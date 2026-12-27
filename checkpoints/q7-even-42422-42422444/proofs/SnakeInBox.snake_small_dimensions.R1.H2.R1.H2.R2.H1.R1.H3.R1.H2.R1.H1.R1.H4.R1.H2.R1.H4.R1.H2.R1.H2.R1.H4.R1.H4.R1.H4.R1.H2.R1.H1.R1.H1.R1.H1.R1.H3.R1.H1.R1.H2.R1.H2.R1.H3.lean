import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36917 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3424597) (lf 9224254832549881741348) (lf 1138823)) (node (lf 59926403964965) (lf 774704906136551452) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 1107993271278157892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621357445551554600) (lf 9002704740385986658318) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863667727) (lf 3416479) (lf 945864778902454314) (lf 43433863667727)) (node (lf 133053390700690) (lf 7600959365160463040542) (lf 133053390700690) (lf 133053390700690)) (node (lf 14027432137) (lf 891795194289242120) (lf 14027432137) (lf 14027432137)) (node (lf 132506990739632) (lf 1062934181702746132) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 101165808427158) (lf 6715398548333900709904) (lf 9224471026222716846154) (lf 101165808427158)) (node (lf 16845873339) (lf 8855419042361449857082) (lf 16845873339) (lf 16845873339)) (node (lf 135804116066455) (lf 1062960569982205960) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946297033705294348346) (lf 1126034055449444372) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319065) (lf 756688308603781144) (lf 1319065) (lf 1319065)) (node (lf 5167980613) (lf 10804871188) (lf 5167980613) (lf 5167980613)) (node (lf 8389369941) (lf 8560036924712169029644) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 9224480004834669281302) (lf 3490077) (lf 3490077)))) (node (node (node (lf 565285) (lf 3228003) (lf 9003056033251550101540) (lf 565285)) (node (lf 1062952877965025420) (lf 7600959364060951412764) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886871749) (lf 639588113840177160) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 1044913185855193102) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 954870335063883822) (lf 1062977062656868394) (lf 44531361898505)) (node (lf 65424767508519) (lf 7379481348182792060968) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929206032956583854226) (lf 1107970178647539720) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 882796790993436692) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008776339) (lf 7896107262643771342864) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107757) (lf 88520752545800) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 7231763265011608305676) (lf 14564384969) (lf 14564384969)) (node (lf 16846151871) (lf 7453223278585886048278) (lf 16846151871) (lf 16846151871))) (node (node (lf 161631833489447) (lf 6715425574329711493144) (lf 161631833489447) (lf 161631833489447)) (node (lf 127007486189767) (lf 1062938032812687382) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070935) (lf 8560172032700990390284) (lf 14967070935) (lf 14967070935)) (node (lf 3162411) (lf 8707610884998695272474) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3260783) (lf 7748515307749944885286) (lf 40133852274697)) (node (lf 104465417232526) (lf 7527028273677414498334) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 78066667864072) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 7748542316153569624078) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1728659) (lf 5829873768000938803216) (lf 9076707919149887209540) (lf 1728659)) (node (lf 16577388695) (lf 927833890537193512) (lf 16577388695) (lf 16577388695)) (node (lf 134705007206611) (lf 909818389160312840) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684412239320891446) (lf 135247849406484) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 990895282853224602) (lf 7379400274593406222360) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 639588115115261964) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 1062926485121302540) (lf 67626072694811) (lf 67626072694811)) (node (lf 3449251) (lf 1044917583901704214) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 7896134288639582126104) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 747687706754334756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 9224317869750525509644) (lf 1827037) (lf 1827037)) (node (lf 3375425) (lf 7453376403172240179226) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3277175) (lf 9224281855247157641254) (lf 42334217805837)) (node (lf 11879686289) (lf 783713204902936606) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 91262015406088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957301805228) (lf 891795194289242132) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 118208171532435) (lf 7526983229984559317008) (lf 8707773038774536716358) (lf 118208171532435)) (node (lf 12416639145) (lf 9150512897748741242926) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907479) (lf 891820483057057800) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 1126008766681628692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421577519247) (lf 8043492068447412797464) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 747686058359308302) (lf 1564861) (lf 1564861)) (node (lf 138003676356763) (lf 8559982881516640485388) (lf 138003676356763) (lf 138003676356763)) (node (lf 3277079) (lf 9002902903167637831702) (lf 3277079) (lf 3277079))) (node (node (lf 128104984289445) (lf 8043492070646436053020) (lf 128104984289445) (lf 128104984289445)) (node (lf 50033081294923) (lf 882796797234806822) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925315) (lf 1107963581577723918) (lf 1925315) (lf 1925315)) (node (lf 3195211) (lf 882795691481841700) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 8707755005684329529380) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 7895990175650529263644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162635) (lf 1044943976006484038) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404841) (lf 7305649321597894688782) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911371) (lf 3539325) (lf 1107994367903711274) (lf 96217938911371)) (node (lf 11363716799950764670996) (lf 8043699237328807100446) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14027399313) (lf 1062931982679457800) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 747687700647411732) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 7822203192758487072784) (lf 9224480052113669275756) (lf 1269787)) (node (lf 138001528610971) (lf 927851482723237960) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076770979996205891734) (lf 1044950569250865160) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16846119099) (lf 693636808805924886) (lf 16846119099) (lf 16846119099))) (node (node (lf 1315079681447624741) (lf 6641611576436974796824) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747322053) (lf 111061479538708) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 882782497342308364) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 7305649328194964455450) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 9224434976534976888868) (lf 13355835527)) (node (lf 3288719403) (lf 8855364982673246896156) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 738667307118723080) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 1125977980355821582) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015053) (lf 1117010368419266646) (lf 1126034055449444394) (lf 97316511015053)) (node (lf 65425170161687) (lf 7379508369780556333096) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327403610195) (lf 882795691481792520) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675407239156768820) (lf 1044926379994693652) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8043618172539944263826) (lf 8043699229632225706000) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12685107357) (lf 91270269943816) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 8559928838321111941132) (lf 16711885013) (lf 16711885013)) (node (lf 16779034814) (lf 9076536757075279380502) (lf 16779034814) (lf 16779034814))) (node (node (lf 127005338443943) (lf 7379517368183718068248) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007083520135) (lf 882794047985975322) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038159) (lf 7748524300655548481548) (lf 14967038159) (lf 14967038159)) (node (lf 3309867) (lf 1044919782924959770) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10403029131) (lf 3408241) (lf 9076680881059448520742) (lf 10403029131)) (node (lf 3288719401) (lf 756691607138664478) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 78068144259080) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408012) (lf 8707809036785230168078) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3556974613) (lf 6715317483540607893520) (lf 9002956971651933814852) (lf 3556974613)) (node (lf 9076653869361651826838) (lf 7600842279266732589100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217476) (lf 1098969576328445960) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130743) (lf 945863679390810132) (lf 16712130743) (lf 16712130743))) (node (node (lf 17044242358287) (lf 8043483061248158040088) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 725164211797442572) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 5682272791614206427148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 1125982378402332694) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174537) (lf 9150548914451132366872) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 882795695575695396) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 9224434963340837355532) (lf 1810649) (lf 1810649)) (node (lf 3522881) (lf 9076689881661633511450) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 9224317884044176670758) (lf 112710479126669)) (node (lf 16174686353) (lf 7600878300367170224158) (lf 16174686353) (lf 16174686353)) (node (lf 999912930287337614) (lf 111055640625160) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 201218144944174) (lf 1062931982679457812) (lf 201218144944174) (lf 201218144944174))) (node (node (lf 6715326495144419672198) (lf 711647914283483152) (lf 9224317901636362715206) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 963865986091106350) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415315) (lf 1062957271447273480) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554745) (lf 1098989367538040852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7010483411371519295630) (lf 6346436649659320827928) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 909815644944941070) (lf 1548473) (lf 1548473)) (node (lf 138003407790235) (lf 738667307521572876) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424537) (lf 8707773012386257649686) (lf 3424537) (lf 3424537))) (node (node (lf 1044936279962468516) (lf 6862945485923151052828) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1486246156383649867) (lf 945847192018108454) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638257863) (lf 7231799294908138962958) (lf 15638257863) (lf 15638257863)) (node (lf 3342667) (lf 1044925280483098660) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 172041) (lf 3408225) (lf 8707773020082839044132) (lf 172041)) (node (lf 130304007577741) (lf 7896026204447548293148) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 1062960573539254346) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 8707601871202370748430) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842263877932630150) (lf 878294296514854936) (lf 1062960569982205994) (lf 7600842263877932630150)) (node (lf 12685058213) (lf 9150512888952648220702) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157846528083) (lf 747682203089190920) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846348531) (lf 909817289648668692) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738740763) (lf 6862999522521609830416) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 8855392031758801862734) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 1099005860212703240) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 8559982887014198624278) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11544101029) (lf 7527055291976643887128) (lf 11544101029) (lf 11544101029)) (node (lf 116561924366530) (lf 127554154201108) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832804045) (lf 1044912086343565324) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8707601877799440515098) (lf 3227943) (lf 3227943)))) (node (node (node (lf 891803995751956615) (lf 3342697) (lf 891803990382428198) (lf 891803995751956615)) (node (lf 4228243499) (lf 9150566931048665137180) (lf 4228243499) (lf 4228243499)) (node (lf 130306960629957) (lf 891789696731021320) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255266891) (lf 8560172033800502018062) (lf 8255266891) (lf 8255266891))) (node (node (lf 7674638256168252850316) (lf 6715299469142098378768) (lf 8707755023276515573828) (lf 7674638256168252850316)) (node (lf 12416639127) (lf 7600959370658021179432) (lf 12416639127) (lf 12416639127)) (node (lf 64327135043605) (lf 1044925280483049480) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885498580) (lf 1125991174495322132) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1286173) (lf 927820696397660176) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 108862456250376) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 738667307118788620) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 7453232285785140805654) (lf 1056881) (lf 1056881))) (node (node (lf 100617059360903) (lf 819738703387082776) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489772093634) (lf 945840589646340122) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14966972575) (lf 9076689873965052117004) (lf 14966972575) (lf 14966972575)) (node (lf 3506477) (lf 1125984577425588250) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624369291) (lf 3539313) (lf 8560181054193896308774) (lf 13624369291)) (node (lf 3288670225) (lf 8855211861385427648542) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 945833992576417800) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845393964) (lf 8707908115977032499214) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 30238650343447) (lf 7895909104260166680592) (lf 9224416979728653418564) (lf 30238650343447)) (node (lf 3825655833) (lf 8855401020266358947884) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716100) (lf 108856349114376) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16577781943) (lf 1107993268392067092) (lf 16577781943) (lf 16577781943))) (node (node (lf 52228882915343) (lf 6641539518842936737816) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564831) (lf 882794047046451212) (lf 1564831) (lf 1564831)) (node (lf 138003542139083) (lf 8707538819708075819020) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293455) (lf 8560172038198548529174) (lf 3293455) (lf 3293455))) (node (node (lf 89462576903014139050622984) (lf 6346391615862070296604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035269) (lf 909817293339967524) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 747675606019375118) (lf 1777825) (lf 1777825)) (node (lf 3211591) (lf 747687700915863588) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918820095555379338) (lf 3195259) (lf 909834881834975274) (lf 918820095555379338)) (node (lf 12550840467) (lf 7600896314765679738910) (lf 12550840467) (lf 12550840467)) (node (lf 5436465169) (lf 134148203380744) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 738675003700232212) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551489900678) (lf 7895963147455695224848) (lf 9076861042636729712710) (lf 7896026205551489900678)) (node (lf 16711622809) (lf 927841587118587958) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 909835981346619400) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933496) (lf 1062964968028782612) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843072142) (lf 7379454317788934766616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 88520752545812) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029609626) (lf 7748371178268217606156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 8560235088593331830806) (lf 3195163) (lf 3195163))) (node (node (lf 1342104577880981547) (lf 7895963154052764991516) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129206509478091) (lf 111061479538730) (lf 129206509478091) (lf 129206509478091)) (node (lf 15503777959) (lf 8559964868217642598414) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 1125990074983727140) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 303117) (lf 3514795) (lf 8707809048879858073636) (lf 303117)) (node (lf 130304812884109) (lf 8043618171436002656284) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 1126027460996972648) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465768) (lf 7748380186566983991310) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1187857) (lf 878304192522305566) (lf 1062964968028782634) (lf 1187857)) (node (lf 134702859460773) (lf 8855419026968287068190) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 909811792090447880) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056435) (lf 1098968476816801812) (lf 2056435) (lf 2056435))) (node (node (lf 120407194837147) (lf 7822257235954015617040) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074925) (lf 88521021857818) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 1126034055449444360) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 6125057705276382412822) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30239724216359) (lf 8043564126041450856472) (lf 30239724216359) (lf 30239724216359)) (node (lf 179225630408775) (lf 135250735710228) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376087631) (lf 1125976880844193804) (lf 6376087631) (lf 6376087631)) (node (lf 3424553) (lf 7231871359099246788634) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2751668233) (lf 3342701) (lf 1107976775717437478) (lf 2751668233)) (node (lf 105015105872015) (lf 6641584558137745408030) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 1062926485121237000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 7748524301755060109326) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237139) (lf 7822104113566684741648) (lf 7748542345840383574084) (lf 1237139)) (node (lf 12819292311) (lf 900812292772921384) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400518164) (lf 1125990074983677960) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136355885252788) (lf 115454224187412) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 85837127663781805736280076) (lf 5829873772398985314328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 129753177489416) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 891789696731086860) (lf 52232909905947) (lf 52232909905947)) (node (lf 3285391) (lf 882787994900447254) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531660455) (lf 8043618169236979400728) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489704943750) (lf 1107974029354909722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1056863) (lf 9224281840953506480140) (lf 1056863) (lf 1056863)) (node (lf 3359035) (lf 8560172040397571784730) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5167521805) (lf 3277173) (lf 7748542329347709157414) (lf 5167521805)) (node (lf 11879702697) (lf 7600842271570151194654) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 1125977980355592200) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957302051020) (lf 738672804676943892) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1252030385236410391) (lf 6198817656675055681552) (lf 9076897070334237114436) (lf 1252030385236410391)) (node (lf 3825541145) (lf 8855337970971087274030) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 129749620178952) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 1044943972181000212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664234464075638292494) (lf 7526983234382605828120) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 466993) (lf 1107974028415385612) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 6125012663782550487052) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490065) (lf 7453376400973216923670) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335525) (lf 6862900449926877265948) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874296258756) (lf 1098968476816801825) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925351) (lf 909805195020632078) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 7748380198661611896868) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171471) (lf 3309947) (lf 1098986069003108394) (lf 1171471)) (node (lf 102266796671122) (lf 8855274911780210950174) (lf 102266796671122) (lf 102266796671122)) (node (lf 14027448525) (lf 738672804676943880) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 891797393312530452) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 48929945346057) (lf 7600833256674315042832) (lf 8707809069770579001418) (lf 48929945346057)) (node (lf 67623924883483) (lf 8043681238323460374586) (lf 67623924883483) (lf 67623924883483)) (node (lf 118211661586583) (lf 1098987168514752520) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1126027458379579412) (lf 2056315) (lf 2056315))) (node (node (lf 270361) (lf 7895963151853741735960) (lf 270361) (lf 270361)) (node (lf 1630403) (lf 90162369667092) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 747674506776330252) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 9224416954439885979670) (lf 3375389) (lf 3375389))) (node (node (lf 1342130966965370923) (lf 7527046286976412385308) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 129207314800843) (lf 891820489163980868) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 6125012664882062114830) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293523) (lf 8560172045895129923620) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1204359) (lf 3473749) (lf 7453376408669798318116) (lf 1204359)) (node (lf 59927477723179) (lf 7527055294175667142684) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058123378647646346) (lf 909835987185123398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621361843598065704) (lf 6125057700878335901710) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1216014783430656015) (lf 3441021) (lf 1044943972181000234) (lf 1216014783430656015)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 909809593067159560) (lf 16174948557) (lf 16174948557)) (node (lf 132506990543024) (lf 1098962979258581012) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 118757994471574) (lf 7379481334988652527632) (lf 9224480033421971603530) (lf 118757994471574)) (node (lf 138001394393243) (lf 9150566947541339553850) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571270) (lf 1098989367538040840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702428286225432634) (lf 1126035154961088532) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 1319057) (lf 6420241640352802766872) (lf 1319057) (lf 1319057)) (node (lf 5704851525) (lf 107762944606228) (lf 5704851525) (lf 5704851525)) (node (lf 6241820701) (lf 8707610877302113878028) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 6125057707475405668378) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9592613182896179609608) (lf 3260771) (lf 9076843009546522525732) (lf 9592613182896179609608)) (node (lf 1062952877763625100) (lf 8043681221830785957916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 76967156219912) (lf 112713566560397) (lf 112713566560397)) (node (lf 893035) (lf 1062927584633110542) (lf 893035) (lf 893035))) (node (node (lf 82209907429036952849072140) (lf 954870335869190202) (lf 1099008059235991594) (lf 82209907429036952849072140)) (node (lf 65424767508503) (lf 7600842277067709333544) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929206034056095482002) (lf 1125984577425457160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 891803990382395412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073901723) (lf 8855337954478412857360) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 88521021014024) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 7305550241306580729868) (lf 16711885015) (lf 16711885015)) (node (lf 16779231454) (lf 7748371183765775745046) (lf 16779231454) (lf 16779231454))) (node (node (lf 161631833538599) (lf 7379508360984463310872) (lf 161631833538599) (lf 161631833538599)) (node (lf 113812943986823) (lf 1098966829831716886) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070927) (lf 9076680866765797359628) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 9224119719063502241818) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 8560172046994641551398) (lf 40134926016521)) (node (lf 855780697969049742) (lf 7895963155152276619294) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139655) (lf 675618010907656200) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 8560199055398266290190) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946361877) (lf 6198808649475800924176) (lf 9224281871739832057924) (lf 1946361877)) (node (lf 105015642742935) (lf 8855392010868080934952) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 945847186716147720) (lf 134704470319301) (lf 134704470319301)) (node (lf 205616661053494) (lf 137447141097492) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 8117414157133615939724) (lf 7600761203478323494936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 725157614727577612) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 1098955282677137420) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457285) (lf 1062931982679621654) (lf 3457285) (lf 3457285))) (node (node (lf 22542605918217) (lf 8043708241229526974488) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 90170758348836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 9224416948942327840780) (lf 1827033) (lf 1827033)) (node (lf 3408193) (lf 7748524308352129875994) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479093899) (lf 3309943) (lf 8560235097389424853030) (lf 112710479093899)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 2818736136) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7583948847) (lf 909809593067159572) (lf 7583948847) (lf 7583948847))) (node (node (lf 100615985488007) (lf 7895918111459421437968) (lf 9002920943954426413126) (lf 100615985488007)) (node (lf 12416639129) (lf 927837189072076846) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 909834881834975240) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 945866977925742612) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 122606218076303) (lf 8855148807692109463576) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 88520215838734) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 8707556834106585333772) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293463) (lf 9076689879462610255894) (lf 3293463) (lf 3293463))) (node (node (lf 128105521160357) (lf 8855148809891132719132) (lf 128105521160357) (lf 128105521160357)) (node (lf 58829979639883) (lf 882796795087323174) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990851) (lf 6051207674188580175886) (lf 1990851) (lf 1990851)) (node (lf 3244363) (lf 891802890870800420) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597587) (lf 3539291) (lf 9224263839749136498724) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 783712105391308828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 1044943973859000390) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 7453223274187839537166) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124955783) (lf 3383707) (lf 1126008766681628714) (lf 113810124955783)) (node (lf 93091568025198314593222676) (lf 8855355976573503766558) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 1107967979624251400) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 90162772344852) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673631771) (lf 7895990169053459496976) (lf 9224480056511715786868) (lf 32437673631771)) (node (lf 16845856923) (lf 954873080487510088) (lf 16845856923) (lf 16845856923)) (node (lf 9076798002144061472918) (lf 1098993765584617480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1130536563082215610) (lf 7231817313704694988822) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 99517413531813) (lf 6715398552731947221016) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284611965122) (lf 111059332055060) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853205) (lf 891789696731267084) (lf 14832853205) (lf 14832853205)) (node (lf 3326245) (lf 7453223280784909303834) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 9076897052742051069988) (lf 11208417415)) (node (lf 34637770743847) (lf 8043735265026314502172) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323589) (lf 747674506507681800) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007723) (lf 7305793436785970806798) (lf 1007723) (lf 1007723))) (node (node (lf 114908697059469) (lf 5756068777307456864272) (lf 7453376426261984362564) (lf 114908697059469)) (node (lf 65424633159703) (lf 7379517376979811090472) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 891802890870751240) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675405039931916340) (lf 1062940778772611092) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8043618172539944263818) (lf 7896134284241535614992) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685058221) (lf 10804871176) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 9002650696090946486284) (lf 14564368537) (lf 14564368537)) (node (lf 16510599358) (lf 9224110709665224228886) (lf 16510599358) (lf 16510599358))) (node (node (lf 100616656707719) (lf 7600878297068635340824) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023109831) (lf 891797393312587802) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827031) (lf 8560181039900245147660) (lf 1827031) (lf 1827031)) (node (lf 3326251) (lf 1062934181702877210) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624254603) (lf 3457393) (lf 9224254833649393369126) (lf 13624254603)) (node (lf 7583703087) (lf 6862963501421172195358) (lf 7583703087) (lf 7583703087)) (node (lf 6375989323) (lf 882783596853706760) (lf 6375989323) (lf 6375989323)) (node (lf 13429788193594314407980) (lf 9002956941965119864846) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5704458261) (lf 6862891436130552741904) (lf 9076743947946906239044) (lf 5704458261)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 1098999269854716114) (lf 1107976775717404680) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 1044942872669356052) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 6198817661073102192664) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564855) (lf 738678858970333196) (lf 1564855) (lf 1564855)) (node (lf 121510733439179) (lf 6124994649384040972300) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 7305793441184017317910) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241161) (lf 981868289972715544) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 891802890870751265) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 9224470992137856385036) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 9224263834251578359834) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 8707908129171172032550) (lf 112711552868493)) (node (lf 12550856885) (lf 8043600158137004769310) (lf 12550856885) (lf 12550856885)) (node (lf 1712209) (lf 115454224007176) (lf 1712209) (lf 1712209)) (node (lf 1648379043382935598) (lf 1098960780235292692) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 7895918115861830975622) (lf 6420223621556246741008) (lf 8707908146763358076998) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 1080959576402952238) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 1098986069003108360) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 1107996566926999572) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191075032088930599054) (lf 6420223625954293252120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 945844441963970574) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 7231862344203410636812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473689) (lf 9002920917566147346454) (lf 3473689) (lf 3473689))) (node (node (lf 1044936280432255142) (lf 7379454319987958022172) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1486246157188956235) (lf 1107976778603741222) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15638257831) (lf 7305586271203111387150) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 1062939679261016100) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 303113) (lf 3440993) (lf 9076707901557701165092) (lf 303113)) (node (lf 103915460010125) (lf 8043600157037493141532) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1098989370558283850) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 9076536752677232869390) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842271574581174410) (lf 878297595049787416) (lf 1098989367538040874) (lf 7600842271574581174410)) (node (lf 16443220149) (lf 927828392979054622) (lf 16443220149) (lf 16443220149)) (node (lf 185823237144659) (lf 84665214124040) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577880275) (lf 945846087204503572) (lf 16577880275) (lf 16577880275))) (node (node (lf 1270046982769180699) (lf 7379517363785671557136) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124077) (lf 1080977168588996686) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 1108013059601661960) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 9002704744784033169430) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12080971941) (lf 7600842268271616311320) (lf 12080971941) (lf 12080971941)) (node (lf 1630279) (lf 129751030005780) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 1062926485121482764) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 9002749782979330211866) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677860873) (lf 3178861) (lf 909818389160345638) (lf 1677860873)) (node (lf 3154468879) (lf 981870488995971100) (lf 3154468879) (lf 3154468879)) (node (lf 121509793800333) (lf 909804095508938760) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255266859) (lf 9076680867865308987406) (lf 8255266859) (lf 8255266859))) (node (node (lf 936845490254913678) (lf 6862873421732043227152) (lf 9002902928456405270596) (lf 936845490254913678)) (node (lf 16577405111) (lf 7822320299542938452008) (lf 16577405111) (lf 16577405111)) (node (lf 102762089264516544363790356) (lf 1062939679260966920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136355885498548) (lf 107756703268884) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 15944730714125) (lf 8855391997673941401616) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 111061479538696) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 747674506507747340) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 7748380190965030502422) (lf 3187075) (lf 3187075))) (node (node (lf 127005338427527) (lf 7379535382582227583000) (lf 127005338427527) (lf 127005338427527)) (node (lf 7896134315035445444742) (lf 945844442769276954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826975) (lf 9224263826554996965388) (lf 1826975) (lf 1826975)) (node (lf 3391797) (lf 7305793443383040573466) (lf 3391797) (lf 3391797)))) (node (node (node (lf 909811796654784651) (lf 3178869) (lf 8707755006783841157158) (lf 909811796654784651)) (node (lf 7583703081) (lf 774706005648179230) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 1044913185854963720) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314162220) (lf 9224416950041839468558) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 47830836387863) (lf 8043483056850111528976) (lf 9003074065242245660740) (lf 47830836387863)) (node (lf 8120639543) (lf 7379517380278345973806) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 111055640805384) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1126007667169984532) (lf 16577650871) (lf 16577650871))) (node (node (lf 52231030431771) (lf 6715326495137909162008) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 891801246301208588) (lf 516157) (lf 516157)) (node (lf 121510733373595) (lf 9076473701182937939980) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375377) (lf 9002893895968383074326) (lf 3375377) (lf 3375377))) (node (node (lf 89464347826477860678582280) (lf 6420178592157042720796) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 945846087204503585) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 78068144308238) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 7231871364596804927524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 918828891648401546) (lf 3219847) (lf 945863679390810154) (lf 918828891648401546)) (node (lf 12550856851) (lf 7822257243650597011486) (lf 12550856851) (lf 12550856851)) (node (lf 7583965257) (lf 135247849226248) (lf 7583965257) (lf 7583965257)) (node (lf 7584194665) (lf 747682203089190932) (lf 7584194665) (lf 7584194665))) (node (node (lf 7896026205551422750854) (lf 6420241635954756255760) (lf 9076897071433748742214) (lf 7896026205551422750854)) (node (lf 1531963) (lf 8855392018564662329398) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 945864778902454280) (lf 135804653068499) (lf 135804653068499)) (node (lf 1121531563521802424) (lf 1098993765584617492) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1318945) (lf 7527028270378879615000) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 82472029306900) (lf 1450145) (lf 1450145)) (node (lf 9224362949183415074970) (lf 8560027917512914272268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 8707809041183276679190) (lf 3244315) (lf 3244315))) (node (node (lf 10994736881380318609451) (lf 756690507627036700) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 113813212455051) (lf 115459526115370) (lf 113813212455051) (lf 113813212455051)) (node (lf 1108013067185733798) (lf 9002686725987477143566) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3195219) (lf 7305793448880598712356) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 565261) (lf 3539297) (lf 9002956954059747770404) (lf 565261)) (node (lf 846773498580074636) (lf 8855274910680699322396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306155323595) (lf 1108015261510713452) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110232232) (lf 882783596853936142) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9346855575561) (lf 927848736225869854) (lf 1098993765584617514) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 9150566932148176764958) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8929206034056162730178) (lf 945840589646282760) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990867) (lf 1107975676205760532) (lf 1990867) (lf 1990867))) (node (node (lf 120407060603027) (lf 7896044212248988041232) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074909) (lf 88520081375240) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 1126035154961088520) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 738672805079711766) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1324087980348211239) (lf 8855220865286147522584) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167279687) (lf 725164212468531222) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376087583) (lf 7305793435686459179020) (lf 6376087583) (lf 6376087583)) (node (lf 3457321) (lf 7305658335394219212826) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899151881) (lf 3162479) (lf 1125991174495354918) (lf 4899151881)) (node (lf 855780697969049742) (lf 6715371534432717832222) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8117504253868195217548) (lf 1098955282677071880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250187) (lf 8560181040999756775438) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161207443) (lf 7895891089861657165840) (lf 8560199085085080240196) (lf 14161207443)) (node (lf 16577454263) (lf 7822347321140702724136) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 91262283989000) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 127550328487956) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 6420169582758764707864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 134151224066056) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 909804095509004300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 891795194289405974) (lf 3318163) (lf 3318163))) (node (node (lf 1035923583082487942) (lf 8855337958876459368472) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 1125988427864424474) (lf 1646665) (lf 1646665)) (node (lf 1056861) (lf 8560235083095773691916) (lf 1056861) (lf 1056861)) (node (lf 3506491) (lf 9002893898167406329882) (lf 3506491) (lf 3506491)))) (node (node (node (lf 24740957921293) (lf 3309941) (lf 8560199068592405823526) (lf 24740957921293)) (node (lf 11879702673) (lf 7895990176750040891422) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 82464848642056) (lf 122609439694991) (lf 122609439694991)) (node (lf 131957302050988) (lf 747680004065902612) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1252047977422454807) (lf 6346391609265000529936) (lf 9224480030123436720196) (lf 1252047977422454807)) (node (lf 8120639529) (lf 900815591307804718) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 134148203560968) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 1062958370958917652) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 86441664369572614550798358) (lf 7600770210677578252312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056825) (lf 88520215658510) (lf 1056825) (lf 1056825)) (node (lf 122610245066907) (lf 693631311247785996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522833) (lf 7748524306153106620438) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402149) (lf 7526983236581629083676) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874766045382) (lf 1098968477689872420) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990887) (lf 945833992576466958) (lf 1990887) (lf 1990887)) (node (lf 3457353) (lf 8560036937906308562980) (lf 3457353) (lf 3457353)))) (node (node (node (lf 25840603766799) (lf 3342715) (lf 1107993268392067114) (lf 25840603766799)) (node (lf 133053390700724) (lf 9150422816960100646942) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448521) (lf 747680004065902600) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 909811792090447892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252200188107210772) (lf 7895981161854204739600) (lf 9224317903835385970762) (lf 84628054252200188107210772)) (node (lf 11585104751533025091626) (lf 8043699252721969889338) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804116164759) (lf 1107994367903711240) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 1099008059235991572) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 8043537104443686584344) (lf 270353) (lf 270353)) (node (lf 1663171) (lf 90170758299668) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 7231871351402665394188) (lf 8389369947) (lf 8389369947)) (node (lf 3391773) (lf 9076861016248450646038) (lf 3391773) (lf 3391773))) (node (node (lf 1417261) (lf 7600833263271384809500) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 891820487016497220) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129453998121) (lf 693632410759413774) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342675) (lf 8707745998485074772004) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 1597575) (lf 3359063) (lf 7748524313849688014884) (lf 1597575)) (node (lf 59926403964941) (lf 7600842270470639566876) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478159274122) (lf 945864784204152902) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 738668407033200654) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1216014783430770703) (lf 3473789) (lf 1062958370958917674) (lf 1216014783430770703)) (node (lf 64324987297813) (lf 8855337962174994251806) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 945838390622994440) (lf 14027432081) (lf 14027432081)) (node (lf 132506722107568) (lf 1107970178647539732) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 972878685320454294) (lf 7527055287578597376016) (lf 9224435001823744327762) (lf 972878685320454294)) (node (lf 12819325083) (lf 981886981670387770) (lf 12819325083) (lf 12819325083)) (node (lf 8191327264458147414166) (lf 1107996566926999560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 6051225692985136201750) (lf 16846250203) (lf 16846250203))) (node (node (lf 1351717) (lf 7600833261072361553944) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 107760797122580) (lf 5704884293) (lf 5704884293)) (node (lf 8389369933) (lf 9076545758776975998988) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 738675004102967322) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 9224416962136467374116) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 8043699236229295472668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629963) (lf 675616911396012040) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255283307) (lf 1098956382188945422) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907429036952849072136) (lf 927851487487967304) (lf 1108015258624950314) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 7822203205952626606120) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 747687700647411720) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 909818389160312852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6862900449933387776138) (lf 7600977371862391160848) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107381) (lf 90170758299656) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 7453124193896525578252) (lf 14564384921) (lf 14564384921)) (node (lf 16779231422) (lf 8560027923010472411158) (lf 16779231422) (lf 16779231422))) (node (node (lf 100617059377319) (lf 7600869289869380583448) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 747686059164614682) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827035) (lf 9224254819355742208012) (lf 1827035) (lf 1827035)) (node (lf 3244331) (lf 882790193923702810) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 8707745999584586399782) (lf 40134926082057)) (node (lf 104465350049934) (lf 8043537107742221467678) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465227) (lf 738668406630367240) (lf 5436465227) (lf 5436465227)) (node (lf 62129722466349) (lf 9076707889463073259534) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 6346382602065745772560) (lf 8560235113882099269700) (lf 29139004497941)) (node (lf 135802505322663) (lf 1080956277868068904) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 1044926379994693640) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130791) (lf 891820483057057812) (lf 16712130791) (lf 16712130791))) (node (node (lf 990895282853224588) (lf 7822122132363240767512) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564859) (lf 88520081440780) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357961290) (lf 1107962482066096140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 1098960780235456534) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 9150512885654113337368) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 882795691481792545) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827025) (lf 9003074034455920082956) (lf 1827025) (lf 1827025)) (node (lf 3440961) (lf 8560181047596826542106) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552835723) (lf 3342711) (lf 9002956955159259398182) (lf 112711552835723)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 107756703088648) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7181295663) (lf 945838390622994452) (lf 7181295663) (lf 7181295663))) (node (node (lf 118209782210711) (lf 8043492064049366286352) (lf 9076707920249398837318) (lf 118209782210711)) (node (lf 16711622839) (lf 7896161322331974303790) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151174) (lf 945863679390810120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 1044946171204288532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 105014031999119) (lf 9150296712871999160344) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564849) (lf 882794047180668942) (lf 1564849) (lf 1564849)) (node (lf 120410684874907) (lf 9002704739286475030540) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 7748542320551616135190) (lf 3326231) (lf 3326231))) (node (node (lf 828759099802173604) (lf 9150296715071022415900) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519692063703115) (lf 891803996489564198) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 133056612319426) (lf 6124994650483552600078) (lf 133056612319426) (lf 133056612319426)) (node (lf 3260747) (lf 909817289648717860) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 106662426919046) (lf 3318163) (lf 7748542328248197529636) (lf 106662426919046)) (node (lf 97318390243469) (lf 6862999529118679597084) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 945866983227408458) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 7748371179367729233934) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6420178585566483398790) (lf 927848735286345744) (lf 945866977925742634) (lf 6420178585566483398790)) (node (lf 12416622757) (lf 7896134291938117009438) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 1125982378402168840) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 882795691481792532) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859676187) (lf 8855220860888101011472) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 8855401035659521736776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798001593970114710) (lf 1108000964973576200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 7305604289999667413014) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 98967590600869) (lf 6862972505321892069400) (lf 98967590600869) (lf 98967590600869)) (node (lf 112163609419970) (lf 115454224113684) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832853197) (lf 909804095509184524) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 7748371185964799000602) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 9224480012531250675748) (lf 13355901063)) (node (lf 25841409253391) (lf 8855392004271011168284) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 76968632614920) (lf 114912724033677) (lf 114912724033677)) (node (lf 876619) (lf 7453367389375915655182) (lf 876619) (lf 876619))) (node (node (lf 114910844559501) (lf 5829855753602429288464) (lf 7748524331441874059332) (lf 114910844559501)) (node (lf 11437512784544570728470) (lf 7896026211044618059816) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 46734814781461) (lf 909817289648668680) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675407238955171892) (lf 1098969576328445972) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 8043618171440365453450) (lf 8043708236831480463376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 107762944606216) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 675616911396077580) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 7231871356900223533078) (lf 1056893) (lf 1056893))) (node (node (lf 127005875314855) (lf 7896026202248525037592) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486173319) (lf 891801247240732698) (lf 127007486173319) (lf 127007486173319)) (node (lf 14967038111) (lf 8707754992490189996044) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 1098962979258712090) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10403045515) (lf 3482023) (lf 7453376409769309945894) (lf 10403045515)) (node (lf 3288702993) (lf 7527046288075924013086) (lf 3288702993) (lf 3288702993)) (node (lf 5302214671) (lf 891790796242665480) (lf 5302214671) (lf 5302214671)) (node (lf 13429734148749316948012) (lf 9076743918260092289038) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 5704491029) (lf 7526974222785304559632) (lf 9224317900536851087428) (lf 5704491029)) (node (lf 3825655861) (lf 8043618180232095678508) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109380) (lf 1125991174495322120) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880279) (lf 1062957271447273492) (lf 16577880279) (lf 16577880279))) (node (node (lf 52228882915351) (lf 6346391613663047041048) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 747686058225090572) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 7231799293808627335180) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211535) (lf 7453367393773962166294) (lf 3211535) (lf 3211535))) (node (node (lf 57727112224777) (lf 1080947481775046680) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 891802894830452772) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 675618010907705358) (lf 1810593) (lf 1810593)) (node (lf 3178821) (lf 9003056027753991962650) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 9076861025044543668262) (lf 112711552966797)) (node (lf 12282405011) (lf 7379535385880762466334) (lf 12282405011) (lf 12282405011)) (node (lf 5436465225) (lf 127550328307720) (lf 5436465225) (lf 5436465225)) (node (lf 1648379043382935598) (lf 1107967979624251412) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 7896026205551489900690) (lf 7379454313390888255504) (lf 9076843028238220197958) (lf 7896026205551489900690)) (node (lf 12416524441) (lf 8043618185729653817398) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 1107993268392067080) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 1126010965704917012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843104918) (lf 6641584554839210524696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 1044923633766301710) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 7305649320498383061004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 9076707893861119770646) (lf 3490073) (lf 3490073))) (node (node (lf 1044936280432255140) (lf 7600815248872875294748) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1486246157188972619) (lf 107762944606250) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577781959) (lf 7453160223793056235534) (lf 16577781959) (lf 16577781959)) (node (lf 3457357) (lf 1098968476816850980) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 565257) (lf 3473761) (lf 9224281854147646013476) (lf 565257)) (node (lf 130304812884133) (lf 8855256896282189807644) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 1107996569813041226) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835670185) (lf 7231871352502177021966) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174406) (lf 878288799225069596) (lf 1107996566926999594) (lf 7600842271574581174406)) (node (lf 16443154597) (lf 8855392005370522796062) (lf 16443154597) (lf 16443154597)) (node (lf 185823505580115) (lf 882790193923571720) (lf 185823505580115) (lf 185823505580115)) (node (lf 2023667) (lf 1044925280483049492) (lf 2023667) (lf 2023667))) (node (node (lf 1270064576834273307) (lf 7527109330774125920272) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124061) (lf 1080980467123880020) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 1099008059235991560) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658419772) (lf 9076491721079005593622) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12081004709) (lf 7822203197156533583896) (lf 12081004709) (lf 12081004709)) (node (lf 47834058006599) (lf 134151224066068) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 1098955282677317644) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 9076536759274302636058) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751602697) (lf 3244397) (lf 1044926379994726438) (lf 2751602697)) (node (lf 3154436111) (lf 1080949680798302236) (lf 3154436111) (lf 3154436111)) (node (lf 130305886822541) (lf 945832893064773640) (lf 130305886822541) (lf 130305886822541)) (node (lf 7181262891) (lf 9224254820455253835790) (lf 7181262891) (lf 7181262891))) (node (node (lf 936845490254913676) (lf 7379382255796850196496) (lf 9076689904751377694788) (lf 936845490254913676)) (node (lf 101717107859607) (lf 7896107275837910876200) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1098968476816801800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027414004367540) (lf 108856349114388) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 85835946946058649289785356) (lf 954842294161932304) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228341807) (lf 115459526115336) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278219) (lf 76968632680460) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 9076545764274534137878) (lf 3219847) (lf 3219847))) (node (node (lf 127005875298439) (lf 7600896311467144855576) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 1062938033081122842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 778333) (lf 8707773006888699510796) (lf 778333) (lf 778333)) (node (lf 3424565) (lf 7453367395972985421850) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3195253) (lf 9002902911963730853926) (lf 1155085)) (node (lf 7583703057) (lf 6715398556030482104350) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 1098956382188716040) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 9224480000436622770190) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447000599) (lf 8855139796094808195088) (lf 9076861041537218084932) (lf 47832447000599)) (node (lf 3825639449) (lf 7600878309163263246382) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 115454224187400) (lf 65426915254355) (lf 65426915254355)) (node (lf 9150697582724241866934) (lf 909835981346619412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 34636696838159) (lf 6862900447727854010392) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 909815644810723340) (lf 516145) (lf 516145)) (node (lf 138003542139035) (lf 9224047653772882788364) (lf 138003542139035) (lf 138003542139035)) (node (lf 3440913) (lf 9076680872263355498518) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678565896) (lf 6641539521041959993372) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 972891882211819716) (lf 945846090358997028) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 999920078052524192) (lf 882783596853755918) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3260743) (lf 7305658340891777351716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 918828892453707914) (lf 3244411) (lf 1044942872669356074) (lf 918828892453707914)) (node (lf 16308986039) (lf 7896044219945569435678) (lf 16308986039) (lf 16308986039)) (node (lf 5436416017) (lf 137447140917256) (lf 5436416017) (lf 5436416017)) (node (lf 7584194641) (lf 84665214124052) (lf 7584194641) (lf 7584194641))) (node (node (lf 13745439023113) (lf 6862963493724590800912) (lf 9224471024023693590598) (lf 13745439023113)) (node (lf 33539064422427) (lf 954863184882860086) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976631447) (lf 1044943972181000200) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531562716496056) (lf 1108000964973576212) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 270367) (lf 7600815246673852039192) (lf 270367) (lf 270367)) (node (lf 855787295642878112) (lf 88521021014036) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9224371956382669815962) (lf 9076536751577721241612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 9002956946363166375958) (lf 3277083) (lf 3277083))) (node (node (lf 1342130966160048171) (lf 6420241642551826022428) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 129207314784459) (lf 127554154201130) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 9076473702282449567758) (lf 1908841) (lf 1908841)) (node (lf 3227987) (lf 7453367401470543560740) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 303125) (lf 3162467) (lf 9076743930354720194596) (lf 303125)) (node (lf 1062952877965025444) (lf 9150422815860589019164) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912724082829) (lf 1126029660020228204) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129196200) (lf 909805195020812302) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 44531361898509) (lf 954870334929666092) (lf 1108000964973576234) (lf 44531361898509)) (node (lf 1499191) (lf 981871588507598878) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 1044919782924828680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 1125990074983677972) (lf 2007157) (lf 2007157))) (node (node (lf 120407060603019) (lf 8043618164838932889616) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107765) (lf 88520215609352) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 639588114242846732) (lf 8120901657) (lf 8120901657)) (node (lf 16846348511) (lf 7231862349700968775702) (lf 16846348511) (lf 16846348511))) (node (node (lf 1324087980348211239) (lf 9150368770466037219352) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 909815645481811990) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376054863) (lf 7453367388276404027404) (lf 6376054863) (lf 6376054863)) (node (lf 3506473) (lf 7453232287984164061210) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4899282953) (lf 3211631) (lf 7305793449980110340134) (lf 4899282953)) (node (lf 104465417232550) (lf 6862945487022662680606) (lf 104465417232550) (lf 104465417232550)) (node (lf 8707854109071898132620) (lf 1107962482066030600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 137454793089226) (lf 9002902898769591320590) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 1269907) (lf 8043465042451602014224) (lf 8707773037675025088580) (lf 1269907)) (node (lf 12282290327) (lf 7896134297435675148328) (lf 12282290327) (lf 12282290327)) (node (lf 134704738771155) (lf 882796790993436680) (lf 134704738771155) (lf 134704738771155)) (node (lf 205616728432726) (lf 129749620178964) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 121506572230797) (lf 6715317487938654404632) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 135250735710216) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 945832893064839180) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 909809593067323414) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999046) (lf 9150485864056349065240) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 747687700647411745) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 8707809035685718540300) (lf 1056857) (lf 1056857)) (node (lf 3522875) (lf 9076680874462378754074) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 8707773021182350671910) (lf 42333143965709)) (node (lf 16174686383) (lf 8043564129339985739806) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 84664140333064) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080994218401956012) (lf 82466190835732) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1252047979033067543) (lf 6862900443329807499280) (lf 7748542346939895201862) (lf 1252047979033067543)) (node (lf 8120639513) (lf 7822347324439237607470) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 135247849406472) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 1098987168514752532) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664369572614550798350) (lf 7822131139562495524888) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056817) (lf 725164211931660302) (lf 1056817) (lf 1056817)) (node (lf 138003676356811) (lf 7305604284502109274124) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211543) (lf 8560181045397803286550) (lf 3211543) (lf 3211543))) (node (node (lf 128104984289447) (lf 7600770212876601507868) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874766045380) (lf 91270269976614) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1892547) (lf 1044913185855012878) (lf 1892547) (lf 1892547)) (node (lf 3490121) (lf 9076545771971115532324) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43432789811215) (lf 3375485) (lf 1126007667169984554) (lf 43432789811215)) (node (lf 133053122248850) (lf 837756400431480862) (lf 133053122248850) (lf 133053122248850)) (node (lf 16174948559) (lf 82466190835720) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 945840589646282772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84628054252200188107210760) (lf 8043555114444149587984) (lf 9076843030437243453514) (lf 84628054252200188107210760)) (node (lf 11585104751533025091610) (lf 7896161328929044070458) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068487) (lf 945866977925742600) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702428837122228314) (lf 1108015258624950292) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 1319071) (lf 8855193843688383250456) (lf 1319071) (lf 1319071)) (node (lf 1728707) (lf 90168610816020) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 7305658327697637818380) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 9224434968838395494422) (lf 3440925) (lf 3440925))) (node (node (lf 59926672416811) (lf 8043555121041219354652) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634058124478226456770) (lf 909834887673495620) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361844068098120) (lf 7748326143371455447054) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375445) (lf 9002893903664964468772) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 1204363) (lf 3359067) (lf 8560181053094384680996) (lf 1204363)) (node (lf 59926403915789) (lf 7822203199355556839452) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1044943972181000225) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 7231862345302922264590) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431687) (lf 3506557) (lf 1098987168514752554) (lf 113809185431687)) (node (lf 11363464596172608667668) (lf 7600977379558972555294) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 1044917583901540360) (lf 16174948553) (lf 16174948553)) (node (lf 1085497268139327664) (lf 1125984577425457172) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118759605141657) (lf 7600842263873569800208) (lf 9224471044914414518380) (lf 118759605141657)) (node (lf 16845889723) (lf 8855365006862502707272) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571222) (lf 1126010965704917000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 6125012669280108625942) (lf 16846250171) (lf 16846250171))) (node (node (lf 3020234789) (lf 7895981166252251250712) (lf 3020234789) (lf 3020234789)) (node (lf 1459212463857270853) (lf 108862456250388) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 9224119711366920847372) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 7231862351899992031258) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 9076861023945032040484) (lf 11208351879)) (node (lf 1433647) (lf 7822347314543632957468) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 693631310173929480) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742795) (lf 1107963581577904142) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429036952849055752) (lf 963886881576763476) (lf 1126029657402867754) (lf 82209907429036952849055752)) (node (lf 65425170161703) (lf 783718702461075496) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972369477) (lf 90162772344840) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407239156768852) (lf 945847186716147732) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8043492070650799079562) (lf 7896125277042280857616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 91262015512584) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 7748272099076415275020) (lf 14564368585) (lf 14564368585)) (node (lf 137455464071358) (lf 8707601875600417259542) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 96218610196615) (lf 7896017195049270280216) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 88521021145114) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070879) (lf 7453376395475658784780) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 891797393312661530) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9597722763) (lf 3342703) (lf 9002893904764476096550) (lf 9597722763)) (node (lf 3288719405) (lf 8855193846986918133790) (lf 3288719405) (lf 3288719405)) (node (lf 5302214727) (lf 747675606019325960) (lf 5302214727) (lf 5302214727)) (node (lf 68726792233005) (lf 8560235084195285319694) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 8707809066472044118084) (lf 46731190542357)) (node (lf 135801968320663) (lf 7527055302971760164908) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 1062940778772611080) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 909834881834975252) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 76974471151628) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 1125976880844013580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 1107967979624415254) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 927825094444171288) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 882795697723179044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 9076861010750892507148) (lf 1826977) (lf 1826977)) (node (lf 3506497) (lf 8707755000186771390490) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 9076743931454231822374) (lf 95118293082253)) (node (lf 16174686377) (lf 7379517371482252951582) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378695822) (lf 108856348934152) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 201218144944206) (lf 1044917583901540372) (lf 201218144944206) (lf 201218144944206))) (node (node (lf 118209782145159) (lf 8855148803294062952464) (lf 9224281872839343685702) (lf 118209782145159)) (node (lf 12416622761) (lf 954858786836348974) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 1044942872669356040) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 1062960569982205972) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 122606218043535) (lf 711652312329994264) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564833) (lf 891801246435426318) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 6125057699778824273932) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408153) (lf 8560199059796312801302) (lf 3408153) (lf 3408153))) (node (node (lf 1044931881915957412) (lf 711654511353249820) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1486237360290627659) (lf 909818394999078950) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577798375) (lf 675618012249899022) (lf 16577798375) (lf 16577798375)) (node (lf 3293515) (lf 945846087204552740) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 106505) (lf 3375457) (lf 8560199067492894195748) (lf 106505)) (node (lf 130304007577765) (lf 6863008536317934354460) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625469003) (lf 1044946175029739594) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803273) (lf 8560027918612425900046) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600770206283894702214) (lf 878288798956634136) (lf 1044946171204288554) (lf 7600770206283894702214)) (node (lf 16443187381) (lf 8855364983772758523934) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 738675003700232200) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007283) (lf 891802890870751252) (lf 2007283) (lf 2007283))) (node (node (lf 50031738724379) (lf 783705508321542160) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 1080973870054113352) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 1126015363751493640) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 7453178242589612261398) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98967590600869) (lf 7379481339386699038744) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561655931074) (lf 115459526115348) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832853149) (lf 945832893065019404) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 8560027925209495666714) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 882796790993469478) (lf 13356032135)) (node (lf 3154468903) (lf 8855419025868775440412) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 882782497342062600) (lf 130306155323533) (lf 130306155323533)) (node (lf 876587) (lf 7748515294555805351950) (lf 876587) (lf 876587))) (node (node (lf 936836693155233932) (lf 6420151563962208682000) (lf 8560181070686570725444) (lf 936836693155233932)) (node (lf 12416639143) (lf 8043618178033072422952) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158293) (lf 945846087204503560) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641074869) (lf 1107976775717404692) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8043618172539877081226) (lf 9150512881256066826256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 108856349040648) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 693631310173995020) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 7305658333195195957270) (lf 1056889) (lf 1056889))) (node (node (lf 127004935774343) (lf 9150404799263056248856) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023044231) (lf 909815645750247450) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827023) (lf 9002902897670079692812) (lf 1827023) (lf 1827023)) (node (lf 3457325) (lf 1107970178647670810) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624270987) (lf 3506545) (lf 7748524314949199642662) (lf 13624270987)) (node (lf 7583703085) (lf 8043555122140730982430) (lf 7583703085) (lf 7583703085)) (node (lf 5302181903) (lf 909805195020582920) (lf 5302181903) (lf 5302181903)) (node (lf 110016824881924623630434348) (lf 9224317870850037137422) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 9076843027138708570180) (lf 1237015)) (node (lf 3825655849) (lf 7896161321232462676012) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269653364932) (lf 107756703268872) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 1098986069003108372) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636696870927) (lf 6420178589958019465240) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564847) (lf 88520081621004) (lf 1564847) (lf 1564847)) (node (lf 121510733439131) (lf 7305586270103599759372) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 7748515298953851863062) (lf 3244303) (lf 3244303))) (node (node (lf 57728185999369) (lf 6198817663272125448220) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906183) (lf 909817295487451172) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 738668406630416398) (lf 1777873) (lf 1777873)) (node (lf 3293509) (lf 9076861018447473901594) (lf 3293509) (lf 3293509)))) (node (node (node (lf 774704907479523466) (lf 3187075) (lf 891820483057057834) (lf 774704907479523466)) (node (lf 16308953269) (lf 7527109338470707314718) (lf 16308953269) (lf 16308953269)) (node (lf 7583965263) (lf 129749619998728) (lf 7583965263) (lf 7583965263)) (node (lf 201217742061614) (lf 1125982378402168852) (lf 201217742061614) (lf 201217742061614))) (node (node (lf 7896026202252887867526) (lf 7600815242275805528080) (lf 9003074066341757288518) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 7896134305132256542774) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1126007667169984520) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 1044950569250865172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140627843104910) (lf 6715371531134182948888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 1062938032275816462) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675162) (lf 7453223273088327909388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 9224281846451064619030) (lf 3522841) (lf 3522841))) (node (node (lf 32438747504683) (lf 7822176177757792567324) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 108862456250410) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 7748308128972945932302) (lf 16577781927) (lf 16577781927)) (node (lf 3490125) (lf 1107975676205809700) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 172045) (lf 3490145) (lf 8560235096289913225252) (lf 172045)) (node (lf 130303739076749) (lf 7896044218846057807900) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 1044950573076250706) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621465800) (lf 7305658328797149446158) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7600842271574514024582) (lf 878294296917508126) (lf 1126010965704917034) (lf 7600842271574514024582)) (node (lf 134702591025317) (lf 8043744273325080887326) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505596499) (lf 891797393312530440) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846315731) (lf 1062939679260966932) (lf 16846315731) (lf 16846315731))) (node (node (lf 1270064576834289691) (lf 7600896307069098344464) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107771) (lf 1080981566635507798) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 1108015258624950280) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 9224065673668950442006) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 7895990173451506008088) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 134149076582420) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087639) (lf 1107962482066276364) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 9224110711864247484442) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899086345) (lf 3309933) (lf 1062940778772643878) (lf 4899086345)) (node (lf 97318524477583) (lf 6420223629252828135454) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 1044912086343319560) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 7453376396575170412558) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 7600743184681767469072) (lf 9224263857341322543172) (lf 10403111059)) (node (lf 12819292327) (lf 9150485872852442087464) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726246480931749908) (lf 1107975676205760520) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706416484532) (lf 111055640805396) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 85837127537679366701088780) (lf 1080943083728535568) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341791) (lf 127554154201096) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905995) (lf 882782497342128140) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 9224119716864478986262) (lf 3252619) (lf 3252619))) (node (node (lf 819750800968704134) (lf 7896044216647034552344) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466154191170060422) (lf 1098966830100152346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778329) (lf 9002920912068589207564) (lf 778329) (lf 778329)) (node (lf 3359031) (lf 7748515301152875118618) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1946296333) (lf 3228021) (lf 9076689888258703278118) (lf 1946296333)) (node (lf 11879702701) (lf 7379481342685233922078) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 1107963581577674760) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057873069) (lf 693636807732150292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 702640715028725776) (lf 9224434994127162933316) (lf 47832447049751)) (node (lf 8120639541) (lf 7600959373956556062766) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 127550328487944) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 945864778902454292) (lf 2039929) (lf 2039929))) (node (node (lf 52228882882575) (lf 7379409281792660979736) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056829) (lf 945844441829752844) (lf 1056829) (lf 1056829)) (node (lf 122610245066955) (lf 6051225687487578062860) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457297) (lf 9224254824853300346902) (lf 3457297) (lf 3457297))) (node (node (lf 97318121824421) (lf 6715326497336932417564) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044949476249747652) (lf 1044925280483049505) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2900074) (lf 891790796242714638) (lf 2900074) (lf 2900074)) (node (lf 3293511) (lf 7453232293481722200100) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918828892453732493) (lf 3277179) (lf 1062957271447273514) (lf 918828892453732493)) (node (lf 16308986003) (lf 8043618172535514284062) (lf 16308986003) (lf 16308986003)) (node (lf 7583965201) (lf 693636807732150280) (lf 7583965201) (lf 7583965201)) (node (lf 7584194609) (lf 882790193923571732) (lf 7584194609) (lf 7584194609))) (node (node (lf 48929945346069) (lf 7527046280379342618640) (lf 9224480031222948347974) (lf 48929945346069)) (node (lf 34638576050203) (lf 1080963974449463350) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804116164807) (lf 1062958370958917640) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121530463204868280) (lf 1126015363751493652) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 270365) (lf 7822176175558769311768) (lf 270365) (lf 270365)) (node (lf 1614019) (lf 84671052595220) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 9224110704167666089996) (lf 1810525) (lf 1810525)) (node (lf 3293467) (lf 9076843001849941131286) (lf 3293467) (lf 3293467))) (node (node (lf 1342130966965354539) (lf 6862963500321660567580) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410282221707) (lf 891820483057057825) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 6051225688587089690638) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277139) (lf 7748515306650433257508) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 565269) (lf 3195235) (lf 9224317882944665042980) (lf 565269)) (node (lf 1062946280693858444) (lf 837755300919853084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849541) (lf 1108019657409740916) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621220008) (lf 945833992576647182) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 26939175854089) (lf 927848737299611694) (lf 1126015363751493674) (lf 26939175854089)) (node (lf 31339772698647) (lf 1080950780309930014) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 1098962979258581000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 91262283989012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073885339) (lf 7600959357463881646096) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 10804690952) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 6124958620587021942796) (lf 14564384981) (lf 14564384981)) (node (lf 16846348479) (lf 7305649325995941199894) (lf 16846348479) (lf 16846348479))) (node (node (lf 161631296618535) (lf 783709906368053272) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 1044923634303172630) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 7748515293456293724172) (lf 6375989279) (lf 6375989279)) (node (lf 3522857) (lf 7748380193164053757978) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 7453367402570055188518) (lf 22541666230281)) (node (lf 96768768655502) (lf 7379454321087469649950) (lf 96768768655502) (lf 96768768655502)) (node (lf 8707854109071898083468) (lf 1125976880843948040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 9076689875064563744782) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 684626316519211024) (lf 9002920942854914785348) (lf 14161240211)) (node (lf 16577388711) (lf 8855364989270316662824) (lf 16577388711) (lf 16577388711)) (node (lf 121510330785989) (lf 891803990382395400) (lf 121510330785989) (lf 121510330785989)) (node (lf 205616728432694) (lf 134148203560980) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 846764701413228684) (lf 6862891440528599253016) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325111) (lf 137449758998536) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 1044912086343385100) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 945838390623158294) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981531652230) (lf 900803496679899160) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 747687708901818404) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194915959185433296928) (lf 9002956940865608237068) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 9224254827052323602458) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 9002920926362240368678) (lf 42334217707533)) (node (lf 11879686313) (lf 8855220868584682405918) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728646) (lf 90162369560584) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 130307833036972) (lf 882787994900283412) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1252047979033116695) (lf 7379409277394614468624) (lf 8560199086184591867974) (lf 1252047979033116695)) (node (lf 12416639157) (lf 8855364992568851546158) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 137447141097480) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 1107994367903711252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550765582) (lf 7895918115857467949080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 738678859104550926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245001371) (lf 7748326142271943819276) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 8707754997987748134934) (lf 3227927) (lf 3227927))) (node (node (lf 128105521160359) (lf 7895918118056491204636) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 882796790993436705) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 1098956382188765198) (lf 1990891) (lf 1990891)) (node (lf 3162443) (lf 9224119724561060380708) (lf 3162443) (lf 3162443)))) (node (node (node (lf 43433863553039) (lf 3391869) (lf 909835981346619434) (lf 43433863553039)) (node (lf 133053390684306) (lf 7527172388865490616350) (lf 133053390684306) (lf 133053390684306)) (node (lf 14027448465) (lf 882787994900283400) (lf 14027448465) (lf 14027448465)) (node (lf 132506990739664) (lf 1044919782924828692) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 84628054252200188107194376) (lf 774698309066784784) (lf 9224434997425697816650) (lf 84628054252200188107194376)) (node (lf 12685107355) (lf 8043735281518988918842) (lf 12685107355) (lf 12685107355)) (node (lf 122609976533143) (lf 1044946171204288520) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702428837122228282) (lf 1126029657402867732) (lf 1702428837122228282) (lf 1702428837122228282))) (node (node (lf 1319069) (lf 9150341748868272947224) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 91270269943828) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 7748380185467472363532) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 9076897045045469675542) (lf 3473693) (lf 3473693))) (node (node (lf 24741897609229) (lf 8855211860285916020764) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 1044942876494856260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361844068098088) (lf 8559982882616152113166) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391829) (lf 9076680879959936892964) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p36917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d40d981af050228dc438c17d068605a23f5c0110fd6188475b8833889a02141f488058e9a21cc3f047eb86ee1fac29f87f90d321a6c84f47f986ee17923f5d179212d1ee6018800c8f1b46043c7474b8fc61fd2399c7770ca7203443c464f89ba46141cd45bd87da46d43f082f30e6a0a043ae829d01b10bd619191c28337066c17a85bb8022003c69a45b9810a1e44272c85f0e9d066e11a819a87c73adc2118eb286af222c3dc42fb81823a4a0cdc2f50262052401a80990022005400982fb0336067c3c887370e9e02141f186231725066e01a8149238a0bd4098809900220054009819b089a2e4a14fc4351d79066e01a819b10661ccc8e3419b853e0c8c1ab82fb0026003c008817b013e0bd401a80330292066c8de84e507c21942272c57d0026003c008817b013e00d4019819b237a0aac098819f088200cc050817b0132005400787930e721d8406d84d30fd61fe400080090096425483f85ed07710a7e17d857d0026003c008817b013e0bd401a80330292066c8de82a5053e04c40508099002a470c8d4813b0e961dec3bf88050e7e1d143e187ed0b761cc4272819f0f1a1e44399873710661d3c042887107c6194c5c944e5806a05248e287310b7a16e401a80330292066c15580a10132004400a800f002621c48e387331066193c5c984e5235a036a272c4490a7e13928e3c78d033d21c61f0841485f705ec04f82f5006a00cc0a4819b01320bec43851c5810a46e63a787370f22067a17dc2a50262004400a800f0026067c3c787350ee2045c18a91a90e961ee417d86250c622e4e5c9806f237201c25c9c04b1d6d21c601a814910e20c545c943b186f20ec2438c2f5006a05245c9800f002205ec04f80350066066c8d4874b0f720a7c15291c305f6067c3c7873510e21bf25c9cb93022d46a63bc87c12351470e396858906be04ec3e191c191021dea8dec31f04121eb43d7873f0e8a1f0c3bf91a9a35216ea8dcd1b9042e10a47f251b9a122108c83b51b78e5a1cc432551b5822e1dd439c87e507d946be3fa854590be21d226bc4dd09ae15142df88071116203a3fcc7f900e145261bb83cd07611fae2ce844909ae16fc408873f0fd610543284b93a2921dc23fcc4070ca116ee14f82a506bd0bd601a822d0b761fe417a91b6970b1a542f24b7d8d2a1b523fcc5bb006a00cc0a4822d03360a9414f82ab053a027c0bd8011001e004c8d5828723720bcc17c810f16fa2e1488591af168e0d7c3e1873f0ef604ec2c18589092a1fe4356873b10b52e1601a8033045a066c152829f05560a74098809f02f602640088015001e442c00380c100e246f4203813b0ef61cfc3e1835f0e5a2e148da84351725442e14086950d323c0a60fc7a1172f21bc4194b7da3720be4179803500660524116819b053a0044007801316fa351c6a18d310d3246fa5bed1b9021e0bcc2dd803500660524116819b054a0a7c155829d0262027c0bd80990022003c009910b000e030403891bd02761dec39f87c306be307c5be8b97237f0a5413d51bd806a08b400880150b06452c31a819f0f1e1cd43f984951dc6108c764514b845a452c0fa51bb852a06528dcc5bb006a08b48dbd14b03e1442e17982f905021a3c34a8699221546d6314885783ea1e8439988330ca116ee01a8033029208b40cd82a5053e0aac14e8131013e05ec04c8011001e004c0fd831f23560a1c2dd813b0ef61dfc39f87450f861ebc1af820b0e5a1cbc3988629168e01dc8da84070c9220d439b88570d5146d631487310e5a026403b806f080e001c60f828105e646843d091b38e6620cc3244c1f8d1e1a5460f45bb829200cc01a822d03360a7c152831f0026003c0bd809f0b760d7c3e1873f0f5a082c31491b1a2d2067a40fc81f0bad46be0608d3ca35b1d8439c8793033d46ae3d987b50e7e1d043e1877d06be46a62dd813a8337066c06c91a78f2646964218760a3470304006518ba3160e623ebc80d0fad1e9641087370f491cf63cb84970e7a1fea8d0c22d03f1467e2209142a33b1cf43d5519b8c6a0fb48ccd15303f1465e89e8398a32b1cf43cb51938f2e0e748c8c73d0fb1463e439874ca31b13e401680f2a3171f5c4068794a313460c1ce5187873a461624b91838fa2460643987f28fc7217c3f1517f8c46175a8bec4ab22dd1e2e39e878aa2f718bc89351798d3217928bbc37b08460e423c4c7890f4145d60998114a2e7134c24b5171901a1fe2411c8230bad45be2eb84951047208c3fbc8430fed45b61e68616a2d708bc0fa51698bae1e3c439881ea2cf08d40d151659046175a3c4c86f0f11458e313914ca2c344643f1515f83f6457688e81f6a2b7011c0485159880e45328abc047228d450e8a183eca2ab175c223882522a20fb28a9c7a922a320343f3514f88160faa8a6d14307d5452e3d191498e6a1e3c0cf5147805200328a2c62f2219450e89187e2a2830a0414e81a2a27f0fb41ce913da2521f823e6c86f0f9944ee14e913981820a0289bc2ab034144d60239133817244c6012800ca25f011c006512d8bae0e74895c81f225321cc3e847a58f4a07da893c5d7223607e2892c85f0f49448e39b91219042175a88fc5e10bbe13e4251510da21a44762eb911b8f4a446642f8820a22f068c88ac7a3222721cc3c75111888e0e72887c22f0c5e07e2886c22f03f1) (ReplayFast.packedGroup 6 0x1d7439a87710f461f8408b82f304fe135c16f81fb065606d431a81f4836b3f445e182b702d206d41ba429f8132004400a801305020bcc08b87750e721e9c3f2829f09af01dc20383eb0c6a189c75984351fd50a7e1798011002607ec53f41b3820a06bc0cd8131029200cc04c8079002206cc03f829f053a03643ae87350fc20f9c1f6840700ee085c8e5429f8022005414082f3236a18d48e58eb3042e10d403b41b3819e00cc04c8011002a06cc14e80d90eba1cd43b887a30fc2045c179827f05be0a4414f81fb042e08348e581f5238a3a7a0d9c109006a02640088015050209f41798871051a045c3ba87390f4e1f940d9829f80ee101c1f586350c4e0a7c75941b3864a0bcc0fd820d031607c451b834122a5041600981050366012c0088e90836b095c12f8a36836704140d7819b026205240198099002a004c037807103f606d47f08ff51fa60dec214800d1ff600bc31481b31fe506d60fd8149006600540098377084610d40068fe51fae40440178629200606ce0d98a4103e906ce00887a30f4e1cd439c875d0eea036c06c811709c60a74179910a820b06bc0cd81310292042403c81050002002402584d70022089c0d990fb042608340da8bd089af033c019801109ae065482e88790501135e0088013042608343f591a9036b0bcc3a6827e820b04240678037006600d404c8011002a01bc0388213041a04140da829d01b21d7439a8771022e0bcc13f82df1d422e0c26b41af826202640088015021e06bc03f8737000e0304037807103f6101c3a7853f112e3ae23a7c74f084608cc75b473780221d7c29f8737035e1d84008801304663a2a3b0c1490262066c08781af00fe1d7c0198099002200543b0829d01b21d7439a87a30fc24724759863517260fa40fd840700ed472600891c900ee101c21a83e9239718d43138ebca39300440fd8213041a2e4c74f82af238b0adc8a9cb8106e92e4e31a81f68ec301e408481490262066c299810f035e01fc3af853f0ec20004113801104663a7c8e281b68ec30264008801300de01c40fd84070ec23a2c44bc63507d220ce8a981f68ec30264038840700de033c01b8033006a004400a821710660a7406c875d0ec21cd439c87e10faa0fa431086350c4e0e647598e9f0ff217c48424833850209f4438818b112e2e4a3afc1310132004400a875f0d3220cc0258eec906701c434c8eed08463b4a3afc1af044e043c0cd81490022004c3af80010012012c5e8883321f706cc82ec19503220b7c1488ea517120adc8e341b3850209f4192828d1d4a3bb45c481b3036d2f4603f80370066004400987eb053a03643ae87610e6a1ce43d187d5106607ec1098217041a2f440fb86210c520e64870905d206717c42f24bd1a0662fc415784d68ebf06bc0988099002a004c038875f14812e2e31481f6948329041198fe09483108c419c2331fc91d7e098809900de01c40d7819b029204240678037006600d403c8011002a084c1068105036a1d3e1198eb2836b108c0da874d85be3a945c484d7856e0dd20dac74f04fd0416140827d036a21c40c5828d084628fc4a58b83020906be2be810f033604c40a48099002206bc001800700160304037807103f6101c26b853f10663ae226bc533029200cc050817b00221d7c2118ee31d4a2e2c75b853903e21e8c39a874d0eba021406d844109a6135c87d8ed48ebf004400a8eb31d8e3b4c0f8863b0f46101439a84410e9a02123a7c4231d4a3bb45c48193060e07641ba41af80222f4429f81af0e6f1a6434d8ef6835f2f440a48033035e0a7406c875f0e6e1d3c2268084835f2f4429f81af0012043c299819b0262052408480cf0066026403c801100260a0413e8871148201dc20391c91d1620ce31a8832a393004413e828d05020c940c891c50c6a07e43d187350eba036c26984a31dee3a9c5c781b2a38f075c1ba51c584fa0a3414083251d3e2e0476181b383ae06ca520c0090a6600dc01980350022004c0fd8065172629041f080850e9a1cd43d18a7f83e23a2a520ca4112b229fc17391c383020416297810497270a345c9818b0942128c4a5851f237b06040824bd1835e012c087819b0262052400891a917a21a6477651ad86820c328d4c0330132004c14e80d90eba1cd43d191a900ee004400a8ec7086a3adc773862903f146a60fd81f120662fc47f282af056e440e109820d06e92f460d7804b001200042be810f033604c40a48109019e00cc050817b013201e4008801500260a0413e87eb00ee21e47eb8fe517a23fd421a90110c5207e43d187350e9a1d7404280db0882166426984d7200643ee2f883b890f30c941468eed17120404183816906ea064412c894e8fd706d474841af8afa043c0cd81310292033c0198035014205ec04c8011002a004c037807103f606bc0f887a30e6a1d343ae808501b6036414e87eb06ee0de41bd837d0bc621e429f8449215921e60da8ff48fd7134c2cc84410a66003443c87eb0a7e112487d86990d3641a401790e8a1f7128c140827d17263f64017900497270c9c106828d1dee2e3c0d948798846101431d8ed28fd71fac0da86950d321a6c88184df21f506d614081b504f91fae7eb8bd1005e135c80141b5864e08341468eed171206ce1838374835f101c0848079002200547598377084600343f585db1d3e)) (q (ReplayFast.packedGroup 6 0x3c00a80a1013e00d408480d920ba05a449c817f1296223c35c832d0282164c2ca8a7f12b2259c4a691d386421ec28e6c57f0c8a105a885c3a3006129fe196825f2216062c036839123991ae6009800f002a0044050809f006a00cc01b81090292036482e816912ae252c49c895114fe0c3c1b5832f129a259c3d889591e062574352819503da1ae474c4f03871206547464a7f82fe05041ba859504be25644b3894d063a1ec235cc6150d711fbe28785210a5a149c4af896512ba0b5c351858103351ec62c28647082f082c20b87b110321fba51cc8730eb9138635084e082d300cc08480d920ba033c03c817d02d205ac1a683610b8216c40a085869287407c29f901484130c44166835f04120a1a43cc98b00fe26aa3dcc377001a1ebc0f5802f07b51ebe0ed8377079a1ee23afc98900fe26922c3c93b00fe250a270c28b06be08263d988810f85066e39784b90ffe1cfc40888670b7e138436f40d9829204240678033006a027c0bd80790022003c00980d90df2066c165836306d21fac104894b05ce0b844a8895314fe0c342de420986d20d8c1768a39061a28f20cdc0d9033605240678037006600d404f817b0022005400780130ebe4174447894b12ae082469b8d31168e2d1469981d703b621e41ba8f0312a2062c4a6831f23ae0c7c1c489590b0e04ec3bf87450f5e082c32389669e070cc418d8f0312ba160c09d877b0e7e1f0c1af82cd05ae254c4b282c5236b14b437a4f0386360cc4293838912b2161c09d877b0e7e1f0c1af82cd05ae254c4b282c50de921e643c8d418522065243cc32712aa0be469a47738fea0bd642f8772841300cc067875f029200dc009800f002a00440bd803501b241744ab894b0336027c6a0833106ca3c0c10481e503da185415b896512a60b4c17a4209813205ec0a480cf0ebe41744a589570262062c03b894d10f20c7c4ae858302761dfc3a287af04120be44aa834104660412781c00f002205ec04f8033006a252c01b895706ca0cc44a88f0303da18544b282d705eb0bd44b34f038066254418d8331013e05ec0088015001e004c7818eb305f2255419f8953059a2902781c033006a252c18d803712ae223c37c810902f6004400a800f236a0e448bb8f03086612342a0857312c146d604c8131006600dc4ab803512961be408480a102f6004400a800f10f201c44ac804b0b0e04ec3bf87450fda10542a189612353162c2d285709a8300cc3af8035129604c404c8011002a004c8d491b51d1a474c1928d40a39b2f1c1ba51b592960a448e651a9806600dc4ab8035129602640088015002646a474691d306d607b41e68e8f23aa01dc21a84231d2e3a4474586250a86112417c91b4a3ab0c9c6a0cd411d15474e5bd837504be099c03b894d12c610d48ea8e96a353065412f82132351473637c8109061a46a44aa81d705f23a7a8d4c6f90212454c1868d4185f2255206cc19b029204240678037006600d403c8011001e004c06c8d4106c61fac4c0894b1a620764699498186e2033c4c04d4181b2066c0a480cf006e00cc01a809f02f6004400a800f00261d7c8d48365239a002c4c6894b12ae474c4a6831f1a8e34dc6988d3303b635048ebc95d0722160c09d877f0e8a1ebc105863f09021a1c4b191d58c86259a8e9d0fb1a8e34cc8e8c3070d320adc13d4d41929a21e44ac89670c8e35048e7c6370cbd473601980cf0ebe004c007801102f600d401b80d9033646a46a38d3323930c1c15b91c78d320a02080c0cf020146a60a480cf131a252c8d4898d12ae442c4a8831b12ce1cb42c4813b0f021d1c44387170d3a1a94350895d12ca149c8e2c6150ded46ae5a28374a353458c6988b451a660a448e351818c6e19728b1c1951a61442e12f832b03162d2e5a58374a1f7097c195818b04354176067898c94ff0c6c53f5011843a10d47464f03863621e44ae858302761df43a08801096e1a944b348798902149c1c488791d412f4631d843897271a442f2498185da1d323afc10900f205f40b481090ebe043c4c04a39862a0b2c17482ed05c628e451d8a7f866629068d58286938717ac2f249b58656097c1ba498d830204024c0c36700f205ac1a685c30b4e16c48de899900fe270a43cc1db07b91fae0be81688ec318dc2f2475f86ce01e40b58343069a170c2d891bd0e9f26d403f898c8e9b28fc39cc52f020516f651e82ed12a90f8e3c0835f0e8e1f1a0f8cb7f06e906d64c091c3157106be5ee8374820b295c8e1894e81b3066c09881490066026400881af020a000c00380c100de01c40fd80d9036a1a5434c81f081b3101c0018011002a004c17d8e8b1d1a3a2421184351d22472c1f587e10fce1cd439d875d0f52036c06c81f509ba0a741138e8f0be206fa0dac40703f600cc0088217036a472c1f587e70e761ea41f184d7846607d21f1d1631d7906d610b81fb0292004400a874f07c606d417984d7053a03643ae87350f4607d43148ecd08463b9a26bc20d042609ec146818b0b7a3a845c184d68e6f0d3c0db45bd88463a945c484d7836e0a7e1a78374820b06bc0a480330022041434a86990d3607c67818ef709be036c24b91810eb906d608b81f103671dd442187a6820b06bc0cd8131029200cc03c8105036606d403f862d0b7906d608480cf006600d404c8011002a004c14f829d01b2) (q (ReplayFast.packedGroup 6 0x1d7e40b812b20ba033c01b8033069e041218fc049060a02f409241358b461752095c1350426417440b80cf006e00cc04c8011001e004c095831f0f5a2d14082875f04b20dd23afc1350026003c008809904260c7c3d687ec8e83149c2654105820a1ee218fc25f063d04ae09a8213102e00d404c807900220054007801302560dcc12f87ad1a6e34c40eb873b1a6604a4179830b1a6a351c1168633033e44548d0412b863e1eb469b8b4506ea0c9439d81298256001c094473b86ee11ec2d1858712c617541f7852707210c7e0c5832b063d15de5a88374826b04d405e8212850f0fbc232410580fe01f40824135a0ba084c40b80d90066027c0088015001e04d41a7836700f20a1c004804900a22d1c69b877b060a1d040944287868a049209ad05d0426205c06c80cf0066027c0bd809900f2004400a800f002604d41138259050e01240288b4722c62d1469a823b1a7607ec1ba81a50c6a0c9c0fa81290f5214cc39d87e707da01f44a9895504122542143c259024a15dc193831f0f5e2e0c1ba413580f20a1c004804900a234dc8b18b4504be0dd41938129026a1d062d189630b0f162c2c68390826b2d141ba830f02f6161c09a875e850f026409381250aee0c9c12f828723550c7e5bd8374850f01e404c8071050e0a2624088690b460fbc230428782f6161c3af831b026b04d43be87410f6a0a1c14482d70d3a260429691c48427417440b80d9006e00cc04c8011001e004c18f80070f1e255c03d898f0fa2096400389b3069e084a3c7c31f000e036404c8011001e004c3c787d19ce22a0469747b992b601ec4c9478f8f1e0d9c18f800720ba0364019809f013201e40088015001e39dc6978b7700e2108c219834f0ef616bc4b1477b866205ec2c3875f23ae0c6c09a852d0ef6260439f82d70ee31f0c1af474f8c5e1cd62eb911b03e9084e5ba8e71042634ba18fd05d102e00dc019878f063e255c03d834f131d0c7e3c7836720ba036401b8033013201e40088015001e004c3dc8e711cee34bc0c5837700de01dc73a804b080e10cc1c484351cf63a048e5831f0882258c1f485a30b521f8424e87351cfa1f4441e874f1cf2266c11391e08e9f13741cb431f81b2004400a8e77001e34bc04c87b9002639c40c58077086a01bc0258389086639d43c7905d102e00dc019809f0fd60c7c1a083471d0239ec14082950d321a6c7418e871cfa15cc386853d13950c7e0c58b770662033c0bd85870ee21d3c18f833f026a21e43bd873f052a1f0c8e2835f05a626023d7c3770f5e00340d381ea8f731e3c1b2836720ba036406780790022005400780131ce239dc6978377032a39d40fd821723b211ec8ee839122ee10cc03289630b861ee28eec0d900223a0431480151cee00dc8ee822703ea1e8c39a87d1107a478422083991cf1478622083cd1cfe477e339866aa3bb01e400880d9002a39dc29380cf08f6004c73883650f72003c697804b006611ec03c8463133711ec7408365079a39fc34382330ce6266a8edc7ab23220e628ecc0d90022004c82e8e710f1e0d940078d2f032a005473b8377019e00cc03c91d9072245dc240843300ca1fac3dc51d9801e004404f803320ba1e3c06c8b770a4e475c1a0834704f1475e1b2833102f6161c3af831b026a1dec39f87c306be0b3416b88791302185437a82c503d5475612c82408f1f417440b80d9006e00cc01a809900220054007801323aa475c2208b751ce239dc69789b500de01dc73a804b080e10d473d91cb07d21f8439a878f05220dd40eb8e73045a067a4b1c47b12c617524c5c95300f6262a8ebd1d5019e01e45ba8e71136a39d48eb8375064a09043a751d784b2075c739822d23ad1fae73d83770b8614841e58ad71cf21fac73e474f8ee21d3c0f791d7820a01f44c951d596ea39c4697819504be084e109837495af127424f86970ae12a060c5806e94af2a0403f807d14ad2a06540807b15ad47360f281ed14ff17ac0df49b380de06546ab49a986ee0e3a4c2c18b03d9260e4348466902f0d4440b4981938a01fc4ce496387961182434c37907460032433c47b07b60e840df81ea902f05f406780790b6605c23f6c2911a611fae26e844913811eb6024806e8ee3260c03f89848ebb1d2440d46b99352268c10489b28aef01bc8b144b78e8221a209bc137096716fc3bd888110210c462bc831087c70f8c09a41698f8622043d640d9819e00dc0198035013e02840bd8079002200540098109029203640b4836306d20dc43f589811272252c17382e105de25444a989650e5e082408987710e6a1d7406d8141082f15dc2c7859312c22574188c59709650826199820885531cbc14587b30e7e1f0c433835f05521b7a0b4c0d90292042401b8033006a027c0508011002a003c009905d02d224e4447894b12ae05fc35c836106ca0c440a085930b2a25744ac8967096e062c4a68321082d12de1c88e8c882f15fc8e68963090e184c343863f082d10560bf859500da050a188c6b906c20524019800f002a0044050810901b241740b4893902fe25440a085770b1e164c2ca896112ba25644b383110e5a1a9453f86fb0e2e220c44287410e8a20043f684b70a7e1052259c511091e16fc25988110fff22043ff47478e8e205c2df43118d7205a4019814920ba0c4453fc34512a91ae60a480330026) (ReplayFast.packedGroup 6 0xcc01a809f014205ec03c8011002a004c06c8817025605fc08082cb020a04d44a5897100fa25d43af847b026e25dc14f850f0b861724290852d12f225fc06b831112de25ec16f896d0d46066c2bf897307de258c21d806d00c606343f78288826b01e409a836f06c6090209ac2e1020a01e40ab898b0f7204d403d80d7131e1fb44cb4135820a055c3dc82e113160bbc1738369059605ec4ab895112ca1cbc10485bd0282257428b86a305520c644a681350a42257c188819b12c215fc08f877c826b11ec447831b026a257c18889608283055c3dc813788f605fc2c985270f6904160bf80cf05da0b8c09b81051556035c55a8525020504de176817f019e1d32082c17f06710406095881701b200dc0198035013e02840bd809900f2004400a800f00260414080894b12e201ec03e896b12ea0554196889102fe033c145814112ee0a7c2e185c90a4225e406b831112de25ec1a3841706ea095c09b811d001a06c4885413782fe04dc0a183fb07de01ca0a0c32d08f605fc2c985270baa05040a285a9009225e406b896f068e0dd412b807307120644746415592da25c423d828b02aa25dc14f850f0b861484296897912fe0c4416b86a312f6066c2bf828712e50a7e4bb847b112204d414f897b062225e20aac9710a4e0552145c72f051625fa14fc47b02fe16a41cf85d5054a0f52145c47b0e6225f412e873882ab25c423d817f019e164c2ea85a912f2035c4b7834702aa0dd412b818d0b2605fc7388f03028a06d6024807282ab25c4187832f12d206d43d88f0312e504160958817006e00cc04f817b00f200440098101020a255c03d898f07c60552109c17f028106ae34a828082ab09640bf834f06ea0d3c12c8329137e1cb41094105802a00440508033006e205c095810102fe033c0aa832d05160b342e185c90a4214b4293810504b20a7a082c07b019e05ec03c81051126265c4ce899501ae1cbc4c583111332105c0d542cd87c60b32270c0bd025d0b3603d80cf02f601e408288930fda265c06b898b059a265423d813513320c44396899e85170a2c1f1c259065a1382145c17b00f2041414585c30b921484296852712be25944ae872f06220f8c4b041ab835604741fd813687c7105c44783e2882f0cb40bf811b02810f8e23d83e3023a260a1f1c47b065a05fc0a181370096260a166c32d02fe164c0a08145009209b40d5c869001a06ac018428b911e1fb44af828b082d04d60bf8134851711ec0bf8615238a1abc1ee85af072216542ea41558026005400880a1013e00cc01b88170256040406c817b00f20f8c0aa807d0fa2096443c82cd10ce1fb43f5817f051626b44e4872f041226dc194878e8517035c4d7828b09c305fc14f41358b1e04d2145c2d70e5e0c3c1af89b10f861a8439f87b305150b3612c87eb13560b341a787af138a1cbc27089c690f326943f689a701ae26843f5c3470fd5219e12c834f0f5d1f4603d817f019e05ec03c8105131211ec3e8850f0b861724290852d0a4e265c4ce89950e5e0b5c3518311033626642bf899107de258c21d806300da0a240ca87ef82363e1a3e8c07b02aa05ec3e8899d0e5e0b5c4cf84e1863a13823f6c47b0b520e7c23347d180f6224c30a831b0dea265c06b86c913150f8e00a8011014200cc01b88170256040403c895107c609641a787eb12a61f443d789648fa304ac40b8033013e05ec00880130fa11fae12c81a504851f46397817f0412255419483748f5f05fc30a837503da0cbc0ca43e392a2033c0bd810507c61fbc4b343e388f6223c0bf831b12be1ebc3e889650e5e0f8a3e8c6150d921bd23d7c88f0636257c3d7841792ca1cbc20b847b02fe1ed62d785d48f5f11ec30a83db07460e8443381bf04be06540f4477d882a25621f1c5af082e175218dc47b02fe16a41cf85d507aa164c152c595072104060bf8100826f2b5c2b6412b902e036401b8033006a027c0bd8011001e04ac1658137063625c451f89eb05d20bc40aa8aa9054a2ada18dc2cb05ce0bb417789a312ae250418d89bc826f04ac1b78363102e00cc01a8079026e0f8c4a5807b048225aa3afc47b06de1cbc398897f12fa1ce6307868487c70dc419cc0cf0e7104de095836f06c60b2c40b80d90066027c03c8011002a003c00982e705c20bb4177813706720f8c69881d904750f8e04c807900921eb4038836f06d20d8c11d81d920210ce60bd898b07c601ec19c893912a20a944b243e3929e24ec4c4899d06370554152c31b0e5e0f8a0abc07f00fa253a09bc2ed05c20b9c1b78363059605ec03c8e7103b239cc73a823b045a262c49d8989054a0c6c520412b902e03640678037006600d4050817b0022003c095875f12e228fc4f591bd02ae143c295853115662adc2c1872f026d1d7e095881701b2033c0198035013201e40088015001e004c8e1894b00f601f44b589750ebe1df469b8d31168a064c0c8873b0656095c094878f86820dd23bec0130022033c8e1894b12ea1d7c23d804900e21df41b38341068e04a44b785a30b1a035c2ea852112f11df63d6825704811dee34585e48ebf2dd473881930322095c195829e8d73095c110431f87120f52095c817006e00cc03c905d0256255c03d898f069e4752109c23b034a1ae2095c213102e01e40088015001e04ac1b3831f1a6e1d7c39d83050251)))) (q (q (ReplayFast.packedGroup 6 0xaf4140517f803a004c6365163857a08228b0c1c1044e06ea8aac04906ee0032896c3770ef544ae36c9127903e16f43605123864e088288fc4ab0925446e4ae8a01044e0bcc0fc5119852a2ada885c48f10d5417625786aaa02307ec0ca4f03840a10443284b779d462d1e0088cbe8d4f1b6435386410bf92b5e22083e8956f1a6418580bd04fd26d68b884929347208c41a496ba27a0fa24acc04d12d5222e1cb888187d221ce1dd886f880e0e3242fc74b07d520ae1bc882a90bb10441f448598afe0822429c69901720a02426c53312b1210e00e8ea2906b14fc24b482b805a1dba40ec4490739206619088108f730cac40e473f82f21cfa3c0c1770f0112ce2be84b282af055c3dc480d80a2268a400c0b910b91f76396880084971cc4125413b82ee04ea3e5c2e713691b8e39786e28dc31cbc370413982ee04e236fc72f0dbd1c563968714814f05ec05346798e6219e207fc17901fd03ee0bc80fa81fb05e407e47178e5a1c5a38dc72d0e351c4e39687128e331cb438c47bd8f961ef23dfc8190fb91e1e40c87868ecb1efc3b24777901a1dda3b1c80d0ec5008e42680229013220440448079116201a414c84310b11dd64218774904b217c41a481b90e620aa40ac86f10a5204e43788288baf20942eb45bf903616fa408c8150b7d203e40985be8f8f20442df4743901e16fa1afc7c706bd008e3a1802293670ddc897415982ea05620adc17502b505760ba815c814b05ec052415f82ea057a43fc62b136511ce239887e902f0df440b47cf86f61f3a35cc3270d71028e0bd80a285971cc41654137805a04da2c3c3770b0d018e293806281b30b9c06c40b5830602d2057c183015d02ce0c180b2871b0ddc1c640b1830602c209fc17f027d050e0bf814288030dec200417182fa05c20b6c17d02d90e461bb8390893f0df424f449d86fa127224dc37d093521ae31a83ea87170ddc1c543b786f20eda1d9c37907650ed61bc83b489430df425044a386fa128a1fec37b07f910161bd8404820f060408341038302040a1ffc37b07fd100e1bd84028f9302ec88f416b82fa05aa0b7c17d02dd0f660c183d8882f163c20b4415865e10523ccc86b0f311d761af85bf0eba1f2255ac2010e692ace29f83ec95570eec1cc47c18f820d7a554c35f0f961f22548c161011d2a06014809e94833c7c7c48a01816e05840d849cb8c6218cc3129090936718bc31190a692bb01344ae483f89b626ca234c5d7223220fa231c235046640c2122c4690b8a118a11fc23f06ca09124e3c62d07d12716315866e937b1a342f249b78c56113c89649b38a7a461a4bbc4dd22591f9e01589768ca71c0c32987e6936344f41f649af805603ca4d6c1c1033d1d4640687509357138c1ce49a78a82125a497ca9100f624ba4d2c6d90d81268e2b28404934300b400648619086218243bc84310ed238e03f808111c526760e091b09337072c5504999873a265e89487a2932b18b48aa49918c4645924c7c533092d262e4c087d2904318ac386917f0e0215144104989888244b24c1d18b0345260642f883e90eb18ac43a497f8c62150c1f648758e06448c43a497b8a82259a4b6c02512d925de15e80f292eb089c89349738fae0e724b8c703235e125a4b6c0b702c203ca4b5c0b7226125a62a0887b89ba125a3d5c7ab0e061efc43d49679046125a4b2d169034125760128161012d20f6439883c92b311041f64957a326068a4a9c2f3224d209e41385d692a30be4893494f8bba0e324a6c63506712506314915c927708cc0fc492585f24572482c40706712386482892501022382449c5430c624532448c5d722560e62447ca57123d21fe39882530bf619e243cc5a50e55219e2d5850290bb0ae4140834301d10f66245826901650f5e1eb85cf07b1212e240858d0ba905160bf8144903b0dd4146821a902f1a5406084a290030c8c38c47ef8b660d4439587290d22179c3b047ed8b82171421e47eb8a4216a43edc47b0ba91f46012808c8e8b16fc3a2815e8e7f0b7428e85bf0e7e03ea3e7c04b07fd05060a081a085b70b6c0ea47c58846012c03847c380921e923dbc0bf0ed91d6640c87588147095423b80a28f671a243d8c5e70bc91e062c4813b0f021c6a3d7c4f901d51e9605e800c8f03221c40c87808f3f1a242f2479b8bd20f723cbc389087d1e3e17c81f68f0705e42c480c502751df6426879a8edf02dc3b6c04900191da643587688ebf1f141af416982d20d7a3adc17901fe029c3abc76910d61d523a6c88b0f6d12ce0bb810d0b3612cc09c474990321db2125c24b0cf10c6e027831a82770c8c09d47458d46203a39fc76910d6204a39cc7450ead1a8e445878285130a2440045bd90e621722bfc29d0d85145e3a4875a8a1f44ac2eb43e38bae0bcc3d243b9903a175a19cc5d722c20fa2190c74510950c7e42687da8637009c0064319830a0a6a188c7490f3d0c3e0c5821c859b014400642cb84aa11dc33c42a9910221fa152c80d0f9d0a7e34d85e4851701e4120428990d6220a143c7490edd082634c830b017a0a020d8c04d025d066e1858124831b44943fa4155a2d2068a0a0c79723220e6a09bc4f9013d04d6016809e825702fc082c04d001904060fd873481b3097c0c581e48143028418b8313140102864fb8321143d027e1bc83b880c7120418f4035806e) (ReplayFast.packedGroup 6 0x7d40fc81fd040619a439886c3054e0a8417e835724ca1f0400f8b789783137c269822f0bae44849449151224a47ac1f583e903f214cc29f8441089a0bcc04f85e92499071e0e781c905462f5c2058bc5179208bc26a84d9038e32a25dec2ab01bd0a8e93481cf83921be40e78bbd17823f4c205924b103e175c890844b088a16f48a89171224a209493f83eb1e3214d426f8493094e12ac4078747096e221c92786730d861af415186e2a49f193432482030e2d073e0e482010bae44848a89125104a07d40e792728f77136c92741cf881648d20e4c1cf24d21eec0e48bd7251308bc40f85d7222645441f4844724d629020e4c7bb045e136c26f81c91483175c8909151224a0fa41f581f9089a14cc29f82f314823822943c673103e20f433441c989b62f345e584d909aa08bc65581c7903e44848d89113224a071c0fa820303914a1640f9121103620f48928825063d4a0e8ce81f4a4ef0f241da47bb8f7608bc40f85d7224220f42de915122e2449441a81f905e62f5c1f483eb0882113429986690ce61b0c155926f249a497e2f483cd076949367c78f251402383a5ebc22f224244940fa85d722e2207c41e8645249a19aa3ddc6f909be134c117881f0bae4484889883d22a244940fa81f903fa080c5eb85e9079a49641d8926f08821eea5ebc4d909aa19a439886730cea19145eb925f07d549a61008e17a24244948b5486f879a0ed4220886f07d1073e0e78e1724d249dc7ea92818a1e444293bc029005a380c78c8ca5243f1134119881f231e00d40414e178402487c40f9121225244940fa927709b6137c2318f2f004a385a90fc0292242004c89284d7188d222e25287f709251cd61198734839f487c0e78fd509b6111c40f85d7225245444454c0b88f20e320e7d21f25020e4c1bf85d7039e3f6c2f48c0a839f175c8a8853722e244844129125103e20f440d8bc1177a19cc9389283078a0c7c0fe820307d20fac2228535039d14de29b844b07d94a0e36d85fd0a2a124a940c39317822ef41bf84d309aa137c26c8f1924b23f6c40f85d72242206c41e9151224a209418f927ea4b317a492c431f8ce60f1493881fd04060c7a93fc3e907d6110422685330a7e380c88d8f82863f103c18f5271846219a21e2c67303ee07d4325864d066a08a42c28317063f10240e7c75d10221b7418f85fd0bfe073c1e2521fa43e49c293cc1f509b6137c2318e1724f235f42089272a4f349e47975271903e44a49389277a222210a938c4db1085487e90f85d924e249da93ec013185549ee2238396a43f487c93b4c0b879a0ed42208c0aa4ef0804890912503ea20942eb9151242e49ce1f486630c99485e2eb9171242d487e10084db09be49cc2ed85d72242454489281f5244e487c93b8f2f1afa118c70b9279817226ca93bc201224244940fb8825103e206c93b521f8402487a93bc5e90402136426a86f9080e103c2048013236e331459386730f8e253c32582a907760c5c38b92758db217f2939c4db108649c626f84d30402027c22085d72242454489283ed03ee07d4299853f05e608cc93892731402004c63d527380263242938c013188d49be014802d1bc5497e29a925f034547ae01691eaa4db08b4935c2ab034549a626d84df1faa00b478c5267802a317a932cbc9178a1f023ddc5d722a20fb429f87ba8f0f1e1c1af5263888244fa3ddc81f0bae463c8899151010a068c1f6833b055614dc17e815b0f0e1eea930c22d034508ae88b81f48393103c204925f0346068411581c90eb9497e15382a10eb949767d98e2b1e962804426895ca4b7004c6255259879a0eda92bc50f23de49564d49253894a26d2928c50f0735493e925839d207949361f08496a497102c19c52498882302c2eb524793520e3428f85910ba9491630d861705de490e29186f2a48300546524c0ba2a245c41f4840718160e2a91fd17110691e263c481f4a47b48dc91c523b8a7e3e6291ccca5002a3f4a91bc021246b004c65e5233877648c625289a8a45f3e1c916c01f1ce148ae1799229853a0a02913c2050822487e90f853307d5489611681f4a4470ef41cd522187820e6a90fc1f705e61c2a90ed17122a214fc435921b892a486620384a50721485e203921598160e42908c1fb2422484e0e08190a423101c322838d07761802353c40707220e3425283bb0d4d483e36c86aaa41b004474149b5936a175a905c38d07220eec252839b2413460c2495207852a0a5c8e891030329481602691ff82c21f42605c4a50925301e180827e861342bc7e2840b0a7e4532181c30306110a5e14b81d90325123e26d84d509b2302c60390af23fe175c152915107d20fac29a848f070e11b400a8811063e0f1a901c209156e0abc15b829106e9480624280b286130c241ba51ff8822102c6d59155215d47f617981f6a3f7075c0dd51f988660e428fbc283031d47d61a48170a3e730dc0088d3ea3e311244d551ef87760e6a8f6c3bf073547ae63c80151e392b5e26d84df1e3d1b06360829d037a070430185ff0776191456b83b49ffb12ac2578e8c9d333ff42568e98a3d33fcc8f3c01f1d1d479614e81be9ebb136c26f8f5ca3c720d41f684d30882027a8f0c3ed0e9620d28eec53f106a47663a5886aa3af102c76551d5877611041da51c38d161c2a8d5c9591ea1464e34c80b92323)) (q (ReplayFast.packedGroup 6 0x45fc8eec1f513021914334517fa24220943f18da90d2e2134113822f0466380c5df80c122fe0fa44359273088214cc10284a11ace12fc25d915b01564a9a8bfc4111366359a6d4c84d024236a48bf9004a39b4674423517f888e492c7fb8881a242175c3f188809b532134090929f22421f8c42681211b523f642f8917f10de4a1c80b517f903e16f440d884d024236a47ec85f1044e06ec0df81c1053a47ac92c83b7202e0eec8f04da9909a048494f884d024208bc88e81f5040a35c40fc82f3103e444c6d48e0d13663746657801105f536a603c916724da0a74429484d8242080489085d7224a1f8c3eb81f5045e08cc42680031b5237449138843004e38e662680111bad37460178029188f311c0088dd09b5336a48bf8027005638e495b8deea2ff36a470c904f004a111c4d58f329b5300bc0148e18909b36a40608da922fe213489087e30402209489281f524e6102c11386bb23ba0a8c22383ed0a6645842d5872b06c60d941a591cd036d47768908201224a07d41179236909b030489087e30402209489281f524e6102c117884d246945fe8ee92b122fd4ade22389aaa44f111c1f6853322c2134c88851dd9b52030489087e3040244940fa822f24fe21362f88b2f09a6213404f4da9a2421f8c1008825224a07d4939840b0bae1f5c0908da923ba489c8568447135602e47a75227a2421f8c1008825224a07d4939840b024208bc8ee9041044e207c40d85f1165e06ec26981c100260edc1dd922723c243128eec12123ba4ac495ac01d1dad4ace8278447135602e47994da9a2421f8c1008825224a07d4939840b082208cc11781f705e6175c3eb81211b5241047178d9f008e4acc85684471356464c7a752b386f200326d4d1210fc60804412912503ea49cc2088233024247746d492b1a2421f8c22385d711031f5c4404da99c7226cc6d452af9c3226cc6bf51dda242080489281f5045e089c40f881b024247742f88b2f0376134c0e0801324b20edc1dd91e11a114ab66b5912f1c0d4aae955801500223a32955cca9003e317a954c6970942127c273924ea54f493c2ea84f122c14a96385834b10f14a8e17286f2a52b4a5403852a1818209fa94fd2991fed47c6013802f0056383480291f11e454a762248880a537008400e8ec8910322041cc5299802a32ba94bc4a1071614cc203886aa52b0cbc10e529382220212936ce0d24da3c8a948c4c3135121364269160a51f072c0d0528d897e0e42945cca500223a22944c4bf23f14a1629984d322c149fe0099269803a3182933c2ef0de5499600e8c40a49f15342ac85d4a44f0f34672521f879a0e3290bcb97077147760098cc2a3b3130c1c851618d2e128a153c01518890486090801f054e499a88dc0a900dd2f6e24987f50fe21f8c3e683e923aa0e1a5e6d1d9092d048609082a717973a340088ca8839f11244b941c9802a31e2090c1cf0242071e22383388243071c15381210392290256bc4830d05290674780111955073e90b8411080e071c153812103920ddc26d8ad71ada00ac3b783911f1212940e7457f8c2e136623e868282430dfc15381c717b613645e5857f0bb61764153837f17b613645e691dd06ee44842eb91250fc61f5c1f483eb244e1104223844d0a6629046b68f891c124a1c3b68049044e025c090870a8aff0a9c1bf8bdb09b22f348ee81c7165e175c40f82050fae16f4520857f250d2f36153837f17b6136490b4bcb8bae1f5c013802b2222382478f921f195529061bb90071f1e35cc22389ab0ede3c9226cc4db09aa137c26c8ad7200e2f2c5e692852242290489287e304660fa41f58e09088214cc29f911b1f112f6e5ed81c7005e17c415391210fc60fa422083b50776493440f881b0ce64a1c8b08600a49b3a540088cb097b72f6c90b46c1805e17c436c86c097b7071c01785f109a6027c2208339038e00bc2f884d3013e11041538bdb2493191489092159302199a5edc02f0be2134c1db83bb013e110426f8bdaa3af0fb4810c74b09292f6e01785f12242207c89287e3103607d40fb83ed044e08cc17985330a7e06ec92681c123c12f668108bd917b64a120e4c5eb005e0f340e483b509a64922597c81f224216f489281f50aff089c2bf42a7838e080440f85d7224244a42de9151224a20940fa81f724e61044597840b23ae485417984d309b6137c15391931e95475e10085d722a24484412912503ea49cc2058b2f103e16f440d912923ae485690a801d22223b1290ac2270be200bc2bfc57f037d475e10081f524e6102c11391b70a6e134c26d84d523ae2fdc1e290aea3af17c401783b703760eec0e091e1003a475a597c2010bae45448908825224a07d4939840722e22cbc90a84d309b607248bfc01d0026319a597c2010bae45448b89121104a44940fa9273080e48540098201103e206c2de85d722a24484412912503ea45fc1bf853709b613548db8b2f078a33d28bfc2270be200bc0dd81bf03820a748bf91eb89a61b0a8bfc3b7077645fc8f0c6730c012f5e0ee81ba979300841514bc59f7612bc73b4bc1824e05fc09e85d496f312bc24943578a7e4782153c5eb005e027c22083ed0a7e004c63f8c2f10563252151c01d1d890a863a887a8839f14fc8b741c9805e49620e3c1c70392073c15186f9045e4a1c5e091dd103e448441e85bd224a) (q (ReplayFast.packedGroup 6 0x347a089d121103e206c4c088250fc60bd40908b4103a207ec0fe8203032a06440e080bd11064bbc33992110bfe4a1c938864907d20fac39786dd0db607bc2bd844b088a1d740ba817702262ec25c6c22f2361220e40f881b0bae45c489089810fc60ddc90e85371ac20fa41f58447088a14d4353867323c217fc93883bb0e5e1b7436d838f0eba12948f58baa8d4f02e414a8f111cfe3c7c7e641d196820ee440a881f1036448441287e3224a04840c286f90d7646dc0fb81f505e6089c1178231045249cc2038411081e0e441c683bb017a358460b867323c21a9c2fe864b0dba0c5c38b888311121e6455481d100222e3260bcdbb20c6305c34c92070e8217042c3870b0bb21cac15b81be9ac3101c1c884a50bae45c48908981243a124c24a84df07c248d405c8f1096834484976881f1036175c0908377001a2d040fd8205032a06440e08d2b1bfe011c6b0921d1b7619cc2ff82950db236fa6b0cd61052a19cc2ff86d91ac937fe6ff921d1c8e19cc2ff82950db2392a6ffcdff052a19cc2ff86d91c0134ae0848049009a358433985ff22321b646954b4182420ddc006912125da0ee440a881f103620943f191250bae07d4939841116824bcc02392f5243a36ec353869923fa0a546df52f59ac21a648fe86a7052a3592979d121104a1f8c89281f524e64bb41dc8815103e206c09092f31c8e1a9c34c91fd052a392a979c4070722129489092ed0bae45c44c0921d092a37fc1f092349683448489281f5045e01245a052f189be124a977ceef0022342291ac6730ccd399e7338011190d3586694804d1ac10f1626a83c49683448441287e3224a07d49398411236e4bb42eb917106fe013491a8d271a52347c5a083930be24bba91ac411009a48d469352efa2421f8c29b881f1036209489283c509aa2cba976c9810fc64494226823325d73f6c0fa52e9845a4b12973c20522b94b9606084a0a5c707ec0ca8283080e191c970c391094a1ab296fc567017e4582909c1fb2425404680881f6a5bb097c11047b786fa1eda095c37d02554b6e0b68096a5b333e40088edca5af0cac12b8374a5ab068c14e82ab10a63d3a969ccc325a300447534bb397660dd2967c6830c314b3636c8602933b07d40fd899d03214b2e25586aca0bb42bc85986d9031e3b14141905ca3ef07ec20586470c8a42bc85986d90bfe1aa40e091f6a5931b6435452c783ea07ec4d6c9ad03214b164ce8100a5872674090810182020642960c4ab1d59301e34c8291180d4afe29591bca57b098c34152bb8506064a94ed1210bae1f8c3eb929c8f2721843c9525789b6495a95cc04d0f49489e2f59226a55b3e6400f8e72a54f492c1f6853f1f654a5e0088c80a507492c67283c1073149be862926d802a3422885c01519851c46388857b0eb93d767d98015192d0a962eb82a522421f8c9258f5d08820f0c4ae8c809ebb102c8858386891f123c05b8f5ca29f14fc8a75239992e004473c4bbd89be2ef291bc4db073548d62038391094a0ddc24984db09be348c3b78deaa45311f41da488b8b5a0384283486f8bd20de492c886f079a134c3f2888b071d489e0ed81baa3fb065413f81fb23f947c617381eaa3d744842eb87e322e20fa4249844109a60eca8bfc29504f944ee29f91210bae1f8c8b891e29e3f137c5bc4e09853a08226d4d03d17b3007c751484d8822102c6bd912f1c2907761dd84d3076d04860ee8003109a048489085d7103e44943f189810fae444c5ec9227227607d47ed844d1b52382401380251faa49ac78f4da99b5249ac937513b845e08cc6d48e09004e3f526d4c02f0052380a5ecd1f11fb208bc0d181f9053a0aac17988531e451b0694187e883bb1b0489087e303ba21345ec83e9088e47a25ecc6c10bae1f5c89087e303ba36a4426840b0182489c7f946c1a24226043f1912503ba36a442686c103ea08145ec8fdb87d2191433546c1a24220943f181dd1b5221341198fdb07d249cc22382050d813f6e6d480c1082208cc2eb87d722421f8c0ee8da9109a3f6c4d992271ad93f6e9138e0897b3111c22686c19c1235b406089b283bb1b040ee8fdb0be236a434b884d2242207c89287e30b7a07e41798bd907d2110404f84d322761b0a5ecd121224a07d4102898106fa102c32280c10cd6113495646c19fb617c411381bf053a448440f87e30b7a45fc0ee884d08162f2a2bfc81f103644844c0857e83bb213489087e303ba1b041f492870882497c92646c1a24244940ee81f5103e16f440d89810fc60dfc7ed85f1072636a442684070c8a19ac220844b24be0ed404f83bb09a649342fe86c10db647645ec41dd903e16f489087e31fb617c411381bf053a07748bfc3e91ae711048f5809e83bb1aec6d48fdb0be244843f18227037606fc06081c10466207c40d8981109a18fc20881dd0aff19cc8f083bb076a110433341dd8d2e35cc1e6925924be4a5c24c85f10d2e12848b084bb09860e7c9518d7303ba15fa6b9ce0f136635ca7edcda9109a448440f91250fc616f47ed917f10d614cc91a81f905e6030434b916109a648a43615235845e48e28bfcfdb224226048928da906fa21342058fd3018208bc0fa86450cd61134205841125593f6e40f911322421f8c892884d22fe07e4179923507d24a1c220925f1fb6068c14e82ab10a63c9291ad121224a) (ReplayFast.packedGroup 6 0x2f6c35e526d828e089c04b525d89be259a925c751010949260288565080548ee0a482a183f20a84042521780960032908c04b08461002903c6270671480e2248b2ea3fb189c0e351f78ce6111c58351eb8ce618048f2c81b103d477626d89b4a36f191c0fa51ab887a0e328ccc02f076d431641e866aa15b485c328505d902a0ee27edd19907d13f363e983989ebb11044ab4105804e0412360c6350d813c7e0cf8831a32a20c271ec1c125751b0636083e89c3311a44e24e09877a2242700c1fb0e9d37fe36c86bc9bf305240424dbf8fae0e623d5c7ab03f11e9e43b87a69b7712ac4da4da9846a067a6b9c0c109453586117819e9a570de495c4d1f805204aa60bc2a90f8d2fee11781a297ef14f424b4be38a7a259a5efc6bf17b721848b24bb186fe00849554b9f903e206c3014b8d888e18b44484b2fa32e0fa24cbc99703e92c9e1358194910718dc3bd486f8c72012c2148400909b18bc5c648258c5e07d23ddc63908011e9617286f48db705ec408880f0e721da4052835901fd1a9e2c585708cd3013c0064645865e08822bfc02f037d14de11f8241005e09640de4535869a05ba253c2ed020d1116293851f07610f1626283cb13510c7e33992170c990b4e22682330461067634b8567017e1282089c6d90bfd0406090819d0202044a118d121224a1f8c4c092ea8203076c9138227020108a604b808f03fb096c05a4113824207f4089910b040708bc962411383fa207c8899121224a044c820822f03f20bcc96a41fda24226043f18121033a14dc18f924b003e111c22282290cd21cc40fe8121258a3a8a0fed121224a07d410181fd03f2102c3f1886b0a6a492c220881f0b7a17a404f84d317b61b0c35e8015094e0ccc169875d258a2c9a114c31f081644843f1886b0a6a492c223801f0a6e207c2de8825033a08bc118822924e6198c10186490e5a3a8c2228441081617a46b9809f09a62f6c35e8015094e0b4c593875c863f44844c087e3224a0484089831f03ea3f6c22383c5258a40f21e2d1210fc60c7c4c0912503ea3f6c22085d722e204840ce81130bd2027c2698835078a4b147cc43c5903e16f442c431f822608bc184ccbd00223a820cec113033a0c7c1e28309250e49ba247c26d031d0c269258447103e16f400a830919e50f1618f8113033a431494385d70fae0f14856844725050f1611385f1037607042bf431f822606741e2831f250e49b21e2d121130243148208673045e19a218fc22f22150c262f88d73044e4792152c0b904fd0676089819d054a44843f1831f06120fa443584470a7e3d72184c5d70fae44843f183c5081644843f18537103e206c2eb917113022094892844707c20c245fb8bfb11050f1636d92a6863f0c7c2eb9171224226043f185f1078a3f6c220809f09a620d49438fb9003e39fa1e2c5f1103e16f489087e3044e06fc14e8d7324920fa218fd1210fc614dc40f881b0bae45c43eb8825224a07d40fb91b724e60bcc205831f091e111c1f0830917ee0f1424b448fa54e0fb44d5853f23263c2a18fd121104a1f8c89281f524e6102c4c085f1165e134c04f844107da48d429f8fb8854b0674089881f0b7a0c7c1529287091e2162152c31f0d4e07ec1dc8815103e206c89092ed13021f8c09082270c8a0fa422084470f4a382440f85bd22424bb409086c30d7e137c24786d9054a21ba3d2ce2b17f2446402680912406099482e46458c8a111c88c91f68c8b1914333431f903e16f489089810fc617c418f87a51fb6110404f84d310b11e9618f82050be20de440f881b22424bb409082270f4a06ea353c1090bae45c43eb912125da260441287e3224a07d40fb86a7044e49cc17985dd08161eec22383e124ba137c24b47bb8cce19cc8578e31135646aa353d12125da20943f1912503ea07dc597822724e60bcc26d84df0816497218fc5f106f2207c40d912125da20943f1912503ea2cbc113927309a6137c0dd840b076e07041dd91e1235638c20cec1130f760c7c8909125045e07e417981f503f6207c88985d722e21f8c0908191032a07040ce829d109a21ac943853f0d4e471a426d121224a08bc8ee431fa2421f8c4268447255a44843f18537103e206c2eb917113022094892853f106a0fac26a840b17be2f8c18f9042968319cc93a484da49648ec1f647bb82261eec11792c28f7721345cf85d70fae492c3dd903c909b207c40d912125da1f8c090839306f221345a081fb040a06443d2c1c11a561e92426c3e9017a21325d5c44707d12e7e2238da8968344843f18537103e206c2eb91711302209489281f5236e49cc20583e117be410c441c49709aa0c7a437d1191c791b762d7845e88972e7c1ba41d18a4a041a089c1210226074422581fb032207040ed80bd0dba2e3496946dd8bae1f5c90e886f171a3e6c36dc4db2221112e2eb91710fae448441287e3224a07d4113822f24e6489c2038391071a12941e692b324f2124a0e8c11322424bb40908377001a074422581fb040a06440e081db0db62e346bf80471c311b6e2eb921d171a35640238df888970ddc00681d122424bb42eb87d7104a1f8c89281f5044e08bc9399227080e10441c683bb079a4abc93c921d24f63e6a0e8d12125da20943f19125009201340e881fb040a06440e081db171a347a0e8c1f5044e08bc93992270822))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c3a68726902f174c1b986828e9b1cb40bf818311a605cc2e986bb0e9a17d4370886d15520936126825513fa4af4517474da7ea30740bf85d306e61d323e0c69501820a0436988168e9b1a1c60c8673145d0ab62e383670e560c5c396817d02fe278419b818311a625240b985d306e61aec3648a1301a20b443418a2f04aa1f043a682aca7eb171c1b386f90e5129ee0c1817d11ba095453c4a1d82fa05fc53d810d14394b560be817f25a925560be817f030224fc0868954a7e7028c09980fa92c3042c2c48a9c929305f40bf818112c2042c4a4526f8e5e0b7428e926f0dc118462e983730c221a1a3c3c0d105a21e1c0af52d5a5aa29f29f8cbaf169210445da53ef88464844201839f0e760e329f6c2df05914fae26d8b7892d7111c4d483910776101c4b5927aa7d34ddc2ea51c38b1a470a7fec58f04253a667fe8e98a7cf163c98142ff817a0bfc13f5359a7a64d629f2c3bd24a14f8e17493e18a56041a9efc2330c5e19aa9eec06d26954f6e17586af0ded4f6613080b4a7af131426385d4a7ab108420153d3876e11ec04f53d1880611e420253cf8c6e470a9e6c205082220ca9e5c47d0d0916ce2d98726a79318bc2eb53c7852a1a3c35b480d86f602fc4068565278b177c25153c384fe0b7c14053c188460ffa3cdc5c30b8a027c3cd83b2a6430cfc0ca932103254c3e23c869725e61a5c8b0930f09414efe25d89a8a77b12b424a53bb8c460ee29dcc307057644e28d7c495235e1c029dbc5310b46100a9dac5e70ff14ece2f483cd0c35066e05e819a95572aac1c653b1830605fc03853af8c56175a9d6c4df27454eae31591b0a7530a540c9431f8c460c7a9d3c18302fa0dcc1b38093011e009c11e53a581d203b4016850292b705f40c0895b01aa2a329d1c62b12e14e860c1817d0052116404747af82fa060405d87aea73f1b9435950ad8e1a42b29cec027011920ce435863510654e6e3b4875ea7330c8c38b53978ba2171c2f785f10a154e56347827ca72700fc58d53918e0e1ca29c7c3c3077a2cc29c6c2e303794e2e17382df0379025610b81948127024c0008094a71301340b08a01016e04940a2c58f0289088e6e781491ce1087e10f836b04454e1e16f81929757113c1de83988eaf18b45d540fd85ba147407e850d8eae0292284c50d0b8614229c2c07b067a057a9c1c2e104b206940f546df85ba1b7a9c0c5b302e121c6060869b27060a04438834302de13d49c053838d3603041a480e502de4e062d384a2a6ff150424a537d8846253a9bdc5df0bb24de60df81bd04fa0a041a0825905ce0a4c1ba53778a4e147c1db53758b82172c2325373842a083c1ba5371869616ac369872a873f013c22c8400871f0de41cf9353071a16441c75229a68248a4342536f8be200bc98a809f0a420f7298bc25d262e4d0498a536d8bd6186a9b5c5ef17254da601582c3037d4d9e26e8492815f076c2f583d9015e122430d420d83b617ac0c883d9041a186c9b2c48901654d8e23f85a308cd4d862f581bca6bf11f433f535d8852085c039535b837a0d1c16f92d6a497492c422535987ba0eda9abc1db05d6064a9aac52d0a520e3a9a9c7eb0b520e3c28f85d48fb70e44201838d0a4e168c2c587daa6a30ed404f884b8b42212a9a7c6730c9914d62d68534a69b1c3435651d78a7a475a9a5c59502894d262c98144a68f06541738190a68b216c90753438a3e142a98ac02f26294d062438684a67f06441958192a67b1404077533b83b6064299cc02f013d4cde23c8464a66b148c37b53338b5e1ca2998c5af0e554cbe17680e88aff17c42bf482f8db220bc30153278a7a4c9a253c52f094d4cb630a81eca657158c8b05311a6220372425c52110954ca622683eca64f0fb43a5c74b092d21064308840a64b163421d411f8652047c1095323883e0f2c2ea532185c24c7a072c34901ca16b40b84805889a0fb44028084a63f097c1938374a63b076c2f5861c96ff2e940998b7ea4e705f40c09272938313748c3495f830605f40c089c1117601f44af531b8d36127a98cd31708fa1a1422f824504d216c4046531788fa0974342482f8fae20ba98ac5f107694c4e2ec865f0cb6120c34253118eca1f62987c51f261b16a42ea530b8ac6100a984c69904fd4c1e1a185a7024605b2982c69904f94c0e1978212a603013c31d8402a5ff1b2c95152fd8a461bd297dc51f0932141a97cc0bb09f61a4c24f51c585de471216bc2d70d421b7a3ddc62903e914c621087ba85e314c41788106a5ef1a3c149827a81e3195c34140ed81da000c07852f5886a0e32979c58d0b221282975c07500e20984059439789b60e5a96ac10d143d216e8b8885aa4271804909864ca58b11642024afb895e45ba416c6730bfa477c4c0882c949f004462a494793be03444a3493d93ae034c49e4a25944a2a240858afa8203189c0804a4b93a2293c0878a4aa58701f403d86c0a577137c4da52b38272028c39c877ea2e7072c0cf43e5a2421f8c8b287f722e60f92957c3ed22e711048b9809ea33f134c8cf809e8c8f151489281f70c8e1c020fcc2f903f12af627182ab028123c65218abd00fa23c2548c04d15214ab623491de960b2c140858a32a54f18a4890528389f2128a93ccb970fbd49d61098076a4e70af407452718a7e1252937c4b7101d2f6e01781bc8d7b) (ReplayFast.packedGroup 6 0x20ec5cb86490c96101c02e81fb00ee2d22086c08d03de011c1108a50814f024c053410b888202840be817f0252171c2e985cd06e60d9c341872b15321a44385863b175e0f842268a8b16ba10f402393a681fb05f40bf85d306e603f434189e281fb05f40bf89e113b204a40508bb50b8e174c2e6836713ce1bec32086431776276c4e8872b0d221c2c31d8baf087a2e9c03280fd088211349d38b5c81fb171c0c1817d02fe174c4ee86c10dba119407dc22700520232053c07f16b902860bf80fb014204440be810f021a27542e6836d13ce0c5c2bd80fd0306230440b89e308ee0954398818112724fd42e381730ba60dcc1b3872b0e52042c348870b0f8e204431d82a90e721c64320864313b6292c21e821d00aa062c053803f139d0436050817d01f60444087817f13ce0c5c2bd80fd0306230440b89e308ee095439881811272171c0b9836705aa1cac35d810b101e1d7425b833305ae275c37089e4821705fc0be81811272144c28e89df055a279207ec0fb014204440bf817d021e22542e383670b2e14ec29c859913be042c4ee40a1830605f42e983730142237407e84770d0629e207ec0fb12aa03f450e851d05ba052c0be817f014227642be818311ba05cc2e98373021a16fc3418a7b00660a1c28b85f6821b03ec0be80a10b2e14ec29c859914ea29c40be88990b8e0d9c085c72b0e521b3c366810b0c761792085c5c70ba6117c27b8c0c81fb052c0be80a101f6042c09d80fd0b2e04320a5c17d01421cb453e413b82fa028407d89550a2604361568a74821705f40c188dd0ba60dcc23b847514f229b4307868681fb03ec0be817f014227642be818311ba25540b985d306e61d1c3e385bf110e1e748e08517050e03f453c86870c22183c51e8a6d04a20b6436f40fd81f605f40bf80a113b215f40c188dd12aa4fd42e883710ba61734338825501fa1a7437b86f325aa17d42f387dd0c82190c5378a4b021629cc0868a6305aa1e0c36f80550f2e29b2086c17d030623741b8836d021a0154053803f0536062c51e410d86da174c2e68373044a10fc0c583890c35042e0be818311ba05fc4ec836d06e6031c352813b14c601541128185031628f401f82d903a903f60be817f13b24e6453e40a182fe03ec08685d306e602843418a1a814303f407d810d0b8e05fc1b3872b0d76042c50e80a10af6287a050c0fb12aa147416e818302fe0434465847704aa1cc407e859b02e60db41b9926f0eba17e44f492d501420c741878a0c8217171c1b3872b030605fc08688cb08ee0954398859b12aa0dc40be817306da0dcc0c086e1055a283c0768a1701a20b445d085130ce6112c3728ba30e224b5207ec18302fe03ec08688cb12aa0d540a7814b0676283c40b86e11436287423b803301f903ee07d85d306e609340c080fb1372042c58182db02fe28640c1891d02fa29dc0b98b0504aa147416e83230632054c0a8814d06be1d643a493f286330c8c2c4847704aa147416e875d0b7e053c0a58517014604cc39f410b85b603ec0c089b902160b442c242db81f6174c1b98731049b1a0c580410b81f61b1c28d810b030226e40bf8a19030624740be8a7727ea17441b8817306da0dcc1af87710ebe1d6416d82a90f322be418c8aaf007e093437b8b050bea183c2c487dd03aa2c040c284770c86029c566805504490c6607d86c70a36042c9fa83188d8f05f453b833b0b0b1b84576451b82fe03ec50c817d14ee0c8c5824319830226e40bf8a19030624740be8a770ba205cc1af877105520b6c57c824d23890b6e3a487590a361b7a126c69d160a162438b410b830624741288255155e184458040fb82fa252407d810b049a144c28e8a9715360ab62e383670d8e1caa126c17d01f6042c0c188e5062a25241b8817306da0ab4522803f04a20b6440b8a990e6211dc126833314d61b8454d85f90b0a1d6c05380c50eaa299425b87990dc60b6c34e83188b0b0b64128803f02fa05fc1b6837300aa016c0998a4b01fe08943b581850efa0b6a126c2d904a200fc1af824d0eb21612156c17d01f6042c4a482ad05a20b745358a9b0dc3171c1b383358d921caa156c0fb021605f415683350666297453581a50d430dcc1b3823c855b03ec085818302fa23942e98373055a09543418a98855b03ec08582ad030605f4472831512924fd42e8817315521d7c1af88890ed21d6436f8a830d422a6c8e2869d12c21c5c54e46a181f6042c0be8949030623940b982ad062a1d7c3b4835f0eb21b7c54186e115322aa444480fb062a042c9fa817d02fe0db41b98961153a1f7438b86a10c8629941878a4a8dc3174c1b986130d0d1b7e02084750bef03fc2c2c133014d0ab60be87310e5e2a643088a9a81f705fc07d8a32849b00fc128939b01fd03ee0be817f13c20cdc0c188d31292174c18b82ad146203ec2fa824d0a3a0b7439685c702e60d9c554886d0b0903ee16e851d0e9a1cb40bf818311a6171c0b985d306e60d9c3438a2f04aa2aa41af886d0eb21d2407d858594261b8207dc88902fe0dcc2e98687145e4fd40be85cd0bee288c07d87150e321b6434f8585183628ac512869107122f4438540fb82fe0dcc2e98687145e21b40c188d308ee147416e872d02fa27840b986df0b7e05440a680a3002e03ea36fc51d0b8e0d9c38786df14271aec395474d8b8e)) (q (ReplayFast.packedGroup 6 0x274a0aec6c50bc9056e348876082b3162438d415388ee2064165415188ce0ff209cc7d72791043e1dc80fd902a1ab207dc04b0805008e0868699004503e626d920a8047008c31b870a81ef17bc2f240c58c5e385a053c62b1c31028e34984f70945028600585e4813b060c0be8009000a023a02bc639009610a420140238ba605fc0538183004607ec037804b008e171c04e846502fe008c0fd80a7030605f409480a1176a2e9c037804b175e18a403b840707d21f848c7804716ba015c48b81ef010502760be817f02520284053802303f6060c037804716ba012c2268bae8047029c02a805701f605f40bf812901422ed458c818302e6060405184072762012c5d78409081e008c46988bd123a0c5419b80c5027224b43bc91c10b3e1a8c3e3815b01f22c8a011c0a102fa05fc09480a706da0dcc04e821d0146101c9d8804b175e0f845da840b081e10240c2805500ae03ec58c81830302031446788b70046245a062c0a3014e101c9d8804b008e171c2e9846480470cdc2cd8315027212cc3bc877f0d46056c07c80f70045028e0538057014205f40bf81290306028c48a8929276223340258153175d028e08680a30b8e0d9c31d810f0e55028e051809d014e01940be817f025202845da8ba70c522ebc43587e9233a07d4113818302fa05341178b5d273a2e92051c09d014e0db41b9821d00aa015c0be817f025202845d380fb0146060c0bf88cb0df22ed431481f70f422e5c06283230ca103160c1817f119615f40c088b30b3617442e681390ef2201c2a3848d16ea0314063891112320a5426540a381f6166c37c80a700aa015c050817d02fe04a45d3818303020cdc05188ab0afa0c5407e8138814703ec2cd86f9014e015402b80a102a2028c2be831502721524403877881470cdc2cd86f902b2028c0c1817f02b9054602b817f0306054c0ac815102bb15ec46b4159830605fc18b88d682a3054c07d859b01f60cdc02b80a102fa05fc0948ba7176a2c642e3818302e6174c1b9836702a21a8c34188d5029a19d433b87870e86232439585130da623420a8c0a102fa05fc0948ba702a203ea0a9c0fb066e166c0538055014205f40bf8129174e15f418a81390ef21a8c0a8c14d02b90276053805500ae02840be817f02522e9c07d818300ee23d447e88c5080e0cdc2cd809d0afa0c5409c86f901fb1de4351880702ba05342a440a780ae02840be817f02522e9c5da818306da174c2e683731692088410280a7087a4fc447b40a782fa05fc09480a100ae0dcc1b68221176a2e9c5a48205030623d447e809d0df2231418a857d01f6166c19b83df0147152440587bd05f902760c18bbb0df623fa02bc0a102fa05fc09480fb00ae02745d780a701462c8a053c40706ce100c1ff863b2665028e025804f1692026c5ae409d880e2ed45d38629030605fc1ef93f100ee07ec038804716ba01ec0fa9125254d015e0be817f025202845da8ba70c5203ec0c1805703f608145a4806f008e012c5ae8baf00fa0ce202bc0a102fa05fc0948ba701f62ed42e985cd02a2015c5d7843d258601545ae804716462e9c9618b5d0c52060c0be809d10d61f843f49129222646740fa8227014e02343e88029004e2e6c5d68ba507320e7402180d7034102765d3862901464b0c58c859b0ca219342bd809c814720dc41c9151233a0fa405381f4813b05cc0bf818108ee028c3a987390d4620440ac815d01f20d4c19b92b3127d015e0be817f025202840c1836d06e6015c11087c517520054591405782fa05fc09480a101fa2d240a9809d00ae27da0a9c0fd169205fc02b89fc81fb060c0bf80fc813b03ec2cd833707be05f40bf812901422ed45d38629013a2d740ae87851012054c42b804f030605f4113808d004e08bc5d241538af61bec2a4409d814205f40bf8129174e2d2407d859b07be2ed4314807b013a07d43d487a122e22e5c32886fb02a618ec5dd415382fa05fc0948bbb16320dc40b9836d06e60d9c2bd870b0a921a2c34b8691100e2edc5d98bb90e8612a426a849282a302840be817f025203ec1b6837302a22d24110805713f105465d393b1008e012c5ae92c3175d053e372861682971b9430c413b8e960faa088c53d2299042e31290ac81fb012c03740fb81fa044418a810d021605f40bf812901422ed42e381830ba60d9c39586910e1618ec5d78ba70276052c320814d16ba053c02393a708821b7407d86c0829f05f41b685d30b9a0dcc21e82211499053622682330d81052e2e3818302fa0db42e98373153a23a4529857d044201549598079089a1194549413b862a060c0be837306ce190c0f78205153a23a4530857d05164aca088c0fd02fa29dc2be818311ba0434085817f025202845da85c70ba617341b3872b021e18ec5d78ba714fa0c8c320864314de225c21e844d00aa4aca087c6910e1504362e383670e51029e113818302fa1104053410b814205f40bf81290ba60dcc0858bbb0d0629e454c86fb153d042e07e817d02fe04a40508bb506ce042c0868227102e2a3c998810f0d22188c336870b108a211c31d9151233a2ebc5d391b707d104360be810d102e297a086c10b014205f40bf81290b8e060c1b685d306e60d9c341872b14f22a3c348870b0c761b742328ba700520432087cbb50c4605f40c185d306e61a0c473817f0cce) (q (ReplayFast.packedGroup 6 0x150438682f9235d2ece40a920e975f02e405e8e56975702e472c4ba781722e9a5d4c0bd1e1d2e9e05e8f04974703047b24ba1803e3ad25c5c01f1d152d7611a80849693006c69a4b19803635c241cc149089a20e2582c62b22092c0e00a8c668c9b307c3264b018c46477a44ac42f11292be62588eb895db117422a85d4959b13f422e809e955f18b42269142953b18b42eb4a9b8ad2100a54cc54122dd2a5e05e8fa6870f1e540d041dd870e07742484a738006001c5394a93810a1d449e44839846a20e2547c48d02012a0e2268a82951702f473c4a83846620e63118a82905b20b42ae855110712a0e92591de94fb02f473843e58a7e0f9253dd17110c520b6202882d080529ce1cf84590a2e29ca53cc015164929d62028a75080129de36a834b266529d61f7931510961352276c4ed076d29ce9a8840494e30e7c22c93150da61352537c0b91cbd217e313885e94db03047784a6b81823b8a519c0c114652996257849490bf102c42f4a6389ba259a4dcc0b9137126c622489b11039298605e8e7a94bf00446754a5d8c6a208a529c4dd106929461de88b290bf14fc42f8a4d895649c2525c7d7116527a601089e8948b006c6ab4a3d803e3a42519c0b91e4528c61028b8a93bf05244ef4a2f81723cfa515c5b102d9289600c8a1e9447007469a4a0f8032283a50fc01d1a6d072601081c892c312b42558960943b12ac9b34a1b817234b250cc8b323064d9a509c62925cd283e00b8e8c941b006c00b8eb293fb27f400d80171cbd27f66a6801f1a5927e64fc801b002e3b4a4fccda5003e351a4fbcd69002e3a2a4f4c01b003e34c2428c4ad13d10c46257936683a7074c188885093d312ac75f49e792d63e1a4f2c01f1d7d27860f5818e93bf138c06f46018ce6072c78f860093b7005400f8c6a93b3113c119923a93af19cc9ef49d58ad210124e9c01d1d99273e74a801f1ff124963148201124926e605e8f0a934718942eb498f8c4618bc83b48d78fae45c438c88d692d7004c64a4961817239aa4aac5d70fae2eaa4a4c01518d924fe38692ca925b1504312916e925306ec0df82e103d9247695a90049233007476a4917802623da48ac01d1dc524462578cea91ff00740098c6891fb004472c48f7803a31aa47ac011195d23a61e0889091cb004c01088e491cf004c472c01d18c9237615f86d491af13741ce472f89ba1cba469c4dd23124d9a466c34d02d9232e2998afa919313744d148bd895e26d2459c4dd07350a9e153925b1c0d226603780730b2a084a44ac4370ba9221e2d186a690db37640088c4e90b7134c26a48578776134c2594847848215fa41dc4f9076d20e6025841d0baa11442004837880a10042d0858d0add20b622b841c903301bc9008074902f19841ec8072902318b4940480f82fe060c037475d877a1d72405c3250811202641486ac900f147c268410f8e1a189408747ff857e06e23eec34708111f6e16082088f7b007c6ec4417882e01d2370c62f104d107620e86e08f5f115c278879a8f574c0c039479d867e0d042bf47998c5a18bc70e4797880a4f4498642b580560ad499781bc8f0f0d040df47858b82170c26847838b96173c26847819c7e1b6471d477f85c646f2197c071065e01ca3bcc49f0ef2128a3bec6230bad1de62c584d08ee32c740088b5a8ed7089c0dc4769869e1ca23b3c5c50ae11d7e23085a30b5207a210cc21904220dd23aec3bf18a51d6606087588eb714fc1f54759857e09f23aac2ef0ded1d4e15e830e8e9b0afc05e827c8e97030413e474985f2443a3a3c2f307c11d0e01683cf09de0eda367c58b0b22100a363c6cf0d8e392a367c4ab0d9d1cfe275849e8e5f14cc8c3471b873a1c66220898f08091c562b18573261e1012388c78d0925133e29981e8899b133c2e484cc8e1f13749f246e38a7a18c48b746e1884e175236fc85b0d551b4e42584048d9f12c46ed42a780420a9a366c5c30add04c609881fb00e91b1e25584ad1bbd1af6316896a8d4b188c95646778c561af2323c6290c8d054e39881528ceb188c8f5466d8c661eaa118c627046119460248bc0841b012c9f740af841a02ba325c37726a519261e493228c831f6c20046118c4620b2307c62725d90b4e31382d28243189c09046098c4e3c0a2fcc3230f0117de23c83168b7f0b849c345b388424eda0a7c5e7029d052e2f3814a8b3718e49ea41e98d3635ca0f3c1e906de079a2ccc3d3277d165e05d92828b0b012c9e0457d80964d722bdc693277115d62d092fa81e3095c07845738c764c2a2a4c0b924e5151e34791be87d318d41f4453b8b121f7216bc02b05ad0b5605c82d4844b0d141124539865e4f7228ec52927b5146e01687ae8a2f013c9d044d58be24ce225cc3510b6512de1a89380896717c48cc44a98a5a471223ac37726a9112e29192fe881f030498d44098d3644e21f0c69b25410d7e91b84db24110d5629984d309450d4e3478295237e0bcc8084337852209ea199c37920650c761408319864a0a6a18bc47b07190c56227823512ad0c3e05c827c85fb15d42e0857285b7138c1cd42d78bde0b1c0df42d58d2a0b0413e42d18d1e1ad2156c2670c124f2a145c21703210a1e71d84471c8509362ec8419071a11ec20042258e12169439441d581fe12e43ff876682e7065c0be817f06e60d9c03c82350486) (ReplayFast.packedGroup 6 0x18cc63a492d8e0237ec4698441003e3b0c4968ebd10de2d22380c01f0172397449f8b730c66150417c916f0bae44848be84a512c21ddc8928545022a07dc38093c7175608040ff85f89bf7007c581c2ad16052bfe57f90e70c6a422a57fc6330c6241fa1c2c53f070a45ba549c4db088e0d5a41fc447107d29ce2a090e68fbf15043ef43f189b60fc23efc3830c9d0fc64d3863110450ab624682ac870b0e148a642fd80422eaa156c7df05fa17b42f883f11e06007c2f685d903ba3af47608a731d6e006c0108d351d1621bc21482ac94e718b48f546c7a2ce37ea1f8c01f0c5e0fc40ee801b00421b1c5398a93095645f44da853309be015c6a24a939526080c1f28e9a952734cc74492831d5929ce75582031d2d1b1e75282031d210fc631a85d722a246fc00f80bd1ce60f9474242fd803e0fc436382fd0fbe07740058ebd1d6e385c31c8ec30bca18ac2a0869524ba3b02530c01f1d6d1b1e1f8800324950fc678182fd8fbe38ec00f862f14c202f400591830bca1a5434782770d320bf453983f108821b1c119814915251b1e6f086c725750bf61bf84cd05fa2bfa8c1ca61017a0dfc00d8021002a466431c863705fa34ec748809504e20a542668afe94c3077400f80bd00163a0473d862f0c7217943478a609c77000c31a913b0c6a02f43ef800b23061794347801f14c338ec5305183803e18d405e81dd1d0218dc8c18e8695ff3ba477684ab15fd38ee71d8e82882f015c2148217082e0252937c2650165478e2d587228aa718e42a949fd8a7e1fec3f491e28fbf49bc93980b9258e1f7c00f8e5c8fbf18bc05c8d690bd217b42f88827233a1f7c4fe84ad12c23d9411780c5221e07e40fd82f3255a24fa4fec37f22de14cc02b89fca58f49bc9398d69003e02e4005899d1c9618e470b8a73127e3734961c54125670be4119866ca55b4f3c98992a786ca21e2950c82327794a0e14a8094a4e7007c937899d175e18b429f92730bb217c47b2914d018a101c0fd865ea4e7000c9258bae95ff150417c8afea4df077400f8e69817239a21f2c62f07c944e635b86b30d9e44e2381c62b0e05496e31792ba8a2f18ac28b524b8c5a44ea920c1fb0cb948ee60c93cea42718bc84a520b8c5e4242904c00f1a0148063178eb6a3d714fc92e51c58a7a1b0c53d8496a38303d406e42ad842e0a2c156865ca37f14fc3ad838522dd40ee315903aa36f18ac66f509f8c5e18ac84f41178292045a8d8c62b212d43fe316862b21fd46be319863521fd408629f90210eb5154e22884570baa10942a98402a33f07fc4195183800614f48c1519983ba31ba8c7c099231307ec0da5183a33e2f8a8afc22f2335453e005815aa0c314fc83051398a5213220eec02103b944162d587289e1702e478550ad8a8240ce17c887487e3000c00383f09f4f0a740764711876a1b4c04f41dd803e07721c0d26b09be1c420eec38103ba17b42f88bab1d36188c7448e8b07cb207c88983e4906f02e47364381803e07742f685f1183a0e047d390330c4620dc95d8ec0906f188c40f911309563b0415581a1038220da819c99d1f4f307431181dd0be217b410183819d5e3d9431192bb094a12ac1c04f658172396a78ac6231ec9396605e80b91e2938fe05e8e8487cb08bc9354381a78e3ab20eec3e503ba0e049204a7189be25ea28bd16510c21b0a111c0b91e35077600f83811d16188c1c085171cb2042460e81dd175638fc89082f51d3a088c17c8541022d145e60e838103ba396422c80070a2e29c4310863b0006027c269897b1d39396653e8381803e0e025dac5910f9b164c9754381983a0f940ee87cd0702002c70b8e9f0c463ac417c8bb51cb23ab24a4c63b08090e0600f8e1912920dfc24681091c323e9c22080030d4a089c0df81bb04da07040ca867503f60e0418f501184660a827d3c003000e0ed49b785cb0b8a174c2408a7507fe18ec2b747cd803e02f43e64d69803e2eba0eecc1d03ba35a23efc01f1c95077600f8fa7017a07743e6c01518b9077620586270a7e217c8a787df0fca1f343fb81dd094a4f1c00a8c709f4f007c00a8c689ecb19cc9094bb58c5212ac5da499d8172397249fc0b91cdd0f964ce83e5127e307278fc63b17251b4e28b84590da60e7a49fc01f0c4645944148e3f1e3e3b8c05e8e99045e46c40e0819327520a0c49f8e829e3f007c3118e3f0bae45c41018ec326fe12949e388509e1f04f49754f0b817a3c225d4c0b91751077600181dc9c9702e47314a618d2a3a124cec3e51c96298400f899c9e07007c74c499d8c4e44848928e99045e2672771c0bd1d0d3a6605e8e7494c3007c5304e4b87ca392c60e4e59852a457c0ca4e4b8c46007c10191210fc6453c75b4a89845e4b1a41bd3a91d7d0f9600f8bab003e0f9453e43f1906e027a1f2cc1d07ca007c3118e3f0bae45c408480cf0016000c1bf8e9d0a8224b44d38e9909a60e14347809f0bca115c22c83f907e205ac1118a889c7f002c70b4e3b89564aea1f2c01f14fa188c00f8c1d00063a4420583e49c3b00446614e198006076c0de826d0325385e31d91789ad30dfc9554d4da44e076c0c9935b0321313e240936e983f4e2c96b4c1d803e030460dc01518d530661a2872a97a31adc3588bc185d64bf2416c63b10592a0e0a48a82977702e405e8f0c976f1c3431291ae976b)))) (q (q (ReplayFast.packedGroup 6 0x30269c78b37077e3022a04c015003e2c7a328c30d017a1942447ca57111e240c04088de911f060c0be888e84ef17442e3817d06da174c2e683670d321a6c2b5802304ee19441864a79804229e2a03c013163950160a68b610d8308bc22386c0a55f45c48a88003255d4cf6016933ca8071a5413e540184be07aa9ffc345061945fe347917ea7fb0f340f553fb8b22132a9fcc1d120b14fde0ec828d03254fd62d48506a7e711d437a53f18bb606b413e4b7d8bde2df29f7d3c1037e0d341ba42d1852a0b429aac69b01820d0c9aa51bda1d246f29f6c193263e0652405c2bf10161d629f4c5a503d11ffe2f787fea7bb07a4972851f0b52142a9edc5ef057e4f029eac50b0ef14cd634d80c127aa1d6428e8295266a103a9eac6f525fa14a424f53c1837a09640df53bf8e5621e42d581e8a77b0ba43a550e98a4a14ac24f50dd84ca02d27e5c049009615c21a4c34706820d8c1b0829b0d1e0a020b5c34901de05aa7e1c38d09913f06180930894e70f1c7e08a7321b90f1e1e390e90a863f0a1e3c53f0a7a3f2a166c37b05990e561ca83c6823b176432c411b823a046c0064143867e0b22058c48502860dac058414380d2050a987c68f052a4c3a322c25f0c894ee62c984caa6170cb49a444c189824c2a55ec1cb07822af29bcc68f0bba002c0029378a3f708dc8fd53b7a79e16942c5856c8c9b19340fa53b1858e00ac0de4fbf8d1e09fa7dac5e90bc93e5e1e8861a9f173e2c7cb853f0a82430a7cbd0cd0a8642e27c5cfbf1f6e14f47da494392863e5c7c6853d1f15250e4a185430a824032834c2b7057a05b2830d3e908cd416601580e89f471a6c06084a3100e4b927cfc2b7036d3e767ce90691f3e150c82c4f9d9f46150429e8f9c9f4741847d152e58d364b92965c6cf25954e862c683ef0ae14e7e14682b30e954d8614a818e8d531c3435452f9a5f213ec16082d526a34f8c07642b5855e02e401582b526c24d429cec4190f051f9e05c87e6a73710249f683e0a7331f84960c83d13891b362c586cd099541968329041208e12bc7505065a0ca4b047535065896212b48325387888214c29c0c5870add4d8615882e901d14d7628485070a420ed29adc0bd024a4d561a482809457023451580908e971a6c3a5535389161a129a8c5db061d4ce634a86990e494cc62c98212828716540a1532f80560af40db532386d6084a990c16d01254c6e001868f052a09f4987d32104fd4c3634680031096127a985c68d0941069e01381a702960d3c12e8240a607076c0c940f183b617ac99d80f103714bfe34586b70d6214b417586f4a5f701c423f808725d54bb601684ef25cf041c07452d58bb6176420184a109461644965c51f0f2d4b1e2c5851f0b421752956d0fb0c35212e42589a8a4e74f443da840490970e4442584a0a4b7007474f520b88460e328efc235205d2be62558af8a35f006c00a801f184503f638680fc8117022c097455380a2154a4ecc62f13b1054e0bd8152a2f318b49054e1786f6385a70cc5eb1c311b4e02786d28e2b18ec38a45f98e5a17e2781c5ef1e051e3e319878ea2af18a48d74acd80522b320fcc63303f11d6634987588b6718e42d94a9b80a22a6a4eac05113a91d0e2f487428a9300ac2a4466986f600a43345139845e18bc0aa4fed86f2455a78fc6291a0139a6119917a9bf718ec1bd936a9ad30dec78f4baf890e4af25b9c00516051c46027845900521c4218dc37b06352a0622c8a8094373fac3868fec85fb1a249cf42ad855a0bf46b4498b81723c82380d1df13160e6217ec01f05f90e0e05c8f5885fb2ebc00f8a1b16e618a46fd800b0e020bf431d936b055a0e0c41b42fd803e0ab47b282ad05fa47ac4ce4a1b803e286c5d7cb73055a2ebc7254417800e105a50dc01f05fa0ab40038e690036105c50d4b73855a2dca17ec01f055a0bf27e4c0b91e75353605c8e60951718ec3459138925b18b45494665877a0d7a156c01f055a1994545892d0c5e3a625c9c6231dcd2a6e31d8a9a93ab18ec4ea477b817a3f22332c77b1a9a19923bdc01f0e02199431d8621055a0e1476a46658cca12b43bd8015125a29463178c628ccb19943bd936722e24f22332c77b26ce1fcc8948a51003e1c043328ebb001617ac8bc46658ef64d9c8b88b932792007c3bd93670fe6444c469892d1d823a7c332926a9727007c9b387f3225229448b8870100162e4c9e48eba8ef71c04156800b004249cc92d84ad09563a3c75a8edd0ef61b84317919d275206b41a9525b80161c04939936b055a007c76f925b1d6949ce93982ad17b149ce00f8021055a3a3c75a91eb8c5e080a8dfc22f033e17ec3354b938bce2e4a1c1c5d70fae136c1cd8383136946660ed9360a3073fac31c8fe4a2fb064c0ca81d922053c0e1628239037d38ee2418e3a9d0f0eec4594e858c3a38ee13386828927136c2494d4d8c4224b25b9c01f13392d2626d93a294c715045314b038bd635323efc6890dca1ac207bc68901ed1c0605e801f16921f7c00f8701160613745b989611dda2ebe31a838496e7007c3ef8eb71d8618c41c247df803e02f43ef8b499d0e3a6431982ad15162ebc496c4dd169226d23efcdfb0e0224b43ef862f1693207c894838311652586319897a8fbf24b46fd8701003e1f7c761492d8e0237ec00f8a1926ce0efc8b8892d0bae) (q (ReplayFast.packedGroup 6 0x11241f68a550fc12cee31a881e96733d748d04b3796a62cc4116809b12152bbe04e80769443003c59649d186e20db41b9836722a62bbc5c4498388be024a47ccb89003a2f3a479c8f3163e007459248f3802600445bd48db8892207489e83e6918310841c6483d8022503a328c5eb0ff1180e8dc80828aef134c8f74463969a003c5944243889e2c720b9cbe50b8e060c0bf85d306e60d9c5b38467048608d40b988c700fa281213ac3cd1351056e5b58c0517d2171c0c185d306e60d9c0c0824308ce113c48389930082260a0a6cb3d09f62cd202fc17d0302118a02ec18302fa053402e805f00c2236c04088f280bf060c0be817f118e0204460405d82fa05fc02f807d00ba27420a6c14d00ba20f20a6c18302fe23e403088ce821b0dc41b6837306ce2c6c5a983bf0aed0276301810d282619442e385d306e60d9c22f809d048205340ed87fe829b0dcc1b385c70ba6180c22f809d048207ec2e883db02b6223c13a8315071a101c0a6879996662ffc601415b8ba219442e9860307b6171c22f809d030605fc5b48b1d16da1e645b3815b178e0f0410b8b2f123e288402e8b42912f17bc15f81be84eb0dcc1b385c70ba6180c22f809d04822cac5f78ad517e9056e2e983730d0a17441ed85c708be2da458e8b6d16de2d9c1e091f6813b0434a0985ef030605f41b68373004e023c04e804d008e09d40ad82208c0704340178379282617bc32881fb030605fc1b6837306ce1a5415f857f037a089c0c581db0bca1d3413e827b0c4209d4003914f05e6088412093a700e21104203860317e2303c60886730c99180e44b86028c23265c59f8771002218dc5958b3d166e2cec59c844d04661b643084b3f8ee200445958b3f27271134912c233014d480e22682330cdd30260088b8695df18d44d84a8d8b8e174c230817d282a257c57780d115190c5618a8c0917f12ffe56a8c0e973b076c2f581b896e3003c5a74b21964200445b84ad58ba2171c2e98393078211841ed888e932f00445994833800e00040be818127d60c4460a8b9d08c70b04074431598122ffc1e08b2c821b20cc08681fb15aa0c543179224862b000456a800702fa060423180eb062a134c5f38bdd17ca2074551899688c7060c0be85c70ba6117c1b98367047a024c56a9415244a118c119818302fa06040fa8993120e29643d1912907320e7402080d31641118e1b98367047a05fc0c0846324062e1a912c37306ce08f42e385d308be05fc0c08bf117de2e042248aa3240728140618992862b05f40c080e901d60a742698fa7062a2fba7d3d2251ebb44549304ad5830605f42e385d308be0dcc1b3823d01261dc2534c2271eb929560be81812252444c1ce81a309a63e9a4eecb55002e2e22480cb43002e2d6a41ec17d02fe281403d89dc9067043432885c706e2060c1b685d306e60d9c22f823d274e240410b883317e206bc5b18b4f178e08d4483809b165520ce3288901042e171c2e9810d08be4e9c1b98367047a07ec419883d0c6a0dcc1b3823d030605fc5e38a5516c22d0c1178a0500ba241a52ac37306ce08f40c1817f03022a8c0fa8a051326241c3d1805d22262d349c9819e9067171c2e9845f106524062e385d3021a117c9d3837306ce08f40fd818302fe0db41108071080e24041b98367047a171c2e9845f06e2060c1b6818117e206bc5f78b630c5a2f1c11a92031326241c0208b2a9203171c2e9845f106620f60a6940516cd20ce0bf818118062f9c5b4844f046a28144c980c3171109d62e3836d0b9a0d9c13a46039702004459543ab95aa240403e8a54821b0de42e3836d0b9a0dcc1b3941b283a011c026822128321a6c08685e50c6e09d6186857100450436a0c865103f60434534941b000e5074026818302fa0dcc1b3823d01260db4023822104ea11041bc83710bb217a42f683ab2796502c16481e905e61d2c2998659052a101ca10862f03ee20cc3d18c0f182a2ccc5f38c132226206c41e86d9039646fc30154219702507e00b8b4ea833506ca0e804d06e60d9c1b6804704420de42e385cd0ada008c18686990c6e50642f2427586f2171c0be836d0b9a0d9c0c0851b01d603a42b683ab004609d43b0830ca83b04343b8541b821a29a41b98367047a060c0be808d0ee129a60148770821b0de4a0985ed0d2a0434a0b8a6900461c1c2f24a698b8e17342b68ab714d20822a0bc6950bda0de427b81e90e0a17925c1d409170600445964a69853a2a8c32881fb031629a431781f50f461ea4889915104d6459c0118be70a664ca2a09c3670b8e1caa551c37106da0dcc1b38aa294f305f40c083a5075202e40754a698b8e174c03c846506e60d9c11e837106da2fc459581af089a08d453446518b8e060c0bf836d06e60d9c10e821b282629e41bb92f500e2012432882770c6e1794a0b94198bda1caaa0bc63706ee17942e885d307b6181c08e4aa3846608d40d74a69830606044c98907007e2a8a4adc14902fa256c5345415889e2f1c60144d78c5e135aa03d40716bd2f1e223844d16cd29e653c8bc68ca3171c2e685710ca1504ea04837306da087410d8435178f2f1c00e8b82a823113c1ce540f801e2d121d6c5c70ba60eb4233540d86f6171c2e685e51c2e1a6c2b7488f830605f4447540ba7364e3e2f68b848ca3008c2e885c702fa0db42e983670ca1) (ReplayFast.packedGroup 6 0x2d4c5a68b55169e04345a18025028203aa0adc0b906f226820a6c05d0032003c59241418a060df4006409b813a065202ec05b013a02e4020802306e205f40bf81810322065402e81db04d603b407492ed00020094093880f013605cc5d68b8702662d4a04dc05b013a064402e81db02fa060405c81950082008c13580e9004a1dc4179809b16662ca40868b2a8137016c04e817d030202e40ca8041004609ac0748001101e2dc402d809d032201740ed817d030202e40ca8041004609ac07480250002203c0bf81270b8e174c076837125da118417989dd030605fc224810d169a2dfc04d88ce821b18d4224822d234229543d1405d80b602740ca819101720104011817d0302017413580e880bb0dc41b9802b03d5016e02e80010082008c1b3836d02fa05fc05c8127061a18ec01685d300b610142e3846680bb02e402f941280b7060c0be837306ce013c3e88549047901060c1817d06e60d9c2a483e70082013c11e87d080830f9c020817d25f20d9c2b185c70e4d010605c854902fa060402084d301da03ac160802d00b62fa45f584db17c9016e0c0817d0172010426980eb005a03b4160829d0a920f9c02d810d030605fc3e2940900b904360c0817d0172134c075802d01da0b040868b3d001e2d62086c4db167e2d4a02ecc0109b62fe202dcbf316d62cd4116815a808306042e885c702fa02e4020829d274a03b428086bb0a66016c0a68b31230a090c1ce405b808202e414e81810ba2171c0be93a507ce0dcc1b38549047603b428080e90002017441e404186e60d9c2a4823b07ce02e40c080410582017c99e800100ba24041b9836704761a542e885d300b60f541ed93b507f2043202dc37306ce08ec02d838d07de04365518061830605f41d5405b8002017434a837b00b60eb41fc85e480b70db41b9888f062a04342f380610802016c31c822080c30dec1fa85e480bb0dec2e8818302fe174c3e292eb28120f541f783f516ca223c5c285e7062901061b983670a9208ec1f3837b017217442e3818302fa05fc2e98181274a017402587c500e20034a0483ef005a039c5f68be116ca2cb41ea895f045a223c020890a80bb0dcc1b385490476017448083e706da0dcc110863906f602e42e885c702fa17340c0806107f603ac166800d0a0650341fb8a791f8626a40a043fb800214c40a0d40914422d42030c1810ba2171c0be80b9274a0f9c1bd85490a6611041fd800d005a039c030814112ae08b48c38bf28283060c59b8bee80c32fa48c38be480bb06042e885c702fa02e49d2837306ce152411d83e706f6060c0bf805d16c22d340a083ef07f600340738b290136234447d8061124d05061bd80b90a92060c0be805b07ee00340738b290922026c471892a80bb06042e885c702fa02e49d2837306ce152411d83e706f614cc0a0800d07ee0fec02e8b6b16c6125c3f9911317f5017602d8b5708c62d3a02dc18302fa05fc02e88e1081a2b1c02d8a02881b01ec03f8a8682830dcc1b3854904760f9c0c1817d02fe00b4073814116c62d3c59584910136238c46888fb125601841f789268283060c2068b6716862c74248814111f607bc0ff891b164e2d7a0a0c1810a36261c020803f0281146e0bf81ef03fe016c5af8b27142d12460c1817f1412242c02d8aca881b060c0be817f045a282452d890b159601f402d895716a50f9e05c85490a66171c0be817f0b9a0dcc1b38181013a0f9c2b6856b03360824000804d00920a74075823b09a6146c20684a50d4212941b8836d06e60d9c2488b630ebe454a248c5330e7a2974248473d96d61d7c5c746a186e60d9c11d8be916c22f745a6863509221fd43f186a0881b14cc39e8be917ba2d345e68407081a0e445f0473d86e60d9c11d85330e7a1d7c5b58b6316862f34203840d07222d923afd41f0a6618d4930879522a245c443583ed0882017424b8b568e7b14cc1b8836d06e60d9c5ad9153168a498431a879522a21a8643583ed0882017228dcc0d17e22f9c5b484638e7a49821f3c0b90a9205f40c0851b07ce300c5f38463004a03ac07484d3053a29a402389dc88c705f42a4851b07ce300c5f38bf1013a02e42e9837306ce06043af823b16d208b423184d309321a84074829d24c21e543eb839b0776300c59991ed13522ff2350c0b9013a146c1f385d30ebe0dcc1b3854904762f9c5f88b69045a118c24c84d3180614cc0c1817f030200044078b3316aa274404d88af118e031c484446396d2300c0c1817d030203ac000880f16662d5404d844f120d0f9e28d809d0a9214cc1b8818302fa0db42e9837306ce06042318bef035e1a843af823b16c611244d883e711b61f842699129222603b41cc829d03422cac0218045116d26c60c1817f080e017403b8b4e8d430d9c1b8836d0a920dcc0d7851b17de02e40be8181004a03ac07484d3053a29a4023942088c7146c04e84630d422dec4d88b5296f7146c3508b3f802e2e1a350c17d030202e4231802501d6134c31a85490a66060c3509263012529a6012818302fa1f44534808e9363011c40744638c6a146c0be809d0172152429985d306e60d9c0c0875f04761dc459f8be51362134c0758001101e118a59fc6350a3614cc0c1817f045a2cfc5b7886b080e017403b8b5296df1f843f49113233a49848d08b6d853a0bcc2044b3f8a66))) (q (ReplayFast.packedGroup 6 0x5d4238807d13b9277e08383f705c616a407949dd8b3e1d124e8c34302e125be2c8848107ed01ae242806a9297252c4e8897901ae25ba4e8c0d101a62ab24a5ca431296035451d49b193a226c484282071b1527468048d6d040a3f8a4e3d0830ce642124d8c20103fe36b24d0c69309e6128a4cbc1bf069a4e2c07481d101e5203e192834106e919062f5802b057a1a3c320880f0bc9264e0ca819304f24fc44c3c7870c211f5601785f103762f6c0c98191068e1f524bfc5310b36118c460496389760fda37dc5d92489182610286090df607da4afd1770f6a16121d1c3a308f60f6a4adc4230ba5255e223915e928f143c91b47c589861f12497c47f21b91dc63dc93d109f200b422c8457093a1b3c3b8492b8a5a249e23d83f692370dbc342490b89fa027a484ce8903963a52483c1c518c124061b78363047923ee7978f3509b63cca47cc01d1d8105ae0b5816e8aa3154420148f395f241cc2578eb290a3214483c48e38f521ddc08a48e185d2263246dc5f109aa4f4c2d183f68b7349ac0a485b891a3168c2c584bb0d420fdc2318c0a847703ac079852b0475233e97c84fb0356048c0f4483b805a20ea463c5a70b5a07a21f6c62b089a4e641f6489785f208bc336489585f219b2447c479110f0f441c6486b893e221c251485d8d1a130c3f5484b871a10b42e645038a3e140a423c53d228520f68ab89cb21fe189c84b47118c761c423f5c7eb093d20ce19283748047008c987482d80464c6a407c02326f11fae011884a8fab008c60f47d180464b2a3e5c02324e51e5e01187968f8b008c98647b980464b523dac023258d1e6601193ec8ee3008c830475f80464fba39ec02316e51cee011917c8e4f008c44a471580462c0a2a9c0230aa51c060118a748d43008c576469f804620b2343c0230e291076011841c8433008c10c464b80464f5a106c0230419192601191028c87008c9b9464180464dea1c7c023071d1846011931e8bf3008c32545d5804619222e9c0230c81174601192d68b9b008c92345c780464aa22a4c023249d0c0e01183028a37008c3f5449180461ee2231c0230e75118601187b4881b008c3e543fb8046258a1fbc0230ba90dd6011837487df0f2420c838c87cf108400080030a6221a41c6437384c64d021b8c6310a7a04ea1b6cbbd24da49aa0d5c2c1035501ae03593d886cf083c1338190862b2604892844f046618bc9ef81f50ce2490213bc04f0b65090e075823b85c6041a07bc37701ed08b62f78b84835f18dc9b541838bd245220c0c3a1071905fe31a83ec82fb13dc96f415b928e2842061c63b2656158c0038404813b1a5c24d409b8c4645e2030c44712fd017e21080418c721962011c8f3062a2e0c0bf81830f8a027440780470ee20c545c1817f03061f1404e880f008e1eb42e385d306e60d9c0308023047611940614023862a060c0bf8b830f8a02743d6880f0002011c03081af0322056c02085c70ba6119401181ad272e17c4a0a8a8d12b6017c5d64023862a2e0c0bf81830f8a0274407804706e60d9c12085c70ba6119499d87ad000201840d78243080e06fc14e802309aa50543cc89c70fc228e404d801118122b545c8409b82b62c8c59889df1679008e18a8b8302fe060c3e28023013611344cb409b889a2e22011c315170605fc0c187c5013a203c00085c70ba6011c23287ad045a01840d785d10082142c1da83bb06ce026c1b98241037e09ac0118499048610d41b8829506ee09dc2f2933b0dea1a1c0be8181125e18445c88b950db22e620c0c31500aa05fc0c08add13262b7c5648a0515c62b8434f80cb0c8617e20d7cb83030605fc3e285c70ba60dcc1b384650482225c061c15b06e205f41b6837306ce2f9c5d281af089a05241198a5880c32e0c1168315030605fc3e2809d101e1eb402380010322056c2e3817d0ba60dcc1b38181032e08ec030846515460f9ca0a8a59132628140a480c316e90f9e5c1837106e617b427b93fd076d01861b98367062a2e0c0bf81830f8a02744078047032e08ec0c881c10486101c0ad80410b8e0dc42e982c908ca2a8c0cf80610f2a0aac8a88c15075b11344e3422d970605fc0c183150f8a02740c887ad101e011c04d85c70b9a15b4011826b0ba20a5426589a9075a0eec1798243080e0f9c11683990fa61f543f187f7138e2e246068833182508b618a8b8302fe060c3e2809d101e011c121840717de300c5b3823304590f9e5c1817f03060c543e2809d03221eb440780470136171c2e6856d004609ac2e88295099626a41d6815b282a2d9c5b58b6909ba1af21d6cb8306e20dcc1b3884727f90eae2528a18862b0c540078017163d0c565a280111635090e0c1817f15dd08b631a8fda83e318c499341738c72197a0adc0411641053618683e0813705fc0c187c5013505063118700821b189c42e405f80822e6c2718bb880bb113402dc62d1565010602e805b11f2152402e837106da0dcc1b38041177e00740f8404180ba01045e1801d1701010602e805f01720104011817d03020004074810d008e501c14e82f30c6a2ce2086c14d00ba0dc41b6837306ce2d2c00e8b4480bf15240a6805b013a02e4020802305e606040a082c100be4cf4012880f16862d4c5a68b55021a2d3a0a0c549029a016c04e80b90082008c17985d10b8e05f40c0815b101e) (q (ReplayFast.packedGroup 6 0xeda228c4f708ae11442f683f7125614a41db8003150d2fc6315893b04664b043d14bef88220c7a5f6c3bb0ce92fae31193bb0ce646ca5f4c6930945238e3c782f911c5280e2948a0297cf12241c64be589c603d41e0931105b52f8601785f103752f760c88b1f265d265e15e93c1132e0dd25e7c55f0b092f360158714978f1594028924907fe177c22b84510942128c4e8851f0b260fda5e1cd61222a296213ac5e9079a185c2948274977f17541c84b3f879a2cfa18ac44f0c72230421083bb062a3f321b9c38d239e0dcc32c48cd811e23340484bbd800e21725dcc23309ae47345804bb5838607347544bb19cc22ec473644b1896239ac7a984ad1ee912c65da8e6509623d3a5dac4af0956397a5d8c4db1cc9246e38e891b0de92eb61349352974b0064697490799523fe40e58fd291e731b44838c5e90a323cc428909a973f122c1348682973702f40114b99817600ac34d82bd16e609f25cac5c50b9e14125c8c51b07192e3e31d83fc9713115401483c907652e1e22387d722a21d5c555c40715552e0e20c83f6956718ec908920b22ee11ec5594b818d161ada5bfc5290a3a1e9413e4225844a10225bec6e50bb2053c30e826703c92dee11a86a496eb1d2c5b9c80f08112dc6616801718c509de13b804f0c96114c2984b6b8c4648d25b4c6d5068a4412407d3c1037e4e2c4074b67809e1a1a5b2c0c109f200b411d840e96c7128c2508b6189e22d7e25f83f696b741749074b5980e24f9c0394b57857e08220eac51903a9242e2f6890a96ab11ec244808e96a726a40a784830c952d463be844f12e52d3e00e8c62969b172c5da4b4588a6100259fc3b7076a223c56f4b35876e4fd41da4b2189061732528c8b3077648c49b348478c62211a320c0b90c81276e01289b290cb104490347658292269406f876510c914b62968f1f19a514b631a862719b113560138f0287bb10a40b94231889208cc1184141889e050214fc29f003e00545d8837f16562cd45288b3f18ea2c8463384d5096617c401793d308821c541ee85270a5a103c16889db18e20ab4255886923ae012c6344b21968a2d344ed801f002a2ec459a8a5127ee008c63884ab23ba31cc15f869504fa0a040d48291068a2c843ff4b4d968a007c00a8b3f053e2ec41bf8b2b166a29441be8023081e07a434d87790f0a14a42c585271f964c740068c6d00564f9462d84e318e62d2e15f8b7c967f2cfc5a2c2ad18392cfe59a837f16562ec49fb91c9180e2cee324837503ae064214fc015003e318c00a801f1676316c2698b35168a2d2c1bc85f1167e0a7c4ed4b3f803e005459f4b4b803e005459a802f06fe2cac2ec85e11696276c156800d00960124634924b18b92d2e2f0801f002a4f243a8837f16561edc62e80c1001a44bc0258c4118d208cc2268df8968b007c00a84d318ce007c00a8bb1166a29449f28c6d26761c540fd80270e6a31025a1c4850cb92cee2698015003e2cec4ed8b3f94a20ab400f8015176236ec0118c709677007c00a8bb1166a00ac38a8c6d09a60dfc595837d017613e40068c6700960ef41cd8c6918c644a459d4b3d808e446a59bc0c100452cd600a801f18c6007c00a8c6123d62ec2599c3750c922cc60f08190965b01240974b2ba35e2cac632800f1a6d2cae00b8011185d2c8e1648b2183ae0dd2392c365056e07aa35cc9db091f33940088ec883531ae424781a90321123e35c834f26724fdc2478729220a1c942e188dd267646ec37b448f891e0d3c59086b916452ca662980111bb92c9e00d8b259842004468e448f869e4fdc99c86b9091e0a441ba8b2384b20642247c27b04fe069424746b9869e4fdc12b83750c86192435c85d1267209ec0d2933e96430c041ba93f704792c7e14685d0920b1124482839092bf027c93b895e963b18b499448058c5a201210ec257043a21bc10d4b1b809e4b12582c5ed09ee2c0e2518af9893e027c9e985a30b164ddc1fb4aef8bda027c2d78345272114be34984f70ef114ae297852b0b9e172438bc9a908750a2638b828909691a7e025869e95db168c23c83f695c314b43794adf8b52173256ec3cd0bd213dc34983b70762000c13a88d10945270e39e89c295ab0de47da4acb80961a1a564c33f032a064c1708610958f3af40088cd889ff13fc22b83b2956718ec32583890aba100a556d1291d0d2a8e8fc83f6951b08dc0db477fa37a14ac3bf93bc950f1a4c250849f0a9613a41fb480d8aca108c20c841f00a212ec1fb8127065316b42d8880c824f04bc0938329269529e626b844f23b529d623f83f694d3015c43785a3085223042fb83910a4e161c1fb4a5d8db22e7a52cc22f104909be135826f25490e3e2f88bda869b4c542598479071d0b0e9b482c3069a41624e8c12713a204b252ac6312151290e01683b49477188c5824a21815601c2355d05d0d55285e2b184a094231614211844115551f460f487d125c9233e05c88cf10e24be22fdc2bd0afd154613382e106e911ce31d855083a711cc02185fb03a52826183834b05010cee000807482bf0cec2cf815e8db70d841b582408a1b168c232435d8b4a15aa011c02322fd0d6e36d835b06ba03fe28680fe82b30c8c0ac4a0582ee162460b853a8c27099c309934094070f4c4d4479b8dde0fda22ec3d508ba1e6a4eec5a702dd0a9615282c888e3) (ReplayFast.packedGroup 6 0x17d43ef86ef0606054c0ba809d0bca2b54305826f02b61c2c0bd87ef066a21e41fb806b066211ac01f88670a1612340ce80cf082a0954108817700fa031c17881570852092429d8359059e221405288b080fb160c06982cb01ae12d43fe88030d460c841298a9f15ee057c03e893681af14541548b0e81a7160c0bb8249064614ec167828910fa16dc28a86a31226299c9c28ad2807f1a2c5c086370d620bac10d87df001217942f5826f0cb20c0c377815b02f60fdc385846b10f20cc40ae8153066a01ac3f7860b15aa05d404e85f50c7e1be417880930d3a03b4018811b02b205e416c80d704920b2c0e9833d007e092c022893701a62c5a124c72d064614ec442888906422aa4129824904a2243206bc0d704a905660ab81590851046e08d841482b30e5412880a5110a16040ac894488530b2c4e68663133d0e563e388bb0a2222e2052c739064202941298043137508460e9853b10fa2214351832104a608421adc5ab18310cf628c8515137d074e5858b1515ea24d40e98ae68553198c56d421196222a5457982111265095612a82a9059628d43318a0a855316045168a270cc6281a12ac87d110a1a8c190825504a7094c33c4255945228544f188d5042301f40af415b84361f7c0ad85c50e1248ea0adc15d0c6e19640ad800904361f7c181868b0d621bbc1fb855d0ac215245c082eb0bca182c36489a90f35056e31b86590d161ac410d86ef00121f7c1818b8105d605741fb85e50c16056c10882550e2d092e12982a90cf2213c3df824a85972c245788ae31262074c58942a98cc6243a125c66315ce2ba456d851100860e520bdc5a50e1505d6306888282a711e4230409d8d161ac410d86ef0fbe18dc32c800917020574175869d013a179456a860b060617d431f86f90fde0cd42d5886707ee142c0ce846b090a033c20a81530b6a05d442482a90e262b042cf8a4882eb05d42cf88ef05962afa0baca47049628da0a9c17513da2ac44778abf15762b042c4851502a505d60bd8175158a198c553417b954a198c561417582ea1604362887d0a2a1a8c51f8aa1270a23b204ec21b00121a2c3588637013a182c2f2417582ea05ec46c409d867a1a2c5c086370d62086c3ef826f0cb2057403582f11296027219ec21b00121fba061c3410ba1027610d868b0d621bbc31b86590186027494885a50e4e2caa061cb810d161ac4175815d066a024c07680c30436186c2f4936d0fbe18dc32c840703f618fc34e86f9067a14e41ad8ded1bce1b046f540c38436186c2f4936d0d161ac437787df0c6e19640048b8102ba0bac31f869d0df2017c20d8425018627541fb84150aba056c20287ef066a083c1308001000e013c075826f12960cf41ad8de3004237a21adc15711e2144c5d8846d018e08d4552433d9bca23ec47840ff84be2612069c1790b3a1b1451a8aeb0b06031c03f835a807f160c063803f12462c345878b0715b22a14396833d01a611c201fc731007e240c48f88df08de0cf4040892102f216740698744807f094c16c803f14ae11dc07f421b97021a2c35882eb04361bd42e18c190c6e19645c0868b0d62086c5e082eb0dea170c2e4870b0ada10a412a446d93da27ac46189ef13e227cc2ce846d02f61b122b6c40f0c6e15b413782088f8f22ec45588b7116a281445f425580be2caa0e9c25503a51c864798bb5121116062c087128d8b1cb42c087208437002434586b10c6e1b145c2400997020574195868b0d620dec1bb837d0012086c45787c704222caa21dc5c90b9e10ea3e3c2eb0f8d22be31b870b0b4a15b42e5858d0cb222b613186848f8f0d141ba479b8b1a15b42e2843a8d930c1c10c421b8d162e0435882eb02ba0cac10d826306ea0c1c36447218f8e0aa438946c98d161f7c005863706a34a94140421b8d161ac4377815d04362e02181c5c10b1a48ea10dc6370cb2177410d861b081a43ec390872684370ddc1bc848107a900265c0815d06561a2c35882eb0c6e0c0c32c8009065610340c5821a866b0d3c2e840098d161ac45c082eb02ba0cac31b83030cb20cd4004837706f6086c10c843b0616470a004c00b0012190c145934b068a0d44092421b801600241b2834506a2086c0368124866b1a2c3588b8105d6057419583030c6e1964240842f0b9e17741758335081a186c37a86c90411074e167819903a50cd6175871f255a1bd2181c6370d16098c18183750e161c8438f8555066a173c33d86f4866b1e6c342415d8d161ac431b8b8102ba09ac38585a506960cd2419c58d0b420fda373c5a308bd05760ae800b06ee002431b865b17021a2c149820905020c1c147826911322caa0add3cf0e4220ca0abc157116e22b404088ae81af056c49e80d701aa24e20aed1cf0c6e196c241868b0d622e040ae858d0b4a0fdc37786e7181905768e786370cb6120c175868b279e0c941a283750cfa246c0ae923a9237170c48d4c0da54e1a12502c59d08da1cb450241c5920e339c0e28cbc9817113c9124c098bda13dc1d84c0596c6300e2ad83f69803188c9a74b738eb20afc2f78b7297ff111c89f4bfd8b42142c2e4857095df00b41bc8695035617b457785e497f300b49e9428f851e0a4c1ba47c18ace0c2c104834b0f824efa5fac2350b712fce31d856307f92b7e21088c10a4e0e42543c44d25262c72495c00315be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154a514c5e9079a1812493c425097e2fcc493838c90670f349484793845e1e4a2a9c8cd016a07f41b292da8a7308bc3398538884b107c5c141b380a2109431c80510aa6100208bc2f903f206cc08b44258c72109420d88330f2d289e2d085a907f9287e0278b44942f4a341fb44ef873e163458d433d805a116419e841909de0eca50ac4df050a12bc9a28b7889df13bc1fb4a0fa4fa359a505cb5b24662972504cd33002230aa503c42b110d280634b83f70a9213d425141358b2e13e42ed8134828b1df42278dbe824b02e40b0804d1402049413c832d028911ae2f8849f08d6128a1e7c5e927a60f3c1db4a05a32a467447647b980a215943dc49f38c6607d24f8cc2d002234d20e2cc7f00263c720e1c1c30389241e0088ed08387241c0e181cd208519363268dd493df0a7c63f80111cbd27b600b8019001e317a4f5cf2d18fe072c7a844c98b2213224f1c281064a09f24e6c0211631081e10382011b1d26fe0088eee8b6f155c2db49bb884a106c1fb49af801e349a4d2cc4b001e34824cfc0111a191e4e155879324d5266674480191a651e4e3c986c2931b34d400f8d88930b283c50f8d6a92f7008494c41c38386241a4b7cb3106e91e2631482010f1206221e7c3cf07ed257e117911714b125160eb81d906e909de027842115be166c1c8858704ee132a49ec44b05ca2b841db485794ba215c89545a58d2a001c00085a4927710b40da468b8d161aca49cc9a927f60e3249bc7d30fea294249ac0c116cd24ce367852707ed24c61b7829a831308040c44923877a251a36fc4ab0dbe447a490c529081d11ae017846a923f09fc140939b05be0d8414d491b8aae152c4b1840e922700a495c490f803a34e2486c2eb0535242e88f8a7b134924261798116920718bc6c948fb851e0d72479c6330c623632478c69926e20a02476d1a12456498246fc4db12f5237697280bf07c24c2c0964335889e266419a48db804e203a46ac42d0715168e2d1827c91870ba408348bf809a025a170c2e105ce1d2a0f2c2e103c9141629085048f370d943cd47cf86f6485a2c7c44d0466466a1fcc6d917bd0d767e09305055e0dd2106c4b9024a04bc2c7835c8303000c003842322ee482c10687cf03024ddc1e4845908ae1f341fb420d800608342ec83f912bd22e69e88403084a0fda45bc01118511fbe3f78e8e916b005c6b848b1800e45dc9059211115f1b3c29388ab88b60fda442c8851d11222600b8d74910b005c6b34883803e3a6a43ec639170921e600184ed000e0ed448585d507ee161c1ff486785f22fc2427c63b225921261e584e7076d20360e58d6090070be441047fd802232b23f7c0171ad91f7e3a6898c8f8f45a494747bf802232e23dac011191d1cc60de81bf0382089c398476589be1d923d3c2f90f1e1e9c37f47a5a5761dea3cdc265145513b61e584ec8eff00745364771803a3bda3a6c2ed27191d1631192868e731b6433b47318d4a475433a472d8db624a2395c01d1dd51c961b181ec8e2f108c54d4713803a3b6a37ac0171af51b260088ce08aab15541fb46c5803a3fca360c20117711a8e2268bb88d0b08145f746798a7e2992331c0b91e7119360088c4a8c7f00747684617827a10e2309c4072041183600e8ed28c17187471d86168c0b3a1430b415f8c0a057c70a46058466477a2dbc54b07ed16d635986b70a521e922d2c2bf0b47203c140459f84b6078c0f08374823f163c08f41e584b206940f2445d81ba469c0d142d985b20e24031802908b9167616389ae88d7162c9bb846a8b13076c5ed458384fe2b24a0145818bee49da22ec5c508b915b605d87708a774edc00445398c52193210dc21b0e9514660258ab28a2b02fc5e345138c5a2ffa288c2e1164513fe34d877e822318c408844b580024bea245c63123ad11de05c8aee88e30d8c392446f8d322822236c0bf101911ae01788da885317bc46e4415860a4d6a1cad3f7266903fe17380fe86b3009c546433d805a13fa19ac62f12750cc634b8a168647009c8fd43218b464e82181c6950e990bc62c68aec85b3149c4b741ab817206aa165c5ed15990aa63178a88834f179c0de81a703710a262d586d484b70a6417e4255886a085c1144253843e097c94a4251891249ba125c6e1233a135a124d31717c108a60c8838d0c26198210dc025081e21c49a842118d322824395419f8006034e2f48b3e811f0e342f38b53029e1b942e28e84808b000c0038097011e011406981fc81b72e543da403da25200f41cd40458006001c5aa8228807b444c51c80dd008a068201dc7f31472137489488b30076036c0a3839d089e44449109113007a0eec220800f002600441568211033e37649058d1c833f0e340018007012e023c113825b090a067c05a920b1d4a3a4470c8ee4842308447508175033d08460018ecb0e2a3a320e9c01319ad05ee217807282f30804062417789162d0a0bac22f1d65057e1178e1a82bb4b9c285415b895a47720acc2050189054e65b80111d35046e1b5823c81af33dc3398cf481a712141c640c791f6031c82b84dd20cd031e26f84e3209d0296215838c813b08ec24f407d80260074639403f8a924582004c15d007e2e04195868b0d620bac1318375001218dc2f286050d0a173c38f86f4807f00245c0815d0d161ac417586370c7e1a7437c86590436) (ReplayFast.packedGroup 6 0x5c76c4ce58dae12943584c9fa2a205fa64cc4070ead30a61c681fb1843101c18f40c381864cba21ac43506e5307e3168b82971b0f045c64c1d8176276a500c0bb1401306618083749103111c3168880982f136c9404c158b9a0bbc0f64461a6ea1182254c2bf037a12a449c4c118d1230425d2c01d1749304e26e89b698231b942e64be389ba2f8a320c02f0c82067c58c4c0f805602e458c4c0d804e26ca0e7c1cf0bad300e0088ca097ef137c5fb4a47a41a327a419c833148d2ef65de8fae97ff2c64002822c97af009c11b8bd697e7136c4084bef889a211a5f3c53d24b92f7e423885b17ed2f6e34c876097a30c341b18365068207b43ff4bc7888e4444942817e887f02e434c802b057a10fc8c94bc1888e05fa5decfa922563eb2329c6310ca605fa5d8cbb122dd2ee60088e72976b14f43718bb1894a45641c84b9d888e211a5cac4f70d26028c8d4849e97230a744b2481d8e8e20725c1c44712ed2e061dd925496fb1bac49c4b5f8d2a2da41404b5590020c325a9c2f3228129b60d582c116d125ae010896a8ff300844f347b58ff21ed2088c11124321b8a3fcc013003a317233dc7f9033e0f3432a867b14da2acc1c54275a76645b413a92668f6b1ed473845c78da6171a523ca4705e12d161bb87609687278c186836305352cfe00e8e7c8e8f14cc59f43b785061d1a1dac029076a0eda59fc4d303d12be601684f90b2e02ec57c4b31894a002229ac0e90a6a03ba591c1a90afd2c7e1e08946869b0d341c64769a7ee190c9b04641857e1a542f78377005e0e3c9ed822d03da0da49c58acd04f510a637286890bde0afc320842905122e5428286048b9b17bc36a82890ed20b5c5ca85050b991d8e3b186c291f7472447d4a4b94961df258cc695057e168a58bc4ab23b9216e220885a8f670a3c7df4581894a4772085c10b0e1a101c97044fd8bda000c1db858109fa1732280c5e706ee1b943d98b7d0c3a0b9c17e44778a0211da417c4db078220bc910459fa46648da12dc4df055647048d391368297096c2cf83750cfa052a583c69b052a2c1a58acb9d01864cea589c37d23452b3638393fe95130df45de87c523450bc63e28a8923b22124178809e948f13dc2618a46876b2b341da4b118f0a1a9a587c02f0e292c3664c80111cf52c2e3a58ac907c12c2614a868f160f16d48bf4af78a922d8a57ad125232a23b20a0c23502812bce11a93aa95e3189c8b24aef802e39c2576ce71002e355a575c447045e239a407cc9d002239fa3e5c4af23b910fe407827c887b10fc21e84bb0c761f2a574c4f9017612721e1c3c10786366a143c287089e113486f4ae780422e2a566c4e70d41277e00e8ec293b3277c075416b82d603aa473c3c1231645ca362ceb9003a3f9a360c6c51d8919b615f869516ae1b0464a8c7f0cda000c01780270502338462582f313b2333a336c6c118fe0afc34a85ef037e06f45b9822703823394473828104f6453c1418ce9199e19b43c48ce703b632a2473c2bf0bde09cc40794028d830afc34a85ef00561d4c40788528cdb17d424680cf0cda33842f8802f0d82110404f936f0b8a4d7415f87308d8319b4670802f0be219cc31193bb0d4a1cc44098227053a0afc5f08ced03824aec26f81130a2e17fc2528ceb19de1b5c1688ca911ce1c4462586c1199d239e6718a8f199d19b6311897709ba1104223844f19c6312c0138ccf009e0dec3be9171092e14cc4a483ff19de101c2a0831f192a081405e912f185d09ce05e82ad192a02e463f827305e6000c4738cef0cda333a473c2ad04e2474418088e7195225140c9466d8a824eb467685ef037e089c3364873863e21cc33a47dd8fba2c7a2d3c02d017613e409b83b3026a176c1e485a716be127a171c4f9017600b41214103820e040c1718acc95c713148bb411b8682046c1864adb80962d62546ca8d06ca0c3256cc0bf278a492256ac487118122ae02584bf15aa22ac5528be716b122ae25f88aa95ab1594455c1e917221612229c45311552b4e45889b2942f29b450b468191821a0228ac0510aca49241ff87c90a2911ae34d80c108d52b3605d918c958b149c290840e9587012c4bf4ac18b82170c2654abf897e16dc1fb8403144e001c2514abb817600b411d85b10b4e04d2559c4bf16c200fc602886b076129b625d83cb0715285e55983ef14da115c50b4ab3884a17642ef8391097612fc1c683c9154a0fdc25184570006027a54fca9f073d090e12180f28b1b02fc2c6848107120f2c601849c956300b41db85db0a1a165a4b1c59112c52a460128a908b1b16342c8849c955307a4207855b12c52a9e0488093004a4d540b64aa5897616da54acaa10b4e2a52550cb1b153f17645404a95808a19a2546c32b04412a26261868d093511462f6869308a229da501ca0314512a162118051017e049a53dc51f16bd109627884e7084a29ec1e4838c94f713c4273842516c20e42536c3ef0b6e0ff2533c04b030200341d3920a94b3081c6de81ff2031081e10282071ae1295e12f912294a3146c9054a4983021f3a3dcc0bf0f71145622c8514948f1a345e84a3fa5120fda51bc42d0719218e1b5825f24e91d8e4318763238128b62e585cf145928d6100914a945b132c369c3c913510d6e1ad870a867b18ec1f78029009e2c6c22c839f0da616842b49211067a)) (q (ReplayFast.packedGroup 6 0x1152361c3cd1642487a26cc5e904ea28a426c836f0de516e622685b916da2fc22a7c54320651306060854f09824b92335cc57002237822dcc6350d862104901459399ce0044765458d980a153c5b143fb8c7a0cca171c02d09f221242c682e30b620fea289c44d17e111de05f847689fb0fdc05f854f093a13062c989d088ef153c26043fba51a0fea22ad25924be130c27886d308c90f1602480bf0b8204f42a789d0813328d47f38a3508ee407422a8e0d089a08d434c862d078a0de40b488ed0ea2454404183ad0132101c02c8d7109fa3c8c016876f0f6a2a1c88644fd855616e411591890f6911de51a84551c1a113411a86990c5a0f140b484771e463f9c4768751010600d46574455946a0f140b48fed1bcd0f1651a90051fce28d45758cae82d328d408481691fca36f465643138ffa3a4217dc8f51d25093e22a927682d328d40b48bab0022144a0b4c169146a093c17d8a7d055a28d474685f5032e317c390878d1d3611cc27e8e8b1d2e0eec117860085f705a412782fb002214fc3168afb146a18b429f85f5116e4aac65a8435078a32cc41c925d188a32dc16584fd0792192c551424f946a37420b4ca3502d20ab41278313174e2b4c316805b088e2e1c3f08795108a44a41cc91bf0445144e05c8c78862705a412782cf05f702f43da42f78d7a129446942cf89ba14fc289424f946a2902105cd61106247820b4ca3505f62f545e99005017a005c00f87b51fee18b42238b870f2a1ea442286c5045e45ac8878d6103462c043358313049e082c17b82cf02d12bb6311897a95a702e478e4a4b94963202559cac507b5292e61889db19c125ae34b85970a9a13e45c4896a8f1b137c89b878d106928e629f8bb092f713745c08a4a886b18dc21a436d92f642aa1abc4df106a0d5c3f984411472444c1b64a9b803a3532522c0b91745077683881dd212128d60c3869093bb0de48a3432d9dae3fb469e419b86162adc026816127120cb40cd49d5805249624e6c4db09ba3d520c3c187109925ee7f68d9c92e72cc4859405b888e016a4b5c4bb140108ee34b802d0b2e13e42ac849f02d608ec9f0836313b9235e6f88df5225637ca458c7d72441171e2f4869715ba0f342e384c3097609d45598483243d143627b80a30a5e127c2e7850d088922be2a489a08ff311345fa47ef8c4e2ec2397cc9f09351a7e009801d032e31bc3908a348d23004c5a745f7803a3ad22b9c0130042338a277c01319a5126e31a88ec88e71a442f68b448213042424d84ef0c76158c23980fa893713bc45b443d8d2e158c31d80070ae6101421e841f0936146c4d44109821217da0bcc3d32415042627781790212022c7c645f782f213bc2fb863b1ad64a7a2fbc1791bce13be34f808b0d3e24d434f84ef02f218ec0108fb7003217dc6af469f8e5e1a7c56584ef017e012c2b9842312d51cbe0bc84ef0d3e1cbc54d842325351cbe31d80211ad63eda34fc0e309de2e92239c423255505e60bc808b01c605e60bc869f0c7611cc39787ef0bee3e1a3f7c69f08e648b2397c1790c7635ac34f922f08e705e431d872f0bee11ca231c463241511ce0bc84730e5f1a7c3fc417982f2022c397417982f21a7c3f780e31aad1fbe07181790d3e2bba397c1790d3e2bb22d7ca451f0d15a600e8e5c811702f42b489d5009e0dec185808b2571167e227897315a5038e028856913aa02f407185ae82f31a7c2cf8ba51536108400c8013185a05e461c45af817a16bc104830b23ea04ba071c56906f60824185800d01c604ba34fc48d021112165c58fe088e718ec6b542138846012c1f7821306d602cc19742138096084c34f439f8bda35a2084cdf909de18ec3f781091fee12142778de702131fbc6fc84ef0c7634c423985cf021222c45e54109821237e41cf87ef1a6218ec2fb837b09de1cbc34c804f0c7644cc78e84dd11ae2d4a397c4730b9e18ec39788b11fc11cbe31d8fe1084648444ed80fb08821cbc78d471ba2e21f5c26d871a8fdf0dfc6f6439f9bf225ec277839f0fde0cf495547ef8c763fcc242c8af1c2d0e7e027863b02121fbc1cf845916361574242866892f727344bd84ef055a3fb48f349cd939a13bc156866923cd37e6698863b1ad637b627792aa95eb448457a88269bd708bc89c922b22f5379e4f68d709b7b072c4264d3189de22de4f688b71a611fbe27787ee95a718bc476c7950f5223b2239c04b0c7611cc20084050aba1072239c04b08b6114c20e847282df0d8c0b745f78096108c90885f701f636f45694b7ba5d64c8c05944ef89de012c31d810911ca108c90885f701f62d645bd808715a52dee277863b1ad623925a9c7a90f2a08bc5a9910e944b1f5c8b884928b3f00845124591889e2dea249c59f092510f620c85910842158c6f38007087937960608de49bcf4cac2d58a7a830f061c0624de588de4efa109c5cf0b92108c10992ea8bab00740098c2289df004c00e801918450cf631d8b1b0aba13bc22c839f00520cf42ea83b29447006451147738ee604526dfc423143e22c26dec08716b135ae211921101f6118c1c6490f8032243a693c3bb25992336457937d0846484423180fa915f012c9be9177242209344574485805202e446684850aa5289e2b181e925ca147c31d8421144e249a690d32b0d2e158c31d80a306b5233e46790889a3b) (q (ReplayFast.packedGroup 6 0xcf4a0b8b0b052203943bc89d916420aac59284bb014a026c08b81e9007e14cc46883c9071a0ec420385d907d609bc3f087e516de0a04889877512121b1a08bcb2109a623c417989d905562ce43fc8bbc81cb47244a287d481ab00cc2ea40d185020394094408180662caa01cc053162500ce08b80c10d360f7c1bc8137048609543f584bb0066163431e83c9085a253c2f24033822e2a241ef813705e21a6c0b7824304aa20f406087eb094a2c2c14180392512040c0a683790c7a17941d281e90ece00ca01cc039002214ba01ccc5718aa2d6c629403387be030434d886b047e21c45858291051a1fac27f803904d60c341b281eb016606440ab81fb006607241d380811cce16e4646408192960354068819914b500e611f887101821a6c140939b053a0d9423880b30322055c0fd83a7006700cc01c88d911de020447543a787be20f40e48fa719ba31f43fc8c92874b26141d2842d129d090e0a683df0d36045c544813705e205bc59883c50f6e012441584c104860bcc1d381e91552047c1e4842d096a253c1d843a788fa20ac3db84d3074e4bd41fd8e670b7208ea1fdc47d08d60fea23ec01300223a2c2898e9c88d718b40e482ab19ba1a7c65b43fb87f6004c0088aef02a50fee31681c916722b4c58043c587be045c0a6869b151204dc17880c10f4e090c0be833f05920da4186424381821a6c48f423b9cde0074795417d968609f20a6c3df0d36045c544813705e205bc2f8802f0f6e053412a83fa829b1a6c06085a3055e0adc396829b029904de08b80c1026e13dc46980a302fa103c000847e826f045c11d80c10d3604dc0f4840f0ab2153425d824307ed04de273813716c6090e1e48a36826f15d42a483c911a9045e5ae83df048611f4322863108d60c241ef80c116ba008c09b89ef0c9a0a7c230815f022e13f41e2890703d214cc42b490788c2191431880c116ba008c40392e50a660c2442bcb6f163911f6235830908c20f7c0608b5d004604dc4f7864d0d361f0427e814909361d4423e446b87be03045ae8023026e27bc326829f0d3617c4017846b0b462c3c3db84d3053a0adc2c984fd156211844c78a8310ad22de2a18802910707a4588840e8e532b9c593447f8ab2153425d83f7079210b4604847f16b119ee33d8d328bab22dc4f685d48393331c1698cba838b07240e2458b8b16008444146f7920e33b2313c6270c6a41da27ec29f09db32540088e7688c30a7c53e8cce86130a7c18442f189ee17b41788b95000613b49e98461013d0bc62f684f705e22b743498af9017e234c051849f0002156c25d84fd079230243948a7706c61bda5aec8e525552d4e14f8cbd001e35ea593cccf00263f82592cb25002e003c62049939326315a4d2cb2713492cc6598926518892cc600980111b9d2c865908b238022005c6124b2198b6003c6964b1b98f6003c6a54b19961230fc00b8c749613003c0088d46960f33340088eb0960b3b0c55fc01119bd2a1674086751cfd27664c98c3d002e31ca4c9c00f0022351247ecccb001e3612424cc91001e35623bcca09002e19ee0078c608c8b0a7c55f45c191fa31e22d8d001003e3a7208bc543022d162e31f8ffe8487505c06082428a5f377c6f08b5b1bb90ebe3ca87a905510ea615587c6814b1f041bc86970ec2030412a87eb00a612ec58983af0752029401f44d1a1d21342171c19328020652121c023150a0b8a09bc0c10d3613e4016840f0ef21e0c29389930765040e01680bb09f2040c2ed84a304861faa081c02d017613e45fc8137020621249ba85b113b11116222852e8a1b064c322819488fb11345ae42e389ee03042f68b95081e1a6c286858b097629dc37b83632665060e179914482df09d433d8182820704dc41d802d017613e442482e302d6040c0b781068307170413a8879030611f426c43cf8b92170c27383ce960333740088ec095df145c74e4ad98a2e31d2569c51719bd2afe67780111da52aee137835c8d4708043514ab18516025414889449547145c883472d86d61cb242bd0d52256434a2c5c0c10d3607a420783b10b16156c22283f707921de2402c23310091e9e27c840f0d36165c3d386a68b4f00bc2f881bf03760a740e088568487234425d85a7048516e63188c89224211343399214847713e405d92df0475133e2dc823309a6133c1f64a8595ba1a4c2f480c10046143253ec0111d6529b60608b0694cf0afc591467b8bd219ea501c1db1611249e25d892693d312ec55f499389f22ac2398c02f0e611b4e05c86d28d874fdc4c945c1884a1b0a260c5c1098126f634a8a6c8c8317c4320486384ca218a43cc5cf14051e9e27c8aba8f3718cc3d345c784b21e6a2c1c5ed10f115b634a8582826b15b409a433d833e171a109c33d0425265e2f78bfe8fbb1f741f042758bd209d2326c29f0c99261625d8b608d034d0434048f58aca2a1245cc63911710d768e4835c85b3149c16c4225844a07a227fc0c109fd234e3498b04908b17bc58c48418aca2b620b9c42102e520e61bc8a668b4b17bc2d2441f883e0e42418c9e9130916261be89bc89db17b427640e38c6e196a06dc49901b502c62f5858880d301a4058408b8116038a3fec5ef181d1dbe2f793b08c1318c430446d38056265a1b9c63706e5163605f858c8d872b742f4845504ea13c436144558f8a) (ReplayFast.packedGroup 6 0x82e702859112fe3faa0a0d28b046a082c0a08fe50d3602fc6f54141846a4a2c1058141200e15947f1822f00a21f4431c8745201105062b281e909a601443e8869b017e144c28a81411c1e167c7f441418d36145c2cf81408a2f4f9470341419c0a3f848c183bd02811456028856503d2134c972846d13120ffa289c4f7139e13dc02885650fa218e40f484d3021204d491180150fae32e44d18cb2826b32a41e0813489ef159497281e90a3e014425f846d09ed082e802900d202e4a7c0288caf1fce072c1e0822f0416239c9c39018846b4a2c11a900d01821a6c6f58fe4846b08d480291e9195613e40078d6c89f3108c4559176846b4a2c27c929f202e144c706844f046a239c6574513a02e32bc1e081cb04ee19d480c44f9a516030427c87cf01821a6c6f589f68a1b18e402784531376100227cc00109f214344bf81090a264094707844f046a029a289c0c10d3637ac70285911fd5143627c81e7021214347c79025224244943a48fe88a1b04242868c8f197244848928749194d14363e2800102120f040e585130022145456283a30a1a14c428b451583960f0408488c10a2a145e406820b0f2240a489287488a2b072c1e08ab90212286c74e45138396213433a850d11823e42286c001158a0e8c1ed85c5083212245538a1f044e18048c144ff889e08d447344f989f2030434d8deb194d13e6060869b002a37ac7f044f788a60ffa278c3c10289139e8b88bde886701242198f0e894314f49d1885b0ca511fe8aa85d488ab00cc17d8013006623da228c4ad0dc50fb629e83ec88271db441843c99d22005c6b743b39b6e005c77443ad88260c7a16cd0930c66440204cc099146a405a0e1c0171b0d045e2f8913a806700cc014811709f2103c0e18459153e0b641d941c3822e00cc1d6811703861e9a1dbc9db0ba90eb60b08b6487132d6c1db917a838700cc08b80bb09f21a5c24f896b005211fa09ac1c31ff23fec1058fe0822f00cc01481170182234a08bc4a1018200cc01489b313b212841d6869b018204d427387eb079213fc1d88b0b0522045c14184a515120e247b38b5b1ed50e263f584a509e20ec422a80331a3e12ec25f86a1005226cc155845116c626142998389076511465c484d308a10f2625080c1006600a44d989d9094213fc06080330052347c4d983c9164613da27fc69b018212843f584f10bb212ec0198af7171215d41ad44f79cba39bc2a78e5687931a6c06084a1075a04d427387eb09e217645858291022e12ec01984bf0d420a0c25280291512347c4d983c916c626142998549076618b41c4c38909ee13fc00b800f18e22d6c63644ff89fe004469f8b5b1a8513fe61f8c2d184e30e44018c3a89ef0474456822887930f245c4838d09a615d4215809b06b61de4155845188a2005c0078ad889e300cc01480eb130a2c0a273c0c1006600a425084d993661752228c451002234fc8958d4289a3006c6bc44c18a860be49e644a1806600a4060847f86f244bc595447d85561d8a1f2c82707ca46544068f2488d7145c6834451987644ac61b4445805208dc2e38be0886324bc046440b9982004475243f3802e28221e7ceab076b004466341358bd220cc0198029079e17a407583cd24b2497c4c2838b026a0ed21d2c29f205d0cf652a909286533aec0088cd685e32ee4648424f9976090e0088e9e82d7102c18f41378c6a0ec209ac43109b1040e0e08bec81d700a412740a3803a3bf2019c32900661a6c06083ad0486028c08184f9005a03aa081c103026e00cc1d684fc820700cc2b2810303d103ae09a859701d6103c536854b09a1028e0b58033075a030419485ed09ee028c2078b370a9611442224137826e00cc1d6864c826f00cc0b583ad0c8a18ac09b8033075a11820b5c0c11a4200ca09ac033026a0e9401680bb09f20ca42f4874317f220ec3d785b702d62ba49f184a7032506ce17c914482df029c86886a521ad04d62b280510f9204d2081c03300a202fc28a85650652139c27881b3083a27442ca87970bbe1284985850c814b0d6c9954033806621b41948033091a0fcc08180a5148a1a6c5448b0b05e21fac7b5828305223db40b784a5022e3d9c7988c83241e072c42a91131b5102961f98033014a0e9c178d41705e102961f986bb014a05be34d816e814b029419483f301821a6c5858291022e00cc54480c10d361fac2528b0b05060ec423540a586520fcc060869b0fd62c2c1488117094a0a0c5448033067a029404d846b904e465422a82ab22cd115682f8b5b20b510969048db487f7334c0088eb687e700cc1f5c29f078b338c0088ec6876318bc8d8432996ba00cc19483ad06250ca65ae8329075b0fbc212891b03d105be22a816e874f34140088eea874b285c21283ef01760e942ed8597154a127a1d2c02d0176027c41d83f310d10e3e21e932a865300cc47f42438d3621c49aa83290aca165c0b841c9a3c64fa439141998aca01443e8415784660be48bd414d92ea169a09bc23312a10396570861881ab004c6834081a7820e3c392853680b328f47fa4033810200cc060869b07be03540818b0b05222c9459080e505e2276408b8779055611348b382350f2a1e443a891511302020c1d689c5006a016461f41178be200bc2d187d5056e2512072c7c107be00cc0408a8901aa0304081869b0fd6)))) (q (q (ReplayFast.packedGroup 6 0x117a147c36f05620a3a077c5ef00561674077874d0ebd00f601e881e8a3b179c30d45198c5a4a72245c48b094a2412066c0cd26fd145e7f082ad1fcd14564b08f868a27281439787d91039143e2f58b98897b1a3425e873e89ff00340238830840f150c10344fba5ca4d0c0f444c5857a1f9c25bc40909a60c62242c73322e911f62758106827304e41ce441b86fa2562147c28f2729106631c879e880b0dec027913087cb179c1bd887c80ff01fc5ae43ab87a229ea1d1c4f315510d7e271847c865f254c204431985e60cd218ac4fb17d10c0e223817f0fc2444c4ab8b6d17f50bde27983f685d72dcc3ac880b0bde0afc3e2890d16bd094e0a384d30fcd08762f58bda840f0be432941fda2c61ed20b0c2bd02c225b415a93f882fb137445e4037806e0e6203fc07f02fa22047f2417d82fa18bc95841e7804e1362095c027025505f603f8312806f00dc041413f89ba0bda07bc0111d2d029e26284c70c96114c2ae894880ff0e4c0f380a701ee04fc34a85ef057e01fc9da8e170c7210a42e686eb0952000c0a0c17d050101fe16080a7072618bc03f4127a41645dc1dd83aa81ef029c05e83930116049403f85d502f2482c18d83d101ed029e0f383df0726029c09f85e71c2e049c2ea920b22ee0eec252814083731efc74e414185f628642e0403b8a8200ec43d413f83ce175490591770776129417d835f02a504d63728b68824f179c4de82d503561bb4372831881ef10cc1fb855f0a1e2842050c44f10cd01fe0f3807f0142495c07b40fb800e09dc4bf40f7a03e3a4c31d8e17119a22d2050c07f01ee079c07d8127014202e409f813509b625840fe413f9fce3a4c80c8f8d14661df417c84e30fae21d400b839d0a6635c42208584824f1be431c8141024e04fc26d804f062a25846fb413f91be3e12093c04f1fce0c5470640fba02e3fa47c784db12c1028620d80a109b625847388f9116a222f46fb8f93004e26cc27f40a1a0323e343708c0b233a38343c780271366081a03fc0f703ce049c03f86950bde0afc050800327b606f470b8c1481430afc34a884503720a0400080270c761c2438e840527a2119a03fd02d1d361a6431d807f01422334444407fa03a3a6c03f8a69111101fe31d8e9b00fe108c28c80fb119640aa03fd023204e19cc31d8e9b1fde3e546ba821f0266081410e902b11f60dac09f89ff175a4d7c33f825d118a27ec20c8a1f13ea01fc709421d95f60c7c1258533080e4c04709412781ee079c37c81270d2a1ff42f782bf0372000c05081bf037a173431c822703821b5c10e90171fd23e3c79281f9224a24da10ec21d026a25440fe421d9fce40647c6867303f217fc40987a083730afc34a89e317a20a02093c6f91f2a40747f78e9b0a820be409390270c72050402783151c25049e3be916f0eee12948ba91771ae903de0f380bd011603dc1f281b9204a407c58f8cb881ef022c05e80510d2a1ff42f78845057e0c0c0138b5f096e278c28e82eb053603dc1c8917707ea049a0dcd24d00a202f40f384850d1e06e42cd85310a66110410e83c107321f4c4c086670ce2017a10eccaf09b627044b88c7905e646420dcc1e700a202f4242841b09fe108c3e78ae324160c6c01583bb07b60e8c12684890b0a0cbc49d82530a6607ec10e81b9053a144c28a8be50c9e3a4a28acf27028a378a289ca79188913fe34784ff078244844a39251224a296480c84e313e619d4791822703824cba27fccaf09b626d46728676890b12140b9c05f0d02098c0b944858bae0ee48b8881309fe121462f44ff8782251c80c8b412035121665a93eb195d106e7f384db275e1f5c9108ca687cb408c74d80171aea29a418d90271c2613c465b41e789f21752053c1e70446029a11ac4a50701088e3178fe4841712ec01f41e7814e079c3178fd083cf042409241418842166c2d9856f0d9e0e42092c62b0c5e3fc2053d28b0282029c801900f024a3f940f38ff5077a0ab44a390130d2a37aa0f3c22f161a403c24681e7131605a449b9015224a07e20f3c22f03ce1a646f541e7961a254480a41259fca403c65683c1101a13fc3ca8e0b0fae48dc91088b32026134c11a8f20814f4a2c08480a7024a3e3c81281b31fd10496053928b021204947c4900b03663f8a092c0a72516079c09241fd9f2225ec78241e78212079c6de8cb883cf4484426912503961d246474125a516029c09281408307005c6bb4135844625ec7f54125824a013c084837b1f0a3fc465385410782193c8998f1a824b381427f8ca6814f4a2c0a08135200e273c7f48cb1017a029c707822f104e46540d1829d03060a0434a902307ca276c09240a782124094227822f014d04d609a8fe3104e46544068caa826b144c10583d7090a04d49f2870f22722134269829d039625b463c4135845e079c0288135195218e41e0880d11ce14543ca84410fae100443788b308363c740fe8a908a27082c05e81090a2637ac34a85171c0e248c7094517889e382460590008a2b0f044cd45139fc22554702420b84160b0405e81090a2632e46f586950d1e32dc65a84db0e71144e11780510782203430088e70f2a11043eb8531246e4884459902709a608d479342c1994e00447454235858225b2105c051041608bc11a8c450782180447393871c2108d6117844f11ce16446598ac30ba9) (q (ReplayFast.packedGroup 6 0x225428a82270bf6398a199c01d00510b9e329818386660b9c48e82e7030617dc7f1418386360b9c1c081830f6a29cc81943a99b62303485a418387020c6c1738aff0aea05840c18edf1daa2f9c730418395fe0ea429e818324ba0ede0088cfa830711447a58c0d03050ea68728f59257612b48558c0d0032369a1c0c2e70aea0d5e00e8ee085cf0b9c199c02710890b9e19986c506360b9c19987b500fe24543b88207888e081a199c2e706360ccc03f87b509de23e41f889de86670c6c173807f026e0ccc3da83498a7e2652199cb0d0e56237c06a431d87824942189d0fd27ca4302173c04d004e0b06006837716b908d61bd841883e3431440f41ed9f9e371c8528efd221204cc0ff854111c5060e00c8d4e82d313748b289770fee1c620a9c5eb17ad0396072861a81ef007476f40cd8b9e1bac1e9860481970ef41df8cfe8133190c32e4059a6624b9201ac2e703da103413380e2805300a4019857480532d7407b80cd00b215d401a847300523f648068153013100a61608575006a03dc014805908e64a2c06581530baa2cc40c181690b3a32c20c1c44d045e1a6424d872f0ea214cc29f80850f6a051c1858b2c82a70f342808a2d16fa28a2065c0cd062500d616082fb030603dc01480cd0aea0c4c945822f03e2054c59885c10ff2137c1c082ab0f6a117401a80cb18bd07c611783cd02a6170411a89a883070bec16080f70052033402c86990aea0c4c94580b9019e060c59887b50936454402e40298aea07c407b805908e600a434c831d251617544d9816924990c762f680eb079a2754280819f14521bb4365831d04f907c617d833301ee15d40f885e906923a2c7e88fe91fde329c78d81cb04b50d262ba81f10bd201641a484350ba90d260f885750bd200a41bc92b90baa1ed44d980f7019a01641a4853f0b3a1652165c5c50b9e141c5c441f1866615d401480f7019a016434c8b450b3e0b2c0f883571fa23fa47f783a9194d0d5e066857506f2016407b802906661a645a282cb25721ed40f8859f02a64a2c2ea804706ae0d22199c3330ae90d262cb8cac866700a405c84d881ef033402c8575069203dc17d83490d3217c45a2843f005e07c41db87b50b3e0ccc189853f1662052440243b7805e02f423f434996ae190207bc0f71fce033480680590aea17c434c8b45203200bc080901c81ef016434c85750be22d1401780cd07921ed4320815305820c4c29f8a8f01ee1652199d13b1fc90b2e07583cd13aa18142918b3483e33c847948f1b151e3c9a066c0590212033491e857500b218ec0dcc699066503362ba80590116084c084855f1109016617d82c116ba0b2c0f8805906920edc1ef87b5128606e417c858f019a373a1dbc1f100b20b2c1a481b9076e14dc73843b7837215d40f8805905960d24092807f019a005c00883b707da000c2ae8cac87db1a5457a43b7876e250c34043b782a60b1c338802d149214dc6ab40cd9bee150406643499fbe3e0c9618e0285970b040f88059024a4a2c16582c7017a054c34a8af516610b2e2ba81838b8220ac2ea405983e204942ba834900b20b041ef89430f6a060c2d882f9036615bc2c8418387be250c3da8029030606e428a82cb0bda27f48ce874925150b2e3da83b70b5d060e0c182f9112e0b2a1dbc6031d350b2e7448f190172276c38184851acd060e74e8f2b0172276c0c14059869207c409282c10aea01fc1db82cb00b200a42ae42cb819e0fb434f85ed059603ac2508fd703661ed2250c02909411a7e2d782c702a516be7ee8f830aa7150428a43b78aea0edc2a985b10ce216c405c8fed0b5e06cc34f45af8a8216ba34fce7125423e1a2a9cfdf0ade2a647c144a188b2013c5248552876f15d41f684a10ce202e41db4681912e1ed2338cf050a6f150444b44a1a15a3e0a1f6c0291d3a40545248182869315d4166c0291a550b1e26f879283e304942ba82cd0d0219c401780bd108a145c1638ff11c0a3fbc78d844d09be07c2163c0bd005e21140a980bd0a2e00bc2f883ed09be0b1c25091c505e60a7413c857f069214da163ce9d08fe0b1a1f6cde31e5608cc1f64681859a04942ba83c90ce31ed401781168a2b0be49d643c98ca615d2166c515059a157c70590151fca1ed44a192b2859b15d405e82cd00b200bc8aa83c8859b02f42ba802f0599145e2f882bd0bf614dc3ce834904f114562ba86530ce20ab428a90151fca1ed44a1898b1fea0be432093ad2025145605c802f0be22a0422c868126ba14542d680450a2d1a062f88a8109aa441228ac5f11502134c22c82ad005e4d742d680450a2a4002022c45914920112338c02f108a19a480a8fe520261ed44a182f9112a4eb411385fb1e41194e0178d2a8c9f18dc34c820906164a92301c53d019b0be43a487a90eee45c406681148b2316449bf4601817a0b3218ac0bb0629171e5b3863b1b7e10f22dcc42106e500d62ea801116624a2c4158721089a08cc2e080350c0516ce3a08390849300bc2f8824904ce48a22cfc6230c5e3faa2cec011251605a474a4597a01e36f47eb455f80fe157a2cac7ef196516463fa85450e050b1e00f900081df0b1c077458d8fee2bc22bac07f148115be74484ad1fa5157e2ae802f148115765ae85d514922902147c363051d14c62a189948a5f10b444343ab89e60eac42542b18ab6) (ReplayFast.packedGroup 6 0x5ae01388450d323d647b08a9d003245c46a78351181a0c2c7a58a4d0f69048600c81c481d7028c2ba85f7014618bc01388450aea035418d80eb0bae06248b887b5003207140908919106a137c0b583a8838b033c01080131495062606a80a3004e211418d9163024215d4317881f0b7a009c42280f709be2162090cf591ec604847af40eb8636028c317802701aa15d40a988fb01d61ed42eb818922e2438487786791db503ae06a802708b2178495c40a383fa02f405c8575014607140ef87b507e203aa0efc0fb0e51071605181fd017a02e42ba81c50f6a026c075c2ad01d6175c8b8915103da0ccc79e41c581aa18ec15680070762198c4c7816881d7198c5c19070814707f42ba80a301aa002c0d782ad017a02e40e287b503be18bc10380eb1ea9081e464857283bf02f43da800b043a06bc05c81df090a0c4a0efc62f24ad071615680fb0c7e18dc003871b279103ae317832d23b9029e1808acc8147028c0fe82ad017a15d406a80a701d61ed404d81c5002619b431f41c58172009c0ef81c5057e06fc1138ab503da28e47b441df8bde07160f68a391ed903ae00580070c7608b407581690819029e05e80b909b6029c3da809b136a175c252917108ba175c8b891210fc60ee45cb81ed07220ccc2038f6708a23da2053c4db0172001c06a863b1c2e029c3178169136a12c426d89b5103e175c252912922e226a424b83bb05f5029e31d82ad000e029c4c781690389029e35d8007049a029c97f89a8814703540fe85eb1c2e026c05e87b50d32054c1568575004e081c051834909aa0afc0de81bf0382077c11382830f120a2476680110cd90a2615f85eb01720334254893916960a24282434986920e9a051c0bd0f6a10a4051858b040217ac70b83ed044e1eec3d4915122e2004c1998d0487db17ac70b869914fe06ec13683a70d161adc30a84a50c260e32103c0d50bd6385c04d80bd0f6a02e426d85d722e2004c41a82ad19c634044bd8c8283bf1a640d281df183209ea0fec57507da07f4013884511f107f61f680d503fa15d4103831b00420064009847308fe303463e8c1f1b1911fe316907088e7136c8b2847310c221643da447389b618dc22c85d70fae45c441a908f2442334a103c3ed01aa07f401a857506360fc42eb9171040d07f6013884507da035418d809b08e642542eb8b8322a23d1c02d81fc88e703542ba83ed0636026c26d85d722ca45c44308021003221643da883520e230346c6420789b6458c3da883523ba081c84943ed804e21142ba80d507da0c6c239847f090b18d4909447f804e211431b845908e611fc24287b50627175c3eb915122e2126c26e88b326ce294c1dd84a513520c4a24dc05b1ed9121601388450c9d11fe0138845087e177400c80132266011c61e44738c5e459443085d722e2136c4a391dd077612944d488590f6a117641a8572806b18dc22c8027108a472434c88fb00122dfc359826f006a0d621f6c027108a15d406a831b013611cc010801908ba062610088450d32209c1f6878b233a0bcc0fa91c72612089c1418189038206ec2ec92a488e700740098c1718d103ae31480ea88bb371c60690d488b3009c42286990bd6054c55d85a288a30804600441998420e42206c01d106d0fc600e862d1d6d0ec631d8dbf14450e5e03f8fe286671d6c29f921a865b129400484b083db13742eb89b50fae07b217dc3970a6611044a442a3980249e43ab423b888e04320b5d0f121da08040b54207895e3ada0fcc0131a0104de0f7889c8263188c3178ebc8223188c66c40eb8c5e429206ac0eb01aa4a6c17d40eb81aa115406a86c501aa0b9c0758137017a1ed43b892b5003a081c53540eb81aa1b1409b80d504ee0b9c3b880eb124a1dfa075c13701aa02f459f82e681ab2d7409b813101d60354014811111fd035609b813101aa03ae2f880eb004e11645408045262a160c290888a826304dc156823b0d8204dc098823b004e0ab405e8f8b017215d43da82a30bde0afc0df82270c1a0cb426e89a70fea44940fc8b26865b0ab444a86628547060c1568333139a0cb44d387f3225215cc95b858a847708ec088813111fe15d211dc1370262035606a80bd030628e43da40d581aa40520f6c4a51d0e26a2098c1370aea0ab409883b1054620c405e80b90c5607b42a0823b10de11044e089ee84770ab411d8a630cc508ee15682f907da274a0f6c2ad13cd04c609b823b0c5607b42068dbf084645dc90585d90bbe0fc425284190a824dfc3fa82f5224a04c47e492bb211110663d28bba881b07b41c0c90f0ae907b609b8277047618ac01381ed1b7e45dc90585d90bbe0eec1f883808263001c17c878f026204521c0c4a514322a648ee8e5883db18ac2ba8a23017a0e042a082f916920fb40f685ef057e06fc1138894870302f41c0897b0032358a1c0c0b9017a00646a4423b8aea0d5c09b823b07010fc601393db057e17340de82ef265908ee90583bb22ee129405c8a1904750e0609b827710fe15d405c83f112f60e046aa43f1803237221f6c20112810f260c6878e87630ab43064381802e24fa199d0b721862a4c86d432d9e9a20fc7aa42e780fe40120c1c62d076104de0c1813706663a4c1c98019065904de0c185f1004e19a417387b5066604dc9258eb6826f009c42285f1026e44ec7758eed0a82))) (q (ReplayFast.packedGroup 6 0x1124060869b0a2504862eb84e3116103763188be2814314f457d407d805201f4598408186de124203ec1210102028406e807d0246134c09c407d81ba020405087c100fa04840a482bf096e07220a4c1490d36030410f8c0b1edd0526060803304590376040812100fa02843e0818901ba060c09184d3039e0522091c2bd081207a409187e6831315943dc81e91732134ca0887d7054d0286090808101420afc0e4840909a60bcc19a81f881bb01f42b440a1810221c403e812103f206243da80dd098a0084050801d05b90376090818903f2020403e80dd00421a6c060801d056a0b7628c8e62831307e4040807d0242379443884c5004206246058f1683130624050c0a11ead0626317869b09f201040c48734814b18ec05241f9810201f443881f8856b087c7a641f9818207e42b442a7a75e3d2203ec08100fa0724269869102420afc18c840880fb048415384e300f90a9e3488139024108b6028856503d213ec26988c7063204ba0e4c2bf044905264db9096808318e4210839100822b544f44121804202040a482a7045a04849c981c8854f05240e4808100260a9c0198cd0854f133c090414981021f0443881c902920a9c11980130c5e0cbc01982bd19010a9e060803303f23cea0a4c7c10f6a03048e48149054e18bc9df82bf08120bcc2269010854f00cc150ccd10513004475a41c980420722129c033119e3cea0fcc2bd0fce0ad423e905883930204060803303f2072412990ab05d64392129c08100662f2427c890e845b0304019906f05d642220e4c08103f21aec0e441f9818200cc6f287590b4a1a1c48c41f398a200446ed4081804202020f3c2f303e505e62ed828105e639a2040c08111c9055e1e18da0810718bc315907c8103020448b8b3102ae020c47f87fd0511020e0ab808307ca05ca041c1570726020c6fd82bf0ffa1a5400981f903ce08b4608834f02f2173490580030c2a0a044f191ad0ffd08b63fe81f9089e08cc4bb81f1190e19cc64441e7802600640f38c3883f3337c6098c7c82af004c00e815683ab33745f98cd282af318c63984db0271037e5c68e4681bb18bc119844f23260bcc15082530669020e1bb86210459020600e80811d8a007476b801d1bae007448780dd1d6a3b54119844d153a2abc4a687510a7e092c2038083231e1ed206ec013121e31346688ac303f1020604082a7253600bc06e80df067a175c00e857309ce3b4a06fc601003a1ca44f381571da503762f88e17067a00bc1bc801d1d8e44ec3da80bd082502065988917005e034c1b685f10026007400c838301020a7406e802f01a60db412480df03060b740ea8c8d17de320a16ecd0517de346a0eac02f0be2137c2eb846b09ce44ec61f87b51dc6455206fca490c02017c61f8c25187a309c1a48a7081bb1a645a280190026034c1c7809b003a318c06f80dd2242320c3078c8881bf341468986a31a2d037626f9165136a449c8d287f701be037424b814905ba15e43da81d5017a455436c8c36871f022c524884f186e309461e8c270eca30ea1a7c2bf27b629fc1a78240870702e428b436d805e190405e884486af11242454355a3962e4a1a8c3511b2618946cc43518c6618a46e443498c46240a19ec62f08fd0cb6316908d0c5243e2189c62720e218a485e42fb871e16ac49342e787be18d419e42898026007448b8c1f18b5093622481cf06aa450a10fc81106aa265209cc44f0271081e5bd87ab25d508062ec88cc83ff0f040e6867483fb108c2b28841251229442c2417982f224e48bb83d108661d020fcc1e719ed07d60e08d2683cf08041254081805e17c4040857e83bf001c908842308c6100a0e2c5f1000e18ec1f7870108ae24ac4998bbe837336bc0078cf8835f17ac2c4418983fe08046a8416b802230ca090c03306ad035e2cc8a3e81ab0044779403581aa035c31b81b90069035e5ae803501ae115208bc0a91131035e01a81e7033e001c06a80290be21c4404d8027087e02f43ef87b5088a24a408b82270492026c2f880d71d6e423c6698f3d212203d40e686730e6206944be40d7a23a07d410081f8814f3b5c051c01119e500d601a891705cd00d606a8575014600d400582ad014e06bc10e80d7152e3f24837908909be09dc83f80f7a47e2a7206bc2ad017a035c3bd8edf216a18bc13b90e50a7e2bec879853b086a0dcc1798db1080e467a06bc0bd01ae137c07b82770f6a18bc09085d722e220d486f8ed5142a438a090c62f24a6002207bc2ad1d8a42bc3178a1512e64aea06bc2ad01722eec7a5862f279209dc8a8917106660e0a053c0a30aea17dc01a80bd0016028c2ba80d50d32009c06b85ef057e08b405381bd037e09ec0e0822705061e2438940d78aea028c06b80f681d714fc3f740d7814618bc01a82ad017a02e42ba80d5004e1aec28481210bae45c454d84df25e2125c252853301ae1ed4075883521c242ac100841881af001c31d930127a2101c33f816b01ae42c4100831e81af36fc10f89b115a2004c06b416b9db242bc6df80171b550486051862f006a0ab405e857501aa17ac70b87b50d82175c8a8917100260ccc67840eba1d62a3c86f4035814615d407585f701aa00d431b8027108a0c6c090816b0312006401083a8831318bc26f85d7103e45c42de849710b21ed429f801921c6369c6dd8c0d06d9) (q (ReplayFast.packedGroup 6 0x107425a807108020f649b286fa81cf2c2c14882b1068203040338059032e031459b869b080a032c2ab80b30b9e2b1422c806b8aae012c019808701821f3c565819101ce01ac1908aa681cf012c25a92bd0802176430d40c581821f3c5658033273e0314073812307c206ac14881170061048e186829108b5039e02580c10d360d8415d831700b20a0411284e9083a2b3425a8400818b0304565869b16160a4415882bb27fe0a0203ac0c10d360aec254406780ce1f0414f80c100ce301c11582b1032e01d41458095042e18dc8f882670cb501d6060837d018a1a6c1898075226a047a03ac0c5006605fc0628b370182019c603822b0626016434d80e7019615342ac80b30b9e10e40918047022e01d414681fb0e9602a614e80a882470f14091864c81cf031418980c100ce301c11582b1273e045c07384d303d20f14299830285632c2c1468b328457019c183834b081102a6117822a80cf02a45858291051a2ccc0548b0b05221a6c060806705760a04182837d159a1ec212cc29f02fd06d66748ceb104233ba02ccffd00b1019e9aa8b0b051a03040628b37032e019c1f6888302f60ae427a84eb020e03a4000839d042e1c9c40b406786fa031459b80472266019c0bd417f8d923b120bdc0cb00662ff44414067808e4d5434d8415060a139c204829d068e060c03340cba5ca1e140b040678d36030459b80c5008e0df489980b30b9e00cc4b281c10322019c4c140b380664f52054c0b3008e031459b803316160a4414683bd019619241ba819101522cf412c813d02fe05ec7d181190562024a0bfc13d008e01cc0da843925ca11e408c809281970ef4585828d0166011c01980c1018a1a6c0cb836526aa105418281eb081204bc0c8828b053a0d1c299806722ae024c22080cb0bae45440bf90df0f8e33c2065c5d7104e1f5c8a8839902fe032c21443bd96160a3414880b3008e0df489980330182031459b869b032e220c08b836503d6064414581fb22ae0f8c97283bd17f90f8e8ab80c10d361e1435383bd02c1045e0238649022e0dd21ced15701821a6c08fcaf50c99039e060869b00660e743ec8a050c9902ce01980c1018a2cdc34d819716160a44059828b042e07048f8826704ca060c07392e5081e168433084fb0e4e1edc275803081cf140433087ad086e201c0f4811f09dd02ce585828d052200cc06080c5166e1a6c0cb915701ce0d941f691f1110606440fd850525ca3ff42d085710b92172c979810701660f8a282c19707da220c1b2915701821a6c01987830f0a4f8c99888070a3e02cc97983e380e20004400850b077b0aec1f18280873b0e6c1ce8287077a4884625844d19c5039e585828d05222cdc060869b00660dd4324819104ca06d4972840f0b4213ec3db87ad0062047c073840889f715c47fe84fa836b1e0c28087ad0c2e06d2280c0c10d36220c998880709f74bcc03b40c589aa031401fcb0b051a0a4434d80c10fd612ec599852f060e23c401f40c5832e2c2c27d836523e206440fd80c489f72c2c146864908b20642279ce5516b6394a277cb91081112de01987b7127600c451f84f515510fb601987b7060a12dc018406d96160a34148869b01821fac25d9289008e01b41ba86490152064444c893b04b228fc55488c70b52024a036c25516160a4434d80c10fd612ec019837d06ca47c40c8806d26620fb451f863d0bca17cc18bc2bb09e60892036d355008e1a6c06087eb0976105418284e700ce01b43ee8a3f062e024a273d35501820c142ad81b089b34d5425d82b926a213d451f83d11095135612a883d0405133e3c086aa899318f40c444c58e1a202457844b785721022254c305050112866e080171ded11ae10284110a7104fe223813f253a374c51c846a893728344c6449781060ab484f441388263ce2245ce79002e3572242cdd705a63b6a0b3c3b11dd90386334804506ee25640b380e127022a8223fd1f10321119e008800f1a7910f613b846685f710f417d833088cf108456f839109962b042e5858708ce2e3a23ec53d14c911ae2358e5c811f0f34047406380c61ac2239c6390842174a235c9591ce90c562b18314887710ec2644463986a005c635445d9d72004466a445b86d60c9c4f044598382213222bc37d0d261ec213fcac904fd115600a8c308853465485d928f19c50bde17b803e810f10a420b87cf10de021c2be445184be08841b482fd03d511261d787d722a22f1a0e3c62d038d11163248190883f4eec3398813083d10d61dd81448867190c0c8442990de15f49b18056883f17fc20cc6d70d65104e1568f3e881b012c1f844039b16003c66842a9a33a465415443f18c76256a1f6c047085a28821f4c41123f90f96321896e828709f40a1827e878707b479e43b1875e111c3eb915115560fa21d4d29d1c510e9e6cc800f19bd0e3e29e8bc0870734a40078c5286db2e4413c422d8b5a08b21abc99115e620a40e0834f8326064414181fb021503362f380cc86930fbc250433d806628b2197c5f10e610c660198b34808b000c02242cb80660b2a0b0c03309f502de05b816085cf18dc32c42d985ce0b62175c42311550b7601993dc83bf36fc0ef42b5806a3f62153c4bf083d02be057807c806b00d403e422d88b62a520fcc421243e05ca0e4c63106ad062634a93b4829318c412641238c6a) (ReplayFast.packedGroup 6 0xe4201ed34926960e42018c69b007a00c4056805901821a6c185819d0ace4b7c46e934900d5016601880c10d3601643f584bf00ea1594028846d03d20e3406dc51b07fd01d602c8b37023600c40aa80750d3602b401e80c10fd64d240c18b0b051a0a0c25f84a527c603b406d832902ae2d6c580407596160a3434d80c10fd612fc03a8643045210ac1d1896282ab046c02c8b0b05061a6c06087eb094a2cdc0aa9093212e043c848406d80da36520aac15502af3afc0088cda82ab2c142628ac68237060c10140db87ca281c18280db155103b6585828d0d3603043f584bf02362aa4215822901da190a08dc37d12b22c2c146869b01821fac25d84bf093213d406883f7060a10ac321822881db4d5415c80ec81b7030434d803301b62374035c04d01a1014e035801700a501ae0358d42818b10441dc9121229a2e5c8928608815b0a4417f406d9b32043c6c94031807a00c459b8033037200f402c80c505f600c458582830d3603043f584a50066055403680ad02ae005c75a8ed50c6a046a0abcd8b1b4e18d406b4155807a00c4019813d1d6a34e40ac8eda827b005c0088c30818b00c401e8033091600c401e80c482373b645ad8ede81af36ac5ad8db0818b00cc06280171d6a06cc77040c59b1606cc6d94031807a00c406b803d00b2031417d8031161a030422440d79ab6005c73a40c58062016458582830d3603043f584a5166e00f408d80fd01ae0314091c0c10d3637aa08dc03101821a6c10f8b0c81af3a0c00b8d64818b3ec40878faa80a7003c638403180b200c434d8033032e014c5a2806d0be602b6585828d05221a6c06087eb097612fc2bd83750c860d9c8c0842b05ed01b6585828d0522030423783e480a700f402c803105f6014c03680771d6d01b6060803d00a601b417d80ad02b21092056c03d00a601da036c2fb1a6a112469d4053802e00f417d805300da3632029c03d05f60304224816a80632cdc01e80530196014c34d8059166e00c407e803d015a3afc6a180c51df502b60298b37007a02b2029c69b00b200c407e803d00a6046c7618d471dfe08145858291007a030434d8bc301ae257a08dc03d007103f61be863900be23042f283670c0e4d02029c69b00b203043f584a516160a0c08780531d7a2c2c148803d01821a6c3a487a3222635845fd80d783820a740c88a8d0501014e34d80c10fd612945858283007a005c1a8805280632cdc01e8031019600f402c8b3700620ecc16c80fd0236035c75f411b80b200f40188b370766005c1d88d9481fb2cdc07e80171d7e130477d40fd8a8600f459b8d951b8a0be489086472299035e8908893224a101c3c781fb0451031617c8a12806300c402c803d018a035c00b81671d85035e6e18c3f1b722bac6cc40c5818a14c40d98eb6818b00c401e805916160a34141869b01821fac252801711e6035c204829d02d60dfc0c28543002e209c1dc88932286465406288150886068c12391d30d59035e0cb80a906ca07ac0c881fb104e03168ce80110f1e30b2029c0170772004440a934d187100c601e8059166e065c0188053018a032e78080171b9503160568ebf1a863bec2608ee8815b005c035c0111875014e01e8059032e00c403580391dda3b0c1d880588073005c5848c3e80632c2c14682910d3603043f584bb097e00cc50383e507ee0d949aa80b5015a00c420483470572024c01c4031806609ac08d809300a62c4c01884f526a102b63f584bf0bf221aa03bc3b100e316ec631406d80220ec4616406b9396016458582830d3603043f584a50bae0ee48a888150d5a1c340308d0100223b9a033c157185d016601e8b2a807300c401c403f844211fa01ec197007a01ac585828d05221a6c06087eb09764a2401f83ed06ea19240c88265096d00fe3e08b0b051a0a440fe806d166614bc27380d6807b01ac585829100b20a34141869b01821fac25d84f92512019c59b8255007a033c4ed80c5007e01c450083750c9210b40568076807f1a6c06087eb094a00cc41e803f210e094c5ad9082818b2c2c14682910d3603043f584d9166500fe41e87eb094a031400880fc807b032c01980c100d62c2c141869b0fd6129427c8067166e00f401f811f0512004475d8ec1157a397208fccdb19ba335c2968b5a807b20f407e8289107a03f40088ec11cba0aac271803c81fb336c66f8cd901fa0ee2065c06700660a84035811f04aa019c0cb80ca823f2c2c14682910d3603043f584bb251215ec1ba86490322218c21688af12c5032e34d80c109f220f406580c50022334c94e8c48819713e4264806c818b3adc1268dd280e3030434d82b9060e0a02035c46100cf2cdc060869b00ce1f3c02584f900d615947d18b0b084e04f4146833b082a1922035c06709f20304035869b0c5e047a035c06b032e019c0628033010e2cdc03840a9861a0da409140718182101456580cb00e218bc204829d015207bc0aa40a981521022065c0c1080a2b2c1798071819614cc019829f032e21340da89eb03963b2c857835f219d01ae03380c10d3601ac17587ea80d72c2c14882b100b2065c03380c501821f3c0198b370d3601c4204829d05720d1c01880cb0aae02cc2e78ac500d60704073c62f12c901c6585829105620d9402c819700ce031402580c10f9e2cdc019833f01ce00c410d84f509d6))))) (q (q (q (ReplayFast.packedGroup 6 0x28e4632403f805a14b401e803f0406334a01fc8270bae45c41548cdb0cf2324a016c03904120a74016913918c500b601e803904120a740169139053a14b4146828319b612bc4b2811f03820aec222402d807a00b401f801106aa02a4595403f80da14b4016803d007e324c631853f037100fe03582a9002e1fec61d8679184d00b601c802d00da082414e809b00221f1c772402d807200c40cb803f005a2caa01fc03f00222cac00780771a7100fe5b8803f00d731bc636846b184500fe5958017076230c201ec031065a00f41018170807b00c41018cd4805b0c2c10480bd06f20a34148869900b200f40358913007e0d9416492a5005a176419e84651486027c1e5855501a101ae1bc85ed170a1f6c185829100b200f4382806a8237119c23140e184ee3192054c011001e055c69d4071a1c612bc76a406d98d2005c619403ba7c6041c2958390807300e414a803b00e200c403680950936028607d802280db00e414a882d0d1e00ec0388031032e01b43e793a901720704359822105de0b8c17e822b0c2a482c20980a1055a3ae466a909d06be4202050d0731d66333c12d907a80db00e40cb82950d1e064c08d8195015211440f1854725ba0d84152403980761184018803b007201c4534804b0846174c1238585088245dc90587410b96149c9dc83bb094a21fc0a880a325d612d44d9889121162a6454b4039806200ec0388039093601160fc80e0807300ec24d8031007601b403880391d7e3b0c75a8ebd06ae01146e94039825a028401c412d80760562050c15100da21fc01d8197095e04b457d810f134602842a0828322e202f454b8f0b033e4bc47d7412d825a364a050c10f0506079a036c03b0142056403680171b3101b601d887f0142175c8b8815103da12bc9bf8f0b00d9028643f8151007601c41bd8ebf1d863af41ab81ed1ba6072472e406d81420a0c00b806c81430e4c0c9811b0ada070413c829d01420e1a043c417010e15f414582170c723fb40ba4151807605fa070c47302a205ca050c0a1144a100a050c0171b2d00ee0cb803b0d1e20b414a8023275202e435982ef0442028411582e2814301c401d868f052a06740ca86b327520bbc12f80a100460ab405c819703d6068c30a920b01c23b4a0d1c2ef032a097c156819703d60bf430a920b002227bc1638cec807701c40ce822d006200ec24b820280770a7c038803b033a3fb41168083036505d60bb926e807701c4050819d045a08bc0ba80bd055a3b145378e771da600ec6324175853e067403880a1045e18bc116804b06f605d476292e91baa44d472f81a30bbe05a2117c29f045a18bc3228087002233ac670822f095e22f426e91dd050631fc16a8cec84ef33ac67093eb19d908be675827719d108b602584230062174c1238585088218bc11784690cdd038614a8023173606541568ec514de07ec73b83c912d101161bd80e10cd2244c1a4822d008909de257810e833f06540c9856d04be4b740cf836903d506760ce8b1884a7319c0078d3883cf064c0e0811b06d9068e40f8827222646740d189ad053a07ec0f38280848f0fd42c3821b8b660e320d9d2e90c99028603880a1043606ca115c5e905fa185418c42218a524f1a10dc03127520a5434786b305de065c171861524161ae20e4c04f2265028603881b3014200c435c80a3809645dc1f788390402108c905874115021f32050c1b300e200c40438a3b014200c48bb920b0e820eec2c38585088200c405188911dad028e0188891014506ce01884a1033b18cc101415180a218e42108a0704ee0e4456086cd02a101c68f581c914c2072403881b3033901c68f58071006221440ce821b0dc63b0a10dc01f039300c48f5807120e641f483881c90d1e0a5424d928300464ea45cd90770cc607047d2878d20f60bf420f9074839300c483988510dc641c20d9c2ad00450676038819d0062306c038801f033b00c424740a180621ae203ac28d03c6064a038c031032e01d48f5807117360284840907f078e100c12a87ef210902860d9802280e347ac1fd80a1036a00c48f5807104aa20f40ce81c91d7e3b0c6318ebb1d7a14f43868af10f8e208451c8829053a0bcc74c828104f21a5414192c91d8107260e48abe80e306d48f58071074e0726318853d002206e657d8cda814306d48f5807515fe3ad484580a1210d06d68f5817e8367067c054c295173602a4171419d879a21e449c41839b7a3b920b5ccf100223b52054c3630b7e02a42a3407580ea095441e816b0306067401180b907864ea414a868f0d660bbc0e0802301722e6c0cb82e303660bf44ce8e990f1a3b020d9c2ef0382065c17182fd0c2a26a41c684a5080e40846498f0904b63eba0cec18302d601d412a883d033a425c75b9093212212bc45e8afb021e477426e8541050642545d4856c833b05ac0c1807504aa20f40ce813f86ee04fa0cec16b030601d412a883d06ee067489a83a90a7a072457d8e24833b060c0b5807504aa20f4008817d99b605f463e418382d605fe0188cd5006205c60088eb882d7135403ac07502cf27c400b807082b3005c6ca4157947234ba03ac3b102ae01d469d41578762055600b816a825b005c0078c6e8253005c6ec411b832a295c0c940ed8b0e15aa03ac00f18d101ae34a80bd050204b409482bb009a05c202ccac10fda) (ReplayFast.packedGroup 6 0x385c0368b2b026218842108adf071a0e4421e83a1039508b69fb821d045a10ca01eca2701820cc4995846f004600f43c2851f0c8626ec32f4215844648020fec193032a08544a2415781d20424317824281d30424009815680bf04c402f8ad501d10746252800920c9067e0cf9030820f08bc0834083802a020a079c62f03f903a6098859b08422a942db838b07a605ca054c0e901e6074417480a884a3021c59542478c5e40ea117c2e905da064a111c0110211088620682fa826304240088130842725140c8420b884212ec1c54111899a142483280c7114d04260888221005a042451a862d044507f63158ec2824b02ec25e4111824a18bc0884125841607f4109803500fa24d410581fd042600d403e822f01060084092422f8b8e0882109c213044318bc8db421384160dec0fe93f7010e087470b8221042608b60eb8643262508ae34c803f23261d4c1928944844307f410593f7010e10cc10581fd0427472406080fb1655082e316862f19a5081e34b820b093d080e268902e83fb18bc65d4091809a02420f3c29700460a5470c81e723a21e643458547057e4fca0f3c295032a008c70c868f17360a5c0f381eba7e61aca0f3c82d057e17bc2a381bf064e46b20f1c2970c8606440ca82991289077651a815083ab09d4514868306de21e4379417d82fa331a0e5c4cb27f6161c1fe41c99afa005c75141b99af2005c74f41b598f6256464841b3998a003c6c041ab83560954615801718c106ae12a80110cf5068e0078d7c833f00b451a8fe280af419402b904720923a8481e90412086068c9f58fd30fe20a145d94057a216176c0cf905120ae41540d580c703661fc41dc84950a6640c4314863520a6015c82641b3855a2054010920f1faa0a0c0d9419f803e067c75441b38bb609fc18741ab8db20ab448586df053a0a0c13e41a3805a411c8248ea1207a410482193eb09b61fcc8949221197906860ca8193060e18420cfc6651d5d06762068b1a8333004463d41978ac61a5c01984a30662147c2d5850a831f005481741898b6e26820c1c5ed06f21e7a0bfcd7f001e330a0bec00f1b0505d61dd927a82e3061400e899882cb1c5c1094159946a055e016802882a300b403f413f804a278c14080f312da059418641358bce04d2096c04f0a1a152c45c411f8c720662086ca35005a15d2051c283014501ce02584232416094403940e78096108c8bb920b03020fbc26388690c962f3c10340e1868a4f3a066c689019a0b8a068c01b1b4d033637486b28157003c63640a985da063a051c4a5021d028605f856508da127204dc0330145016e06683cd127100e68bb84bb03fa0a9c21184530b0a2a940558ada8063319c00a8ec4805b00c401c802d00b601b614a806d01422a2c003802280db1a6414a86b3223214ec183819305de1e6202dc02d00b6021c04d405b80da11840da802d01360254146829100da00e431b80e101520f9406883eb0c5e016a068c69901a102a607081b5005a026c04a828d0522085c145806d00721a640cb91f106ca099c132811723022264203800701520faa070c02d01360a2c0e0803904120a7407340d18f62002c03b40a98c6a13f4326875b22a223b204dcb2b00db47ac016806b84aa059a01ec28d0b7e09f2016c03d08c200e4016806b007b00f4101898f003e04c2035c40d02cd00f601e8131040500f60168039081a00f4101405d832a064c171836925b900f60088017185a18a461c402d80da11840cb8039005a0174036803101520a5488c882d0d32034c0ca8193004601d40e0806b017219241838547053a06843ca87d722e2026c01e9095092641fa04dd08d213a420495b8a2e80bb01b423080d1005a01b402e809b00ea047c07090951d6e424c3e5907e81c30a8404d81d5002204fa068c02d00da017404d80311d72423484c909d2242175c3f187d7003e41cc03a811f21024a7495b84471c3e3cfc517810d13b6363a02ec031005a01b401c809b08c2062402e87070355017623080cd12720f3422e807501a216ec201817d18c5016e1548b2b09fa0ebc3fd87e90a7e017402d864d008e03842f492af13b9038614f80e100223b1208fc5e9243e09d404f8ad681a3034415d8b330c923502068c69901a20c0419b40d18e3e2cca054c29505f9027e0f0819104c6039203bc3070576471a016c02d00720a5434c819727520b8c17786b2807b00f40088e751d821e344ce403d99ba324c3c68c7c805b01b401e8039005a2adc018809b08ba207c40d80a900ee42548489093211e027c66940a998c63afc75e8ebb1d82027e0e58673022501b604d820280d74b7452b8361054a09ea01ec02d05aa01b404d803d00d63adc8489093211e3cf445e84dd20fe06542b6819303f607740e08872807b01ac01c802d156e01b404d8031013e00f473a409f80d600e40168ab700da01de04d8011037214fc649406b807200b404d8699032e06540c982e303f60704159827b05e601aa036c02d00620cb401c8699032e0654171819303f60acc0e0827b05e61174035c1f70f46444c6b0403f860e0ae4429403d8bae45c451c885124e100b6016803f007a060c75b403d807e0d54035803d040639d451c846080d700b401c8209053a00fc1aa8965103e072c8898bfb1d7500fe008802d807a14b4016803f18d231bc6388c5d10be)) (q (ReplayFast.packedGroup 6 0x7b601e86fc83d700f433341e3807a07da0afcead002233220a5c69b008104c601e81ec824300f441340f5845e2de2079c695057603ca051c03d2575023e34d8b0b01461faa02dc08f00b501ee1bc837b01ea227c446807b1135044601e8966819f00a401080ce81eb113c226904c819f08fc1bc837b048a311c1bb903f02be113444f408386fa0ddc1bc811080c700f41c24045868e03ca021c0631c72011403e8043013e020c9818120813f4fdc2f78695057e500c0c9827b0006261c0ca408380c638e402284dd008601f49fb80830d1e018404f40af80c21a3c9fb81ea813f00f42eb89b50fae12941cd86b50eba4fcc142408389ba01f4981803d02ae175c4da8dbb0fae12941cd83bb13520a12021c04500c638e403e93f7052a0a440ab8043056e0afc1ba81310bd6027a021c03d00fa0a5402280cf11c2018c71c814b00060424284808318a2376c726812101ea175c27180af03b622ec4bc87d700860e6a084c2910d2a042414040838106055a0d3c5cf0de64c720a5c07d052a055c02280631c7246640878131810604866288e4701f23932087c5ef035206fa07cc03d0241020e01e91650fee28740f683111ba9011601e80631c72011403e80f9056e020c01587fd017246640e581570262207c7248e4d18a2391c40d83c11681020e07c82b700fa37bc621810f010617bc41687870a8d03e603e93f701f2052c3fe8def1886020c14a87990a8d020e01e87fd00fa020c6e686950bde055c45e81a9002a134c3ff8de90daa11d43aa414b81f2018c71c807d021e00ac05c91990396055c0f98131807a45943fb866b007a136c9f58c41063a3772087c03d00c638e403e8def188637d426d810f0326076c58f8df0821f00f408740f9807a018c71c807d057e0af46f78df509b603e4087c29502ae22f46e640f9807a0afc15e829d00fa064c0ed88d70d1e16d2031c07d14ce018c0ab864d007a01f4017834d0faa034c1dd81c104fe19aa031ca6727ee1a3c14a80610d664bf48da84b280c33864011404581f20114030825e808b01140ab806300f903e6022815700fa078c078c79d01c30adc2a340dfa2fe280c15b876880c30e4c022815700fa0a5c06f85ef046a043c07080f11c9e31447238e410782111c1cc87d30fc601845cd8dfc81e3037c022815700fa03e42f7823504aa0a5c08780f081f301f40228157052e037c07c810f83b6052c16281a681f301140ab80df0bde08d414f8e351c36312c7168223088e465c1c740df80fa037c12a864c81bf037c15189a5084203e44ec40df821e046c01e8c1713b1011602f807d049209540228173021e01f4124813107260384022825501be0e0c5ce8b8d18b1011603e869d02620e4c070824904aa020c022810f023600f460b827481e3043c07880df81be3142078c03d176a03c2124c13100fa2694043821726760a7c6258e2d171a38c2098c07d053204c404389a482631a7414c825f0262092403e827d0faa0a9404a89a4826301f405882bf02610a9607f866084fb00bc2f8827d266e16a42e193588533097c03e802f0e2a09541c1803d00fa0a64017871502e61f540e0834d077600cc52e8a671caa39345da8e44854726bc628429986f217c45ed4131805e17c403e81db0162489c49e834702610a2601e91e502250a1e99f85bf06e90a161118c4a84ff2974594427d989e4c520fac34d03ea1f5213bc03d103d0386070825f80fa097c71582551a46003c626425f86fe1932070c25f053e038210ec03d23b903860708e2f06ee0874723827702e6390213bcb8d18a103860708e3304eb01f412a899281c301f4070873d0439038601e84db01c238c418e8c4a81c300f426d807d04aa09d40ab81e306e616e407084070a6604ec0874275807a136c2c08391084209d435e8e4284eb00f48b288611bfd099e01e925684bf18dc03e936b0bde35a439e837707ae091412f8c4b1c5a088c22388a484bf0ddc1eb82450eba229422387bc84b700f41dc424787de0f3446081d4848700f42eb422f807a208a078cb0918b1017e02f80f1045e01f4041c1db0105090634d81298182087a087c1291a4903c6117805f0d3601f49fb82410bd6076c4e180e501fa4c7424380f103220adc32192bc81fb490c49086f280bf08bc060805f00fa0e5407e85ef057e2d7a07ec07d0c9a2c2c14180c10d361fac252824102ae00cc07e803d099d03f601e807d0c9a2c2c060869b0fd6129414180330482055c02f84f3021e0ee407e8243077639441c688c1080e390c143833881fb00f403e864d1616030434d87eb094a0a0c019824102ae017c279810f0772207c89482431ca203f4143839884872054907866a84830854117c159188d085659b807c80c700b4623868d0066085400187150c9a130c8ec89a909020f6c23a806284470efc1e08e30842b217432641cb857a45fa0abca4f1bbd04c6120867d0c3104260d48345128a1ffa079c0bd095102ee01e82f308120a741fc40a581761a5c2b18315014903a610282a280bf017c0198e3880bf017c440864c810706a43ff406da392301c4a293f700561d4c15e932f0ba202a202fc86d0182088456589a4807b18b401e821501d204240368247006a01f4027805f010501b601e821502ae00d449a807c807b00f411180f2807b04c410a86210d3200f40988215010e) (q (ReplayFast.packedGroup 6 0x19d47a140eb81e2066a06ec0dd02b2093a06ec159017a037473981b10172056405e80dd1e0e03dc07580c9022a04442054115824e3e6a088c0bd01d6056406e8f9b01723c1c60f80c881bb056405c81e301ba102c0b4813b0331037608a80dd03c603dc0648159017204440ce411581ba078c07b80c902b202e429f840b0262067206ec1d101ee03240ac80bd018203742a08f9d1d62077c0e140dd83a203dc0ac80c1022a037407d81df02b63ac40998d8682b7078c064815905f2056c7b28eab1a6625a40c68a3082b703240ac80b90266056c6a540dd82b202e40f381ab033203240ac840b01ba078a0d5c1e302b202e40d5411583c603dc0648159017203040f080fb022907860f180f70192056405c81e1022b102c08a81ab82763cda08ac2f9035604520f3c159081605a40f141e183c6074407b80c902b202e40ef81e7002e3ac40f08eaa83cf352c6c382f90ee625a20f1c0eb02b22dda0e8c0eb02b207445bb41e1840a238a0e8c0c902b207447b284dd02d2102c31d89611d6105a60ac81691ec907460ac80b90332078400b81d083c303dc06481270277032426e80f702b2102c29f813b106a101c3f98aad0719074607b80c902b203040b4840b01f62bb46c14169859e032207bc0eb01920ab40ac80b9017a3e647508f2d207a137407b81690de906c600b8d5883570bd43ba87f50fca0aaa075c0eb02b21de2075c159061203ac0ac80bd0302102c0c487b504aa3e820c4c2a9019103ae0ac8309031205640c0840b01d603220c4c159017a0bc2064c1590182032466180c125a103260608003006a043c064899f1de9032606481888337030401a93a903ae0a540ca868f0006043c9fb871506ea18442da92f68193032406086b881ab07ec0cd40c9818200d4001871503ce03240d581c101a906ae0608035000606440c981fb04da066e06781b681ab0354684827d1a15035606080d504fa26fa064c003018200d4087871527ee4fcc05c81e7077626a41a684a5257e2b0428180c125de02e406080a70782342c6428c6b0db20a6427180c91391043e15f810e8313030422e412f8df241140c482051af6008c0af870d132221dc0f981ed05e60be42998f99009204ba0c4d0490df241140c4815f0e1a2644125879b10ee311c7cc81f303da01341798533025f12e409741898d1e45fc14a829d1f7e0bcc0f187a30b7a106435f40f781ee102a0b4c04b02b605a431d904a82231374088415b89ba04f62a08110826f00b4184412b832a07ec1624119894a0912079c2b500663f52071c02700f9033e0fb8227224a2092063ca5f1d9d0266095807c811715d40868842810700b40d5407b827a094a02bc25b102607d2022c5c307b624e2004c1890c6e1f0455b820905be022c02281e10696015c03d832b0922098c14d82e70876002203dc65f0cb6120c9924057841218dc55b834b04de18dc02b8379271d015e1858ab704120b7c10c86370f82011401a808b017a15d451a81d100ae08f43d984cd02b62e141d288a1026e228a02bc575146a0b7c31b836b0536473c071815b085e097413486dd0f3e00148ad80ce808b015c02281e080af00b402b8b570611015e05e8c07156e082416f8057239201be321821280af015c88c802d0c6e2adc34c82090106056c3b04057805a022c8b1819b03c2102c6238533155d011605e8c07223200b42b085330c6e1f0455b820905be022c34c80490516085c079804522c620ac01f837507ca15449c1826500ae026403791ff0bca0464623933700f5011614587c12232133405e8c07005a1a6418582090a22472402281d101061d8406385e908e1031e10b802d018e14245728afd159e07bc1d240f3851602f4603802d0c6e2adc10482df011603cc5ab840b0aa206c404c41e18c6e1a64185870a83132adc10486370d322d140adc6d104dd03a626e823480ef01dc75781e100663a8c544815f014a396c060808f04863ac43eb82211356111c205407780663a8c544815f01820a449cf81891d5201dc1078eab011e3ac411087c10816056c08b8d331d3e1044074420f86ea00cc751814b041e102c6308229088e0f04203827480ef2a240af80331d46030415d8077044a3ac4269808f10223aac0a5840a83134e7c0c482bb068a10220f0ceab04aa19ea0c4c5990d264ed42f380c105221fac1ba83e5097e07840c882631f2e0fdc0c489a10ab218f210fc36106d20a443cc40a5843e102c0528eb10d3602e40a48c47183a19ea10fc0a51d62052c755870d03ee151474f8c0b03e6311c20d82f91ce5029610f80a50815087e34d80b9043d0ba628c840a85c74d5c30c42878bb20c8c01380c123922dd421f8c070a220a1a16ccf670782320a16ad27f25150a3e05c828e8363101c117416391b601f2050c0a1108102fe05f855b02c606c20adc519188d00f601e815a858f00f450542c5807a4572159c03d0639035e01e80d6818b00f406241cf807a073a126c03d049907c601e81f0856300f458b4169807a05a2155c03d06650aa601e8a38829b00f40a642a5807a0e22151c03d0b4d0a6601e8b5a852f00f41fc4285807a1c3a13fc03d11d109f601e8a5c827700f409d4275807a2cba12fc03d06a5092601e8afa848b00f48b7423f807a450a11ac03d136908be01e914c844700f48b241f7807a44820f9c03d0dfd) (ReplayFast.packedGroup 6 0x1b6001806c8397000c0e5410980060422047c003011d037e00180de8283000c0a041e18006081a09fc003027d065e00181968167000c0594149800605220bcc00302f1077e001824c83a3000c160409d800602720e2c003080903be00180ee8387000c60641b7800613fa0d8c00316bd06ae00188fa8343000c4cb419d800614d20cdc0030b45066600189e2831b000c1ae4189800608320c0c003042105fe0018aca82d3000c161415b80061b0a011c003004504f600187ea8277000c8744135800644ba099c0031fd904ae0018668824f000c18d411180064caa087c0032609040e0018c0681f7000c8e440f7800626ca006c003001903c6001828081d707642f582e281d3212429f817e81c3000c3e740dd8d1204d206ac02d0815010e02f8042819f000c9e140c9800609e2060ccdb1512333a051c0a3205d02f601a8eef00423bc205cc4af176d02be00e807e80e301c47b940a39512057a038c0351eb63dc4010c34d02061f52005c02100fd001e1338eae800702f4060800301ba00d438a8007101e002c06480af09be030406e803500e2064c0e08007055a02f405c80cf014612944d483bb04fa291a051c0c90016028c05740cf978a08d205cc00701920ab405e80e109d902be06080dd006a01c40c981c10016001c001810f0e2a032415680b9017a26e47888c77019e02bc78940cf84fa20bc1dd834d1e1901c606080dd006a001c0018715017a203c06080dd006a0a54141800b000e032415680bd019e01c47dd8bc50531033e7d68e75095e0a62038c0dd018200d4136800300e203540c8407181ba030401a82950506002c00380bd03820b1c523400b800e000c06e80c1006a043c05e8c031c7d001e00180dd018200d40878715017203dc00580711eee001c0ca819303f6070406781fd10e63dea067c0cf000f030406e80350006043c00580b900e220dc07b80c9000e0a547bf82a904923db42a080171f020fc46a940718182037401a93f700e203a4136829101f503a6074822701e2030406e80351c020652074c0710016030406e8035017203a4136873b164103a6060803527ee000c07d81bf0522087c2ed827a80e3002c07b80dd000602e415b80eb00e206fc1008b2080e3002c05c80c101ba00d4001871500e203a4078822722f60be47be87451ef103ae00580b900e2032407b80f101d6089c154917b05f23dba075c0cf0506002c05c80dd0006044406480f71f3e049c1548f6a81d3030406e80350172002c07b82551641033e07480dd056e03c400180c1006a065413d81fb0bb6033c0df40e981ba03c4060803505e609c409540e1800603740608035021e02ba038c0c101ba00d4075807101c2066a038c0710172002c07b80c901d2099c7b040e98182037401a93f7000603a4141826d052203ec39b8127801603dc06080dd006a000c38a80b903820b1c73340fb800625141ba819104ae06da074c0dd01ee03ac06080350d3203240c9827b035a0aa407440eb818200d49fb8271034103a600580b91c2e320c0088e4a80e3030406e803500061c5405c800b019203dc3ea834d01d607140e083bb04ee0aa440d8f6b259a3d9a005c0f70182037401a811100e217c43ea834d03820eec074800b002203ec13e81271a321a645a286751a29049e07480f10aa6032207dc0c101ba00d40058011019203a426f811100061c5468880f50191002e06480e901ba03dc038834d0776030401a87d5038217c408880f100061c5400580fb0aa63be40e282a91dc903ee13e85530cea3c045ed8efa81d301c407480dd018200d407b8003021e03241548eeb03022762074c0c9000603740608035021e01c407b87d503820d341dd87150022344c15486751a0a03ec68b407184ee044407b80c92252206c07484df024e099c06480f7027604cc06080f7019208d4154825b172e04f407d8070827b03dc25289a907760e4420380c101ba00d40018715002e3b6478a8eda8277001c1f8822305521fdc8718b791da9049e06480e909be0444093813b027a03d487a413b827a3b82099cdaf01ea34e2093c0c904ce03da074c00301ba030401a810f01d204561db8ede81d303dc06488b3077626a425280e88223000c06e80c1006a043c05780f781e2000c06e80c1006a043c38a80c9055a02e407b819b052a03ac15b80e123a2097c13987a3225204440088ed30aa63b42088cf511e96273491040f7800603740608035021e032415680b901ee397c7aa8f53096208741248f4b0a7e15042f883c51c2e3d5a07bc0f7000603740608035021e032415686f681ef032426f800301ba030401a82ad0e2a088c11a886101ee3b3c6ff8eca81ef004448840f1800603740608035021e032415680b901e241ec79c84df01ee214411a40f781920ab475980c101ba00d40cd80e1002209ca078c0f10182037401a8003021e032405c80af026239747a38f4509b603d2057c295015d03c60c4800301ba030401a871501e2420c847818102cd03c60c480f1000603740608035021e1c549fb93f3019203dc8448eb509be03d411a9087094a0b4207bc00301ba030401a810f0faa0d340e083bb01ee09f458040f781d603741a683bb018200d43ea81c10312424c07d8675158d03ae06080dd01d600d2078c00301ba030401a871501723d0479d8f3d0faa0d3407d81c10776)))) (q (q (ReplayFast.packedGroup 6 0xfe01d807f007e01041219151005a0a7c0d080a3188e023c585828d05222c1c10887c10af608ec08b8d788083004c1219151007601fc016801706fa01040368e272072429410781271b2e08ec84a406d802e00ec03f803f00260104016806d206e388c0938881212101b600b803b00fe00fc020829f03ee260412d8813151219cc03680830bfa2dac36c84472126049c0ab40838ce60eec1e0838d080e0c7c0fd81910382044c060406d8ce6096c40a88130486454401680a3188e1b6414485fd03820eec1a7838d19320842020c0130082113c13f8cd8808307dc4c0844f16d500fe01d807f002e0a7c009803f04ba386a01fc24306fa00b4817820f1b12004c83b91510476049c838403b853e005c01d803f03420104035c0fb277d01060098041214a02ec853404183fe2d3a01fc03f0026428c0ff80c0807f004c544907703fe333a01dc15924b5005e14f9075002e00ec0e9807e8077004c850802d206a070c0938d9107d2423a00bc29f20ea388400990a1028a14641dd908f24163aec00b8d90803f4fdc07d8103167500660d087c1032e464c180803f0d2e4fdc036822b06ea21c411b932e8027004c00c81a101be007c5448830803f004c00c81a101be0854013804703a100660098a8900460802009c1590d36020c00981a10032007c205811f010e02040a082bb0249006600981a102b2027400981a1029605645a9401382b2010400980990139004e14f801900820564009808300d600ec0bb408186c60da418680ce80771a6c3a9803b0276230a035cb07081614c47cc403b8d36020c15e802b03322d54204401980d6010434d8083003203e405682bd00561d4c0cc840901020a34046830d00762002056c06b1642276402080f9002609dc00f912902aa09c416d408181c61a6c041874b033210240a08b75011a0c1404080ac81f3006434d80f900d6175207cd3f7026900660358019161605641f98076803305640358a0f02b2004c00c8d67002e09d2035c15900d6095416a80f3838601f2035c04102b201ac04ec01f081501ae14f804100d6017c1be820e80d701ac009869b0106077c60590c280830a7c03581590026020c02080f300be03e404e8c0b160d03e602f814b00d6004c0418c0b1b4903ce0a5815901e6052c0ac8087013a48f2020c0550082015431c8159009e1f440968ac5041603ce0938b528083017c03580130d36020c0208c0b13f1027608f8087013901ae14f80f30342050c03580130d360df4667907b01f241d428785eb1e7217942718639102241c207cc06b0106004c34d80f9052e09fc1598f39053a113c269813f00bd03ce03580f30749050e0798143197603cc035818e828701ac39481a100d6037c4f2907880d7004c348806b00fd04d62f581db13864cec32b80e481e71a440a8801281af1a6c30f851d05ca4a8c10682070285007e120801382b21a6c019801f047a035c079811f039233c45588013005103ce00f823d06fa03cc03e80e3038606da04ec07d013a070c0d0869b010605dc0a082af056e049610c83dc813b038c03e869b01060af404e814081e7035c11e801f0342037c043825501e605dc2ec8b9881af007c11e81a10d360f7c09a80df1562095410b81c9267605dc06b8b98813b068434d808300661d4c15e809d027e04941478293081205749aa830c826b0df400f80e3047a04d403e4177810605ea06bc5d926260d9c32d40ad92624c4a04cc0ad013102fe06b8dae811b1a6c056807d01c602dc02681c9034200cc1ba8239017e0f8408e88bf011a0b74130855b04a6038c0dd85d902ee117a08ec8c7260e058205fc0ad00fa038c13c8153009a09ac05f82650376176408e809104c209a432d411d80664c6422f847902390996056807d01c609e413580bf0d36072401990fb0aa20994048845f08f2198213cc0b7009a0684204835904ca094c048930705b902b634d80ad03930c140fa40ad8d3602b49fb806e83432dcc15f87590212038a079c03321c61a6c04190e71386068486f90e50177088c36c88770cee02ec3a38702803f00cc751848d003e0074079401f80663a8c0e48255003e0822083c525020d09ce6828d03058e33fa086c033091a0434079426d80662aca041c26d010600cc2ba8a3505a909b6136808304e509d60ee8e8884e701f4131c0e304c509c616c8eeb18d203e4772422d8536050a041c26d01061a5c1368b4506fa08b2136c2710c6e09b434b837d0bca08b607d822c84e304dc136c029146a48f4112c07d01c60892131c0f70ba900de2278233006d097e14f859284bb333c278907684af113c0fb898104fe275c67440aba3e6005c05542538862025a11cc23704720dd2126c0eb267508f6019807a845308141d6422586fa06da096c5570259087e0198ea300662d1a0e4c0330391084e9348ca48423102c49a8b06841f009c09a420d88ee1a34092895d240a29d427a855b1ae5027646384f50139082601981592079081e01986ef0d5e103c972855b0a1505b6463816c8403056491e41f5856e03c20f7c07b03db046c0988b208043321c0108c8883cf00cc08d40b38b8a173c05941e386ee00320d3c4870d0504be67f832f1a0103ae07581db0bd603945d781a7257903ae0759357175e4c72001c003025d0416001810482bb000c0ae41438006050a054c0030151) (q (ReplayFast.packedGroup 6 0xaf48cc8c9c8067009c38a8cfe803b009c41f892d183e000c63b8c8d001232240808c7c8037000c0ac8019198633cc67e80031a1a000c2238035048608fc3eb92b7190a02dc15e8c9b0a86343c07d822b17ba043a00cc29f02b200640938cbc8033049c65f8003024e330c027837b226604c463d401798c200f465e401583060f34372838d029e19543054013800600d415f8109013d002e75b82a91ce9000e00b801d08121d2c00185eb0035000e34d801900060774094840a8007056401d801d08120bcc734801d0e96000c54482950401000e6238033003a1a6c0af8003061213dc0a04003988e096c40a800b007600cc583801d0e960a0c2048017002600548228041000500560198b07002600e4047817c801700cc5838019003a1d2c20482f30446005443b805f03e61c340af82950015017e0098cc680832c1c2f381b101ba1b5c354815e807700ec27c83a48077004c81b8033160e00641018a8902be023c0578e9e8067007420482f3003205fc49a811100be134c19a82210405007601d801d0066080200eca89003200ec03f80330d36010451a801c80830d841b182b9057608b200ec019007601fc544803302be0074019801700822c1c54480130d360184297813d03c20eac2cc854906b6112c16485d906de0b849674061803200ec03f803302e1010600c803b00fe00cc00b80130df2010422b863d09f205c2020c0410df2005c34d803327360b2408e836f05c20b94480808100c20a9c3dc88f500a202842b280db0c39018600c803304861f5c34d840b0292311c00b869b0066004c2cc813d097e01841e8888f01ae2e7c04940618032005c0098683155215dc30f4041951200cc0af8019007601fc00ec01d014900ee019803b007f00b43bc403b802e2c2c148807506962cca019c0170026068401f807d02a601040c6803300da06ba019c0330075010615b82af002e068401f807d02a60dd414980610067068415780fd002e00fc03e815301c60adc287869b0bd6004c019804080c3068415782b7002e00fc03e815306ea0a4c01dc1a1055e005c01f807d02a6038c15b850f0bd6018200cc06b002e00642f5803a80d700640d08019002e00fc03e8153002601ac0d781ab00db049c31e406b802e0064157803f00fa054c07182b70a1e1a6c2f58013006603f403580418ca203dc02081e500da02d403b816d1456011c02786e705b901de00984f70f8218f2036c01700260f44305838c80d7006401f8224808f024c04b804721b9018607e869b002e004c02081e500c202cc302406180662b141ea847b091217140489320808303940d3861c807f005c00981db00c203ac0c8403b88121d2c00dc163051a2c5200cc0190066067a00cc123043d005e019801702b22ddc00b804100be068434d801b007e04f42528b0b050600ec54480130066006405f84f900da01ac87782d321c501b600d803f0066005c58582831512068434d813d094a006405f84f90082017c01d801321d60b4c86f406b803600fc019801716160a0c54481a10d3604f42528019017e13e4020805f0076004c14c90f105a6439200cc0130066005c00d81a10082017c34d803f027a1294585828300d601b414c801921e101b601d80130066005c00d8a8900da43ba020c03f0036010403b40198076081400b801b0d3600fc5858283027a129401981a100d6096c40a810b053243dc342824b0032010471b406b8066347201fc1590066005c01f8843021900fe0198017003603cc1c0403b802600cc00b801b138e420c0cf8a890066421c00990850342422436c93bb0512204c0e085fd077600ec7f181cd169d00ee614819080370a7c019803f003600ec00b837d215e01ac107805e80d700cc0098082803700ec00b8013006601ac02f801b215e020e04190b0803700cc01d801700d6017c009801b1b5636b4041c2330e8901b6102824a80d700ec00b8013006601ac03690af216242dc6cd89350d0a42aa036c017003600cc22a406b807e0df409381050076005c019806d00d63ecc2a790aa80d7005c019806b0a860342036c03300da40cc035c013006601aa036d0331f6501ae7e28fc70452357201fc017041200cc0ac8bd88077005c019906f00662e8200bc69b0076005c0d0806a802f00ec0d0803f002e0a7c009806d1512020a036c03f002e0a7c03680130107017c119844f02dd01b601f8017027a1294036805f13b202ac1198c0b054a032a036c03b007e01f400b801306fa017c9fb84f9046618f48bd85e505e605e40fa81ad088900fe01d803f00da098c03bc1a10d36070c013837d27ee049c082813d16164f84148823900ee171404186a702c1020e9978801128901de34d813d097e004c13691aa80db00fc01d8263008303ec0d093f702060a1c5858375128a09bc1ac403f80760df41078b2a807700fc1848041002e004c036803f00762c2c03b8083160e023c1da40838d364f243eb86f9042226540e38533080e35cc1c684d302e901b601f829f00761a7400b8c47089e08cc00993c903ee04e40f887d7224a134c1cc84d7077601b4822851913520e340f4840b273a2a92036c231040a19cc205904324163602020c03f24fe01fa01fc017005a061c03f403b82b2057c5448308802f00ec03f802d0026010400b81a1206d005e0fb8981002e19cc01f844f03d5) (ReplayFast.packedGroup 6 0x467400e801f008600cc1b08365005e003c0098191103201cc01280ed060a13840158147089e0212009c00b03f603fc3b58824801f000c00b80350326003c0ca4001800601041dd80090092005c0188001037e070c01a801b037a00f40ce822703821c5402582550026007c0ad8043050600dc0058003002e00d4121917b22e201140238011004201346518ca117ee326a026d1510ea22a1a023c00300162a1490e80bc808b002c0978b0d00220be47764037806e0062020c0030012005c0188001038600d40de81c10e2a012c1a6838d003201940ca82830026010c01bc519048609cc3eb8751006d00f625393e1135100c600580090386005c0bc8042805f000c2e28044805708cc005401b8016000c01a81c3268e07ec00d82330085006e3a7800a8013000c00b803500120064058801303ce014c055801b13b1002600180270006002c00b80351642046c0158bcd03c602ac029801b13b217bc3b782d70012089c4a28121233a20940fd80a901121b6a00dc003006a099c02b8018802f000c1bb8017041e0af400d81ee804f04c408d401b8006002c01a8377002e041410782bd024e0adc027802300b241a400980270e2a0e4c2f887d5059601440d28945008e0a44220819503f6006c03882c5005e0be44238b0c805f35547be88651edd006e0018017002600d41bb820f056e013c01185f100a2009c3ea81c1069a0eec38a829d0006046c4ec80ab09be09f433a8aa2802f000c01a80170faa075c0ec82b700860dd4148819503f6092c0054017857a000c00c8035056e00740f6400f801607ec0c5801b019100261b08169020e03ba002c29f255600f4004800b002e004c018804d005e00146748ced18fe2a3c26f8cef0a7a2fdc1b887f50c8e104417c8c2f00823252002c00b005e01340188013002e00447668ed11cbe2a3c26f8ed30a7a2fdc00783710fea34dc32380050f860be473b402f809a00c40098017005e009c00c8043139a073a026c0030d7100c600580030026005c01581cb0062431c86490cb0202433445b80c51f6e01046cf4031979a164c00981cb002e00c486a90d91da21634009847d0cf2436c8b18fbc8063072c063800b04461fdc15e802b002e00c47668a8f1da622dc0628e771a6e010600287c28063002c9f584af00320a640a6828305e6032200bc0030062004c00b90b92182088c3fb8ec70082072c85f804d27d60062020c0031d8e42e47a684df01ea008c85f4017802e00640178040802f000c1c9803100260dec0fb827709ca44a400b800f006e010c10780671b4648dc6cf4037806e002a00bc00b0726004c673801704ae010a020c0e11655002695580090081013600990c1217e42ec0d482a2808309441f54009807a4aac020800b000600247db804d0a9e4332020d2ab007a010499d821716550106955803d0026008c02080c6809f4fdc0fe829100dd01369fb80fb020601ba020cb2b003e000c0048b2b012a0a0c026828b03820f7c7c5825f001609142578c651da63b4441782f9008101365e28fb905323ef2020c14d0031002659583df001100361bc802f0019002600180490012004c5588305031100f609b92aa8017000c22e846100160064027802d008200f462382e900160064027803d005a311c0dc802d04aa482c21a9036807b013c00580190262088c3fb802327ee004c01e802b057a056c14886d30bb603c4026819101520d0c4a2404da7ee062c061404180f2013c1bb805b00be04140268c9318c614fc124804080bf013c0168cba80b7013c008802d06ee3a7c10785ba80a3040c19193f701f60dd2027c00b0d220e5a005c691001600a2026cc49024e334a020c02319b5002e0208377005e059c52487c3009a0044005404d99a60aa4649403b87ce00ea020c02d049d00f67a38f4527d6397201dc00307de016c0ea403984861f5c6a58a1122ee14cc08c40198006006401a808a8033006403d40058bba178c002801d056e066a012c899266201a41c8401da7ee1cec1488b3a8033096400c816b004a0072019c2550063008c009824c804b070c1508255090a004467b82d31899006601180030032029a00ec02d003900660168019003a004c08a4019805a007412c8031004a006402881e3005608d426f92968063009400c80510062078c01582230fee4bc47304025804a3b742528025006612ac7624033a2ee01ea012c4a5095e12b467c90b322ee003c6d7401d9d4600b45a34019a472008c96c801d04b200b40128033206232fc751905300322c1c20681a28067000c093807b0096108c8bb8b4d0435009600180a6803b021c03d401b85e60b1200cc54105f202e200bc00302b2005c01a8212802f006c0ac8019004a005c00d8019003a33c49fb8cfb004e17d40118cf90de21b641219171006602dc64b867918cd00ce0018cfb0a12320426f883511524ae464b401d8036006400e8d050046340c10e84af18d100760138017003600740198ca1016e013464581e3050a33b2019c2a900c633b200ecbf30035005e001801b02b2006400e8035199632fc00b8003006a102c1bb8131055206d200ec01b02b2006400e80259996102c65f8033197a00e40128c1f18f500e60f1804d125a3242019cccb0562008c0af401d80360064013801d0e2a33d200ec027003a1c54689401d804e00cc496801d016e))) (q (ReplayFast.packedGroup 4 0xa401680050002057c1118829001a004c085400d805200b40028001079d00260048029005a001400087788013000c0058029005a00140008009188e0064003804b0846482c8bb83bb169a086c0068011032207ec53c4011800a000406c8072801b0bf40664009800600640068011000a00a48bb920b094a0eec016800114323874004401180060014014802d000201540e280391e6500360028001005207140168b1b0006009c00240078052001c00c8005000200b4006812b0022057c123801702ca06cc005802d0002311c12581fb032a064414181c1058e23f200bc001048e00b40af812b160e07e40fb8223224a20a4005802d0002311c26b81fb032a064403982830382004c83582c720d9004e005802d00021c3410292e317d63602008c02d00320004095800f81ce1de2006c023000a00040038019005a057c006838d0722487c1dd84a50022003c0018ac103010046001802d0002419c83182991c7a09f2007c001005a2c1c1c884a50dc60352006c005000e00642038003005a000406a822f001a311c166813301d10036005800101aa11344a64009800600b40008ea6800f000c002800100fe00b4969802d0002001c1338cca800f00b40008011000d000600180350046000c01a8001001a006401880090386005c12181210ea2) (q (ReplayFast.packedGroup 2 0xd2002c185000300140148009001600a401680050002003c00c8133188e095400380d505a60032007c00500520004003888101a90026000803e800f003c00480070bda001406980150075003e0028001005200b4004812b001e0044002809b00110046014802d000a00040048007073e2c1c0b9805d0506) (ReplayFast.packedGroup 0 0xac800324fe0002001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36917 : (runProg 6 (evenMask 217) (s36917,get4 s36917 0) p36917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h74 h85 h89 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36917 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7530,(R u65 Z24 65)⟩,⟨Z1102,(R Z5100 u126 126),Z1102,Z1102⟩,⟨Z1920,Z6562,Z1920,Z1920⟩,⟨(R (R Z2651 u50 50) u51 51),Z7079,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3875,(R Z7653 u85 85),Z320⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5269,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2067 112),(R Z6770 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2888 u119 119) u128 128),(R Z7197 u74 74),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4814,Z7816,(R (R Z612 u68 68) u74 74)⟩,⟨(R u89 Z1499 89),Z5743,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2235,(R Z6858 u68 68),Z2235,Z2235⟩,⟨(R Z3130 u57 57),(R Z7291 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4950 u126 126),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u2 Z1725 2),(R (R Z6186 u74 74) u85 85),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2360 48),Z6965,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3456,Z7397,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3769,Z7554,(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1145 u85 85),Z5149,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1956,(R Z6713 u68 68),Z1956,Z1956⟩,⟨Z2681,(R Z7112 u85 85),Z2681,Z2681⟩⟩,⟨⟨Z360,Z4396,(R Z7673 u85 85),Z360⟩,⟨Z1369,Z5330,Z1369,Z1369⟩,⟨Z2134,(R Z6791 u68 68),Z2134,Z2134⟩,⟨Z2959,(R Z7217 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z656,Z4862,Z656,Z656⟩,⟨(R u32 Z1534 32),(R Z5966 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6891,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3253 127),Z7312,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4979,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1797,Z6274,Z1797,Z1797⟩,⟨(R u112 Z2428 112),Z6995,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3517,Z7418,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3822,Z7590,Z159⟩,⟨(R (R Z1198 u85 85) u119 119),Z5199,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1977,(R (R Z6731 u68 68) u74 74),Z1977,Z1977⟩,⟨Z2748,Z7145,Z2748,Z2748⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4751,Z7746,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1402 89),(R Z5395 u126 126),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2168,(R Z6810 u68 68),Z2168,Z2168⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7236 u74 74) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4911,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z6029,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,(R Z6912 u74 74),Z2314,Z2314⟩,⟨Z3333,(R Z7337 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z989,Z5030,Z989,Z989⟩,⟨Z1828,Z6351,Z1828,Z1828⟩,⟨(R u112 Z2472 112),Z7021,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3614,Z7453,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3855,Z7611,Z267⟩,⟨(R u96 Z1241 96),(R Z5233 u126 126),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,(R (R Z6751 u68 68) u74 74),Z2025,Z2025⟩,⟨(R (R Z2786 u114 114) u126 126),(R Z7179 u74 74),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩⟩,⟨⟨Z551,Z4775,Z7771,Z551⟩,⟨(R u96 Z1444 96),Z5563,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2208,(R Z6839 u68 68),Z2208,Z2208⟩,⟨Z3077,(R Z7264 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z761,Z4932,Z761,Z761⟩,⟨(R u96 Z1643 96),Z6118,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2337,Z6940,Z2337,Z2337⟩,⟨Z3427,Z7367,Z3427,Z3427⟩⟩,⟨⟨Z1028,Z5068,Z1028,Z1028⟩,⟨Z1873,Z6410,Z1873,Z1873⟩,⟨(R u113 Z2516 113),(R Z7051 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3663,(R Z7502 u85 85),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,Z7534,(R u65 Z30 65)⟩,⟨Z1116,Z5109,Z1116,Z1116⟩,⟨Z1927,Z6578,Z1927,Z1927⟩,⟨Z2661,Z7086,Z2661,Z2661⟩⟩,⟨⟨Z340,Z3879,(R Z7658 u85 85),Z340⟩,⟨(R Z1332 u25 25),Z5280,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u112 Z2074 112),(R Z6774 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2921 113),(R Z7202 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4819,Z7848,Z618⟩,⟨Z1508,(R Z5766 u126 126),Z1508,Z1508⟩,⟨Z2239,(R Z6863 u68 68),Z2239,Z2239⟩,⟨(R u127 Z3147 127),(R Z7295 u85 85),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4966,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1749,(R Z6202 u74 74),Z1749,Z1749⟩,⟨(R u48 Z2364 48),(R Z6972 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3488,Z7402,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7560,(R u65 Z127 65)⟩,⟨(R u55 Z1152 55),Z5168,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z1960,(R Z6717 u68 68),Z1960,Z1960⟩,⟨(R u49 Z2688 49),(R Z7117 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z382,Z4684,(R Z7686 u85 85),Z382⟩,⟨Z1379,Z5342,Z1379,Z1379⟩,⟨Z2139,(R Z6796 u68 68),Z2139,Z2139⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7221 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z667,Z4871,Z667,Z667⟩,⟨(R u96 Z1548 96),(R Z5978 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6895,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R u127 (R Z3261 u119 119) 127) u128 128),Z7318,(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩⟩,⟨⟨Z969,Z4992,Z969,Z969⟩,⟨Z1801,Z6310,Z1801,Z1801⟩,⟨(R u112 Z2432 112),Z7002,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3524,(R Z7428 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3827,Z7595,(R u65 Z225 65)⟩,⟨(R u32 Z1206 32),(R Z5206 u126 126),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,(R (R Z6736 u68 68) u85 85),Z1990,Z1990⟩,⟨(R Z2755 u50 50),Z7153,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u2 Z473 2),Z4756,Z7751,(R u2 Z473 2)⟩,⟨Z1411,Z5423,Z1411,Z1411⟩,⟨(R Z2184 u74 74),(R Z6815 u68 68),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u127 Z3032 127),(R Z7250 u74 74),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z735,Z4916,Z735,Z735⟩,⟨(R u96 Z1604 96),Z6042,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2319,Z6917,Z2319,Z2319⟩,⟨Z3339,(R Z7342 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z997,Z5044,Z997,Z997⟩,⟨Z1845,Z6363,Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z7030,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3619,Z7459,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z288,Z3860,Z7617,Z288⟩,⟨(R u96 Z1247 96),Z5250,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2029 u119 119),(R (R Z6756 u68 68) u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R u55 (R Z2809 u51 51) 55) u63 63),(R Z7183 u74 74),(R (R u55 (R Z2809 u51 51) 55) u63 63),(R (R u55 (R Z2809 u51 51) 55) u63 63)⟩⟩,⟨⟨Z559,(R Z4782 u126 126),Z7781,Z559⟩,⟨(R u96 Z1451 96),(R Z5575 u126 126),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2218,(R Z6843 u68 68),Z2218,Z2218⟩,⟨Z3082,(R Z7269 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z771,Z4937,Z771,Z771⟩,⟨(R u96 Z1648 96),Z6138,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2341,(R Z6947 u85 85),Z2341,Z2341⟩,⟨Z3434,Z7372,Z3434,Z3434⟩⟩,⟨⟨(R Z1039 u68 68),Z5077,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6422,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2604 113),Z7058,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3670,(R Z7506 u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3759,Z7541,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1137,Z5132,Z1137,Z1137⟩,⟨Z1934,Z6610,Z1934,Z1934⟩,⟨Z2672,Z7090,Z2672,Z2672⟩⟩,⟨⟨Z349,Z4060,(R Z7662 u85 85),Z349⟩,⟨(R u89 Z1338 89),Z5289,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6780 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2930 113),(R Z7207 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z634,Z4827,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5819,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R Z6871 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,Z7301,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4970,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6210 u74 74),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2385 112),(R Z6976 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3501,Z7406,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3800,(R Z7569 u85 85),(R Z139 u68 68)⟩,⟨(R u55 Z1163 55),Z5184,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z1967,(R Z6722 u68 68),Z1967,Z1967⟩,⟨(R u49 Z2698 49),Z7131,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z403,Z4739,Z7736,Z403⟩,⟨(R u89 Z1389 89),Z5374,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2156,(R Z6800 u68 68),Z2156,Z2156⟩,⟨(R (R Z2993 u114 114) u126 126),(R Z7226 u74 74),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨Z671,(R Z4881 u126 126),Z671,Z671⟩,⟨Z1572,(R Z5994 u68 68),Z1572,Z1572⟩,⟨(R u112 Z2287 112),(R Z6903 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7324,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z979,(R Z5000 u126 126),Z979,Z979⟩,⟨Z1812,Z6321,Z1812,Z1812⟩,⟨(R u112 Z2436 112),Z7007,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3533,(R Z7433 u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3832,Z7599,(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z5218,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,(R Z6741 u68 68),Z2004,Z2004⟩,⟨(R Z2759 u50 50),Z7158,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z518,Z4762,Z7758,Z518⟩,⟨(R u32 Z1419 32),Z5495,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u74 74),(R (R Z6820 u68 68) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u127 Z3043 127),(R Z7255 u74 74),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z739,Z4924,Z739,Z739⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6062,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2329,Z6927,Z2329,Z2329⟩,⟨Z3388,Z7356,Z3388,Z3388⟩⟩,⟨⟨Z1010,Z5058,Z1010,Z1010⟩,⟨Z1856,Z6371,Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R Z7040 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3644,(R Z7489 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3867,(R Z7644 u85 85),(R Z295 u66 66)⟩,⟨(R u89 Z1286 89),Z5260,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2039 48),(R (R Z6761 u68 68) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R Z7188 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z563,Z4793,Z7789,Z563⟩,⟨(R u96 Z1458 96),(R Z5685 u126 126),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,(R Z6848 u68 68),Z2226,Z2226⟩,⟨(R Z3100 u128 128),(R Z7273 u74 74),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z775,Z4942,Z775,Z775⟩,⟨(R u96 Z1653 96),(R Z6170 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2345,Z6952,Z2345,Z2345⟩,⟨Z3443,Z7377,Z3443,Z3443⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5082,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1900,(R Z6462 u85 85),Z1900,Z1900⟩,⟨(R u113 Z2617 113),Z7062,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3697,(R Z7511 u85 85),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3763,Z7547,(R u2 (R u1 Z41 1) 2)⟩,⟨Z1141,Z5143,Z1141,Z1141⟩,⟨Z1951,Z6670,Z1951,Z1951⟩,⟨(R Z2676 u114 114),Z7100,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z353,Z4212,(R Z7668 u85 85),Z353⟩,⟨Z1351,Z5303,Z1351,Z1351⟩,⟨Z2110,(R Z6785 u68 68),Z2110,Z2110⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7212 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z648,Z4852,Z648,Z648⟩,⟨(R u32 Z1530 32),Z5895,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2255 48),(R Z6882 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,Z7307,Z3182,Z3182⟩⟩,⟨⟨Z941,Z4974,Z941,Z941⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6226 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2403 48),(R Z6981 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3510,Z7413,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3817,(R Z7576 u85 85),(R u2 Z155 2)⟩,⟨Z1191,Z5195,Z1191,Z1191⟩,⟨Z1971,(R Z6726 u68 68),Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z7138,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4744,Z7741,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1398 89),(R Z5380 u126 126),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2162,(R Z6805 u68 68),Z2162,Z2162⟩,⟨(R (R Z2998 u114 114) u126 126),(R (R Z7231 u74 74) u85 85),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z695,Z4904,Z695,Z695⟩,⟨(R u32 Z1577 32),(R Z6010 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2308,(R Z6908 u74 74),Z2308,Z2308⟩,⟨Z3324,(R Z7333 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R Z984 u81 81),Z5007,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1817,Z6342,Z1817,Z1817⟩,⟨(R u48 Z2459 48),Z7015,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3589,Z7447,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3847,Z7605,(R u2 Z260 2)⟩,⟨(R u96 Z1232 96),Z5227,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,(R Z6747 u68 68),Z2016,Z2016⟩,⟨(R (R Z2781 u114 114) u126 126),(R Z7174 u74 74),(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4768,Z7766,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5547,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,(R (R Z6824 u68 68) u85 85),Z2201,Z2201⟩,⟨Z3054,(R Z7259 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z746,Z4928,Z746,Z746⟩,⟨(R u32 Z1636 32),Z6094,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,Z6933,Z2333,Z2333⟩,⟨Z3397,Z7362,Z3397,Z3397⟩⟩,⟨⟨Z1017,Z5062,Z1017,Z1017⟩,⟨(R Z1868 u68 68),Z6389,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2511 113),(R Z7045 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,Z7494,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z300,Z3871,(R Z7649 u85 85),Z300⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5264,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2058 112),(R Z6765 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,(R Z7193 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z574,Z4805,Z7798,Z574⟩,⟨Z1486,Z5712,Z1486,Z1486⟩,⟨Z2230,(R Z6853 u68 68),Z2230,Z2230⟩,⟨Z3105,(R Z7282 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4946,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6177 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),(R Z6959 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3451,Z7387,Z3451,Z3451⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5093,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1911,Z6534,Z1911,Z1911⟩,⟨Z2646,Z7069,Z2646,Z2646⟩,⟨Z3704,Z7525,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3712,Z7531,(R u65 Z25 65)⟩,⟨Z1104,Z5106,Z1104,Z1104⟩,⟨Z1922,Z6570,Z1922,Z1922⟩,⟨(R (R Z2652 u50 50) u51 51),Z7082,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3876,(R Z7654 u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6771 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2890 u119 119) u128 128),(R Z7199 u74 74),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4816,Z7817,(R (R Z613 u68 68) u74 74)⟩,⟨Z1502,Z5744,Z1502,Z1502⟩,⟨Z2236,(R Z6860 u68 68),Z2236,Z2236⟩,⟨(R (R Z3131 u57 57) u63 63),(R Z7292 u74 74),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4952,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u2 Z1727 2),(R Z6194 u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2361 48),Z6966,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3460,Z7398,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u2 Z61 2),Z3771,Z7555,(R u2 Z61 2)⟩,⟨(R Z1146 u85 85),Z5152,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1957,(R (R Z6714 u68 68) u74 74),Z1957,Z1957⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7113 u85 85),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z377,Z4528,(R Z7679 u85 85),Z377⟩,⟨Z1370,Z5332,Z1370,Z1370⟩,⟨Z2135,(R Z6792 u68 68),Z2135,Z2135⟩,⟨Z2962,(R Z7218 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z660,Z4864,Z660,Z660⟩,⟨(R u32 Z1535 32),(R Z5970 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6892,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R u127 (R Z3258 u119 119) 127) u128 128),Z7313,(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4981,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1798,Z6282,Z1798,Z1798⟩,⟨(R u112 Z2429 112),Z6999,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3519,Z7422,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z160,Z3823,Z7591,Z160⟩,⟨(R Z1199 u119 119),Z5202,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1978,(R Z6732 u68 68),Z1978,Z1978⟩,⟨Z2749,Z7146,Z2749,Z2749⟩⟩,⟨⟨(R u2 Z470 2),Z4752,Z7747,(R u2 Z470 2)⟩,⟨Z1403,Z5399,Z1403,Z1403⟩,⟨Z2170,(R Z6811 u68 68),Z2170,Z2170⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7237 u74 74) u85 85),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z721,Z4913,Z721,Z721⟩,⟨(R u96 Z1601 96),Z6030,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,(R Z6914 u74 74),Z2315,Z2315⟩,⟨Z3334,(R Z7338 u85 85),Z3334,Z3334⟩⟩,⟨⟨Z992,Z5031,Z992,Z992⟩,⟨Z1834,(R Z6354 u85 85),Z1834,Z1834⟩,⟨(R u112 Z2473 112),Z7026,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3615,Z7454,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z282,Z3856,Z7612,Z282⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2026 u119 119),(R (R (R Z6752 u68 68) u74 74) u85 85),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 Z2797 55),(R Z7180 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z555,Z4778,Z7773,Z555⟩,⟨(R u96 Z1445 96),(R Z5564 u126 126),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,(R Z6840 u68 68),Z2209,Z2209⟩,⟨Z3078,(R Z7265 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z765,Z4933,Z765,Z765⟩,⟨(R u96 Z1644 96),(R Z6122 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,Z6941,Z2338,Z2338⟩,⟨Z3428,Z7368,Z3428,Z3428⟩⟩,⟨⟨Z1030,Z5069,Z1030,Z1030⟩,⟨Z1885,Z6411,Z1885,Z1885⟩,⟨(R u113 Z2518 113),Z7054,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3665,(R Z7503 u85 85),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3741,Z7538,(R u65 Z32 65)⟩,⟨Z1121,(R Z5113 u126 126),Z1121,Z1121⟩,⟨Z1930,Z6579,Z1930,Z1930⟩,⟨Z2662,Z7087,Z2662,Z2662⟩⟩,⟨⟨Z344,Z3881,(R Z7659 u85 85),Z344⟩,⟨Z1333,Z5281,Z1333,Z1333⟩,⟨(R u112 Z2076 112),(R Z6777 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),(R (R Z7203 u74 74) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z621,Z4820,Z7852,Z621⟩,⟨(R u89 Z1511 89),(R Z5772 u126 126),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2240,(R Z6866 u68 68),Z2240,Z2240⟩,⟨(R Z3156 u126 126),Z7297,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z920,Z4967,Z920,Z920⟩,⟨(R Z1759 u114 114),(R Z6203 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2375 112),(R Z6973 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3496,Z7403,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7564,(R u65 Z128 65)⟩,⟨Z1159,Z5173,Z1159,Z1159⟩,⟨Z1962,(R Z6718 u68 68),Z1962,Z1962⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7128,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z383,Z4733,Z7733,Z383⟩,⟨Z1380,Z5353,Z1380,Z1380⟩,⟨Z2144,(R Z6797 u68 68),Z2144,Z2144⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7222 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z668,Z4877,Z668,Z668⟩,⟨(R u96 Z1556 96),(R (R Z5982 u68 68) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z6898,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R u127 (R Z3262 u119 119) 127) u128 128),Z7319,(R (R u127 (R Z3262 u119 119) 127) u128 128),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩⟩,⟨⟨Z970,Z4994,Z970,Z970⟩,⟨Z1808,Z6313,Z1808,Z1808⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7003,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3525,(R Z7429 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,Z7596,(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),Z5211,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1991 55),(R Z6738 u68 68),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2756 u50 50),Z7155,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u2 Z474 2),Z4757,Z7752,(R u2 Z474 2)⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨(R Z2185 u74 74),(R Z6816 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,(R Z7251 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z736,Z4921,Z736,Z736⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6046,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2326,Z6919,Z2326,Z2326⟩,⟨Z3341,Z7353,Z3341,Z3341⟩⟩,⟨⟨Z999,(R Z5049 u126 126),Z999,Z999⟩,⟨Z1846,Z6365,Z1846,Z1846⟩,⟨(R u112 Z2478 112),Z7035,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3620,Z7460,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z289,Z3861,Z7618,Z289⟩,⟨(R u89 Z1281 89),Z5253,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2030,(R (R Z6757 u68 68) u74 74),Z2030,Z2030⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7185 u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z560,Z4785,Z7782,Z560⟩,⟨(R u96 Z1452 96),(R Z5582 u126 126),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,(R Z6845 u68 68),Z2219,Z2219⟩,⟨Z3086,(R Z7270 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z772,Z4938,Z772,Z772⟩,⟨(R u96 Z1649 96),Z6142,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,Z6949,Z2342,Z2342⟩,⟨Z3436,Z7374,Z3436,Z3436⟩⟩,⟨⟨(R Z1040 u68 68),Z5078,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6442,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2605 113),Z7059,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3672,(R Z7507 u85 85),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3760,Z7544,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1138,Z5133,Z1138,Z1138⟩,⟨Z1943,Z6618,Z1943,Z1943⟩,⟨Z2673,Z7093,Z2673,Z2673⟩⟩,⟨⟨Z350,Z4068,(R Z7664 u85 85),Z350⟩,⟨(R u89 Z1340 89),(R Z5290 u126 126),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6781 u68 68) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R Z7208 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4839,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),(R Z5833 u126 126),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),(R Z6872 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3179,Z7304,Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4971,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1765,(R Z6215 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2387 112),(R Z6977 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3503,Z7408,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3810,(R Z7570 u85 85),(R u2 Z152 2)⟩,⟨(R u55 Z1164 55),(R Z5185 u126 126),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1968,(R Z6723 u68 68),Z1968,Z1968⟩,⟨(R u49 Z2699 49),Z7135,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z404 u68 68),Z4740,Z7738,(R Z404 u68 68)⟩,⟨(R u89 Z1390 89),Z5375,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2158,(R Z6801 u68 68),Z2158,Z2158⟩,⟨(R (R Z2994 u114 114) u126 126),(R (R Z7228 u74 74) u85 85),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨Z676,Z4885,Z676,Z676⟩,⟨(R u32 Z1573 32),(R Z5998 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,(R Z6904 u74 74),Z2295,Z2295⟩,⟨Z3318,Z7325,Z3318,Z3318⟩⟩,⟨⟨Z981,Z5002,Z981,Z981⟩,⟨Z1813,Z6322,Z1813,Z1813⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7008,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3564,Z7444,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3842,Z7600,(R Z244 u85 85)⟩,⟨(R u32 Z1219 32),(R Z5220 u126 126),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R Z6742 u68 68),Z2007,Z2007⟩,⟨(R Z2760 u50 50),Z7162,(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨Z519,Z4763,Z7760,Z519⟩,⟨(R u32 Z1420 32),Z5522,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R (R Z6821 u68 68) u85 85),Z2189,Z2189⟩,⟨(R u127 Z3044 127),(R Z7256 u74 74),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z740,Z4925,Z740,Z740⟩,⟨(R u32 Z1627 32),Z6066,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2330,Z6930,Z2330,Z2330⟩,⟨Z3392,Z7359,Z3392,Z3392⟩⟩,⟨⟨Z1014,Z5059,Z1014,Z1014⟩,⟨Z1858,Z6373,Z1858,Z1858⟩,⟨(R u112 Z2485 112),(R (R Z7041 u74 74) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3645,Z7491,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3868,(R Z7645 u85 85),(R Z296 u66 66)⟩,⟨(R u89 Z1292 89),Z5261,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2047 48),(R (R Z6762 u68 68) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2841 55),(R Z7189 u74 74),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z564,Z4799,Z7794,Z564⟩,⟨Z1466,Z5689,Z1466,Z1466⟩,⟨Z2227,(R Z6849 u68 68),Z2227,Z2227⟩,⟨(R Z3101 u128 128),(R Z7275 u74 74),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z777,Z4943,Z777,Z777⟩,⟨(R u96 Z1655 96),(R Z6171 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2346,Z6953,Z2346,Z2346⟩,⟨Z3445,Z7378,Z3445,Z3445⟩⟩,⟨⟨(R Z1064 u17 17),(R Z5086 u126 126),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1901,(R Z6466 u85 85),Z1901,Z1901⟩,⟨(R Z2626 u119 119),Z7065,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3699,Z7522,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3764,Z7549,(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1142 u85 85),Z5144,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1953,Z6682,Z1953,Z1953⟩,⟨(R Z2677 u114 114),(R Z7108 u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z354,Z4224,(R Z7670 u85 85),Z354⟩,⟨(R Z1359 u74 74),Z5304,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2130,(R Z6786 u68 68),Z2130,Z2130⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7213 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z651,Z4853,Z651,Z651⟩,⟨(R u32 Z1531 32),(R Z5954 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),(R Z6883 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,(R Z7308 u85 85),Z3184,Z3184⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4975,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6234,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z6992,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3512,Z7414,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3818,(R Z7577 u85 85),(R u2 Z156 2)⟩,⟨(R Z1195 u85 85),Z5196,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1972,(R Z6728 u68 68),Z1972,Z1972⟩,⟨(R u113 Z2724 113),Z7139,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4745,Z7742,(R u65 Z447 65)⟩,⟨(R u89 Z1399 89),Z5390,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2164,(R (R Z6806 u68 68) u85 85),Z2164,Z2164⟩,⟨Z2999,(R (R Z7232 u74 74) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z697,Z4907,Z697,Z697⟩,⟨(R u32 Z1578 32),(R Z6018 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,(R Z6909 u74 74),Z2310,Z2310⟩,⟨Z3326,(R Z7334 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z985 u81 81),Z5017,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1818,Z6346,Z1818,Z1818⟩,⟨(R u48 Z2463 48),Z7016,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3595,Z7450,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z261,Z3848,Z7606,Z261⟩,⟨(R u96 Z1235 96),Z5229,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,(R (R Z6748 u68 68) u74 74),Z2018,Z2018⟩,⟨(R (R Z2782 u114 114) u126 126),(R Z7175 u74 74),(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4769,Z7768,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),(R Z5549 u126 126),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,(R (R Z6826 u68 68) u85 85),Z2203,Z2203⟩,⟨Z3060,(R Z7260 u74 74),Z3060,Z3060⟩⟩,⟨⟨Z747,Z4929,Z747,Z747⟩,⟨(R u32 Z1638 32),(R Z6102 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2334,(R Z6934 u85 85),Z2334,Z2334⟩,⟨Z3399,Z7363,Z3399,Z3399⟩⟩,⟨⟨Z1019,Z5064,Z1019,Z1019⟩,⟨(R Z1869 u68 68),Z6391,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2512 113),(R Z7046 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3656,Z7495,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z308,Z3872,(R Z7650 u85 85),Z308⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5265,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2061 112),(R Z6766 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2878,(R Z7194 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z588,Z4807,Z7802,Z588⟩,⟨(R Z1488 u25 25),Z5720,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2231,(R Z6854 u68 68),Z2231,Z2231⟩,⟨Z3115,(R Z7284 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4947,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6178 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),Z6961,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3452,Z7390,Z3452,Z3452⟩⟩,⟨⟨Z1095,Z5094,Z1095,Z1095⟩,⟨Z1912,Z6535,Z1912,Z1912⟩,⟨Z2647,(R Z7070 u85 85),Z2647,Z2647⟩,⟨Z3706,Z7526,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7532,(R u65 Z27 65)⟩,⟨Z1105,Z5107,Z1105,Z1105⟩,⟨Z1923,Z6574,Z1923,Z1923⟩,⟨Z2659,(R Z7083 u85 85),Z2659,Z2659⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3877,(R Z7655 u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1327,Z5273,Z1327,Z1327⟩,⟨(R u112 Z2071 112),(R Z6772 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2891 u119 119) u128 128),(R Z7200 u74 74),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩⟩,⟨⟨(R Z616 u68 68),Z4817,Z7826,(R Z616 u68 68)⟩,⟨(R u89 Z1504 89),(R Z5745 u126 126),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2237,(R Z6861 u68 68),Z2237,Z2237⟩,⟨(R u127 Z3145 127),Z7293,(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z883,Z4958,Z883,Z883⟩,⟨(R u2 Z1730 2),(R Z6195 u74 74),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2362 48),Z6969,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3462,(R Z7399 u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7556,(R u65 Z125 65)⟩,⟨Z1147,Z5160,Z1147,Z1147⟩,⟨Z1958,(R Z6715 u68 68),Z1958,Z1958⟩,⟨(R u49 Z2686 49),(R Z7115 u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z378,Z4560,(R Z7680 u85 85),Z378⟩,⟨Z1377,Z5333,Z1377,Z1377⟩,⟨Z2136,(R Z6793 u68 68),Z2136,Z2136⟩,⟨Z2965,(R Z7219 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z665,Z4868,Z665,Z665⟩,⟨(R u96 Z1546 96),(R Z5974 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6893,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R u127 (R Z3259 u119 119) 127) u128 128),Z7314,(R (R u127 (R Z3259 u119 119) 127) u128 128),(R (R u127 (R Z3259 u119 119) 127) u128 128)⟩⟩,⟨⟨Z967,Z4983,Z967,Z967⟩,⟨Z1799,Z6298,Z1799,Z1799⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7000,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3521,(R Z7424 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z161,Z3824,Z7592,Z161⟩,⟨(R (R Z1200 u85 85) u119 119),Z5203,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u55 Z1980 55),(R Z6734 u68 68),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2750,Z7150,Z2750,Z2750⟩⟩,⟨⟨Z471,Z4753,Z7748,Z471⟩,⟨Z1404,(R Z5413 u126 126),Z1404,Z1404⟩,⟨Z2176,(R Z6812 u68 68),Z2176,Z2176⟩,⟨(R u127 Z3030 127),(R Z7248 u74 74),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4914,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6034 u74 74),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2316,(R Z6915 u74 74),Z2316,Z2316⟩,⟨Z3335,(R Z7340 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z993,Z5033,Z993,Z993⟩,⟨Z1840,Z6361,Z1840,Z1840⟩,⟨(R u112 Z2474 112),Z7028,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3616,Z7455,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z283,Z3857,Z7615,Z283⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u119 119),(R (R Z6754 u68 68) u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2803 55),(R Z7181 u74 74),(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z557,Z4779,Z7774,Z557⟩,⟨(R u96 Z1446 96),Z5566,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2210,(R Z6841 u68 68),Z2210,Z2210⟩,⟨Z3080,(R Z7266 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z767,Z4934,Z767,Z767⟩,⟨(R u96 Z1645 96),Z6130,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2339,Z6943,Z2339,Z2339⟩,⟨Z3430,Z7370,Z3430,Z3430⟩⟩,⟨⟨(R Z1036 u68 68),Z5070,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1892 u33 33),Z6414,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z7055,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3666,(R Z7504 u85 85),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3756,Z7539,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1133,Z5116,Z1133,Z1133⟩,⟨Z1931,Z6602,Z1931,Z1931⟩,⟨Z2663,Z7088,Z2663,Z2663⟩⟩,⟨⟨Z347,Z4020,(R Z7660 u85 85),Z347⟩,⟨(R u89 Z1335 89),Z5286,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,(R Z6778 u68 68),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z7205 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z622,Z4822,Z622,Z622⟩,⟨(R Z1516 u85 85),Z5775,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2241,(R Z6867 u68 68),Z2241,Z2241⟩,⟨Z3163,Z7298,Z3163,Z3163⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4968,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6205 u74 74),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2376 112),(R Z6974 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3498,Z7404,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,Z7566,(R u65 Z129 65)⟩,⟨Z1160,Z5174,Z1160,Z1160⟩,⟨Z1963,(R (R Z6719 u68 68) u85 85),Z1963,Z1963⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7129,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z395,Z4734,Z7734,Z395⟩,⟨(R Z1383 u25 25),Z5357,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2145,(R Z6798 u68 68),Z2145,Z2145⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7224 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z669,Z4878,Z669,Z669⟩,⟨(R u96 Z1557 96),(R Z5990 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),(R Z6901 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7322,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z971,Z4996,Z971,Z971⟩,⟨Z1810,Z6314,Z1810,Z1810⟩,⟨(R u112 Z2434 112),Z7004,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3528,(R Z7431 u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3830,Z7597,(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z5213,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1993 55),(R Z6739 u68 68),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2757 u50 50),Z7156,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u2 Z477 2),Z4759,Z7753,(R u2 Z477 2)⟩,⟨(R u32 Z1414 32),Z5459,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2186 u74 74),(R Z6817 u68 68),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u127 Z3037 127),(R Z7252 u74 74),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z737,Z4922,Z737,Z737⟩,⟨(R u96 Z1606 96),Z6050,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,Z6922,Z2327,Z2327⟩,⟨Z3384,Z7354,Z3384,Z3384⟩⟩,⟨⟨Z1005,(R Z5052 u126 126),Z1005,Z1005⟩,⟨Z1847,Z6367,Z1847,Z1847⟩,⟨(R u112 Z2480 112),(R Z7037 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3632,Z7476,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z293,Z3864,Z7625,Z293⟩,⟨(R u89 Z1283 89),Z5258,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2035 48),(R (R Z6758 u68 68) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u55 Z2811 55) u63 63),(R Z7186 u74 74),(R (R u55 Z2811 55) u63 63),(R (R u55 Z2811 55) u63 63)⟩⟩,⟨⟨Z561,Z4789,Z7785,Z561⟩,⟨(R u96 Z1456 96),Z5658,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,(R Z6846 u68 68),Z2223,Z2223⟩,⟨Z3087,(R Z7271 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z773,Z4939,Z773,Z773⟩,⟨(R u96 Z1650 96),Z6146,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,Z6950,Z2343,Z2343⟩,⟨Z3437,Z7375,Z3437,Z3437⟩⟩,⟨⟨(R Z1041 u68 68),Z5080,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6454 u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),Z7060,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3675,(R Z7509 u85 85),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3761,Z7545,(R u2 (R u1 Z39 1) 2)⟩,⟨Z1139,Z5134,Z1139,Z1139⟩,⟨Z1946,Z6622,Z1946,Z1946⟩,⟨Z2674,Z7097,Z2674,Z2674⟩⟩,⟨⟨Z351,Z4124,(R Z7665 u85 85),Z351⟩,⟨(R u89 Z1342 89),Z5294,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6783 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7209 u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4850,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),(R Z5848 u126 126),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),(R Z6875 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3180,Z7305,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4972,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1770,(R Z6222 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2389 112),(R Z6979 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3505,Z7409,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3813,(R Z7572 u85 85),(R u2 Z153 2)⟩,⟨(R u55 Z1167 55),(R Z5188 u126 126),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1969,(R Z6724 u68 68),Z1969,Z1969⟩,⟨(R u49 Z2700 49),Z7136,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z405 u68 68),Z4741,Z7739,(R Z405 u68 68)⟩,⟨Z1394,Z5376,Z1394,Z1394⟩,⟨Z2159,(R Z6803 u68 68),Z2159,Z2159⟩,⟨(R Z2996 u114 114),(R (R Z7229 u74 74) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z692,(R Z4887 u126 126),Z692,Z692⟩,⟨(R u32 Z1574 32),(R Z6002 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2300,(R (R Z6905 u74 74) u85 85),Z2300,Z2300⟩,⟨Z3320,Z7330,Z3320,Z3320⟩⟩,⟨⟨Z982,Z5004,Z982,Z982⟩,⟨Z1814,Z6330,Z1814,Z1814⟩,⟨(R u48 Z2456 48),Z7011,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3566,Z7445,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3843,Z7602,Z247⟩,⟨(R u32 Z1221 32),Z5223,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,(R Z6745 u68 68),Z2010,Z2010⟩,⟨Z2763,Z7172,Z2763,Z2763⟩⟩,⟨⟨Z522,Z4764,Z7761,Z522⟩,⟨(R u32 Z1425 32),Z5524,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,(R (R Z6822 u68 68) u85 85),Z2192,Z2192⟩,⟨Z3049,(R Z7257 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z741,Z4926,Z741,Z741⟩,⟨(R u32 Z1629 32),Z6070,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2331,Z6931,Z2331,Z2331⟩,⟨Z3394,Z7360,Z3394,Z3394⟩⟩,⟨⟨Z1015,Z5060,Z1015,Z1015⟩,⟨(R Z1866 u68 68),Z6375,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7043 u74 74),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨Z3647,Z7492,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3869,(R Z7646 u85 85),(R Z298 u66 66)⟩,⟨(R u89 Z1293 89),Z5262,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2048 48),(R (R Z6763 u68 68) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 Z2843 55),(R (R Z7190 u74 74) u85 85),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z567,Z4802,Z7795,Z567⟩,⟨Z1474,(R Z5691 u126 126),Z1474,Z1474⟩,⟨Z2228,(R Z6850 u68 68),Z2228,Z2228⟩,⟨(R Z3103 u128 128),(R Z7276 u74 74),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4944,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6174 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2347,Z6957,Z2347,Z2347⟩,⟨Z3446,Z7380,Z3446,Z3446⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5088,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1905,(R Z6470 u85 85),Z1905,Z1905⟩,⟨Z2628,Z7066,Z2628,Z2628⟩,⟨Z3701,Z7523,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3765,Z7550,(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1143 u85 85),Z5145,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1954,Z6686,Z1954,Z1954⟩,⟨(R Z2678 u114 114),(R Z7110 u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z357,Z4344,(R Z7671 u85 85),Z357⟩,⟨Z1360,(R Z5305 u126 126),Z1360,Z1360⟩,⟨Z2131,(R Z6787 u68 68),Z2131,Z2131⟩,⟨Z2946,(R Z7214 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z653,Z4854,Z653,Z653⟩,⟨(R u32 Z1532 32),(R Z5958 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),(R Z6884 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3249 127),Z7310,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4976,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6262,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z6993,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3514,Z7415,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3820,Z7588,(R u2 Z157 2)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5197,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1974,(R Z6729 u68 68),Z1974,Z1974⟩,⟨(R (R Z2731 u85 85) u119 119),Z7142,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4746,Z7743,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1400 89),Z5391,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2165,(R Z6808 u68 68),Z2165,Z2165⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R Z7233 u74 74) u85 85),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z706,Z4909,Z706,Z706⟩,⟨(R u32 Z1580 32),(R Z6022 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R Z6910 u74 74),Z2312,Z2312⟩,⟨Z3328,(R Z7335 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z986 u81 81),Z5018,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,Z6349,Z1821,Z1821⟩,⟨(R u48 Z2466 48),Z7017,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3596,Z7451,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z262,Z3852,Z7607,Z262⟩,⟨(R u96 Z1236 96),Z5230,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,(R (R Z6749 u68 68) u74 74),Z2021,Z2021⟩,⟨(R Z2783 u114 114),(R (R Z7176 u74 74) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4773,Z7769,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5559,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R (R Z6827 u68 68) u85 85),Z2204,Z2204⟩,⟨Z3061,(R Z7262 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z748,Z4930,Z748,Z748⟩,⟨(R u32 Z1640 32),Z6110,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2335,Z6937,Z2335,Z2335⟩,⟨Z3424,Z7364,Z3424,Z3424⟩⟩,⟨⟨Z1022,Z5065,Z1022,Z1022⟩,⟨(R Z1870 u68 68),(R Z6402 u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2513 113),(R Z7047 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3658,Z7499,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z309,Z3873,(R Z7651 u85 85),Z309⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z5266 u126 126),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2064 112),(R (R Z6767 u68 68) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2879,(R Z7195 u74 74),Z2879,Z2879⟩⟩,⟨⟨Z590,Z4808,Z7806,Z590⟩,⟨(R Z1489 u25 25),Z5732,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2232,(R Z6856 u68 68),Z2232,Z2232⟩,⟨(R (R Z3126 u57 57) u63 63),(R Z7285 u74 74),(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4948,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6179 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),Z6962,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3454,Z7391,Z3454,Z3454⟩⟩,⟨⟨Z1099,Z5097,Z1099,Z1099⟩,⟨Z1918,Z6538,Z1918,Z1918⟩,⟨(R (R Z2649 u50 50) u51 51),Z7075,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3707,Z7528,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7533,(R u65 Z28 65)⟩,⟨Z1114,Z5108,Z1114,Z1114⟩,⟨Z1924,Z6577,Z1924,Z1924⟩,⟨Z2660,Z7085,Z2660,Z2660⟩⟩,⟨⟨Z333,Z3878,(R Z7657 u85 85),Z333⟩,⟨(R Z1328 u25 25),Z5277,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2073 112),(R Z6773 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2892 u128 128),(R Z7201 u74 74),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4818,Z7847,(R (R Z617 u68 68) u74 74)⟩,⟨(R u89 Z1505 89),Z5764,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2238,(R Z6862 u68 68),Z2238,Z2238⟩,⟨(R u127 Z3146 127),Z7294,(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨(R u2 Z895 2),Z4960,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6198 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6970,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3465,Z7401,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7559,(R u65 Z126 65)⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨Z1959,(R Z6716 u68 68),Z1959,Z1959⟩,⟨(R u49 Z2687 49),(R Z7116 u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z379,Z4652,(R Z7681 u85 85),Z379⟩,⟨Z1378,(R Z5338 u126 126),Z1378,Z1378⟩,⟨Z2138,(R (R Z6794 u68 68) u85 85),Z2138,Z2138⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7220 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z666,Z4870,Z666,Z666⟩,⟨(R u96 Z1547 96),(R Z5977 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6894,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R u127 Z3260 127) u128 128),Z7315,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z968,Z4985,Z968,Z968⟩,⟨Z1800,(R Z6302 u85 85),Z1800,Z1800⟩,⟨(R u112 Z2431 112),Z7001,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3522,(R Z7425 u85 85),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3825,Z7594,(R u65 Z221 65)⟩,⟨(R u32 Z1203 32),Z5204,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1989 55),(R Z6735 u68 68),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2754,Z7152,Z2754,Z2754⟩⟩,⟨⟨Z472,Z4754,Z7749,Z472⟩,⟨Z1406,Z5422,Z1406,Z1406⟩,⟨Z2179,(R Z6813 u68 68),Z2179,Z2179⟩,⟨(R u127 Z3031 127),(R Z7249 u74 74),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u96 Z1603 96),(R Z6035 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,(R Z6916 u74 74),Z2318,Z2318⟩,⟨Z3337,(R Z7341 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z995,(R Z5034 u126 126),Z995,Z995⟩,⟨Z1843,Z6362,Z1843,Z1843⟩,⟨(R u112 Z2476 112),Z7029,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3618,Z7456,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z287,Z3859,Z7616,Z287⟩,⟨(R u96 Z1245 96),Z5248,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u119 119),(R (R Z6755 u68 68) u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R u55 (R Z2808 u51 51) 55) u63 63),(R Z7182 u74 74),(R (R u55 (R Z2808 u51 51) 55) u63 63),(R (R u55 (R Z2808 u51 51) 55) u63 63)⟩⟩,⟨⟨Z558,Z4780,Z7775,Z558⟩,⟨(R u96 Z1450 96),(R Z5570 u126 126),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,(R Z6842 u68 68),Z2217,Z2217⟩,⟨Z3081,(R Z7267 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z768,(R Z4935 u126 126),Z768,Z768⟩,⟨(R u96 Z1646 96),Z6134,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,Z6946,Z2340,Z2340⟩,⟨Z3433,Z7371,Z3433,Z3433⟩⟩,⟨⟨(R Z1038 u68 68),(R Z5071 u126 126),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6418,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),(R Z7056 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3668,(R Z7505 u85 85),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3758,Z7540,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1134,Z5127,Z1134,Z1134⟩,⟨Z1932,Z6606,Z1932,Z1932⟩,⟨Z2671,Z7089,Z2671,Z2671⟩⟩,⟨⟨Z348,Z4056,(R Z7661 u85 85),Z348⟩,⟨(R u89 Z1337 89),Z5288,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2084,(R Z6779 u68 68),Z2084,Z2084⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7206 u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z628,(R Z4824 u126 126),Z628,Z628⟩,⟨Z1519,(R Z5784 u126 126),Z1519,Z1519⟩,⟨Z2242,(R Z6868 u68 68),Z2242,Z2242⟩,⟨Z3175,Z7299,Z3175,Z3175⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4969,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6206 u74 74),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2378 112),(R Z6975 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3500,Z7405,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7568 u85 85),(R u65 Z130 65)⟩,⟨(R u55 Z1161 55),Z5183,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1966,(R Z6721 u68 68),Z1966,Z1966⟩,⟨(R u55 (R u49 Z2694 49) 55),Z7130,(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩⟩,⟨⟨(R Z401 u68 68),Z4737,Z7735,(R Z401 u68 68)⟩,⟨(R u89 Z1388 89),Z5368,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2146,(R Z6799 u68 68),Z2146,Z2146⟩,⟨Z2988,(R Z7225 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z670,Z4880,Z670,Z670⟩,⟨(R u96 Z1559 96),(R Z5993 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R Z6902 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7323,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z972,Z4999,Z972,Z972⟩,⟨Z1811,Z6318,Z1811,Z1811⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7006,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3531,(R Z7432 u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3831,Z7598,(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5217,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1996 55),(R Z6740 u68 68),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2758,Z7157,Z2758,Z2758⟩⟩,⟨⟨Z512,Z4760,Z7757,Z512⟩,⟨(R u32 Z1418 32),Z5488,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2187 u74 74),(R (R Z6819 u68 68) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u127 Z3042 127),(R Z7254 u74 74),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z738,Z4923,Z738,Z738⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6054 u85 85),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2328,Z6923,Z2328,Z2328⟩,⟨Z3385,Z7355,Z3385,Z3385⟩⟩,⟨⟨Z1009,Z5057,Z1009,Z1009⟩,⟨Z1852,Z6370,Z1852,Z1852⟩,⟨(R u112 Z2481 112),(R Z7039 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3639,Z7481,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3866,(R Z7643 u85 85),(R Z294 u66 66)⟩,⟨(R u89 Z1284 89),Z5259,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2038 48),(R (R Z6759 u68 68) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u55 (R Z2813 u51 51) 55) u63 63),(R Z7187 u74 74),(R (R u55 (R Z2813 u51 51) 55) u63 63),(R (R u55 (R Z2813 u51 51) 55) u63 63)⟩⟩,⟨⟨Z562,Z4791,Z7788,Z562⟩,⟨(R u96 Z1457 96),Z5681,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,(R Z6847 u68 68),Z2224,Z2224⟩,⟨Z3092,(R Z7272 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z774,Z4940,Z774,Z774⟩,⟨(R u96 Z1652 96),Z6150,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,Z6951,Z2344,Z2344⟩,⟨Z3439,Z7376,Z3439,Z3439⟩⟩,⟨⟨Z1044,Z5081,Z1044,Z1044⟩,⟨Z1899,(R Z6458 u85 85),Z1899,Z1899⟩,⟨(R u113 Z2616 113),Z7061,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3677,(R Z7510 u85 85),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3762,Z7546,(R u2 (R u1 Z40 1) 2)⟩,⟨Z1140,Z5142,Z1140,Z1140⟩,⟨Z1950,Z6630,Z1950,Z1950⟩,⟨(R Z2675 u114 114),Z7098,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z352,Z4192,(R Z7666 u85 85),Z352⟩,⟨Z1348,Z5298,Z1348,Z1348⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6784 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R Z7210 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4851,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),(R Z5858 u126 126),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),(R Z6876 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,Z7306,Z3181,Z3181⟩⟩,⟨⟨Z936,Z4973,Z936,Z936⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6223 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2402 48),(R Z6980 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3506,Z7410,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3816,(R Z7573 u85 85),(R u2 Z154 2)⟩,⟨Z1180,Z5194,Z1180,Z1180⟩,⟨Z1970,(R Z6725 u68 68),Z1970,Z1970⟩,⟨(R u113 Z2712 113),Z7137,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4743,Z7740,(R u65 Z443 65)⟩,⟨(R u89 Z1397 89),Z5379,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2161,(R Z6804 u68 68),Z2161,Z2161⟩,⟨(R (R Z2997 u114 114) u126 126),(R (R Z7230 u74 74) u85 85),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z693,(R Z4899 u126 126),Z693,Z693⟩,⟨(R u32 Z1575 32),(R Z6006 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2306,(R Z6907 u74 74),Z2306,Z2306⟩,⟨Z3322,Z7331,Z3322,Z3322⟩⟩,⟨⟨(R Z983 u81 81),Z5006,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1815,Z6338,Z1815,Z1815⟩,⟨(R u48 Z2457 48),Z7013,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3572,Z7446,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3845,Z7603,(R u2 Z258 2)⟩,⟨(R u96 Z1229 96),Z5225,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,(R Z6746 u68 68),Z2014,Z2014⟩,⟨Z2764,(R Z7173 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z531,(R Z4766 u126 126),Z7762,Z531⟩,⟨(R u32 Z1426 32),Z5543,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2198,(R (R Z6823 u68 68) u85 85),Z2198,Z2198⟩,⟨Z3052,(R Z7258 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z742,Z4927,Z742,Z742⟩,⟨(R u32 Z1635 32),Z6074,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2332,Z6932,Z2332,Z2332⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩,⟨⟨Z1016,Z5061,Z1016,Z1016⟩,⟨(R Z1867 u68 68),Z6377,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7044 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3649,Z7493,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3870,(R Z7647 u85 85),(R Z299 u66 66)⟩,⟨(R u89 Z1299 89),Z5263,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u48 Z2050 48),(R Z6764 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2844 55),(R Z7192 u74 74),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z569,Z4804,Z7796,Z569⟩,⟨Z1480,(R Z5703 u126 126),Z1480,Z1480⟩,⟨Z2229,(R Z6851 u68 68),Z2229,Z2229⟩,⟨(R Z3104 u128 128),(R Z7277 u74 74),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4945,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6175 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,Z6958,Z2348,Z2348⟩,⟨Z3447,Z7386,Z3447,Z3447⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5091,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1906,Z6533,Z1906,Z1906⟩,⟨Z2645,Z7068,Z2645,Z2645⟩,⟨Z3703,Z7524,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3767,Z7551,(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1144 u85 85),(R Z5146 u126 126),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1955,Z6703,Z1955,Z1955⟩,⟨(R Z2680 u114 114),(R Z7111 u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z359,Z4392,(R Z7672 u85 85),Z359⟩,⟨Z1368,(R Z5308 u126 126),Z1368,Z1368⟩,⟨Z2133,(R Z6790 u68 68),Z2133,Z2133⟩,⟨Z2958,(R (R Z7215 u74 74) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z654,Z4860,Z654,Z654⟩,⟨(R u32 Z1533 32),(R (R Z5962 u68 68) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6888,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3250 127),Z7311,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4977 u126 126),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z6270,Z1796,Z1796⟩,⟨(R u48 Z2410 48),Z6994,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3515,Z7416,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z158,Z3821,Z7589,Z158⟩,⟨(R (R Z1197 u85 85) u119 119),Z5198,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1976,(R Z6730 u68 68),Z1976,Z1976⟩,⟨Z2734,Z7143,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z450 65),(R Z4749 u126 126),Z7745,(R u65 Z450 65)⟩,⟨(R u89 Z1401 89),Z5393,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2167,(R Z6809 u68 68),Z2167,Z2167⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R Z7235 u74 74) u85 85),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R Z718 u74 74),Z4910,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1599 96),(R Z6026 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,(R Z6911 u74 74),Z2313,Z2313⟩,⟨Z3331,(R Z7336 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z988 u81 81),(R Z5019 u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,⟨(R u48 Z2471 48),Z7019,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3613,Z7452,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z263,Z3854,Z7609,Z263⟩,⟨(R u96 Z1238 96),Z5231,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u119 119),(R (R Z6750 u68 68) u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2785 u114 114) u126 126),(R Z7178 u74 74),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4774,Z7770,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5562,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R (R Z6828 u68 68) u85 85),Z2205,Z2205⟩,⟨Z3075,(R Z7263 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z749,Z4931,Z749,Z749⟩,⟨(R u32 Z1642 32),Z6114,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2336,Z6939,Z2336,Z2336⟩,⟨Z3425,Z7365,Z3425,Z3425⟩⟩,⟨⟨Z1024,Z5067,Z1024,Z1024⟩,⟨Z1871,Z6409,Z1871,Z1871⟩,⟨(R u113 Z2515 113),(R Z7050 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3661,Z7500,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z310,Z3874,(R Z7652 u85 85),Z310⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5268,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2065 112),(R Z6769 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2887 u119 119) u128 128),(R Z7196 u74 74),(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩⟩,⟨⟨Z591,(R Z4811 u126 126),Z7811,Z591⟩,⟨(R u89 Z1498 89),Z5733,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2233,(R Z6857 u68 68),Z2233,Z2233⟩,⟨(R (R Z3127 u57 57) u63 63),(R Z7286 u74 74),(R (R Z3127 u57 57) u63 63),(R (R Z3127 u57 57) u63 63)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4949,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,(R Z6182 u74 74),Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z6964,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3455,Z7395,Z3455,Z3455⟩⟩,⟨⟨Z1101,Z5098,Z1101,Z1101⟩,⟨Z1919,Z6546,Z1919,Z1919⟩,⟨(R (R Z2650 u50 50) u51 51),Z7076,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3708,Z7529,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36917 ok36917)

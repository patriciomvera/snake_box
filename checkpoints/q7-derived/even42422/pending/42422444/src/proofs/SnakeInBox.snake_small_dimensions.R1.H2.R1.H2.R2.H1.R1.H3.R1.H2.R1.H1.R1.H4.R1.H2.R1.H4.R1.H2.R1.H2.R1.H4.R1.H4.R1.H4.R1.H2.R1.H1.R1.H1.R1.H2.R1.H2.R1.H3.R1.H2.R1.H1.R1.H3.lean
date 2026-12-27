import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s31167 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7600815242275805528080) (lf 90117) (lf 90117)) (node (lf 1107989974287311026) (lf 8855337970971087274030) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564368581) (lf 1157554857613033508) (lf 14564368581) (lf 14564368581)) (node (lf 16309182643) (lf 7231862351899992031258) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028833030774806) (lf 6862945485923151052828) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12684992669) (lf 9150503897146556252218) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1157560359734657128) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 8781713118765142343716) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12080971941) (lf 9297915704756752678942) (lf 12080971941) (lf 12080971941)) (node (lf 14228750533) (lf 9298276025712291807322) (lf 14228750533) (lf 14228750533)) (node (lf 2105567) (lf 15972810774) (lf 2105567) (lf 2105567)) (lf 9445881521099733975230)) (node (node (lf 1450033) (lf 7600959370658021179432) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 15570575464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 134154512400466) (lf 130307900154029) (lf 130307900154029)) (lf 3490121))) (node (node (node (lf 1812045835) (lf 9372026932528314974224) (lf 1812045835) (lf 1812045835)) (node (lf 12416622761) (lf 9298122879135705120814) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 130850541649958) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664330421) (lf 1107970178647638042) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102265185861787) (lf 6862999529118679597084) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 9395421196) (lf 6241820701) (lf 6241820701)) (node (lf 140204713140459) (lf 1071986461069115430) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 128104984289445) (lf 7379535385880762466334) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638143177) (lf 137449759055994) (lf 15638143177) (lf 15638143177)) (node (lf 16040927463) (lf 11006165028) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 16174686353) (lf 8855401018067335692328) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 17247289366) (lf 1712209) (lf 1712209)) (node (lf 69276682272814) (lf 137455463252086) (lf 69276682272814) (lf 69276682272814)) (lf 3440993))) (node (node (node (lf 112710479126669) (lf 7600842268271616311320) (lf 112710479126669) (lf 112710479126669)) (node (lf 8254873651) (lf 9372026952319524274228) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 1157559256599134258) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672243) (lf 9076743924857162055706) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8117414157133615939724) (lf 8855274910680699322396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 8855419052257054507084) (lf 401441) (lf 401441)) (node (lf 6376087583) (lf 945832893064855564) (lf 6376087583) (lf 6376087583)) (node (lf 68727732019261) (lf 9076843017243103920178) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7315234853) (lf 8043708244528061857822) (lf 7315234853) (lf 7315234853)) (node (lf 128656686547147) (lf 945844441829752844) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835915977) (lf 15838576678) (lf 136904835915977) (lf 136904835915977)) (lf 3440925)) (node (node (lf 64325255864371) (lf 9150503889449974857772) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948557) (lf 84671052693530) (lf 16174948557) (lf 16174948557)) (node (lf 8855513644349823500462) (lf 1071946878649925654) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473785))) (node (node (node (lf 14295474329) (lf 6346391615862070296604) (lf 14295474329) (lf 14295474329)) (node (lf 1126004372998078618) (lf 9150548930943806783542) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626341195859) (lf 1157552661139882058) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372063017957968363702) (lf 1044925280483065892) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270353) (lf 8043744272225569259548) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 8855401042256591503444) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 8707809035685718540300) (lf 17114587295) (lf 17114587295)) (node (lf 69827243729007) (lf 9224416983027188301898) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1062952877763625100) (lf 9372026940224896368670) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 2105382) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 127556503011396) (lf 16040943819) (lf 16040943819)) (lf 3424565)) (node (node (lf 9002857885867424759972) (lf 9297969756748374245422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133055538446547) (lf 1157555956453589018) (lf 133055538446547) (lf 133055538446547)) (node (lf 132507192107185) (lf 945866977925742614) (lf 132507192107185) (lf 132507192107185)) (lf 3539327)))) (node (node (node (node (lf 4630814725) (lf 7600833256674315042832) (lf 4630814725) (lf 4630814725)) (node (lf 3825655849) (lf 9298077843139431333934) (lf 3825655849) (lf 3825655849)) (node (lf 16443416773) (lf 1125990077601628196) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867061) (lf 8707601877799440515098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 7895963154052764991516) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9371873833230728282170) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 1157559260491448428) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302006923448) (lf 9224443983734231646244) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3087335463) (lf 7600842271570151194654) (lf 3087335463) (lf 3087335463)) (node (lf 639048) (lf 9372081028500401651824) (lf 639048) (lf 639048)) (node (lf 2105565) (lf 90170288537626) (lf 2105565) (lf 2105565)) (lf 1056895)) (node (node (lf 3288702993) (lf 9371846801737359360040) (lf 3288702993) (lf 3288702993)) (node (lf 6375989323) (lf 17248927854) (lf 6375989323) (lf 6375989323)) (node (lf 139104127393965) (lf 130857453863016) (lf 139104127393965) (lf 139104127393965)) (lf 3359055))) (node (node (node (lf 5033385995) (lf 6862891440528599253016) (lf 5033385995) (lf 5033385995)) (node (lf 16711622809) (lf 9150666020136072118318) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101266) (lf 141303753916454) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135041812513849524) (lf 8707664928194223816730) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 119859250970779) (lf 7822239228152575868956) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325167) (lf 8855365006862502707272) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 97865930522636) (lf 14832853205) (lf 14832853205)) (node (lf 138005018534075) (lf 9002893911361545863218) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 15637881001) (lf 7896044219945569435678) (lf 15637881001) (lf 15637881001)) (node (lf 50032947060747) (lf 17248124940) (lf 50032947060747) (lf 50032947060747)) (node (lf 1908841) (lf 115459727441956) (lf 1908841) (lf 1908841)) (lf 3408145)) (node (node (lf 3892740147) (lf 9372026945722454507560) (lf 3892740147) (lf 3892740147)) (node (lf 5436465169) (lf 141302814277654) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058063) (lf 945840589646282774) (lf 132507192058063) (lf 132507192058063)) (lf 3539297))) (node (node (node (lf 112160656195725) (lf 9371765728147973521432) (lf 112160656195725) (lf 112160656195725)) (node (lf 103916399648923) (lf 9298059833138968330294) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 1157552660737228868) (lf 14564384921) (lf 14564384921)) (node (lf 140204444672215) (lf 9003056027753991962650) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431767) (lf 7896107269240841109532) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564857) (lf 9372026965513663807564) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 1125976880844029964) (lf 8523604047) (lf 8523604047)) (node (lf 114852675792889672658419804) (lf 9002920942854914785348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 90673421238059478307602444) (lf 8043735266125826129950) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 1157555955514064908) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803241) (lf 16778215462) (lf 136905372803241) (lf 136905372803241)) (lf 3440927)) (node (node (lf 11363716799950966136868) (lf 9371873825534146887724) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 1157522971104264218) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 127550328455190) (lf 1974385) (lf 1974385)) (lf 3391869))) (node (node (node (lf 14228357272) (lf 6862900449926877265948) (lf 14228357272) (lf 14228357272)) (node (lf 8389107771) (lf 9150666024534118629430) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 1157560357721391178) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372058511608756486326) (lf 7231925407792333471780) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319057) (lf 8855419025868775440412) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 9372026969911710318676) (lf 46734412161093) (lf 46734412161093)) (node (lf 778273) (lf 9076897039547911536652) (lf 778273) (lf 778273)) (node (lf 69826975227967) (lf 8707908153360427843666) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 7449485359) (lf 7379481348182792060968) (lf 7449485359) (lf 7449485359)) (node (lf 130306960629963) (lf 17248436274) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 135253084520516) (lf 68727060930637) (lf 68727060930637)) (lf 3359035)) (node (node (lf 65424767508519) (lf 8855256906177794457646) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045651) (lf 1125984577896005658) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445818464107209818288) (lf 1044950569250865174) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1646737) (lf 9371765723749927010320) (lf 1646737) (lf 1646737)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 141300398063654) (lf 65426915254355) (lf 65426915254355)) (node (lf 68177774944308) (lf 9224110711864247484442) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 50031738724379) (lf 6862963500321660567580) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 8043744288718243676218) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1157559260625666158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827377979451) (lf 1071954575231434790) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 26940786663461) (lf 6863008537417445982238) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028805) (lf 141300398063649) (lf 7047028805) (lf 7047028805)) (node (lf 1777825) (lf 111061009776666) (lf 1777825) (lf 1777825)) (lf 2105599)) (node (node (lf 7583703057) (lf 8855364989270316662824) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 16510099574) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930401964) (lf 130857722298476) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3424597))) (node (node (node (lf 42332338626565) (lf 7379409281792660979736) (lf 42332338626565) (lf 42332338626565)) (node (lf 4094124059) (lf 9372080992216517935150) (lf 4094124059) (lf 4094124059)) (node (lf 5973401673) (lf 1157532868319674418) (lf 5973401673) (lf 5973401673)) (node (lf 69827109511223) (lf 7748515301152875118618) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958042) (lf 9297978754052024352796) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516145) (lf 9298122893429356281928) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 127552744914956) (lf 14832804045) (lf 14832804045)) (node (lf 9372081034555501002938) (lf 8707773027779420438578) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3959808011) (lf 9297996769550045495326) (lf 3959808011) (lf 3959808011)) (node (lf 49483124137994) (lf 738678858970333196) (lf 49483124137994) (lf 49483124137994)) (node (lf 66527500509225) (lf 134151425392676) (lf 66527500509225) (lf 66527500509225)) (lf 3522833)) (node (node (lf 133603213615283) (lf 9297942734051098345516) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965257) (lf 141303216979990) (lf 7583965257) (lf 7583965257)) (node (lf 132507191861423) (lf 1107970178647539734) (lf 132507191861423) (lf 132507191861423)) (lf 3457393))) (node (node (node (lf 1187857) (lf 9371873814539030609944) (lf 1187857) (lf 1187857)) (node (lf 138001528610995) (lf 7896134305132256542774) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 1157555959272161348) (lf 16711885001) (lf 16711885001)) (node (lf 136905775308983) (lf 9003083049351756234778) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 104464343359642) (lf 8855355975473992138780) (lf 104464343359642) (lf 104464343359642)) (node (lf 1548473) (lf 8855401038958056620110) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 738667307253137420) (lf 14967070927) (lf 14967070927)) (node (lf 114852675792886373586534460) (lf 9003074065242245660740) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103915460010125) (lf 8855401012569777553438) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1125988426924900364) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465768) (lf 127555295051826) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457321)) (node (node (lf 134702322573477) (lf 9150566939844758159404) (lf 134702322573477) (lf 134702322573477)) (node (lf 6040485971) (lf 945840589646340122) (lf 6040485971) (lf 6040485971)) (node (lf 62129722695761) (lf 135247849373718) (lf 62129722695761) (lf 62129722695761)) (lf 3506557))) (node (node (node (lf 30238650343447) (lf 7822131141761518780444) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 9372062982216054931510) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 1157555960211685458) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393785) (lf 9224173767756588924964) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 29140078338053) (lf 9372026939125384740892) (lf 29140078338053) (lf 29140078338053)) (node (lf 41786274258948) (lf 9150666042126304673878) (lf 41786274258948) (lf 41786274258948)) (node (lf 1056857) (lf 11006148630) (lf 1056857) (lf 1056857)) (node (lf 115457138711701987074490430) (lf 9003074085033454960744) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7449600047) (lf 8855220874082240544808) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 17248583748) (lf 114912724033677) (lf 114912724033677)) (node (lf 68177238007884) (lf 129755928952906) (lf 68177238007884) (lf 68177238007884)) (lf 3375425)) (node (node (lf 65424633258023) (lf 7379535394676855488558) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230532) (lf 141298250334244) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846332147) (lf 1126015363751493654) (lf 16846332147) (lf 16846332147)) (lf 8855139796094808195088)))) (node (node (node (node (lf 13490135185) (lf 9371864802941729341456) (lf 13490135185) (lf 13490135185)) (node (lf 8120639513) (lf 9150539919346505515054) (lf 8120639513) (lf 8120639513)) (node (lf 5839151127) (lf 127550328455201) (lf 5839151127) (lf 5839151127)) (node (lf 139104664576181) (lf 1044919782924927002) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 405355854179819530) (lf 7822203199355556839452) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 8523341855) (lf 9298140900131284402234) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 1157560360539963508) (lf 8389369947) (lf 8389369947)) (node (lf 69277555056698) (lf 1108000964973576230) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 57727649128485) (lf 7896026205547059920926) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399365) (lf 141303216980001) (lf 14027399365) (lf 14027399365)) (node (lf 1925351) (lf 130852219371546) (lf 1925351) (lf 1925351)) (lf 3416479)) (node (node (lf 11879686313) (lf 7896161319033439420456) (lf 11879686313) (lf 11879686313)) (node (lf 130855844045002) (lf 88521021014038) (lf 130855844045002) (lf 130855844045002)) (node (lf 69826572574767) (lf 134156391448686) (lf 69826572574767) (lf 69826572574767)) (lf 3539287))) (node (node (node (lf 42334217674757) (lf 9297870665461944008728) (lf 42334217674757) (lf 42334217674757)) (node (lf 4228341787) (lf 9371864822732938641460) (lf 4228341787) (lf 4228341787)) (node (lf 8120901717) (lf 1044932980890206258) (lf 8120901717) (lf 8120901717)) (node (lf 69277286588470) (lf 8560235090792355086362) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 12684861595) (lf 7600896313666168111132) (lf 12684861595) (lf 12684861595)) (node (lf 499761) (lf 9372081006510169096264) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 135249326424076) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 8781596032871411892274) (lf 2072701) (lf 2072701))) (node (node (lf 3892690954) (lf 9298059819944828796958) (lf 3892690954) (lf 3892690954)) (node (lf 129207314784459) (lf 1157522970164740108) (lf 129207314784459) (lf 129207314784459)) (node (lf 65977744687144) (lf 13153894438) (lf 65977744687144) (lf 65977744687144)) (lf 3490073)) (node (node (lf 133053122248883) (lf 7527109346167288709164) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 141303753916438) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452463) (lf 882795691481792534) (lf 140203773452463) (lf 140203773452463)) (lf 3375481))) (node (node (node (lf 11879456909) (lf 9372026936926361485336) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261234) (lf 7896161326730020814902) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 51133398278171) (lf 1126007669787672644) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204310323383) (lf 9224480007033692536858) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1318945) (lf 9298086840443081441308) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 7748434228663000907788) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345000124) (lf 8707809069770579001418) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 846773498580074636) (lf 9150566932148176764958) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 11006148641) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 135251876560946) (lf 16040960235) (lf 16040960235)) (lf 3359023)) (node (node (lf 12685058213) (lf 9372026947921477763116) (lf 12685058213) (lf 12685058213)) (node (lf 133605361377491) (lf 1062938033081122842) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991998988336) (lf 945863679390810134) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408255))) (node (node (node (lf 47282624069655) (lf 9150296715071022415900) (lf 47282624069655) (lf 47282624069655)) (node (lf 16980091067) (lf 9298059835337991585850) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 1157562557281550418) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445145505848) (lf 9224281854147646013476) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 28590255415300) (lf 7600815249972386922526) (lf 28590255415300) (lf 28590255415300)) (node (lf 116561924391109) (lf 9372081014206750490710) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 13556596758) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 140204578824415)) (node (node (lf 15973351599) (lf 7822239234749645635624) (lf 15973351599) (lf 15973351599)) (node (lf 130306960629901) (lf 14094180434) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 137452510462026) (lf 132507057873101) (lf 132507057873101)) (lf 3506497)) (node (node (lf 93696104730989123407855638) (lf 9150422825756193669166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804051) (lf 1157536165915082788) (lf 14832804051) (lf 14832804051)) (node (lf 16577880275) (lf 1126029657402867734) (lf 16577880275) (lf 16577880275)) (lf 7822131135164449013776))))) (node (node (node (node (node (lf 81924) (lf 7895963147455695224848) (lf 81924) (lf 81924)) (node (lf 1107989974287311026) (lf 9150485876150976970798) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16443449557) (lf 1157555957124677668) (lf 16443449557) (lf 16443449557)) (node (lf 9224480056519836713138) (lf 7453223280784909303834) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933719577) (lf 7379454319987958022172) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091053) (lf 9371864826031473524794) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356763) (lf 1126027460996972648) (lf 138003676356763) (lf 138003676356763)) (node (lf 136905775456441) (lf 9076861023945032040484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12081004709) (lf 6862963501421172195358) (lf 12081004709) (lf 12081004709)) (node (lf 5839118409) (lf 9372063002007264231514) (lf 5839118409) (lf 5839118409)) (node (lf 1826977) (lf 16375513110) (lf 1826977) (lf 1826977)) (lf 9445881521099197104318)) (node (node (lf 3288719401) (lf 7896107275837910876200) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 17248878696) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 135254024044626) (lf 139104396091597) (lf 139104396091597)) (lf 3539273))) (node (node (node (lf 106507) (lf 9372080975723843518480) (lf 106507) (lf 106507)) (node (lf 16711622837) (lf 9371909855430677545006) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 141303216980006) (lf 135804653068499) (lf 135804653068499)) (node (lf 1135043461982863572) (lf 7231925402294775332890) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 119857371906203) (lf 8043591149838238384156) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819292335) (lf 9298276008120105762874) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 84671790792716) (lf 8389369933) (lf 8389369933)) (node (lf 139105067163867) (lf 1099008059235991590) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12416524453) (lf 7527109338470707314718) (lf 12416524453) (lf 12416524453)) (node (lf 1044953874766045380) (lf 9395511308) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16577798375) (lf 97867541135396) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 1466419) (lf 9298122875837170237480) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 97867339808790) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 738675003700232214) (lf 140203907735787) (lf 140203907735787)) (lf 3473761))) (node (node (node (lf 112711552868493) (lf 7379517368183718068248) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924949019) (lf 8043618185729653817398) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 1157560356110778418) (lf 14564384981) (lf 14564384981)) (node (lf 136905775538391) (lf 9224317877447106904090) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 34636696870935) (lf 9150422815860589019164) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056817) (lf 9298140910026889052236) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 1071933684510277644) (lf 6376054863) (lf 6376054863)) (node (lf 68727731888189) (lf 9224434984231558283314) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 7315365933) (lf 9298086841542593069086) (lf 7315365933) (lf 7315365933)) (node (lf 128657491853515) (lf 1157540562351046668) (lf 128657491853515) (lf 128657491853515)) (node (lf 136904835915945) (lf 15972810790) (lf 136904835915945) (lf 136904835915945)) (lf 3473693)) (node (node (lf 64325524299827) (lf 9371864818334892130348) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 141297579245594) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762365821102) (lf 1107975676205760534) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3506553))) (node (node (node (lf 14295670937) (lf 6420178592157042720796) (lf 14295670937) (lf 14295670937)) (node (lf 4094124085) (lf 9298122883533751631926) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 1157554860163170378) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372063017957968232630) (lf 1062939679260983332) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1319071) (lf 8855401011470265925660) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 9298122900026426048596) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 9002956940865608237068) (lf 778333) (lf 778333)) (node (lf 69827243663455) (lf 9003083075740035301450) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8707709976289488437388) (lf 9372080983420424912926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 11945787425) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 129755526299716) (lf 16846250187) (lf 16846250187)) (lf 3359031)) (node (node (lf 1499191) (lf 7600878309163263246382) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1157559254988521498) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1062960569982205974) (lf 132507192074417) (lf 132507192074417)) (lf 6715299469142098378768)))) (node (node (node (node (lf 1170973288927690757) (lf 8043555114444149587984) (lf 1170973288927690757) (lf 1170973288927690757)) (node (lf 3825655833) (lf 9371864819434403758126) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 97859890626593) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 8781388854094412939290) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17044376608779) (lf 8043537106642709839900) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228341791) (lf 8043735281518988918842) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 1108015261510713452) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854496202495295672) (lf 882803388063301670) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3624206375) (lf 8043564129339985739806) (lf 3624206375) (lf 3624206375)) (node (lf 704584) (lf 9372081032898448162936) (lf 704584) (lf 704584)) (node (lf 1810593) (lf 10335076378) (lf 1810593) (lf 1810593)) (lf 1056893)) (node (node (lf 7583703085) (lf 9371864816135868874792) (lf 7583703085) (lf 7583703085)) (node (lf 7449731147) (lf 16375881844) (lf 7449731147) (lf 7449731147)) (node (lf 1135039063399416012) (lf 134155988795496) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3539279))) (node (node (node (lf 614411) (lf 7895909108658213191704) (lf 614411) (lf 614411)) (node (lf 1531963) (lf 9298239972726016966702) (lf 1531963) (lf 1531963)) (node (lf 135254830153943) (lf 137449758998566) (lf 135254830153943) (lf 135254830153943)) (node (lf 1135043461982617780) (lf 9002812833374113513498) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1286173) (lf 7896026204447548293148) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9150512912042392404040) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 107761535320076) (lf 14832853197) (lf 14832853197)) (node (lf 138004481663163) (lf 9224254840246463135794) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1044936280432255140) (lf 8043618172535514284062) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 50033081278475) (lf 88520081457164) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642313) (lf 127554355527716) (lf 66528037642313) (lf 66528037642313)) (lf 3440913)) (node (node (lf 3892756531) (lf 9372080988917983051816) (lf 3892756531) (lf 3892756531)) (node (lf 5436448841) (lf 129753177489430) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 1044919782924828694) (lf 132507192058031) (lf 132507192058031)) (lf 3375473))) (node (node (node (lf 112161729937549) (lf 8043618169236979400728) (lf 112161729937549) (lf 112161729937549)) (node (lf 138001394393267) (lf 9371846809433940754486) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368585) (lf 1062957275004371012) (lf 14564368585) (lf 14564368585)) (node (lf 140204444672183) (lf 9076843004048964386842) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798358) (lf 8043681221830785957916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 9298276018015710412876) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 6567734521552385032204) (lf 6375989279) (lf 6375989279)) (node (lf 114852675792889672658419772) (lf 9076707919149887209540) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318390243469) (lf 8855392005370522796062) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 1098966829160628236) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789159081) (lf 107764085456946) (lf 132506789159081) (lf 132506789159081)) (lf 3490079)) (node (node (lf 12416622771) (lf 7896161321232462676012) (lf 12416622771) (lf 12416622771)) (node (lf 50033618231379) (lf 882794047985975322) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 129749620146198) (lf 62129856946281) (lf 62129856946281)) (lf 3416479))) (node (node (node (lf 14228553880) (lf 7379409283991684235292) (lf 14228553880) (lf 14228553880)) (node (lf 4094074909) (lf 9298239977124063477814) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 1157562556744679498) (lf 67626072629275) (lf 67626072629275)) (node (lf 2039929) (lf 7453286336677250744356) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 9372081013107238862932) (lf 46734143692805) (lf 46734143692805)) (node (lf 761945) (lf 9224470992137856385036) (lf 761945) (lf 761945)) (node (lf 115457138711704186634747966) (lf 9003056058540317540434) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 61026184060967) (lf 7600842277067709333544) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793849485) (lf 13153894433) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 137452107808836) (lf 68727060930605) (lf 68727060930605)) (lf 3391803)) (node (node (lf 65424767508503) (lf 9150404811357684154414) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 1157562553523453978) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464106941382832) (lf 1071972167417741334) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1384601) (lf 8043618164838932889616) (lf 1384601) (lf 1384601)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 6376054867) (lf 141300800765990) (lf 6376054867) (lf 6376054867)) (node (lf 65978550091828) (lf 801725399423041562) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 50029859659787) (lf 8043555121041219354652) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341879) (lf 8855401027962940342330) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 1157560360137310318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727731871803) (lf 1098976173398310950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31338833174565) (lf 7379517371482252951582) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047094345) (lf 141300800765985) (lf 7047094345) (lf 7047094345)) (node (lf 2105553) (lf 115459056353306) (lf 2105553) (lf 2105553)) (lf 2105597)) (node (node (lf 11879702701) (lf 9150512894450206359592) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 17248993398) (lf 131406606491851) (lf 131406606491851)) (node (lf 1135039063399170220) (lf 134156257230956) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3490133))) (node (node (node (lf 24740957921293) (lf 7600770210677578252312) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254890043) (lf 9371765743541136310324) (lf 8254890043) (lf 8254890043)) (node (lf 8120901719) (lf 1157536166854606898) (lf 8120901719) (lf 8120901719)) (node (lf 66528440148023) (lf 8781532969282489057306) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 9371765730346996776988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516129) (lf 9298239987019668127816) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 129751768203276) (lf 16980353237) (lf 16980353237)) (node (lf 9372081034554964132026) (lf 9224281861844227407922) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3892690988) (lf 9371783745845017919518) (lf 3892690988) (lf 3892690988)) (node (lf 49483258355722) (lf 88520081588236) (lf 49483258355722) (lf 49483258355722)) (node (lf 65978214719560) (lf 135250937036836) (lf 65978214719560) (lf 65978214719560)) (lf 3408153)) (node (node (lf 133603213631667) (lf 9371729710346070769708) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 134151224066070) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485263) (lf 1125984577425457174) (lf 140203773485263) (lf 140203773485263)) (lf 3482023))) (node (node (node (lf 10035389090458612408332) (lf 7896161310237346398232) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001528610971) (lf 9150512902146787754038) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 1098986072023400516) (lf 16711884953) (lf 16711884953)) (node (lf 140204310421719) (lf 9076870025646728658970) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 999903581619609754) (lf 9371864809538799108124) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548465) (lf 9150548944137946316878) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 8781388846397831544844) (lf 17114587355) (lf 17114587355)) (node (lf 139105067245805) (lf 9224471022924181962820) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 130304812884133) (lf 9298122870339612098590) (lf 130304812884133) (lf 130304812884133)) (node (lf 59929625469003) (lf 2105366) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080992019110232232) (lf 129754318340146) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506473)) (node (node (lf 16443154611) (lf 9298140892434703007788) (lf 16443154611) (lf 16443154611)) (node (lf 6040502355) (lf 945844442769276954) (lf 6040502355) (lf 6040502355)) (node (lf 62129722695729) (lf 909824986230177814) (lf 62129722695729) (lf 62129722695729)) (lf 3539325))) (node (node (node (lf 47830836387863) (lf 7895918118056491204636) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 9372080996614564446262) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 1157559258746617938) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440295513) (lf 7748542328248197529636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 28590255439909) (lf 9372062967922403770396) (lf 28590255439909) (lf 28590255439909)) (node (lf 46184320770052) (lf 9298239994716249522262) (lf 46184320770052) (lf 46184320770052)) (node (lf 729121) (lf 311318) (lf 729121) (lf 729121)) (node (lf 140204578889967) (lf 9224435013918372233320) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11142328850567662002214) (lf 9150368779262130241576) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130306155323533) (lf 13557309514) (lf 130306155323533) (lf 130306155323533)) (node (lf 68177238007852) (lf 130855440597066) (lf 68177238007852) (lf 68177238007852)) (lf 3408193)) (node (node (lf 65424633258007) (lf 7600896323561772761134) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 801730896981164065) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 1071984262045827094) (lf 16443662547) (lf 16443662547)) (lf 6198817656675055681552)))) (node (node (node (node (lf 13490266257) (lf 9298086833846011674640) (lf 13490266257) (lf 13490266257)) (node (lf 12416639157) (lf 9298113871936450363438) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 127552006717478) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 1062934181702844442) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 405355854314037258) (lf 7895990175650529263644) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 12819325111) (lf 9371927876426256826426) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1157562559563251828) (lf 6241869853) (lf 6241869853)) (node (lf 68177976049722) (lf 1062977062656868390) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 10920940896786848227366) (lf 8043600158137004769310) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107668906181) (lf 141303619682337) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990887) (lf 134150754304026) (lf 1990887) (lf 1990887)) (lf 3424517)) (node (node (lf 11879686289) (lf 8855392010868080934952) (lf 11879686289) (lf 11879686289)) (node (lf 1071978771065200842) (lf 90170758299670) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 62129856700463) (lf 135255903092846) (lf 62129856700463) (lf 62129856700463)) (lf 3359067))) (node (node (node (lf 42334217805837) (lf 9371657641756916432920) (lf 42334217805837) (lf 42334217805837)) (node (lf 8254906427) (lf 8855364995867386429492) (lf 8254906427) (lf 8254906427)) (node (lf 5973385241) (lf 1157552659529269298) (lf 5973385241) (lf 5973385241)) (node (lf 567519531733008438) (lf 8707809043382299934746) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 121506572230797) (lf 7822257242551085383708) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056829) (lf 8855365009061525962828) (lf 1056829) (lf 1056829)) (node (lf 6376087639) (lf 137448349712396) (lf 6376087639) (lf 6376087639)) (node (lf 68727732084845) (lf 9002956961756329164850) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1417261) (lf 8043699237328807100446) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 882794047046451212) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 13556596774) (lf 136905372803303) (lf 136905372803303)) (lf 3522841)) (node (node (lf 133053390684339) (lf 8043618180232095678508) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 137449758998550) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 945846087204503574) (lf 140203773255855) (lf 140203773255855)) (lf 3408249))) (node (node (node (lf 14026940557) (lf 9372062965723380514840) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029082) (lf 9298113876334496874550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398212635) (lf 1157562556342026308) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310192311) (lf 801730896981180452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 7896161312436369653788) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 9298239990318203011150) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 9224173754562449391628) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513899808129212) (lf 9224317903835385970762) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1062952877965025444) (lf 9298140884738121613342) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114897932) (lf 11007172644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 137450899849266) (lf 16846266603) (lf 16846266603)) (lf 3506479)) (node (node (lf 134702859460773) (lf 9372062976718496792620) (lf 134702859460773) (lf 134702859460773)) (node (lf 119861130461395) (lf 1157554856941944858) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279995991730552880) (lf 1098986069003108374) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3441023))) (node (node (node (lf 47282624118807) (lf 9297870667660967264284) (lf 47282624118807) (lf 47282624118807)) (node (lf 12685058221) (lf 9371846811632964010042) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 1157554862176436328) (lf 122610245066955) (lf 122610245066955)) (node (lf 113643749955257345633878072) (lf 8781596025174830497828) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517413531813) (lf 7822176178857304195102) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924391109) (lf 9150666044325327929434) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 14093533206) (lf 1827037) (lf 1827037)) (lf 140204578824383)) (node (node (lf 130854635831471) (lf 9297978760649094119464) (lf 130854635831471) (lf 130854635831471)) (node (lf 8707854109071898132676) (lf 14093918290) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 127557442535506) (lf 132507057873069) (lf 132507057873069)) (lf 3522881)) (node (node (lf 93696104730989123407757334) (lf 9297996778346138517550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 945846092506480676) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 1126034055449444374) (lf 16577880243) (lf 16577880243)) (lf 7895918111459421437968))))) (node (node (node (node (node (lf 2483134469) (lf 9297915697060171284496) (lf 2483134469) (lf 2483134469)) (node (lf 135252682408119) (lf 9298059828740921819182) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832804037) (lf 1157559255659610148) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 7748371185964799000602) (lf 2007157) (lf 2007157))) (node (node (lf 1515673) (lf 7600815248872875294748) (lf 1515673) (lf 1515673)) (node (lf 1564735) (lf 8043708259921224646714) (lf 1564735) (lf 1564735)) (node (lf 138003407855819) (lf 1157562558757945448) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238745) (lf 9003083054849314373668) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 30239724216359) (lf 8043555122140730982430) (lf 30239724216359) (lf 30239724216359)) (node (lf 5772001352) (lf 9298276037806919712880) (lf 5772001352) (lf 5772001352)) (node (lf 1810649) (lf 16509747222) (lf 1810649) (lf 1810649)) (lf 9445881518900173848766)) (node (node (lf 3288719377) (lf 8855337967672552390696) (lf 3288719377) (lf 3288719377)) (node (lf 5436465227) (lf 15839010924) (lf 5436465227) (lf 5436465227)) (node (lf 139104396091565) (lf 137453047332946) (lf 139104396091565) (lf 139104396091565)) (lf 3391821))) (node (node (node (lf 5033271307) (lf 5829873772398985314328) (lf 5033271307) (lf 5033271307)) (node (lf 12416524441) (lf 9298140893534214635566) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101266) (lf 134148203528225) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135043461982863540) (lf 7748434236359582302234) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 981886983952629915) (lf 6863008536317934354460) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 9372062984415078187066) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 90169349013516) (lf 6241755165) (lf 6241755165)) (node (lf 139105067163835) (lf 1099009158747635750) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 128105521160357) (lf 7600896314765679738910) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 10805673996) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 107763145932836) (lf 16577847527) (lf 16577847527)) (lf 3383707)) (node (node (lf 32439284441139) (lf 9371909852132142661672) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 107762944606230) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090799) (lf 84664945688598) (lf 132507192090799) (lf 132507192090799)) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 7600878297068635340824) (lf 112711552966797) (lf 112711552966797)) (node (lf 8254873627) (lf 9297996782744185028662) (lf 8254873627) (lf 8254873627)) (node (lf 14564384969) (lf 1157562555134066738) (lf 14564384969) (lf 14564384969)) (node (lf 136905775538359) (lf 8707908122574102265882) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52228882915351) (lf 9297996768450533867548) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 9371927886321861476428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 1098955282677153804) (lf 8523604055) (lf 8523604055)) (node (lf 68727329366109) (lf 9224471013028577312818) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7315234829) (lf 9371873817837565493278) (lf 7315234829) (lf 7315234829)) (node (lf 128657491869899) (lf 1157552656979132428) (lf 128657491869899) (lf 128657491869899)) (node (lf 128108608430249) (lf 16375513126) (lf 128108608430249) (lf 128108608430249)) (lf 3490077)) (node (node (lf 64324987412517) (lf 8855364991469339918380) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 801725399423000602) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762097385646) (lf 107756703236118) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539321))) (node (node (node (lf 14295670941) (lf 6641539521041959993372) (lf 14295670941) (lf 14295670941)) (node (lf 4094124077) (lf 9371909859828724056118) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 1157555959674814538) (lf 67626072694859) (lf 67626072694859)) (node (lf 9150697582724241866934) (lf 1071946878649942052) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319069) (lf 9298122869240100470812) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 9371909876321398472788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 9076743917160580661260) (lf 778329) (lf 778329)) (node (lf 69827243663423) (lf 9076897073632771997770) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1433647) (lf 6715398561528040243240) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 11946696754) (lf 130305886871749) (lf 130305886871749)) (node (lf 1126030764565946570) (lf 130855037943876) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3424567)) (node (node (lf 31339772796967) (lf 7822239238048180518958) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 1125984577425514522) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 1107996566926999574) (lf 132507057856721) (lf 132507057856721)) (lf 7895891089861657165840)))) (node (node (node (node (lf 1253521) (lf 7896026197850478526480) (lf 1253521) (lf 1253521)) (node (lf 8120639543) (lf 7896134300734210031662) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 141299189956646) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 9002749782979330211866) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673631771) (lf 9297915703657241051164) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 8855392020763685584954) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 1157560360003092588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1044932977064558630) (lf 2056315) (lf 2056315))) (node (node (lf 3624255527) (lf 6862999530218191224862) (lf 3624255527) (lf 3624255527)) (node (lf 704590) (lf 88520082333708) (lf 704590) (lf 704590)) (node (lf 1777873) (lf 97866870046746) (lf 1777873) (lf 1777873)) (lf 1056889)) (node (node (lf 3288670225) (lf 7822347321140702724136) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330891) (lf 17248977012) (lf 61029271330891) (lf 61029271330891)) (node (lf 1135039063399415980) (lf 135255500439656) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3375445))) (node (node (node (lf 1155085) (lf 8043483061248158040088) (lf 1155085) (lf 1155085)) (node (lf 4094124083) (lf 9298276001523035996206) (lf 4094124083) (lf 4094124083)) (node (lf 1777753) (lf 141304022384678) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 9076599809669085937690) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 8043600157037493141532) (lf 33537051025421) (lf 33537051025421)) (node (lf 516157) (lf 9298086864632337252424) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 111060070252556) (lf 16980353243) (lf 16980353243)) (node (lf 9372081034555501134042) (lf 7748542335944778924082) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3959808045) (lf 8855274911780210950174) (lf 3959808045) (lf 3959808045)) (node (lf 49483258363979) (lf 725164211797442572) (lf 49483258363979) (lf 49483258363979)) (node (lf 66528037642281) (lf 129753378816036) (lf 66528037642281) (lf 66528037642281)) (lf 3457297)) (node (node (lf 102816619602099) (lf 7600842279266732589100) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965261) (lf 141303082745878) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 1071941381091704854) (lf 140203907735759) (lf 140203907735759)) (lf 3408241))) (node (node (node (lf 112161730035853) (lf 8855274908481676066840) (lf 112161730035853) (lf 112161730035853)) (node (lf 138001394393243) (lf 9371864823832450269238) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 1157554859760517188) (lf 16711885013) (lf 16711885013)) (node (lf 136905775440087) (lf 8781713113267584204826) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613844549658) (lf 9371846795140289593372) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564833) (lf 9372062994310682837068) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 7748326142271943819276) (lf 8523603999) (lf 8523603999)) (node (lf 114852675792889672658288700) (lf 9002956971651933814852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 130304007577765) (lf 9298113863140357341214) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688581) (lf 1157559254048997388) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835670185) (lf 111062620389426) (lf 136904835670185) (lf 136904835670185)) (lf 3522847)) (node (node (lf 12685058227) (lf 9298122878036193493036) (lf 12685058227) (lf 12685058227)) (node (lf 49483795300435) (lf 1157532866709061658) (lf 49483795300435) (lf 49483795300435)) (node (lf 62129856946257) (lf 130849265991702) (lf 62129856946257) (lf 62129856946257)) (lf 3441021))) (node (node (node (lf 14228553884) (lf 7526983236581629083676) (lf 14228553884) (lf 14228553884)) (node (lf 8389107765) (lf 9372026953419035902006) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 1157552661676752978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393833) (lf 7748434241857140441124) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 24741763391493) (lf 9298140883638609985564) (lf 24741763391493) (lf 24741763391493)) (node (lf 46734412128261) (lf 8855419057754612645974) (lf 46734412128261) (lf 46734412128261)) (node (lf 761937) (lf 9224479999337111142412) (lf 761937) (lf 761937)) (node (lf 115457138711704186634616894) (lf 9224416987425234813010) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4228243495) (lf 7822203205952626606120) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 13154656324) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 115462277578826) (lf 62129722466349) (lf 62129722466349)) (lf 3440955)) (node (node (lf 65425170161715) (lf 9297978763947629002798) (lf 65425170161715) (lf 65425170161715)) (node (lf 12544308438262711230546) (lf 90162503909409) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445818463007429755056) (lf 1098993765584617494) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 7895909104260166680592)))) (node (node (node (node (lf 1646745) (lf 9371783738148436525072) (lf 1646745) (lf 1646745)) (node (lf 3825541145) (lf 9371873826633658515502) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 115459526115366) (lf 65427317907539) (lf 65427317907539)) (node (lf 68177573347380) (lf 882790193923670042) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 50031738740763) (lf 9297933718055750565916) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 8855419042361449857082) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1126030759531855982) (lf 6241869909) (lf 6241869909)) (node (lf 69827243499579) (lf 909834881834975270) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727112241189) (lf 7600878300367170224158) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593321028) (lf 141302814277665) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1712289) (lf 127553684439066) (lf 1712289) (lf 1712289)) (lf 2105593)) (node (node (lf 11879702697) (lf 9298086847040151207976) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200842) (lf 16778535034) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1957999) (lf 135255768875116) (lf 1957999) (lf 1957999)) (lf 3359063))) (node (node (node (lf 42333143965709) (lf 7822131139562495524888) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232283) (lf 8043618184630142189620) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 945853789087875122) (lf 5973401625) (lf 5973401625)) (node (lf 69826975031351) (lf 9076680874462378754074) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958028) (lf 7379535384781250838556) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056831) (lf 9372026963314640552008) (lf 1056831) (lf 1056831)) (node (lf 16980353229) (lf 130851279847436) (lf 16980353229) (lf 16980353229)) (node (lf 9298289549712696230074) (lf 8560235103986494619698) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3087368202) (lf 7896107270340352737310) (lf 3087368202) (lf 3087368202)) (node (lf 120410416455883) (lf 141296639721484) (lf 120410416455883) (lf 120410416455883)) (node (lf 65978214719528) (lf 137449960325156) (lf 65978214719528) (lf 65978214719528)) (lf 3424537)) (node (node (lf 102266796671155) (lf 9297978762848117375020) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 141303619682326) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485231) (lf 90162503909398) (lf 140203773485231) (lf 140203773485231)) (lf 3506545))) (node (node (node (lf 1225023082331373585) (lf 9298122867041077215256) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 138001260109979) (lf 9298086854736732602422) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 1157559257807093828) (lf 1794139) (lf 1794139)) (node (lf 135805995245751) (lf 9224443978236673507354) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581619609754) (lf 7896134290838605381660) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548449) (lf 9371909873022863589454) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 9076536751577721241612) (lf 14967070879) (lf 14967070879)) (node (lf 139105067180221) (lf 9224480030123436720196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 130303739076749) (lf 9371909846634584522782) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 10805788698) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129196200) (lf 130853829984306) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3522857)) (node (node (lf 12416622757) (lf 9150666019036560490540) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 945840592800858138) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722499121) (lf 945853783786012694) (lf 62129722499121) (lf 62129722499121)) (lf 3359103))) (node (node (node (lf 47832447000599) (lf 8043492070646436053020) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 8043681238323460374586) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 1157560358258262098) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440295481) (lf 8707773020082839044132) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 24191940468740) (lf 9372080982320913285148) (lf 24191940468740) (lf 24191940468740)) (node (lf 46184589205508) (lf 9372026971011221946454) (lf 46184589205508) (lf 46184589205508)) (node (lf 1056849) (lf 11945787414) (lf 1056849) (lf 1056849)) (lf 140204578889951)) (node (node (lf 12752126127) (lf 9371729708147047514152) (lf 12752126127) (lf 12752126127)) (node (lf 130306960629957) (lf 17248632906) (lf 130306960629957) (lf 130306960629957)) (node (lf 61579966644268) (lf 134153975529546) (lf 61579966644268) (lf 61579966644268)) (lf 3440961)) (node (node (lf 65425170161703) (lf 8043618181331607306286) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368595) (lf 801730902282879012) (lf 14564368595) (lf 14564368595)) (node (lf 16443662515) (lf 1108013059601661974) (lf 16443662515) (lf 16443662515)) (lf 6862900443329807499280)))) (node (node (node (node (lf 13490266265) (lf 9371873810140984098832) (lf 13490266265) (lf 13490266265)) (node (lf 12416639145) (lf 9371900848231422787630) (lf 12416639145) (lf 12416639145)) (node (lf 7986667543) (lf 141303082745894) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028021) (lf 1071941381091803162) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073885339) (lf 8043564128240474112028) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 9150666026733141884986) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1126035157578367094) (lf 6241820749) (lf 6241820749)) (node (lf 69277487677498) (lf 1071984262045827110) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 10920940896786848227364) (lf 9297978755151535980574) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14564270277) (lf 134151224172660) (lf 14564270277) (lf 14564270277)) (node (lf 1990891) (lf 135250265948186) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 16174686381) (lf 9298113868637915480104) (lf 16174686381) (lf 16174686381)) (node (lf 130856783577295) (lf 2550407190) (lf 130856783577295) (lf 130856783577295)) (node (lf 69826438094895) (lf 135256305746036) (lf 69826438094895) (lf 69826438094895)) (lf 3375457))) (node (node (node (lf 2804103272981491433476) (lf 6862963498122637312024) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 67624193450011) (lf 8855419039062914973748) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 1157554858552557618) (lf 8120901705) (lf 8120901705)) (node (lf 65978684325942) (lf 8781596019677272358938) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 12684861581) (lf 7896044218846057807900) (lf 12684861581) (lf 12684861581)) (node (lf 466993) (lf 9371900864724097204300) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 738667307118805004) (lf 6376087631) (lf 6376087631)) (node (lf 68727732084797) (lf 9224317890641246437426) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7315267629) (lf 8855355976573503766558) (lf 7315267629) (lf 7315267629)) (node (lf 1053962173398221003) (lf 1157532865769537548) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132506789404873) (lf 14093533222) (lf 132506789404873) (lf 132506789404873)) (lf 3375389)) (node (node (lf 133053390700723) (lf 9371783753541599313964) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 84664945745946) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762366017742) (lf 1044925280483049494) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3424633))) (node (node (node (lf 936845490254913676) (lf 9372080980121890029592) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1126004373065261210) (lf 9371900852629469298742) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 1157540566511796298) (lf 67626206978075) (lf 67626206978075)) (node (lf 135805189939383) (lf 882795691481808932) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270365) (lf 8043735265026314502172) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9372062995410194464846) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 7748542315054057996300) (lf 17114587343) (lf 17114587343)) (node (lf 9445872510601273245884) (lf 8707908148962381332554) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1062946280693858444) (lf 9371927861033094037534) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082885) (lf 311329) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 111063828348996) (lf 15906726091) (lf 15906726091)) (lf 3375413)) (node (node (lf 16443220149) (lf 9372080991117006307372) (lf 16443220149) (lf 16443220149)) (node (lf 133055269994707) (lf 1071941381091762202) (lf 133055269994707) (lf 133055269994707)) (node (lf 111225898279994892218925104) (lf 1107993268392067094) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473791))) (node (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 1157555961688080488) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775554793) (lf 9076743930354720194596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 98967590600869) (lf 7895963155152276619294) (lf 98967590600869) (lf 98967590600869)) (node (lf 13691846853) (lf 9298239996915272777818) (lf 13691846853) (lf 13691846853)) (node (lf 1827033) (lf 15570108438) (lf 1827033) (lf 1827033)) (lf 140204578693311)) (node (node (lf 130854635831471) (lf 9371765736944066543656) (lf 130854635831471) (lf 130854635831471)) (node (lf 8117504253868195217548) (lf 17248698450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 129756465823826) (lf 139104127639757) (lf 139104127639757)) (lf 3547567)) (node (node (lf 135802102669491) (lf 9371783754641110941742) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916741) (lf 1157552658589745188) (lf 14295916741) (lf 14295916741)) (node (lf 16846315731) (lf 738675003834531866) (lf 16846315731) (lf 16846315731)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 4630618117) (lf 6862963493724590800912) (lf 4630618117) (lf 4630618117)) (node (lf 3825655861) (lf 9371846805035894243374) (lf 3825655861) (lf 3825655861)) (node (lf 16443482325) (lf 1157560355171254308) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867093) (lf 8560027925209495666714) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1777817) (lf 7822176177757792567324) (lf 1777817) (lf 1777817)) (node (lf 4228341815) (lf 8855364999165921312826) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 1157555961956515948) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812229816) (lf 9076870031144286797860) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29689901285415) (lf 6862972508620426952734) (lf 29689901285415) (lf 29689901285415)) (node (lf 5772001352) (lf 9372063014101892137072) (lf 5772001352) (lf 5772001352)) (node (lf 1810641) (lf 16778215446) (lf 1810641) (lf 1810641)) (lf 2105473)) (node (node (lf 7583703087) (lf 9298059825442386935848) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806795) (lf 17248911468) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057627309) (lf 129757942218856) (lf 132507057627309) (lf 132507057627309)) (lf 3457357))) (node (node (node (lf 221195) (lf 6715317487938654404632) (lf 221195) (lf 221195)) (node (lf 16711622825) (lf 9371927869829187059758) (lf 16711622825) (lf 16711622825)) (node (lf 122060287959250) (lf 141303619682342) (lf 122060287959250) (lf 122060287959250)) (node (lf 1117027414004367540) (lf 8560090975604278968346) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 119859250954395) (lf 7379517370382741323804) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325175) (lf 9371864833728054919240) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 9395552268) (lf 8389369885) (lf 8389369885)) (node (lf 140204578660539) (lf 7748515314347014651954) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 15637749925) (lf 7822257243650597011486) (lf 15637749925) (lf 15637749925)) (node (lf 50033081294923) (lf 9396297740) (lf 50033081294923) (lf 50033081294923)) (node (lf 135255904026855) (lf 111061680865316) (lf 135255904026855) (lf 135255904026855)) (lf 3375377)) (node (node (lf 3624304691) (lf 9298239969427482083368) (lf 3624304691) (lf 3624304691)) (node (lf 7583965263) (lf 127554154201110) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 801725399422943254) (lf 140203907735783) (lf 140203907735783)) (lf 3514795))) (node (node (node (lf 94568470151309) (lf 9297978751853001097240) (lf 94568470151309) (lf 94568470151309)) (node (lf 94905178124558541550665754) (lf 9371783759039157452854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1157536168062566468) (lf 16711885015) (lf 16711885015)) (node (lf 140204444672231) (lf 8781695098869074690074) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52231030431771) (lf 9371783744745506291740) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 9150666036628746534988) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1107962482066112524) (lf 6376054815) (lf 6376054815)) (node (lf 68727329366077) (lf 7748542345840383574084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 59926403915789) (lf 7896161313535881281566) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1157554856002420748) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 16509747238) (lf 136905372803273) (lf 136905372803273)) (lf 3359007)) (node (node (lf 11363716799950966136882) (lf 9298086849239174463532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948497) (lf 801725404724740122) (lf 16174948497) (lf 16174948497)) (node (lf 9372022478413690945710) (lf 115454224154646) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3375485))) (node (node (node (lf 12080873624) (lf 6715326497336932417564) (lf 12080873624) (lf 12080873624)) (node (lf 4094124061) (lf 9371927874227233570870) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 1157559258209747018) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372063017957162926262) (lf 1107975676205776932) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319065) (lf 9371909845535072895004) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 9298239993616737894484) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 9003056020057410568204) (lf 778321) (lf 778321)) (node (lf 69826975227999) (lf 9224480033421971603530) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288719399) (lf 6862972514117985091624) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 11946434610) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 134153572876356) (lf 1941613) (lf 1941613)) (lf 3522871)) (node (node (lf 65424767508531) (lf 7896026214343152943150) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327403610195) (lf 1125988427864424474) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507057856689) (lf 1126010965704917014) (lf 132507057856689) (lf 132507057856689)) (lf 5829873768000938803216)))) (node (node (node (node (lf 1384593) (lf 9297978747454954586128) (lf 1384593) (lf 1384593)) (node (lf 3825639465) (lf 8855364992568851546158) (lf 3825639465) (lf 3825639465)) (node (lf 5973401683) (lf 107756703236129) (lf 5973401683) (lf 5973401683)) (node (lf 68177774944340) (lf 9076536759274302636058) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 50029859676187) (lf 9371702679952213475356) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 9371900854828492554298) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 1126029660020228204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827377979483) (lf 1062947375842476070) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1384489) (lf 8043591150937750011934) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1319041) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 107762474844186) (lf 2105561) (lf 2105561)) (lf 1056881)) (node (node (lf 7583703081) (lf 7896134297435675148328) (lf 7583703081) (lf 7583703081)) (node (lf 12322920488879407095882) (lf 16509747233) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1080994218401956012) (lf 137454523727976) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3391829))) (node (node (node (lf 15944059559941) (lf 6862900447727854010392) (lf 15944059559941) (lf 15944059559941)) (node (lf 33539064487963) (lf 9372062977818008420398) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401685) (lf 882803394304573490) (lf 5973401685) (lf 5973401685)) (node (lf 69827109511255) (lf 9224173762259030786074) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069837) (lf 8855256896282189807644) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 9371873840927309676616) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 115458116829196) (lf 14832853149) (lf 14832853149)) (node (lf 9372081034555501134010) (lf 8560199075189475590194) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3154485259) (lf 9150422816960100646942) (lf 3154485259) (lf 3154485259)) (node (lf 42886054371338) (lf 1157509776025010188) (lf 42886054371338) (lf 42886054371338)) (node (lf 62129453998121) (lf 130852890460196) (lf 62129453998121) (lf 62129453998121)) (lf 3490065)) (node (node (lf 133602945179827) (lf 8855220876281263800364) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 130852689133590) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735727) (lf 1098962979258581014) (lf 140203907735727) (lf 140203907735727)) (lf 3441009))) (node (node (node (lf 918828892453732493) (lf 9371864807339775852568) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015911276699) (lf 7822347328837284118582) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 1071964470836232225) (lf 14564368537) (lf 14564368537)) (node (lf 136905775440055) (lf 9224434971037418749978) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613844549654) (lf 8043699236229295472668) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105535) (lf 9372081008709192351820) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 9224065668171392303116) (lf 14967070935) (lf 14967070935)) (node (lf 114852675792889672121417788) (lf 9076743947946906239044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 130304007577741) (lf 8043744273325080887326) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 1157560353560641548) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465800) (lf 115460666966066) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424553)) (node (node (lf 12148170917) (lf 8855419034664868462636) (lf 12148170917) (lf 12148170917)) (node (lf 5772050515) (lf 1157536165243994138) (lf 5772050515) (lf 5772050515)) (node (lf 62129856946225) (lf 134148203528214) (lf 62129856946225) (lf 62129856946225)) (lf 3473789))) (node (node (node (lf 116560313417880) (lf 7600770212876601507868) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094009373) (lf 9298276005921082507318) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 1157554860700041298) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393817) (lf 8781451909986754379812) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 29139809902597) (lf 9371927859933582409756) (lf 29139809902597) (lf 29139809902597)) (node (lf 46184589230149) (lf 9371927891819419615318) (lf 46184589230149) (lf 46184589230149)) (node (lf 729169) (lf 10334978070) (lf 729169) (lf 729169)) (node (lf 115457138711704186097745982) (lf 9224435001823744327762) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7449468967) (lf 7895990182247599030312) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 13154394180) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 127556905664586) (lf 68726792233005) (lf 68726792233005)) (lf 3522875)) (node (node (lf 30239992635415) (lf 9371765740242601426990) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 90168610832420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896691) (lf 1108000964973576214) (lf 16577896691) (lf 16577896691)) (lf 8043483056850111528976)))) (node (node (node (node (lf 1646761) (lf 9298059812248247402512) (lf 1646761) (lf 1646761)) (node (lf 8120639529) (lf 7896161322331974303790) (lf 8120639529) (lf 8120639529)) (node (lf 7986667603) (lf 141301337702438) (lf 7986667603) (lf 7986667603)) (node (lf 139104664576213) (lf 945840589646381082) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738707979) (lf 6862972507520915324956) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341871) (lf 9150566947541339553850) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1157562559160598638) (lf 6241869901) (lf 6241869901)) (node (lf 69277555056730) (lf 1071964470836232230) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 57727649128487) (lf 7822239229252087496734) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 141303082745889) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 129752707727386) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 2105585)) (node (node (lf 16174686383) (lf 9371873823335123632168) (lf 16174686383) (lf 16174686383)) (node (lf 122059751022794) (lf 17249026170) (lf 122059751022794) (lf 122059751022794)) (node (lf 69826572574799) (lf 137454792163436) (lf 69826572574799) (lf 69826572574799)) (lf 3424599))) (node (node (node (lf 42333143932933) (lf 8043492068447412797464) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228341811) (lf 9371783757939645825076) (lf 4228341811) (lf 4228341811)) (node (lf 5973385289) (lf 1157540564901183538) (lf 5973385289) (lf 5973385289)) (node (lf 69277286588502) (lf 9224254827052323602458) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 10537361549) (lf 7527109337371195686940) (lf 10537361549) (lf 10537361549)) (node (lf 499769) (lf 9372062992111659581512) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 134149814779916) (lf 14832738461) (lf 14832738461)) (node (lf 9372076526007534436538) (lf 8707809056576439468082) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3892674570) (lf 8043681222930297585694) (lf 3892674570) (lf 3892674570)) (node (lf 129206509478091) (lf 801729253753634828) (lf 129206509478091) (lf 129206509478091)) (node (lf 61579698176040) (lf 11945787430) (lf 61579698176040) (lf 61579698176040)) (lf 3473689)) (node (node (lf 1089973376620331187) (lf 9371765739143089799212) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 135250735710230) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452495) (lf 801730896981164054) (lf 140203773452495) (lf 140203773452495)) (lf 3539313))) (node (node (node (lf 10035389090458612408332) (lf 8855419023669752184856) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 855787295844221082) (lf 9371873831031705026614) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51133398278219) (lf 1157560357318737988) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310323415) (lf 9224470999834437779482) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 122058542678175) (lf 8043708243428550230044) (lf 122058542678175) (lf 122058542678175)) (node (lf 2105533) (lf 9371927887421373104206) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 7453286323483111211020) (lf 14967038159) (lf 14967038159)) (node (lf 9445872513900345131196) (lf 8560235117180634153034) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304812884109) (lf 8855419026968287068190) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 17248239642) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621220008) (lf 134152364916786) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3457325)) (node (node (lf 134702591025317) (lf 9298239971626505338924) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361361107) (lf 1157540563290570778) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184944) (lf 909834881834975254) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3383707))) (node (node (node (lf 47832447049751) (lf 8855148809891132719132) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 1126015366369067090) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950812216) (lf 8781559996377811468324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 28589986979844) (lf 6862945487022662680606) (lf 28589986979844) (lf 28589986979844)) (node (lf 117111747322053) (lf 9298276023513268551766) (lf 117111747322053) (lf 117111747322053)) (node (lf 663585) (lf 13153894422) (lf 663585) (lf 663585)) (lf 140204578889919)) (node (node (lf 130854635831471) (lf 7379517376979811090472) (lf 130854635831471) (lf 130854635831471)) (node (lf 130305886822541) (lf 14093533217) (lf 130305886822541) (lf 130305886822541)) (node (lf 68177036410924) (lf 135253487173706) (lf 68177036410924) (lf 68177036410924)) (lf 3473729)) (node (node (lf 65424633159703) (lf 8855274920576303972398) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 882795697723179044) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846348531) (lf 1071986461069115414) (lf 16846348531) (lf 16846348531)) (lf 7526983229984559317008)))) (node (node (node (node (lf 109962438312080) (lf 9298122862643030704144) (lf 109962438312080) (lf 109962438312080)) (node (lf 16711622839) (lf 9150548926545760272430) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151126) (lf 130849265991713) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641074869) (lf 1098962979258679322) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 9297942725255005323292) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9298239979323086733370) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1157562559697469558) (lf 8389369941) (lf 8389369941)) (node (lf 140204713140467) (lf 1099005860212703270) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 11879653541) (lf 9371765731446508404766) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 141303753916449) (lf 15638012101) (lf 15638012101)) (node (lf 16242262246) (lf 137449289236506) (lf 16242262246) (lf 16242262246)) (lf 3482023)) (node (node (lf 16174686377) (lf 9371900844932887904296) (lf 16174686377) (lf 16174686377)) (node (lf 130856783569098) (lf 8657354774) (lf 130856783569098) (lf 130856783569098)) (node (lf 61580100878382) (lf 137455329034356) (lf 61580100878382) (lf 61580100878382)) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 7895981166252251250712) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840795) (lf 9298239976024551850036) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 1157555958064201778) (lf 5973286937) (lf 5973286937)) (node (lf 69277219209270) (lf 9002956948562189631514) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 14832345229) (lf 8043618171436002656284) (lf 14832345229) (lf 14832345229)) (node (lf 1056825) (lf 8855401037858544992332) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 909804095509020684) (lf 8523604059) (lf 8523604059)) (node (lf 68727732019293) (lf 8707908135768241799218) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3020201997) (lf 7896134291938117009438) (lf 3020201997) (lf 3020201997)) (node (lf 119860593524939) (lf 909815644810723340) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789404841) (lf 15570108454) (lf 132506789404841) (lf 132506789404841)) (lf 3391773)) (node (node (lf 1482805) (lf 8043699245025388494892) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 88521021112346) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 1062939679260966934) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3449251))) (node (node (node (lf 12147990681) (lf 6198817663272125448220) (lf 12147990681) (lf 12147990681)) (node (lf 1126003273486450842) (lf 8855401025763917086774) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232909905995) (lf 1044946175029739594) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372063017957968363734) (lf 945846087204519972) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270361) (lf 9371900838335818137628) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9372081009808703979598) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 9002920912068589207564) (lf 14966972575) (lf 14966972575)) (node (lf 2089087) (lf 9003056054142271029322) (lf 2089087) (lf 2089087))) (node (node (lf 1062952877965025420) (lf 9298239963929923944478) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323595) (lf 1318950) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 115461874925636) (lf 16846282987) (lf 16846282987)) (lf 3391797)) (node (node (lf 16443154597) (lf 7822230230848925761582) (lf 16443154597) (lf 16443154597)) (node (lf 133055538430163) (lf 1071941382367461402) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507192107241) (lf 1126007667169984534) (lf 132507192107241) (lf 132507192107241)) (lf 3506559))) (node (node (node (lf 10330573028833030774806) (lf 6715371533333206204444) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 8855355991966666555450) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 1157559260223012968) (lf 138003676356811) (lf 138003676356811)) (node (lf 136905775554777) (lf 9224317882944665042980) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11544101029) (lf 8043537107742221467678) (lf 11544101029) (lf 11544101029)) (node (lf 14228717765) (lf 9372026973210245202010) (lf 14228717765) (lf 14228717765)) (node (lf 1827025) (lf 15838576662) (lf 1827025) (lf 1827025)) (lf 140204310388959)) (node (node (lf 15973466287) (lf 8043618178033072422952) (lf 15973466287) (lf 15973466287)) (node (lf 8707854109071898132620) (lf 15570108449) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 130855977467986) (lf 139104127639725) (lf 139104127639725)) (lf 3457353)) (node (node (lf 104465954169010) (lf 7600959373956556062766) (lf 104465954169010) (lf 104465954169010)) (node (lf 16443416787) (lf 1062939682818326564) (lf 16443416787) (lf 16443416787)) (node (lf 16846315699) (lf 6567779565245240213530) (lf 16846315699) (lf 16846315699)) (lf 7379454313390888255504))))))
set_option maxRecDepth 524288 in
private def p31167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3c2ca817b073627bc2cd8a569fc32d3438882e105ae30140ac813f136d3f662fe8fd89fbf17fc12a81bc9fbb321c0b78c1c9e2b17d478a4fdb8e2e1c4c2ac858a9fb31c4c38886ad091229a27ebc71109ba145a7eac5490d153f4e24d84bb1fa122567e9826904ca22527e9c89104e223127e8cfa901693ec628087111f613e9627c8fa507e13f3627c8fcd0dd93f3e27c86f11f9b39fc3ce4fcb8ebe07227e4c40900d53f1e2ff81b89f8b17c428f4fc38326057a7ddc29d02e93ed61dc84d11f763ed428b833508960c027e0cb3b167a0b927dfc5010a060b927dec2f709620df22f6c7170bd93eee25484ab06011dce3b982c49f73078c0d34fb78b96167a7dac3b9072d3ece0d682589f3f3e7c1624fb1872e0e742b085be8ccf159428f46638cc6146c3334faf8bf606ea7d6c7230f513eae38e87bc9f5313e439f87cb0f3d25964be829712c93e9e07284b7008a03027d2c79f1f471f2c3c747a58e421e9427c4fa189fa0e5a7cfc7711cff1f5c3ea4e799cfe119c73c4f9d8f961d7a7cdc4510d113e6621c83f09f2f156c2c84f95881207827c9c5ff03793e462a6868a9f1f156c2c74f8d833209ec07d81589f17158c1bd4f89816a07243a08f878f7e1d827c2c5f70a3d3e0e07d8f8184f607827bfc55b0a3d3df600083309ef70a6c12b4f79827604d27bbc1cf03753dd60e7806681a3038c14f80d09ee709cc7b34f718a4a147a7b7c1cf03713db637985250cd13dae3eb87689ed3157c28f46f18e121bc27b3c70b094e0b1405a87731ecb1f2c39f4f638e1e176c7b0c2c50f621ecc3bb4f5d8e161c3c2b94f5787fa0f7a7a9c5f907c13d262fd851e8f2b1f5c3ca47898fae1e22597c1df0205282638b87130e222b7c2cc8ada93631c4c4d88a0894d31c5c38882e1059e2cbc2af8a6902ea16fa534ca6916ad3c160e7810094d32cbc2af8a690bfe1c4c38886af04561c5c7a485c302ca3c127a8c53106153d267a48f4d8a02144c1cb4f49965e14842928a690abe1c4c38885ff0d5a11547a48f5b0e2e1c4417082cf19023d340ba85c29e9b0e0c19a8f4706113d26597855f0e261c4453485ff0d5a12145be4a69965e157c38b87150e2229a42fb85250b7a197c796c3831e0310341864a69859e2cbc2af87170e261c4416b8f2d059e2cbc2af87130e220b5c5348f009e771c5c38a854f1e330c3c1844a6987063c6416782dd04022cbc38b87151e76121419a8a6906120c3c7a38c810a42153a7a3c30f06220bf462b4a6983e21c5c38a810b061a0c240878417061e29a42ab8c6c9e770b3c597855f0e261c44284850105ae3cec2474a698e2e1c54297853114d13c66597855f0e261c4416b82cf1e3230dc79dc5fd1e8d3c666218b2f1e32157c38b87130e220b5c1678f2d9eba16f278cc383082e0c32780c2570d652cbe389871105ae0b3c7808b2f0d661ab42ff82569e27002407c4f11800a03e2597cb2f1e763c6422a8f0105c20b3c78881770a3e17fc61f87150e220b7416785f70bfe310c100816f1ea23cb41e94f11986e3bfe2ff851e965f3c6478087130e22146c357822b165e3bfc5eb4f0f8e2e1c4c7a64f0b86ce0c02597cf010e261c4428d86af1e9214242808f19091e1c5478b822b08aa2cbc5f08c91004e0f441f183eb1ea6314418083671e1d2cbe1158f11045611547ab8f131ebe0f441f18efb1e162f34099814506020d9c5974f579eae3d7e1f583d09e273c4c5ed4f499e021c4c388851b1e913d7628d8f469eb7105c1e94f4b8c1206a279dcf191e9617c42fb8f3b17ae3d0c63a4f598e2e1c543888a7114d2165c5294f3b9e762f8c64c8f43847e3cda79dcf4303460b3c16e82011e753d5e38b87130b1616341b2836d02762f3459e80211eab05bc09a4f538e2e1c4c6438f4d18a13cee22a87150e26069c79d83d09ea31c54388816f13de27ac7a7c62f07a53d361b2858a9e97068c78087130e223d2616b82cf1e8f095c3574f4599320fac62b4f199e021c4c38885fd090a3c643574f4383e23ce27a0c11502153cfe1c58c929e7b1c4416e82cf03fe198279dc60b0c1a29ba79cc1ef17713cde0f881aa9e6307140d44f1d8e2a1c4c1ff86229e3308ac22a87170e260b5c16782571e3a2f840138f310b16321c78c8f35827604da78ccbe1004e3c6409b4f3387fa0c0278cc1411e32300a798cc651e5f0d1c7944f1d84563c72796c6331e5718d45174f2980560cc2793c63315b93c5638a871303a218924d8c7170e263c544d84f25869e0cc278ec16f1df604e40158bce9e233bec5f14f018e261c4428e855b0ac63c043588f1108aa3c745ed8c8700523c8e1c583329e4306f478fc1e302193c767888455059e0b840bb802b06623c740b78b889e3b3c5409a4f1b85ee0dea78ac7170e2615b42b78a2a9e2314745e78c6518c605bc0138f05026a08fc09d814118662fe40de80ff03c6043c08349b1936215a44d74f018ac6156c1158f111e0208ac16b82cf04ae3c440148efb0456321c09b8f1502763c660e781029e2f074c3124f159df604dc0a08c029e273bec6434f11979e3c2c7844f0f96923c360a281369e1705bc5f04f09805604e2783cbe118ca119c6384f05804e04e2781c56d0ade2bf2780cefb18c93bfe77d8c709dfb0e2c1864efb804e3be60b781389def31c40b78c169deb0ec40c7852f0bb5) (ReplayFast.packedGroup 6 0x1c5c536871514e2175c296801712f92c5e02b8a678e56247e38e873501050326389871114e61c1c28082e3059e129c13984f901660b14064808901a6247a2ebc1490e221c5c536871314e6144c28485d70ad615a44db8a4d162e3f845338381005a010c0228811116603840c884a704e6299439487190e7e02d258bc7110e2a2c5c5384fef81f615427f0c7110e2a29c452e84390e2629cc30387070cf61f0438f87510f7a1c74395871714da175c2b48a4d0ad626dc0a485130a120b8416b8fe114ca0e040b1831f01d631fc08e862b01f625f2532c02d00862044070816a8baf1c4438a8a710e2e29b43898a730e0e3f842eb87af0e3a1ef458b8a6514ba181c21c867a94cb1c4438a8a71162e0c3c532843306152c5e10b821912fa00744244a6582921c4438b8a6d1fc2175c3d7871d0f7a1cd458b871514e21c4c53987070cf619e43048a65146602047f945d78e221c5c53687070a2614042ee85d7074e16541ce8a569fc3063c0c8897d00362042532c62d0e22143c280842b083a2992533c1490e221c5c536871314e60bdc5268569063e31ea0b5c3b500ad05260a487110e2a29c438b87130a1e1424280858b02d6299c2198439087a11045328a5d1496212417b840b00c618942f7842894cf05ac38b87130292162c7f085670e221c545388a730e0e143c28485011fde1814303860914ba28cc205806300ca0d9442488b301be129c1398ff50e321cfc3e480b10d9e02242478a6708d211ac62e4ff58e221c54538821901be1c1c28785010e661eec03f8679083a18b42148a649fdf3f842b387110e2a29c438b8a6d0e2629cc3838fef1166129c1398fa30da20af410b82190f9225f442487190f5a17741d8801d14953fbe7f085670e221c5453887071fde19ec3dd87c30e321c843e487391fea21247fcc0df01053fde0c883b50bb93fd6389871114e61c1c030805f14ba28cc24f8ff184da1b427f7c2190426212402f8a329f4709cc253867b0da21eec602c7cb0f9105ae388871514e205ac4be821707921c4c7f08a730e0e3e8c6028fef1fe13fce03188489fe31c4438b8a6d031e1c5453882171fc2159c383811d0e9e1d4438e871f0f5e1cdc2ee84f707620ed40418a4b102200644244fef8e0e1c4c3888a730e2a29c47f083c902d625f410b8fa3180a1c5c536818f0ace13bc2ee87af0e3a1d3c08e4fa38c0e10e424f867b18930fb47d187ba980b05ac38b87130292162c1a3858d02763f843888a5d180a0ff46248f1180120bd2602c71114ba03ac38a8a7112fa085c1a3871314e61c5c2a885230aae146c18782f71e2206fc304862518093c463888a5d0e2a29c43898a7314660bbc62b8b111e3a018c0328c55109222cc3378083094e09cc39987190e7e3c4405a416b82d63f962f98f1c82d71c4438a8a71002e292c21e8717021e1c4c0a4858d02763f84539816b146603ec7f7860714ba018c032884911663f940798bfc9fcb1c4c3888a7304e6129c38a8a710432037c0a487170b1a03ec04187330e321cfc05a802d1fc93fbe0858c2693df115420683e082d71c4438a8a71149610f438b8a6d07621c4c7f0856714e61c1c17082cf0c12084c63f867b0a9e14843de8c2719221c743d785dd02d605dc4f74fe385ee0c8a7f0c7110e2a29c438b8a6d0a5a25f4295801714951cee391873a9f7b03ec0954a478aba146438b87150e26144c2a8854f01f63ef42c941498ace1c4438a8a710e2629cc3838fe101d6052451981030c1209b41098581039229343b084a30e3a1f3436841499fc23f8c0a4855b0aba1464388871514e21c5c536871314e6144c16b82cf039e09645238feb0c0e29747f78fbd0b2603ec4be85510a5a3f9a7f7c711059e0b5c12c8a470e2a29c438b8a6d1496153c2958fe7987609046424fe38a3a1c5438981df0c493f862ad851d0ace1c4438a8a710e2629cc38382d7059e3f8c51986250c1209b41098c9b1fc2160452684a30da21f3438e8761038e068c1208259148d3f86388871514e21c4c5398fe11fc628cc304851d0c4a1c5c53685931fce0d1c1bb8c7f0a5630127f0c55d0a3a1c5c38a87130a26142417082d702b2164c1be8fe10812188a7f0cfef1fc13f8e2ae85590a3a1c543898ff10c463fbc7f18c909fe3156c2ae87130e2229cc284850105ae0b3c0318065109222cc7f8825d0926291c53380910d262faa7f7c55b0a3a1c4438a8a710e2629cc16e82d7059e181c3048a5d1466018c03281e1037a2124459825d01be08642208fee9fe31c4438a8a710882086406f871314e622cc7f7c4a704e602247f6c0b10eaf1cfc38c8733010505262ad802d0ace1c4438a8a710e2e29b43898a7305ae0b3c0758155136e040c0c582710292073c3ab82590e3e291c3a18feb0c0e29740318065109222cc06f84a701693fae64d824118813f9e7f2802d0a521c4438a8a710e2629cc38b8707136e16342c982710a3214741a383770aa2153c1878fe7180a188c312806300ca212445980df04321104253867b016a3d943dd4c0598aa30147f4c00905e13f9e388871514e21c4c53986070c12297451980650036011a7f2c7110e2a29c43898a730e2e144c28482e105ae05642c685930a3214742ae854f06fa0bdc3118a5d0c0e3f822e2cb47027e30022e1c5c50a32170a7f1c7110e2e29b4289850105c2)) (q (ReplayFast.packedGroup 6 0x17147888c4c8b8b05c42e2803f0e2a1c445668713159e25f451c8609081232224bec2dd05ae3e523abc31f05f917162e2802d02e21c5438987571912234e2fa8f16903330f416e82cf183a07fc5d681ef00ad1cc639187308b8b0b8401f871102e21c4c567871715920b5c0b189c30ad617120a4c03f029205c40c54149807e05c43888715159a1c4c56787171592270c2b58c7b0a5614b4553898b0036012c2e2403f807e077c40c403f829200fa3dec2e1059e05da01fc7150e222b3438b8ac9007e262c2968b8282931c4438a8acd0e262b3c3de8607157a20640a48717159200fc4c5818f042e00b40b882e105ba0b3c2a885210a4605dc5058fdd0d8e073c032820111a6015c06e828f1ecd1ef638a8711159a1c5c564803f131614b463f85510a421ef240cc03f02011e0e28d8624807f05243888715159a1c4c567803f0c12181c51c8abd01f60194026403f829200b407587150e222b343898acf12fa206401f88d3009a129c13980fb1472084c06e8f88807f05240b887110e262b3c38b8ac9007e1e0a4bec1710e221c4c5678717159225f407d89c30ad6077c644497d8e2e1c4456483b5032203840a4802d01d61c545668713159e28e4136821303921d7c38c872900a505260b882e105ae057c0a487110e2e2b240b88713159e1e0e4e1856b165e32220a4c7110e2a2b3438b8ac90f0614ac553852d1316006c40c81710e262b3c304860714722af407d89c3029225f23c1c78302e20b8416b815f01fd1e0e0938782909f307410081f100ad1e0e16b817105c21c4438b8ac90e262b3c63d856b02be270a0b8c7150e222b3438b8ac90e260b8416b82cf0b261e0c4db81710b1614642ad81591f1a154478a898b04b214b47f38a8282e31e0c38987170b260b8416b884f02b21c4438a8acd0e262b3c3038abd136e1e0c38b859315921c1c17082cf01d603ec4c5858b1fb6085c0c7852d0ab6291c58a8c7d190a1af408e874f0e3a1dd4162817102f6282a4dbc7130e221c545668acf1472247c304884f9fb61ef6648871105c20b3c0bb8c2702de282a2ebc7130e2e175c2c947838e2e1c4438a8acd159200b43ab87bd0f0628e4109891f18fe2c6c295852d154e262c00d801d1032213c0c883b508822c5a48fc7170e2a1c4c312851d0b151e0e01687130e2e1d5c2b387110e2a247c2c5851d0ab61574311878312fb0194469491f805a1c5c3ab87bd0e221c545668ac918fe14ac2968aa7002e262a3abc7150e222b343898acf0c12181c3ab8a3890231cfc3e587328f7b1c4c38b8593005a159c3888ac90e0e14a42c5855b0aba1e0c469803f103203840c883b50bba1ed4390872f00a51e0e3888713159e1c1c284850105ae0b3c06e84a704e61b443e887210e8a02cc044825d09262a0c0488ac48eff1c7c3d84757957a019403188d3109e03742538273016a110410c87568baf0b8416b815883170b8416b815a829302ac09d856b0066013c5a340c98e2e1c54389871116162c1c4ed856900862b3202bc7170e2a1c4c388870714e629b453885d714960ec421e852b1f96212406f821900ae26dc0c5856b0bba247c3d740578e221c5c536871514e2175c525852b02921c4c53982e105ae015c3048a33019229342b48c7b02b61c5c38a80fb0aad0326388871514e23f2c424821901be175c525843d0e2e29b41d8877f005a011402188b31022064453287290e561cb438c871d0e3e1cfc39a87770f460324040477f8e221c54538871314e6015c3048a331f96212410c871714da175c525852b087a0ec40a485130a120b8416b838102c60b9c07580fb062a25f43c1818f023a1d56391875480af1c4438a8a711f96212410c87bd0e2e29b42eb8a4b0a5610f41d881490e2629cc38385130a12322433d85690f82293438f877f062a015c17383809f973fd4388871714da1c5453885d7149614ac21e81490e2629cc38382e105ae3fec7f9806300c228cc459826d042619ec7f087bb02c61c640758fca9fe73fd4388871514e21c4c7f98a729ff71ef47fa87110e2e29b438a8a7102921c4c53989b70ad632247f9c6091ffd1ef67fa87110e2e29b438a8a710bae292c29583b10e2629cc38386051ff6153c28d86250f7a26dc0c5856b04e217743d687190f921b44253806511651ef67fd87150e261c5c2eb854f0a3618942ab86051fea052438882e105ae03ec0b18ff300af00b4388871714da1c5453885d7149614ac21e83b10e0e086433d87bd0e3a3f8406f872b116600fc408819100ad3f8601687110e2e29b438a8a710bae292c295843d0e2629cc3838fa31fc215a4408804314993fee3028ff50e221c5c536871514e2175c525852b087a05243898a730a26142463d856b0ad226dc5268ffb070200b402188111fc2086410988491fff018c5194ffb88123fd62eb82ff0e261c44539871514e22974303871714da175c525852b0292144c2848ffb149a0e040168fff1ffa3fd46444fff8a12144c0a487110e2629cc38b8a6d0bae292c7fd8a4d070200b438a8a710a5631ec7fac56b136e010c4088ff5042e08644be801310913ff638b87150e26188c28d854e9ff715a41748c4c9fc31c4438b8a6d076a0644070871514e21c1c7f04ff58e261c44539871714da0ed40c880e10e2a29c4383860708723f8633d87bd0e3a1cac02945d78e22) (ReplayFast.packedGroup 6 0x1c1c16e82cf07c6181c5f180b10c56074c39f878f04051e0e01d87110e2e0b3c28082e301a625840398715160e110404584550e262c2413984a701ba1e0c3af8ae90c0e02c43a0871d07a61f263c883ec8ebf1c4438b82cf0a0200ec17180d312c2143c039807115ea015c1ea84290cba1d7a3c7c7190c5a1eec33b478385ae0b3c2b1825c81171c4438b82cf0a020b8c06989610e2e1c44045851305c20b8c532805d10422ca401780028ebf195428f405184e6129c38385090a0218145778a4c80771c4438b8a6505c20b5c01d805102b22762028c7130e221c5c58484a701ba1e0c38c873f1386299428982e305c200cc5da403b8e2e1c443898b090e2a2c1c13987830e321f2425387070076159c367868d136e290439f80dd05ae0b3c0e7825901620914550403b80a21e0c38c878f0e261c4438b8b09094e299438a8b070a26142401d838105ce0bdc57486071f3100ee38887170e262c243c18719007e1cfc25380dd14ca0b8416b89c30076057c4ec40518f061c643e4878f0e261c4438b8b0904e6129c5328715160e1c1c2898509156a10f40288ae90c0e1b442b382ff070200fc17483f083170dfc0c5803e80a303ac3c187190ebe1cfc38987110e2e2c2413984a701ba299438a8b070a260b8c17089c3039229040288bb580ba2082028c7170e2201440198bb513b10726304821303912ed607d8bad80c6007a5a3c273162f129c58ac0dd01691e0e388871701ba1c5458387330f062164220821900fd1e0e3888717162a29043dd8715160e29c40318bb515d2074c21c8783042e004c4d4478385ba29c45da82cf0e221c5438b8b070e0e19dc316820300ae3f943c14b158e661c4438b8715160e2c5442c8b17087a005455a4b178e221c5438b8b0704261c4c58486090e0e1eec33b862d162d2c6e57a863300ad2c5e38987110e2e2c2438a8b070c1206fc16e82cf176a18ac1ff878300ae234c0ff4b1584260374220807e8ea31ecc3a845c581be17123c1c7110e2a1c5c583850f0a022ee4214878295df1c5438983fb159f17cc3114acd858a02043ba87358f7e1cd2564c77505892b1638b87110a263ec42e14a8385c20b3c0ba4a658e221c5438b8b0714ca216410c8441005a1c4c5848a8309da129c25188f1007e011402089d91042062455ec0df162d2ade39a87bf0e552a9e574806514812a0e38887170a020b3c17180d712c2299442c8a8315ea01cc5a94a838e221c5c2808715160e299442c821908821c1c287842708560f243168a830c0a0ffc33b8c4915d11e4e39087929507140428787110e2e299442c842b0c5a109c2fc8715160e086422080df005a1c4c584870715060f7c0418a330e661824520871900ca1cfc4e188f095071c4438b85010e262c2438a8b070a1e109c1ea8ae90c0e2e32538c7130e221c5c5848715160e181c3048ae900c629023b3c7230ecd1d8e3eb876294cb1c5c3888715160e004c00a85570bae2e0a526c4910d1a1b32525cfa90165291e2b3838094732ed438b87110a1e1404639842708322bd2519c2190cee020c3e187398f4e1ce24eec9dd14170c445c149dd98a205bc60849c384e602d24dbc6091fe1216e39080df0e72020a2ebc7170e22175c295885a8baf1c5c38885d71569262e3a3879c8e5b1cd43df87a08e3f1c7c39649898f561d1e3eb874692fb154400b854e8b8b020c40880b483171c5c389871103161714584491f848206a2469c7150e26234a427cc3d191a0b74167884e90b714c44d4481998ae0d3c63445d78a5a26220b8c7150e26018402f862a8193032401f87170e2a1c4c388850f0a020b7416781710a3a17bc2f985f50b161094102881900ae26dc2eb8569160e1e0e3198af48baf1c543898711161618cc57c41718e2a1c4c31280650c45032638b87150e261c440648b09161605c44d5852d170605c41d687130e221c5c0648b09007e1c5417082d70aae154400880150a320124033858b02c6074c40c85c58ada27720b8c3ad0e261c4406488f50e2e2c2401f87150a26140417082dd059e04ac00780170a9e05c44118521006a05f41ce8b491462166c56f43ad83be019c009810081930324034806d03be074c01f82e105ae003402485d71032058c0c540c9807e032448f80670026003402483ac83171c5c388818a875b1c5c38a87130e220b8416b8625020217d42e240c987fe077c0e98063029200fc38b87150e261c4417082dd05ae25f4064812b02e21e0c2a740c985ba0b3c0ff80570e2a1c442878501084e198c4db82e301ae00fc38b87130e0e144c28482e105ae007c02e802d009a04ec06488190b163f6c2ad855d02fa0e7412c848d0142262c1d689c30c662adc42d88f3160610fc06f82731fa5270e3888a2315aa2bbc2cd8f06936f310c79c8c2893171c5c38a87110e0e2c1c57a896111e22ad457f843301b609cc1d58fd281931c5c38a85570e2215a40648af512c226a455a80770a622ea24bec03f0e2e1c5438987110a26143c17082d7002e0044191855100921e0e28c858b0b8b20640b1818b8ad215bc4ec4171801e012400b87170e2a1c4c7fe854f00ca1e0a0a4c409060100fe3888713159e00fc0b88717159205242b5818b138505260b8803f180205243888715159a1c4c56785c5157a181c64483011ffa31341878fe88b8b05c401f8c0107c6))) (q (q (ReplayFast.packedGroup 6 0x14ac7ee8a7b06ca0c8a543cac30e2e1c44543859915112fae23483d2971b0b3c16b825d17d6325c6168f1d171a3bea293ca6116ae14a42934f9583c606aa7c4c51b03793c1e01d873f0a321c5c389858b007e15a47ee4b5785ae0b3c12e8a610e220b845cb8b8902f62e0c5ab8523048a2d845c9816f0dc227f25a9c41907a5298629282dd059e08142928b610a422e0c5c987170e2a143c2808b53085607dc20e8a6114be14b40854c1d96ea2a9c2898501183a148c1ca8f069ef327dc3488a2a9ec300ac3898711142a284c3478332932726444c9852b13013ce618189869763308c5d88c3f1e570904790c1ef03553c7664b8f1782de30b2783c2e1059e05dc38b8b8917062d84594c16f0716283c2e58b29170d30765538c1c94471b842d049e78e2a1c444f349ff8e2e1c545088a0f0a5627fa4f5cad50b322b424f3c9eb144618c431789e694471c4438a89eb00ae18cc5114c49992631160b78c28983b0b841678b971e9a2e245c9817b0dc23004608c16f16c13006388838b14292ff664c8c7515de315a5f1c6350d392f8658289a70a622aca594c5190e2e1c4c594858a979b1a54349873e979300ac22a833297730e2c6434bb59ef216325c6c51b1e42062a594c02b15e92c6e0138136960f00ac09b4aff869e2f324d7c02b065d26b64d785971359201e4dc8891006a201a57ac347065d2b0e2ce859b00752ae65f08245192d2ad65618ac10ad626fa553c5130a020e5c5384aa193fe2abc2cc8aa894e31c5c38882e1059e05d42e1408381ba085404146178c2e147a533c70f031e14bc2ee4a6583360172526c4d30e09287e26c842493d727ac7958a1e948f07c40864a41810a01aa51cc3bf0956145a2edc70f0bb528ce0c385d89463188425986d893b31c4c111861d0d0d262e2fd83e091df09cc36744e189c20aac382870310bb17dc2918f7e90b313ec27f837e9047111426b83b90a2d20862ac85c68f93036c1d187bb89f2262c067407f886a01cc03f40b581c200d425280b48f630374137803301691e6e2f983ff07bd1cb610c844109f21cb403f478f8bee1aba3c1c0e1043211045338054842f085c08e475f86ce01223a2c48708491cfe38987110e2a2c2c01d875f157214ac5c187130e22140416782e301ae258c06d803b0e2a2c2c3af8ab90a560ec438b87070a260b843a285571046004c0c8885d0e7e176c2ca839d02fa1e0a39fc7130e221c545858219087a00ec29587070a1e14043d887b30f821cdc33c80810c5a107439f47838e261c4456f803b1462166c3c7475f8ebe1d342ca803b0e221c4c0088823076a1e0a3c7c7110e2e170c5c4475f8e261c4456f875f00760e9c38887130022208c3c1c19101c21c545858707002e26ac29685db00aa1d863da872f8f4e1cba3afc7130e2200ec17082cf0b2a166c0be8a308e9b144c280839c8e8b1c5c38a8011001e155a0b5c19102d51cfe2158af88e4b17bc32f472388120bfa390c5ef0e3b148c28f471982822ff2354c51d0c49175e25389c30bae1b4232ac4a704e61b4405885d78fa211b63d3874487e317bc28f40c9819223bc463809510f903260648933011e2a6a12dc2f70701062e0c58245047e31120e4c7230e99062e5f58241179105c67b085dc81930244046895c80a3077c0ac403b8e221c5438b8b07007623c402880c902e2216406f8707088228cc316850f0a020b74167820508562c6a064cb8d00a31c4438b803b11e21c4c5848715160e181c3048aa680771c4c3888717161209cc2538715160e0324574825b0076216422080508077096c01d87130e221c5c5848273094e03745328715160e1c1c289850905c20b5c5388063148202c43a087450e3a1c843b087d103921b44075856702c6062a12dc03b14ca1c5c38885130a12140417182cf0112034c4b0808d011e2a8457f8493091e1aac354875f10b229c478e83fd169a3154633837d06a200fa064c03b0e261c4438b8b0904e6129c38a8b070e0e142428082e3059e181c21c80c90112034c4b0808f15fe124c247868d07921b343e6871d0f91032638887150e2e2c1c21c87131612181c01d8273094e037453287070a26142405887410e8a1c7439087910fa20fc436882e706fa00fc06483571699014606e82191fd900ee38887150e2e2c1c01d8ae908721c4c584860700a2022413984a701ba02ac38380b100d21cfc00980150e3226a42eb87bb042e19ea01dc0510e2e1c4412d8aff090e022401d8713161209cc25380dd14ca1c1c289850f0a1211b42058605019202c41c087450ace1c843e886d088db1c5c388850f0a020b8c16780d7084e258457a807310b229c42048a3884b7115428082cf05c6014405580d70145022e16e82cf03fd014619287170e22140417182cf01a625840288aff011e022c42c87110e2a1c5c583821908821c4c5848273094e03747f6408b8e221c5c167850105c6034c4b084c1011e1c4c5848273094e037416b8a7101622f8c39e87250f3611b434686931542234c12d40518e261c4438b8b0904e6129c06e8a650e0e144c284808b0caa216453880b117c61d1406487210fa21b440288a468cab022c3888717059e140401d82e301a625843898b090e2a2c1c287850900e601c457a80570f061e3c57483d5092210a42b186550d5d1e3e10c844104e6129c06e87150e26) (ReplayFast.packedGroup 6 0x115435b434b8056050409a8c0f03ce07b40a0802b02ca04dc11581a5045a03cc0c18775082e0f4c22a845f17c60d2c31b4be39eba1a3436f86ef17c61f8460f8c7e86973d74296866d0ce60d2c2ba4c0f828200ac60781349e3b03747e8472d81be1cb22ebc0dd0bad3c3e3858fa294bf03747b344e18e22138232ac0dd0ca928ce06e8f729387034c79d40838876020a4dbc70f146523be52f803a80ff037c03f47cb8e1623ba3dfc70d136d1ece06e89c28f531c547ea47a783323eea3d1c21d03fd1e8638a8f908cf71c3433d46798e1a19e2059c0dd016502c606e80b08ddb1c2437646ef8e121bba375c7090dd519de38686768d971c2c365405381c2014a2eec70f0bb9020606f80808d9b1c2c36646d18e161b42364c70b0d911b3e38586ce8bb31c3c2ec47818f4e1e023a5c7a70e951e1e3d9878680171efc00547978f7e1e5a3c8c7bf0f211d963df87648f0b1f2c3c2476b8f961daa27cc7a909f11e7e3d184f88f3b1e8427c47798f3e13e23bbc79d09f10b163bc82c48e371ddc162400b8e36002a065c0db0195033606d80cc80ab038402a40cf81b6033a594c5631651299e1d88a66949b1c445264a318e2628c277ac7151f3529960748a6482d703840b54e778e1e3fda562c0d3158939d61108f8294132b0c504405d81d20172060c0e50181035e07180d68bd71c5c2f545e98e2e17a2735c70f1de9398e2ae8f0e8dbb1c4c36e468b8e2a1a2a382c7110e091a2638a86888d0f1c5434340d581c60352381c7110e051c0638887008db71c4c36d46d98e261b6236bc7130dad374e1408fa68eeb306460d811b058a1dd43a7c7bf0e9d309635c86b486970d4c1a54c0f82ca05040d5822b034e071460081a7037e3a942f88c0f079e18f41f1866b0c4d303e20d8dcc96c317241c185c086970d1c1a5834f16c21dee16284f91f5a1dea5b0cc0f029230923b8c02b1cbe396c7318771027204d4115823f028a37f466884170faf0f4c22a877d816e029a3b8ce650ebb1d740f98db48ebb05943b881aa873f1d741cf8eaf1cd63d040fb8dd2873f291c3be81f11e6e04c41cf477d82ca07c473b8e731cea3cdc3b8c22b025a30023b4c63f07a61b7c22a8be28ebb2d846a98d4f00561d743b4876f828204d23b4c02b17e62fd409a8139027a050c08681f503d20b143b8877b0fae1df43b487a9048e119c1e983d11e521054208849d069613e23aec02b02da348c0a081371e3a07a408280f31aa2098c20b83d308be119c123876f0ed21df43eb87e10eba071c33685350c6e1c3c3774f1d9e823542783c2c5048e3dac3b847d58dbe00ac22a845f0d6e1bbc11587d5026e1f5c0a18c178ee20b125b0cc171a5a07c45b04c7f858a1df43bd4c1d83e23d0260bc1f116c234a40f88f37182e04b40864c179e6e08ac0f88b611a5e00ac09a816518033d6c22a8be30dbe105c31f4be38abe1acc35b86b90a3615cc2e485be97c302dc03680a717870f8c5d8c45507a12d86015839f8216069c0778002873306ac5f183d282ff0e7c27f839882f305e4165817e94a3294456189e694a72d8461147598f561f5c3ac4a5194a61c543888a50955f1c54388803b15ba14ac5574ba187162dd25c6cb8d06192e4e370869c971b2b0c086478f8e261c443c74b698d7631fa5b0cc3f03e2324a5abc6e100752ca63898711091617dc3564aab838a03ca529c7150e22294c793805694a718bc31a8a529553078c11581bc942b19b431e49738e2e25cc50a85310a5a2aa250ac7170e2a2b642978aaa9423121c1a249e393c61c543888a150c622842507c7130e221214356496b8e2e1c544b58a110a5a283a56ac03b15ba14b44cb4a69891629a2528ca5115a9264e5698c92909b1c5442649738e2e1c544c94969965230a24b3c38306192136426896712e614ac4b44b29882e305a578c141026d2b4e20b8c70953711a454d4ab98e2e1c4c01d8afd0d222a52553c45507a52a8635d869a94f71c5c3888aa0941b115434e484d8e2e1c5442649eb95ba28442cc8ad88e8b1c5c38889eb1419034e388851b0a321c4c06986af0e8a09545348b608e8b0b8416787450a4a05dc29187110a36146438980d30d5e1ab416b82570916144c28083950e2e2d845c18b8916522dd2528ca510c622b4a52fc7170e2a2bc43188a5e94c300ac1994a03870627c60b285c28e8b1c4428d85190e26034c35684550d5e0b8416e82cf02ea2d845c98a691fb2122c12a8b7d16ea3d34553820116d22e240f883d302de30043178f5885c71c5c38a871317c1034e53080d3183a1d14171497188320c324b3c52d0a5e280a426ca2912e214c450047458a32144c2808b8916c20e740b78345090e3c7c38a87110a1e1404213866285c70b3c16e820505c20b3c530817701a60b8c60e4527883a0c32171c5190a26143c2808b8916c22e4c1ce816f13ce1d141a240d396ae0b5c167825d14c21c5c38a82e102ee2e344f88f8903c62ae44b38a6116ae149c5c689f105ae0b3c12e8f8903c62ae428082e301a6197460e851b0e2e2e240b78a7b17421664549892d083201cc60b884d07ba018c0dd4ab9957209145e18a8982de04324f8ca6116ae0b84167817705ae097438b871503162a244b3c9f913ee14b42958967002e27c2544ca61171a30445d84a7b8a521c5438885130a1e00ec5528f070b96)) (q (ReplayFast.packedGroup 6 0x5bc01581350ada3dbc2cf45359a5e0f242b3802b064a1a340a08135026e05bc0b68167082e14d41cf85ff036e362229acc0f0a520c2c186830f074a0e2460085750aee176c13487ab1cfe3dac377824703e218fa208c07b08223994299c4171df9104620b8efd028200ac09b81350512159c04d852907a610441978575070a061c2ed875902e510466008327061e0c1a0fac38b060d04f60a0802b18490336336853280f714d429081f5019a10443ae813d0286105c67881f7021a05b403d475d8822157c22f834f1a4910462af814108be105c5f141f58a6a14842af868d1dfe033420884170eba050c09e852103e91f5e0fb810c8ebb105c2908f828823105c50f40cd8a6a14842af8eff019a396c20b8db503e610440d5822b047e37f43ae81450fae33423aec02b026910462af85350a423bfc066875d1cb5033620b841080f701e403d863f0c7a303c06f8219099a03343848bf38e960b120fac02b061a303c1c18f8902ca043409c81f103ea07a45fa8bf31e0d3e262e386df0c7e07c46914f838abe117c7adc3471b89287e2af85210282117c1a38f5b028200ac09a855f0a42117c187831b143e0e0c1834a1f82ca14841e4862d0b8e170436f8a1f0a9618fc0828f6f131d117e015845e9ee70f3c00182eb06151046290855f00560504186838308223dbe19383d29ecf0d3c1974f5b98420be2735ce6b0d9a30143d645358abe16541e48567064a1a3404d839f0a6a17fc01581b7082e303c7ad81e31fbe34227adc41702163d467a8863c8a6b105c29a4ea5861e1da61f182fe8a6b17fc0158c0f0a6a1da470345358bfe050409b822b0a6a06f274fc63d0a62042a0dbc11502823d04079813703c606fc11581b6984b3094749c45506613a460a080f89d1b0c441854e618c7a18dc38482931d161bba612c1370aee08ac6124dcf88ce3ca46e6c3d11b970d1c6e4c3e30601371617e830f061530861f183ce978309345e04c0b82ca04d25e0c25305c92ef6229806a973f1a7c28f4b9d854a035a5b0c1bf03511f5631f86df12ce171a3e4c1d30ed919ce09b80f90456372a2eac1871591117e09a832f0aea05945b04411826a15d40b285c90b810d2e0e281a683cf001407a409b8136350208cc23f1d39026e2ea81190696026c0158417181e384c2ff81e708220f3a20ac27702bd104660783e30822387c336863d03c63dba208c1d10c521ae4730857683db0fac1e741e7981e0d1c1a78e1506020f8c1e683271b91026e1a5802b03ce308470e8467047e303c1988333013604e4208841b082a1f220f3c34b00561a3420b8c0f079e0f4c5de8bc108be115c0f38e1f0cda0f9c1f5863d0c6e38540f686ef1b9e37220f3c34b082e303c1e783d308be115c1f18bc1177a157c01585f1173a0cbc1c285d303ce19ac33986750c46189c27c86b9037e15dc0d3814303da31fa0f3c68d0c7a18dc0f681e70fa9174e2e9813d0ae92e761a783271b9238523e4c353052a1f221a5c089082e2e741a58e911ece1db40f181d10c7a19b4752434b973a105c1e783e31b9a07cc0d3863d037e19ac336834b1d492e7620b808900561a342af8b9d1b8a3ca4197845f08ae0e141e78c0b173e19b41f3863d0c6e078c38482930dde3d6c745c7a50fbd302e20b8b9d1b8a3ca42af85f100560f3c1f18c0b03c63f7c001830b05d60c3c17f8e8a981700ac346863f0c7a1dd438486750456095409b8139181604f414b87d49b8b0f4c1e783e31b892e7e74985ff0ed12e76015868d079e0f4c1f1845f08ae37141978b9f0cda0f9c31e863703e607b438486ef173a373e3ef83850f492e7e01583d3079e0f8c22a8dc5065e0e0c22b845f0abe0e1474f8dcf03e606ac746851b173d3a7e2f88b9f1d3b06a409b81bf1cc304ec0814b9f87a61154115822d046e1dd435a86b703e6079c35c86df173e2e747304e9b84561dd26e2c347069e0c9c18085271b893a3e18782fe9d1b157c0d5863f04561b7c35985bd0d7217242b84e618ae218dc2e986730ef5306605b804c97c70f4c193830c8ee305141aa8576823304641e48e650ee22f8c60c8dfc97c717fc2af82551fbe078c5f14c1b87060cba2eac1191cc2175474681cf0eda386460cc417181d1db62ff82550375175674d85d50056105c1e783d308be306c60c868d035607b40f38137035204f40a1876d18fe18dc3f086ee9b930c1c197830f18030d1c17e45d59d36105c1e9845708be11541e785d503e6372231dc60d03511756116823704563a742af8c1b18321a340d3876d0c761b7c37786b70d661f7c3f085f10d723a7c0e083e718fe1e9409e85d50ae51db60df83e30cd6182c74f834b8be2189a08cc34b02323a84747855f0bfe105c6078e1b0ed309547ef853583c61dd208cc34b00561a340a0876903c604d409b8f5d082e303c6008f5b023203cc1e9830d06160c9c297857482330a3c10382630eda091c3368f6b182e04640c385349ecf3a447ef8e1c9eb7302c7ef8bbc8edb098c123876d1f0e071a600ce8d1fbe38623b4c141069600ac09a813702ca08ac60084170c7a19b43b48e911d4a17fc7acc1d303753d362ff81ba9803300474e4dcb837e06ea607c46707a50d2e1a58ea1181e07cc6e54f3b816e01b2793c5d91d471dfc3cf4c0f8abe06ac0d3822b038a3a8c2f88be3882e1dd631f83d30dbe) (ReplayFast.packedGroup 6 0x25a62cb89f690a332143708c80909b09040d5481d87d60bd2361c187136e1eac3da87b71cfe31fc3d286c30ddd006e804801b17111d161208136803725cc00d8ba1138505a638b87111359006e4b98b75003605a2354c77f0fb905a68048b8880370e2c289850f201214044b9839501a6213400d855b0a3e17f42fb84250e8a05bc4b4401b909a05bc28990090a0225cc1ca8a090d52280438a871100362e0c6168ad915a9006e0b48513201214044b983951412006c00e8f1715b21c54388803b15ba207442883b50f05213628990090a0225cc1ca86a91402213400b896a90b7216c162484d8a2640242808973072a2132354c9730a2640242808395061e0e2c35489ff109b3d8453c8c848d532e0c28990090a0225cc1ca8a0907160c3c354884d155e16645688f1715b31a3c5304ad18e2a1c5c56c80d30e26143c280855b0b1616347e2851f06ee17f42fb8f8d084a28ec56886090c5e326253cc02b0e2e1c4c2ad8bb494ef2b0c38b87150e2228a42cb8a2e941731841888c468d53143c2898323201214044b983950d5228042848a0b16e126ce62d831119091aa62878513064625cc80487170e2a1c4c16b82cf18a2319463e83110d52300c4d982ef05e2001c5a48155165e16340818c910ab6073c64b8c3f04b2090453c860714ed26ce38b8713068e0d442c9815516911aa68048c510622002459a8c9113661c5c38a871301ea03dc09d81bf0d52163259ac0090e2e1c4c17882f3068e0f8c1f5858b18e214744e4c39f07b926ce08a8c22935b27244d689b294f70b8416e82d7059e2d141888fc093932b0c38b8711138a16644e44a07801240324eec55d06da0d024b9d0152016143c2898e630646157480487170e2616342c5813b068e0db45038a7b140221344ee9011168921364268ac312e529ee6288c7d201e2d22503c13b1669280638b871114f62b0c5008597140d2cd6087901316923fc459a5013a02631448078c7ca0272e0c8098ac3202140562ae80d30e2e1c5438982e105ae16342c5855106da049c0ac41e7827e079a809c30913ba0c4459ecb3d2023008c09a500f800e403618882f0a017144c280839d2013034c38b87110ab216fa803c5590b7940162ae8340a007087c344500181c21e7c3ce871f0e6a015415e8ff89fff030413e806a9ffb17fc7bb4ffb8b9615d25b8cb6d16e2145a7fbc5fd09120f7a7fac30f0aa53e460158f909fe706ec1158efa81fb043c07e4ba997522e9c1724ff182de04227f6c6cd1fd330143b94f919f2204d27f0c3e308aa0f7a7edc1f102153f660fb810a9fab0f8c1ee4fd386020f8c30a4cd1891210425ebc27b03260b925a1c6b70d5e12b46684b4196862d041724bd397ae2f4c1724fd18cda14e27e5c3eb0c293eee0f881a69f6319b43084fad826a04ec3ea80fe9f530f042f64fa7833a17a27d1c1f11f3f042c087838d02013e6e0f1810a9f331b1c24c877a9f2711540f54f89882e0c2a736cf9f0ddd075e0eb81008d4b02ac01e413d8d4a18a203dcf89027a01ec0158f6f0056397c0b7810d0272078c0f8822b1cd93e46197856d0b3d39b67c98e6c9f1304f403d802b028204d40b78f6f1a793e0e1c585269edf0e2c199845508223d762068efc9ea30c7c17f41b7836e0bd2783c34f05e939ae0b28138854f1ad435782a71499396e35b86ad04f21b72668c27f0db92fd610f868685030a040244bed868e3a4a3eac10f021104f65fa87d5027a34bc5f68521189e042c6958cf1083a3d42627c1f719e10a06140815a97eb04f403d8d288fab04f4690439f881a0c2a0dbc3e307bd04f6015868d028204f4004834f066215dc2ba82f105ea03e407a849504da1834735413d828200ac316839f027a06dc09a8165189e359467b855f0a4207dc20e87d4836f0e7c5fa8d38827b17f40158e5b027a06dc6b0413d805617f431681b71b12157c6688347027906de7a081b71d2f07dc0f88cf49cb734e401585fd1cb60cc422a8f569cb717f4316834719a30ff41ee82fb07be133c18e842a88bf0ff417f439f80f60e7c6bf845f1abd0e7e015807b0ace0c943468d3d073e17fc0db8d7a989f050401585fd1e660d1c1988575027a11542e4851907be0bdc1f983fb0aa6153c612c2270d0d307e2fe855f1803148428f4bf58bfa0ff41ef845517df3ca41a3830097db17f47b4445f8abe14840a0845f17c70d1c3ab475983ee3d0222bc3fb07b910462fe83e087cb00ac001438d837e069a1c3c2550ef90be618782f8869706fc315420f8abe3f120f5c22b0ef9050e0f9834a81370f8c1e8407b8136050c03d8a1f1a5d026e04d807b028634bc20b875883d30c3c17741438136104403d802b0d1a050409a81371eba05bc0b681670456050c198857708aa119c35c82690d621b7c20b863f03e207a4082824701ea3dac0048c4f182d050e0a0802b013604d40b7841100f60d3c6b2409b882201ec015868d013639945f68bef1cba0d3c7b3838d070e0cc46da845708360f3c1f283eb0f3a1e947d587d10286172c2cb863f0c6e07ac33d41438aea15c40a186cc8137104403d85330282159c015809b183e3a5c294834f0a6a083c09a453582822c1a107c289001203e407a82f10aea098c107818307623d8a208c07b082214d420b8759143f00ac3aec38b065d1ace10c877a8d631acc28e86b08eb3)))) (q (q (q (ReplayFast.packedGroup 6 0xb8c1a78b7085c714a4187834705c50cb61878529065a0d1c2b782fd14160d3c015833308c20d561c58c50865b3ca404d8c6b061e006c2898509065a0dec17f83e306aa319c57783d118b90d561f180d30e2a1c443368c690bee197c20683fd079a3172196c30f0a520b8e17e8a0a81370c3c00d87170e2a1c4c38385130a121404346809b007615b417186910d1e1afc36086bb06aa159421e872506f62b0453f848d0926027404f808911a224f426683d5065a2b3c633432d81ba0cc41968025074a292a1eac7170a26142400d837b0a022b04246803b01a61c5438883e307ae0f5432f8abf0c5e315c6348f7d05e91c9617f88190f4e0f8c1738aef0e4a10341e68f2918b91c9601d80d30e2e1c543888aed0c5e1c941e88bfc90331a342848501091a2bbc3d3cf2918cd159600d87170e2a144c284850115f62b1c246845f06f50d562b682e30d76026c01d86910d1a0c3c38b8715068e15bc1aa8a9d13aa0bf400d82e105ae0b3c12c815b1e2a26b21aac2e3013600ec347868d0a12140416b82cf06aa0224249825d15710f663708c9086ab0c3c04d834705c60bf401d835509920f6401d8ad9188d0f662b68529061e0d1c17e87a686ab15b4187834705c60bf42b28819087a0eac35f87070ef20f647b2835490332c441a78b128acb2bfc5e743558d1a0c3c04d856d00760b8c34786bf0d82159435d852906aa1e9e1a78a0a86ab1424280848d0076034c38b87150e261c446238c5506aa17cc31180b307aa197c471862f103115961a3871711d20bf4059835706aa311a1ecc56d05c61afc21e870707561e941a386bb013600ec347868d061e1c5c28785090a0215941ec848d05fa2064317842915d90f66171856d068e026c01d868f061e1c5c287850107b2027417e88190c5e10ac57643d9868e15b417186bb013600ec34786910d1a0c3c38b87150e262ae417e88190c5e2a4c1ec83d50c462a341748c548acb1f0c3ef803b0d1a006c06985090a0218b433b82af0432084c37885950aca12342fc86668acb1c5c42b805f14790b8e2b6809b0d1a0c3c06987170e2a1c4c38885090a020b5c16782e3091a2bf45e68a9f0ae20d1c17e85650f4e197c2fd82588f4f143c28084268acb1c5c389850100761c54582850f103218bc2148af285c71c4c38a871701362c1418782e30ada14a406987a70aca147c2f98571068e0bf440c866d135b319c1a78c548acb147400d80d30a3e1a342b288f395062b123d3c7130e2e1a34187801b01a61c5438885130a1e142428085f90cbe147c2b287a7153e2f3457e83d50ae20bfc57382e916e11e9e38a80d30e2217e433082e105ba0b5c1678259035a04ac08187a7158915b604d868d0036034c38b871318c615b44798afd08ca2f346378a9f135a32342fc851f138215941a38b0a935b1c4c38a8717160a00ec346801b05ae0b3c3368631191229ac2f98fb30c4923ce38987150e2e026c2b68b0500761a3400d85090a0212344798c8d0cda18bc6448af30be60f5431148f38a121404246830f0036034c38a87110bf2197c18883d505fe31322b6c01b18c6026c01d802b0d1e1a4400d87170e222b641c18a19027227c4643409b813615b447989ad068e2706187801b0622280a4d6c02b00360cbc5858bb891e714ac2e5856b0d7615a44d686910d1e23cc346801b0e2a144c284850105c20b5c1678a8104b23c540ad89d113b62702540c68d00361c5428985090a022a0456e89db86f62bbc24649ad8d1a006c38a87110a26142428082e105ae0b3c4ed803f02b60dec4798f1515de09642468ad491e723cc648456d813614ac346830f00361c5438985130a1214044d68b030b9615b4565837b05fe2cf42468b0108ca2c2c6384b3d87c6144c284801b0e261c54565837b15de183c6488b0b8e2e1c4401589af1e520e0c5e68e6b0b852c0e00d8b8694070bf462649ad8e2a1c4c3888b0b003626b45018b03191a1b844798c8696071a3400d80d30bf2147c479856494071a3400d87150e2614242808c6f091a119458049ad8b9615dc1a3834f05fa3144479c02b135a118638b8711005604d45018332876303ec0ad409b8a52282c00d8c63162614ac1d8868d061e1c5438887070a2614242808b3d0ad61afc36086bb0ad2026c63389db007e2bbc17f837f18ba12341f1802d008a2c0c479846908c202cc1e78f6508621de259ec01b18c614ac346830f0e2a1c4c284850105fe0f8c3078c6715de12345808bcd05fa0d1c2bb813b167a040c78a81bf035230ca59ec01b18c605045fc409b8036318c34786bb18ce2bbc62e809b05fd29e608a81088037006c289850114f20e5c59e43d58a1214041ea848c967b034c38b8711200d2cd60f181bf03712ca62ac851e95bb1c543898b010d222a5a56ac7150e222c0c5e68aa494f704ec099478f85ae0b3c3c78b2904ad006e56a8e63202a157400d81650e2e1c4c2c5858d068e0db409d901114f604d400082f095ab398c2ae801b02ca1c5c389858b0b1a0db409d8b3c95a319b431b4a0f8bfa283a557c311061129e63de801a92e71c54389897294ef0fac1e64a19805604e4561833294031c5c3898f7893ff30143bc49eb94ee1c5c38a871113d527de23283d293bf165c51549ad979a04da4b4c9f30e2e1c444b489fc92e7286450d860913bd25ae63a86e118f1) (ReplayFast.packedGroup 6 0x17e429887170e260b8416e8a9f02ee08044fd8a450b32294a1e6c531172e006c0b487170e260b5c1678c6f18e20f342f785fb18e6096461b86bb04822a7c2cb86e9138631b2298c169172e006c39f85310bde17e463986bb18dd14c639f803b172e006c0b48531109e31bc2b586bb18e617d461b82411dee04ca427c1690036180442782d7059e05a430082590be61c5c06987150aa21cfc01d8b9700361c44170856b0d763fac4de812702b514c60b48b97003614c442b8c7b18fa31b42f9863690af0b5c1678259007605a45cb801b0e2a1c4437485f310ae30f46448c8d048219b455248578e7e00ec2e587198d763242374c01b11a231ba298c169172e006c30085f518de18dc63845138dc2310a1e6c96b18e10e664e2895a8677324c1cc8c3e866f023c462430780362f6c5cb87110a12140463784911535062e4fd89fd0d1e27d20b4cb0302d2026c069851f0ac22e220b4c0d30a3e2e5c0c58bcd060e1aec347803b0ad6026c01f83370b2a2e5c00d80d30e2e1c5417082d7059e05dc0b4853102b6096478a8637184e15440b787d4860f2e5c0c58bcd0b2a026c17082cf060e05dc42b833714f626c2183cb970e7e1b840b78ac301a61c5438886e91851062e2ca809b01a61c5c38a87130e220b84167818b0a3e0c1c1e6865f0cc210340f181770a263c5438c8857067628942cc8afc90af282442b4719972e1aec5c68c268a27165417082cf079a05dc38a80d30e2219840f1851f00360b5c0ad851302d205045448bf0879b2e5c0c580d30a3e0c1c370801b05c20b5c1e6815b0736144c38c86bb11a6326238cc713127a271a1e6cb97060e1b842ca809b0e2e1c4c17082cf1e2a326435d83cd15fa0cec504817710ad0f362ca809b0e260b8416785990b2e05dc509833b14490c1e2ca809b0e220b84167803f066e0ce456b8ac302ee289a0c5cb970e321aec39f86e105ae0b3c12c80d30e2a1c4455082410316310c32f840d079a172c2cb8c3b0e2e034c38a854f061e103418343cd972e026c0698ab9090e147c61b833914ee0f346e48c308e332e5c06987150e261c4438c865f140218940df8a03123e310a501c0d30e221c5432f859501360b8416e82cf0dc200fc100817714a227c619b851e8e331c5438989f11402188c31283e3037e2e5c38c8a0b0482280a505c50f0a0230c457784248e332e5c06987170e2a280c1208c430e321b8461d87a703d2153a501cb97172606a46214a01972e32647f58b9293e31c540698f3c93d7280401d451381360cdc19d851293d30d9c3ab49e38c020f824efc1452021274e26682991f99273e14c86ee905721cc038882a904f219c0398826937f233c49d808d14f9241624480a290c321844828091120502ce059816b12fb1c7c3a148d18b9631c201fc7a7007d144e38b87130a2626fc4e98569139d144e09d87170e263c0c28947198b962d5a2e1c1370ade1a6a04dc09b0276170c01582e1059e05d456289e302690e6e00d88d08137277c1cd80d30e2e1c5404d897d0e31278e6088b8893bf03fc04d81271705276e00d8c8d028a2d3a1cdc5c300560e6c6058ac487370e6c5c445c38b8605944ed45c39826034c38b87150e22276c04d8c6102de153c632830f07ae170a4edcc1301a61c5c38a809b18c227563ea855093a317d428f40578e2e07c44f180570b2e27a24e2ca99011a23b24e0c46b14c126ce23583308a271c5c3898ab48737144c28082e1059e0e6c0bd8168935b002407b499388ce0f424b4cfab0f3924f638b87130e7e165c4eb493380363f7238cc01b0e3231ea468cc8d0282301a42bc73f0e2e1c4c4ef8a12903332042e585728f4f00ec2b4873e8c6f00ec39f85cb16d10d2e00d87150e261b8439f863707a60f3c3038bcd07c632241a581a88837106c1e947258b3204e2374cf010cbd19d624383428ba70e0405b80a28adb24a44888075105d159634789328a632a1c4b4446186ce0d0221ec3ff07b90f56363877a81370f54538809b07af0e0c18443d596ea2c0c5c4838b18223eda1aac417079d0cbe6388993079d0c161a782ee85c718bc182409b81a61c5c38885130a02026c171855f072e16f2171c2e1059e0b8c2898501072a2e240bb89ea865b07cc31e43138c5a1bb2171c0d30e2a1c4428785010626026c2fb865f05c63f9421342e396060cb404d87110e260b8c22a83130bee1ab42af80d30e2a197c2068c671dfa3242196c5130a02026c388871305c6115418985f70d5a157c1ca85310a560c3c1888b7500361c5c38982e105ae0cb4197832715b62644304856f14760ec44e2432f8e2e2aec17e8354865b0d1c197409b81362e5a189c52b0076026c1878529062626cc64f82ff0cda18bc1f18c9b15de0f3c63c431385c61154295803b01a61c5c38987110d6208ac189851d0be217fc1ea8c69065a3d1c01585bd068e306a1eac66d0c6206ac62043138e260b8c22a87110d5a157c1968313062214ac33a85130a020b8c21e830f0a1e14241ea82fd16e10f5601d84bf00361c1c1a3832f18c62c4c63285710ba615d4374849904e21dea197c02b065e0e2c5c4432d8a2614041ca852b00760b8c25f843d01361c5c3898707163e31a46498f3f06262b6c24c859f0f4a0a5c3ef86ec85c7006c1718c631e5e2702171c52b061e144c28785090a020cb42b8834705fa)) (q (ReplayFast.packedGroup 6 0x157c183cfc50db90b9605e806685c3204404042dd8c3209fc28f855f0db50b5e2428342859f17dc7b8426186ee0bf212fc5df0a4206cc15485bc836714842ef85c0836312ac25883de8037006c5eb416980362f02083c01b1471034e00d88228167006c7da409b8036145a02bc01b05c900fe12f82c704c100ee0b78a4680370b7401d801b007e17c4059809b0ac61e3c64c8c4111e632441678a83184e08040b7874d00ad02ce16e803b0136006c2b1878f059e080458188f30e2e1c54069810702d219b405985cb0f7a28a2059c107160605a433680b30076026c00d8563141e1e3c479868d0a1e140458c8425065e2b4c1f383e911de2b441e985d1097e39820b4c03b1606026c00d85630f1e23cc6498fb7070630a45348344820f23cc04d801b0ac600ec3c78c49016600ec581809b0036158c507878f11e6143c2808425082e23bc50a85cb14a5034e06987170e2a041c5c1854f061e05a47c480b282d323cc04d801b0ac600ec3c78c48820f026c00d856300761e3c06987170e2a041c61489d51901041e04d801b0ac6283c01d878f0a1e1404541842513cd02ce00d809b0ac6283c5be408b82822aaa01fc03b0136006c2b187130e220b5c16786ad0d5e122c12b403b8136006c2b180d31dfd006e0b4851d0e2e1c44069801b150616fa00dc169172e041c2f785f50036324c61f82411e6e308a00dc1070366006c0b485f5172e05bc1208c0c80372e5c00d83cd02d2041c2fa808b0e7e00ec0d886bf0d8215ac01f82d7059e096438882e1137a1a740af8043008a11a401688150166231a0d8c169020e17bc00d81b0836705a408385ef003606cc0d8c1b1191906ce0b481070bea022c39f803b172e026c06987170e2a1e9c01f85cb0ad604cc09a901104823f9c0008b390a9e0d9c18782f1186106c616b82cf02d2041c2fa825901160f345cb801b0e2a1c4461e8241069606ac3198aa4820f022c39f8b97003605a428e809b05ae0b3c0d88107045609642fd81b30d7632344998b93144611541c183448367026c16782d7020e05a412c85fb04562e5c045873f0362006c28e80d30e2e1c546448c990c6e153c5c9830f08aa0f5c1a24107972e022c39f81b10076006c06987170e2a041c64487a7007e15ac31b854f061e06cc0b78c268367026c09a901100022d34178836718a9041e5cb808b0e7e06c4083801b02d20b8416786bb048230f42fd8c8d036605dc5cb808b0e7e06c400d86bb079a0f240b4851d0136034c38b87150e22143c2848a2f0c0e19b45118a1d18f60e0c205854f05ee0d020d9c08b0e7e2e5c35d89328363006c38c8c86820f022c38882e1059e041c0bb8c2702de27f2083c7150e22022c552873f079a0f245cb86bb0c0e18241838a8f146e019450680a681170f345cb801b02d21c5438982d7059e041c2f785fb04b2022c61e8c89048206c400d808b172e05a408385fb187a09042f78c8903660b5c16782590e2e1c541708f4b153a16640bb89f881170f340b481070bf617bc5cb808b0d76310434786910e2a1c441e9840d1f2a198a19dc347041b0e0c1a0408b811610341068b97179a0f4c1e6408b820e1c4438a866302d217ec045420d83660b5c1678169020e17ec12c87170e260b8437441b385ae0b3c0b481070bf609642f783cd172e006c38a8713190e324461f86bb048206c655187150e2206ac0f186630352103430583ce820f0f345cb81690a3a026c06987170e2a041c64981b1036617d41ec8f4f0cda115463e854f061e0d141c182e28367041c64981b10c6208345cb81ab0a2506c6106810702d21c5438982d7059e06cc64885f504b206c455141b3841a041c649801b190e0f341e48b9702d21c54389850f0a02181435d8603154606cc5378635084a2bda106cb97020e324c1e68bcd0d223d3c64983cd07921c54389820d15a62bda106c50f0a0210a20d8c01b020e321c1e68169172e1a3c35d833b0bea3242083cb970dc231145cb86e1020e32640d8813b165e0e6a0d8cb970dc205a40838c990bea144c1208132820f006c5cb86e1191a1c5c38982e1059e1aec0d8822b020e083429889d7025a05dc4f545318036323406987170e2a0b8416b813b02b63fbc40c420d82d20f341e486050136006c6468b970d761474287850905c20b5c428840b041a057c3a68460841b1c5c38989d702060e6a083cb97036208cc1158169079a0f2430286030dc2006c64686e50dc6034c38b87150b3217342e7884f0aa2043c10681b503c6041c614420d82d20f243028603003632345cb86bb01362c7c389870705c20b5c0df81af0c2a18441f184391e8a0fa43bd8f0b041a057c4ed89b4836305a41e683c90c0a180c00d8b970dc2323435d87170e260b84167853103621ba654f859902ee27ea298c3cd172e1b841e481690036323435d86050c0614c437487150e260b8416788510b3205dc4f089730c1628b2428c7170e2a1c4c5828a3f0c162b9a374c71701a61c542a78605003632341e481690a3a2e5c04d850f0a12102c17b834308aa2a82298c01b172e1b8464681690e2e1c4c4278819153e04ec1cd81b102050f360b48b97003614c41e685f30bf20f643748c870dc232321ecc3d919311ba62988169079a17e45cb86010a26090435d86e8909f172c42845138a2630fa374c2d7059e05a41e6860104b2) (ReplayFast.packedGroup 6 0xb34380862d0e06142c16a86db01c60364073845d08d2118c15a8829066e1c2c35e808f144a15b449484350f3a1e5c20f46bd81c6039443488a5117a01c41058435083e1e6439d8080856b038c07286bc847b062c28582d50d1a1b6c07180e5047a0ad435ec09501221a4c43d42b58d1a140c16687010c5a1c0c07480e514720ad435e8a25011e1fac1da83a9118216b445c46bd9052110410c850b05aa1a3436d83370e16118c22e80e901b2039428a82df144e1e9429487c30bda19dc35e877b146e023c3f58191118128de07480e30fea064449642b58a160b5434686db066e20a428182cd0e061654380862d146e0ad251cc0e301ca24bc04788c2866f038c0728336946f03a40728a25011e0a543f58897076a16bc4604a2581d2038c3fa83b5075224b42d689249053038c07280e71052023c41742b585620abc15a846308ba038c06c80e50a2a0b7c2208a270f4a14a43e187b50bda19dc35d85d9125a023c460423d8d1a140c166818b0e061654380862d0a160b5436d80e901c6036428a82df01ce28942f68a3b047a24ac4098a9910962a5c54a870b04e608642208191076a28dc39d8c7f0186020211ec0e901c6036411a823d106e02344ac895b0ffa28e44ab4a3b81d2036407280e7117e23b447587ef105a23a411a823d14731c2c10c844103220ed463f8a378f8a1edc33b86bb0bb128963468503059a062c380862d0e06142c16a86db0a5209145124a2f91d602344ac4a2d8b2a03a407287ef109e0ea447485ad11ad28a604684a712b520de07180e501ce20dc046882c944f1c3410c844112d219e2512c59501d2038c06c80e501ce24ac4098a99117e212c54b870b094e086422086790f821f0c3bf884f152a16b454284cb07521e920c5c50b05aa1a3436d80e901c6039428a82df01ce03243848a0b141224ac4098a99117e212c26684a7031628940c8818d152a25fc2f685490a962a5c53a844107664002512c0e5117e142c16a868d0db62a64253827301c624ac266829901ce212c07488130e12036428a82df144a0b1463f87e10de218b45138a950bda28a454b854714ea0ecc21f877a9453039445f850b05aa1a3436d8a99094e038c49584cd01ce212c07488130e12036422087a507660ea41714a2781b231fc3db80e7109603a4409851105b60ed4427877b0a5211043448a96944b038c49584cd0532039c42580e910261c2428882db01b208541058219042225fc5218a97146a286454a83b5144a1a24500862d0ca22a2c3788a91085e3a2a512c5290a9a176c53a87b5087e1e9250cc51505be15242f6418b8a160b5434686db01c603940648a0b1412145416f85950bd22a542cc818b05be0b340bb4a0f80aa1c7c38d4a0d80e2082c5f980ce9417038c07286950d220e62504c0e301ca1a3c19bc337126107d617f830f03e905f615485b902f9092612481ba887310e43038676895f12bc0604a038e020f9c3824a018446187c34549fd889e102a4fdc365068527e6013800293d70a0c4f3c19302b127862fb89db8ab61ada4ebc343076e0d124eac55b0be21b4c35a49c789560dfa4e1c0231e1916a62d483bb0bd5173e0aa885706ee163c2e7859080db0f8c03649bd9422121c28e83e08c6f158c72d45318536040c31b810088230edc2fe81b10bfa104429883de92d715841a24339927a03a40728339066a25aa4dacf1905f9124611581a886730ce41a0834701d203944e1875f136a12445c0800120190ce607480e5067225ae02489c2892325ac22a84911379270e0118b24937b0f4c20b8419176d124629184910a3d26d628885030a2a142c5b8449192d617ec2858503079217dc4da8490903b000440e49b581ca038c16a82cd0c1126c6187810f0aa90b86170801e92e703a4072804692d724f45bc8487004e2d5249ec02b16e524ce07480e50091189633e862491e714942fc851e91df00ac0118b3e8e7b1aec2bb40b18162032c3a3873c85c30b6c16f812a855b0ab415782e11629234e13986cc91a319f42aa48c78bea06e242bc155020505863fd80710fc905760ae82d302c1214610d8100909f06441da85da904708642208081156e015240cc295019d18ce1a4834d0f39035610c867681a3180406a80d10379035630082a50c66035426a83e0902b11a41e8415386ce0bf20a6c153029a015a408c14b02a2015a3dec27f14611e9e36986ae8f43077c080478f88320f3a3a6c3e300d11cfe05b80a08e330db40aa804a8e2f12b436d47159aaa0e2c6a6471389a61a9c38045bd8d621adc2f886dc832f16f42e381970bd9112e180834305fa112c26884a90772026a35fc4cf0d7d1c464ff86cc8e0f11941e846e983aa048c08046e5878a17aa334c6610cd2111c34546e388ca0cca360c42307c11afe22281068cbf400c322851e8c6f087430c4633854a136c06b4619833209dc02b460b81ca039c7ba460984b202822e8c60107b9173e13f858314620c022e6c4b50db116961dd85b1032e17aa29ec5190b2216341e085ea8a63110c28bc4d70135144e29286f30cbd143e1858633021514260f7810a8a03158c1a144f397ea19143278f7e87d3111c34443e78abe14847e243d989d613c42798691051a3fb2113c2270f41081e14382070ee50f3610986090ced0e6e1b29004869715ec2d285e8865f17b42f486db0a7a))) (q (q (ReplayFast.packedGroup 6 0x9cc1a580c7818e0314566434b84e6129c1da8191088208643bd80c30e59085e183807f01ce212c07288bf01d2204c071892b0316144416d80d905aa142c3cc8217042a082c108897f148628d450c864b152a03241da84cd06961b743438227138a18b453a84a7087e274a1a5c0e71096039445f80e312560364302861f0c3a2a2c4e284a108761c42183c07f01c624ac0c580e505aa145428582df0e1e1c243858b21152a03244e286a10bd2169c183421780fe1f043cc821701ce212c07288bf01d2204c071892b0316144416d80d905aa142c16f82c50ee62b2439787390f2e30143a78a750dd625fc0418a8b06961b7434589c50a52151c25387cb023a2a5407583b50ad6014c4dd802d02c51bae03f87c10f32085c07488130316286437583b515291f06071892b01ca0a6414880c90c96290a3ccc0e500fe22fc071892b05aa142c1358273146a1e644e246eb81ce212c07288bf01c624ac28880d9058a1dcc39c8c050f2e29d4113834b1516128421d86eb0ef51e5e39c86c5887e3fe21a5c6050c36271425386cc842f03a4409818d032225fc50c8a9480ff062c07480e301b2039441b807f011a099c3fe821709ca13c4275843b086a10fc2208949129e24dc4ac834b0c92032439b875118fe06340c888ff0d8a255a3a8c51101c6085410888ff121e187c11347378a220b6c07187e10fa61bb431686870c0a186c3cb46498a22140c16d82cd0c9210e63448a030d0d0d2e07180e5050e0a3448d822f8c96032210bc0e300fe023407487fd04ce20dc06c80e5045e23fc0c68215069603243e089570e1e0ed421c82871236192c4ac852d157a08540c680e301ca0b5416f802d006621847fc81630e6e03ac3a882168873085421c47c181d2038c3fe80d90a2a0b7c2f485ad0f16250448583a905122c3c507434b906e085407480e3011a1ff413380d90e120a3421c422f81c601fc04680e90ffa20dc0c580d901ca0b54285822f06960abc10582190422246c4ac890f1432255c1da864b01921b9c3168651129e131437687df0f4a28a43ccc61d0db91b9e07180e5011a192c06480e90ffa0ed4133851105b603644ec868917ea28a44ad86b10a52181464e86cd0f9e1f443bf87a50dce213a325c5110a060b6c166864b0d12280c5fa434b84720d2a3c5c51505be16bc2f4434b80fe023411780e901c61ff40c580d901ca0b5428a850b05be1e2c0c48185032221844858957069617a436285950b6216bc49b8941019216f41d984c90db61bbc5148e8a8f2f1b344ad478b81b201fc046822f04ce2b2439a8ff9106d1b1628a82df0a9617b2117c0e30e1e1c344ab8a1912b101fe07282d50a16039c03f88ed0dba08bc303c61d0c3601ba21cc18d10b508be28582d501ca01fc47686dd0c0a038c43a828b01d21fbc41b851505be23ac10c8441087217b44748191076a181c1328263045e224c45186c5111614b433d8c390f82074438f81630ec700b402946c585aa0b7c1d8460781ca03a43f783b50322086438680d9058a1cbc07280e900aa1fba21cc0e511d61c3428582d50db61b742f8860501c621d414580e90fde036428a82df0a520f9c33d85e90f8a23a40c88c7f04ca098c44988a303f21adc28c83b10aa107e628182cd0d421c84501407f81c6039443a828b01d21fbc41b85150d7209a40fc88eb0432110421c86b10c0e14a403f8189030a0644449889d11d216bc7d3407f8d721ac422082190e16039407188750a0603641668c7f058a1f143c587b70e7219e431687050b2a157c5168f630d6a23a42fe85ad11ae132c5bc807f181e0e3a303c6b90432110421c86b10e16039407487ef0a06036428a82df059a17b44748191076a31fc16287c50e72181c33c8f630c5a165438246078fa6039416f85150bda23a435c818b01c6142c29588cb0d8a1b2c367866d0c0e128c64588dd137e17dc17b8f8b0d691b1607282df0a2a17b4474852b119603a43f783b50882086438580e310ea03642b489bf0d8a13e4375c0c501011b1628880e50a2a127c7f188dc88731c2c07280e90fde038c43a818b0a06036428a82df059a323c21c87010192133436285290bda23a40c885cb1cd91b1607180e510ea133438580e90fde036437588e903220ed463f877b0f8a1b1433d46eb81c6039443a84cd0e1603a43f780d90a2a0b7c2f485950dde1f6c3ef87e11f5631fc33d81850d8a22743d285b10752235a21cc70b01ca03a43f7818b01c6036428a862d087214a433c87b90f8a39fc63f8189030a0644449889d11d23e9c2d785950dd6032221cc62d0316323c38580e501d21fbc28880e301b2145428582df0bda320c47485cb032214ac29685690ad631fc465888b137e224c3f087c50dd619dc21c83cd0192181446e88a31cea0bdc20585fb037a196c4c541f98d7207e411ec6b104791af630f88dc847b062c5ca41f98d72144428182db059a07e438287010d0e157c2f886b483f309a438580e301ca21d414580e90fde20dc0c580d90a2a0b7c316864b115a01c41058bbb0de617a44748191047e305c3b181f88317140c166868d03161c0411e864b0c921af412280e301ce142c16a868d0db603a406c80e50a2a0b7c4958813153222fc4258a9114861c2c253827300ee10d4263820b05222eac35d8bb30cfa17b454a8191076a1dea35ec68d0a06) (ReplayFast.packedGroup 6 0x25407180e50a2a0b7c2f4811d097e12f406485ad10dd047603f8093012a02440be811d01c6039428a82df0bd217b43a7887b09321c2c07480e701b213e439d817303f221e450c801e83f3038c07380e503f220920b9c17d01c60394073882502e621e40fcc2191ff105f607180e701ca209421f844110d605cc43c411d8126038c03f80950122039428a82df0bd217b43a7887b04d21c2c2ca80e90fce039c412818b01b2139c1d483b310de21ac0be85b102e603244318879051a061410c8e6c812701fc0c580e901c6036407282d50a2a142c16f8829012621a43fa81f9023a28e410c825b09ce0ed41d483b3125a249449085e902fa16c419785950192241c19b8297030a09cc736425b81c6024c03f882901ca21a408e8a39043211040fc849b01b2096c06484bf07ab0e5427c425b81c6024c0fc807f1052047451c844101ca21a424d80d904b613e410c83958e763fe212dc07f01c6024c28182cd097612f4494892504b616cc2db83950e02194c28f43958de6144428182d50a1610942fe86b50e620f7a12dc503059a08f638287030cae194c11e85630a3d08f62818515072905f628a82df0b5a17a208ec1f901c6024c03f80e502fa08f408e84bb097e24a432480c883f3038c049818b01ca0b5428a850b05be1c3c384870b164224b406489310bda07e436e423d81c6024c072886900fe20a428882db087610d421f89271252248432480c902e628dc11e825b0d121a2c50086510c362434488833704da08441498a5e84b705cc51b80e3125a05f407487f505be0b3429480530e5e1ed42ed85950b3205dc483423d81c603a43fa80e510d21454285802d006a096c49141738a2a0b7c0b9417d81c603a43fa851505be0ed41d9892d124205ce2a385ec823b01fc07180e5012621a424d882901b21e943bc84f90fa21d4c7b2873b023a24b450c88f702c708547fc411d80fe038c072809310d2126c07487f51052062c28882db05aa142c2e4819102fa181436e868b0d0e0cdc29485230f9615a42b5892310c20474493817301c60394434827302c600b458b416385aa145428582df02c60e0407d82f70aa5047607180e510d20b5416f860d0f662434016816301d603ec47b8215023905f607180e510d20b5428588d312621b7430e8173921a08447fc409380fe039416a850b01ce08f436e80930c0e28e2049c50b05aa08f436d81730b7a158c28c86dd0c0a03a4072807f011e1fac0be88c1076a038c0648709098220a428a8219088210e422d852b116a0f54072807f011e05f446084c101c605cc064870901d21fac1da88290882024c0c580d90f4a1f7c392879888b7036462f867b08b625a221cc66b01d203943f588c1076a036428a850b0a52153c33d87c30f4a0f5624b8495116e3c6c45d423d82e608f210bc2d50a16157c2de417d81c603940b980c90e12085c074807f011e1304414818b0a2a0b7c07385e90bda1654294874f0dde0cdc35887db0fbe1f8424c8c8f1f5605f451c8a190763151c00f417d81d203943f580d90432110433d87a50d8e0ea463f88b9030a16c444b4173842e03a4072807f011e1fac260818b0a220b6c06c851505be05cc46085e90bda1e2c2d385ad0b461d3c44b88b9113a0cdc0c283a9170a2e5438586f307ce2e443438b8b147219bc33883d482e7085c072807f011e20a40c585110a060b6c166817d076205cc51c864b114a01c45dd86f3087105ce2ca80e901ca023c3f58897076a064438784c11052036422085b50f4a1ddc3ad87b50e8e05cc2ed88190a5a01c408545b581ca144416a85150a16126424a8459118a22ec36e874f17022de429583fb064622d21d8c07f011e03940be8897042e1304414850305aa142c16687050e0616e43168a3908820ec424c88c50dba1a84302889d01aa195c32c87b9117a22943a38077103105f610b807f011e140c07282df059a16d438287030c5a16e451c83b109322314350817d11390ec603f88290882086407480e5011e1fac1da81910e1e085c26080d905aa142c16f8a270ef61e9429687c3110219dc30286dd066e225413683b1114116e628182cd0e0a03a4072808f0fd60ed40c8870f098220a416d80d905aa142c16f864b0c92229445e807104162eac21a8baf0b962ea433e86dd17663e6419b45b581d2039404787eb076a1c3c260882901b216d42dc889d0e2228e43258649114a22f403884350f751c462208710913b039416a850b0932125446288bb0e63185c36e471181d203943f583b503221c3c06c830789f21cc402a421781d2039403f808f0fd620a407182b10532030c14a82910192225c452878b0c96230451c83b5104501fe07180e500fe24ac3888a95042e0a6414a80c90f1627d210bc0e500fe22fc071892b0a2a0b7c3888a950bd217b43a789c504e6129c2ca80e71096085c54b844104320c1c07488130316036444e80c9099a1bbc3ef87e10f4a31fc1d48185150a16c44fa489d8a2a0b7c2f480e91026038c49580d90f1616b44fa8a85030a132c1d4877a8f3313344e7474f85aa142c36d83e70db91c46073807f1096085c54b844104320c1c07288bf01d2204c071892b01b206441da8711018e02b455e471181ce212c074881301c624ac375c0c31045031e06383b503221dec16280af0e5e05aa063c191018d0d2e0c884410432)) (q (ReplayFast.packedGroup 6 0x25fc54a87a90b0e16d453e8441075e00d458a8f1d0e820314252c73501010d2e0b5839901d2204c037826b152a161c53e83af006a0d2c38f8052869703a4409806f02d60e641358a950b0e29f40568743016909ae253870b015a03a440980e71096038c49580a500de159c28882db01b203941a583b50b6a1a2c3e085291cee1ed43db877f0e5e31fc30b820b12fe16c4113864b14ea032421f84cd0f3d05ae05680e9102601bc2c28589152a29f401a84a502d61d0c58a416b81d2204c38f816a815b029403782b7057209bc056826b04e626ec51a8a990b0a2a540748813076a039c425806f0ace14440298abd0e5e10ec22087b5151616d42ee852914011b1e36883af13fd05c60c883b502e11ace07280e90fde22fc052806f0312064444985850c7d1ac628182cd0e061c04350c5ef0871181e2c18a088b970ed47518e7686b30ebc01a87790f0a0d622ddc0a50ce201bc4ea86050ace038c07280e70b76032430380e301ca21a414c84c101d21fac28882db01ce0cdc50484990d921f1c3e78e7f0efe1bb431686890a5239dc2e588c08ce301bc4ea8605014a159c28882db01d2038c07280e7012202543f385bb01921a5425f828d0cde21ec13486cb0f8e1f3c73f877f0dda18b434485291cee172c43b466f81ce0394303465981c60394052806f13aa16ec0648875051620dc30280d9046a282c121861d114608443b98f9d038d18fe07180e511d202344ab46218b7a176230bc21500a602b463f45d98a220b6c34480e901ce172e2a483b08b7b145416f85ef0cfa10e42f545bb8a060b3438187010c8e15641f845b5814a16d454b4399814a038c07283988b730a3437645b581c6039451745b1814a038c0728a431222023c45244258a22140c21245a38ab62e7a2ccc10f003d15ae1a389b48ad315642ef85210b7d159629283f082ef10e40bb450f8ab2300222dc5fb087315647b843d983221762052c0e301ca02945aa43cd83220ed4793432f88821aca16ec6e10c7d0a262ae836d0685096e2fa8f58846306ec51883de842f0fec0fcc5f307bd01be07180e5014a01bc5aa418b92fa014a0bec12701fd047633e854e812719f42a8407f80fe1a4c348895c80ff1594495406f8a220b6c07480e301b2039416a850b01ce062c03f8093012a024441287e7023a21dc3878191076a05f4037859503f2032410b828d0db61bbc43d87d90fba39fc24c8269180a1dfc3bb86cd0bb6110430285290d1621e20fcc06f0b2a05f4072807f0126025407480e301221f9c08e8877076a1c3c06c82d50a1605ec0fc8231109e1ed43d28499092a21ec43886db0dba1a8430b423180fe024c04a809102f601bc0be80e501d2038c3f3811d10ee0ed4387818b0a220b6c06c82d50a160b7c29482310c5a1bcc36d8c8f10f61264134856b0ef21e744308c051f561b34302868b10f214b41e6885f047b3ef443242318a5207e407280e301ce2094288850305b60b5428582cd0e021a242af8879043208c424c849510f61cc4438423182f6039407480e30fce0ed438780e7104a03641ea41f981ca038c28882db0a421494344887917222e045af852b0a5a143a037c0e301ca01fc04980950122047443b80e7104a140c166806f0a3207e411887050cae1c8432c887310ce01d45d78bab0b962e9a118c1f90c0a01bc28c80e500fe024c04a80e901c602443f3811d10ee064438780e7104a062c06c82d50a1603242de828d0db621ec24c82690d9a1f4c63f8c2b042a082c08541f980de146c28c817d01ca01fc049809501d2038c04887e7023a21dc1da81910e1e039c412818b0a220b6c16a850b0dba07e443d86b5019212641348c8f192a0a342e5823119061104291868710f101be0be80e500fe024c04a80e901c602443f3811d10ee0ed40c8870f01ce20940c5851105b60b5428a850b00de1b7443d849904d207e406486b1051a323c64a85690b2e21b44378231087610d421f844110e221cc435887905ee1a1c32189f106f508c607180e701ca209428880d90eee1dec73f820b04321bb443388790c5a2fd20fcc0e500fe024c04a80e30122142c16a86dd10f609a424c817d01d21f9c08e8877076a0644387818b0a06036428a82cd0e0a1c0c0bd85f70d6a1de43cf8563180a1c7c367856910da1d8c1bf417b81ca038c0738825086a1104439864910f101be0be80e500fe024c04a80e901c602443f3811d10ee0ed40c8870f01ce20940c580d90c0a01bc43d849904d21b343e887a5087610d4220887110e621e430f864910ca032410883d880df05f4072807f0126025407480e301221f9c08e8877076a064438780e7104a036416a850b0db617c4037861d0c4221e4438851f0432110424a86a10f4a03241468231058901be0be80e500fe024c04a80e901c602443f3811d10ee064438780e7104a062c06c82df059a2194131821100de03241468c7f0fc21bbc2cc817b10c501be072850b05aa1b6c07386a10c2e01ba0bec07f0126025407280e30122140c16684bb097e12f443980c910de08f4072807f0126024404a80e3097a21bc25f80c905aa142c2db817d04d2098c43d886505ba1b720bec09300fe025404880e301ca12fc06484bd10de16ec431828901ce209425d88730c9221e410c84e501d21f9c08e887703221c3c0b9c0d910b5047603f80930122) (ReplayFast.packedGroup 6 0x3a43f78189112601bc05288bf032218fc2c388cf09460ebc15c82c301c621d42b380d90e661cd4602879d0d9e132c05788d6816b05cc05a80e5011a22fc05280e310ea0a2c073882d01d21fbc03780d905aa142c063868d046a1b6435880c90e12196413540c782e602d4072808d117e038c43a828b01d21fbc037851105b6036402a872f018e0ab42da8687042227644ea88a31642098c16242ad81ca03a404687ef016a038c43a80e7105a0b6c166882300e2081445640c781ca03a404687ef016a01543938e7f0e5e22fc07188750516039c41680a50c5a031c2da882300e201cc06288ad11c21bb432d80c8818f05cc072808d117e038c43a828b00de036410882ad058a09941318893114615fc063864104cd0ab607280a500de038c3848b210192156c34f82678c8e147a108c0e701ca0234416820b042222b4451864b018d05ce05a80e5011a22fc05280e310ea0a2c07487ef02e6138c13382ad0192015439382bf1cfe0c4a15fc26701ca023445f839904d21c2c07188750516039c416806f0ace144416d80d90e521cbc60282c50d96086430286870b690ab6072808d073205cc07184e3117e09a438580b510ea0a2c073882d01d21fbc06c8a0d115a192c135c5b50432283a133c0e5011a22fc12280a482e7039404688bf073209a438580b501c621d414580e7105a029406c81730d22032405788d70996283419788ad0c9616d2057c68d0a060b3407180e5014a0e6404688bf0d220324380862d0e0614942ca851105b602bc2d983f114761a2c3208c0082e7039404688bf04d21c2c05a80e310ea0a2c073882d014a01bc2b3851105b6036436787c70fa21f4c73f8c7f0416086410888ad0b6a228c32580c9099a1bb43d2862d08761af434340b581ca023445f80e310ea0a2c073882d01d21fbc052806f0ace144406c82df09ea13b41d783b5075226fc31f88d70b0e15e42c18399112a02bc36787d318fe08541058219111622b42da85490b52197a057c0a50a06038c07282cd0d1a1a44056c0c90b5a1c0a046c0a5015a02d40468239015d023607480e3014a02b404687fd00de0394387870b0c7e256c2c185851276013c01a8b0c816b03a407180a5015a02343fe806f0a0603941668189030a0644430890b0c7e15ec2c280b50b5e1c0c382816b8bee1ad205ac0e901c60294056808d0ffa064431f806f01ca0624430858712761614514839904ce159c03f87cb0fa211b405a40af81c60294056808d04ce20dc06c80e505aa142c05784e509d610d421d8441087e253c4a485b5126e19243a880c918fe1cdc3468a0b0c361b62057c0e3014a02b4046883700de159c07280af04160864108891b0b6a243c32580c9018e0e645148a0b0f961f443e38e7f02d613144a786510bb21b9c31f416b81d2038c05280ad011a1ff406c87a5076a1bb431f862d0bb1031e037851105aa142c4ec861d13c21b62057c0a5015a099c0b98836815b029403782db01d2038c06c80e50a2a0b7c16680e71256212c40980ad055a09ac15f85b50e1a11040b589d50d62032414c84cd018e2a5427885290bd615640578a850b4a16a44fa83f10a3e06142fa8a0d040216c2057c0d9014a038c49580e91026039c42582bf0b6a1c34220826b015a0394037816b13aa1ac40648299018e2a5426682ad0ace0ea40578189137616141cc84a70f4a1f4436840af8e361dec38f80af00a505ae073884b057e16d4220870d04d602b4074881301c624ac05280d902d62a540c883b50dd6031a0b5c0e312560294037850301ca145416f82cd02d60a6414a80c913ea16bc2f5870310ba1c121a5c5f71efd05ae073884b057e16d4220870d04d60ab405680e9102601bc2b380d901ca145416f84f10a5217ac0b58c7f06961f4c4dd80331696013c2c1839909e7129c368416b81ce212c15f85b508821c3415680ad01d2204c071892b014a01bc2b380d901ca06240c289bb13ea05ac2c385af073229f406484a70da20ebc26689fe89e31c342b38f0f0cf62a643e2858518fe06244dd42bf84d60ab405680e91026039c052806f0ace144416d80d90f820afc58e868b0a5205c454a87a907610afe05287c104d60ab405680e91026039c42580e3125601bc2b380d901ca275435880c90e120afc54a8191018e31fc275843b0fa62a2c368861b15310afe310806e84d70ab405680e91026039c42580e312560294037856701b2039415f820b043208442d885b5146a192c06484cd04d6187430f83991516129c21d86d10bae1f4401980350f4a26ec4df83b50b0e2a52135c0e7109608642da820b0b6208544bf82bd00de144416d82d50a161ea42798a950db209ac1cc42ad81ce212c037851105aa142c30282ad15321b64278820b043216c427985b489e303a440986171376062405680e71096029406c86cd09e213ac22087b10b6a11b43e082c48d9b03a44098617137600cc0c480e710961b342768abc8d9b03a440980e71096185c4dd8033015a1712156c0e91026185c4dd80330312039c42580e31256029425386cd0b6a110410c8a3301860ab2366c60501d2204c30b89bb031209ac54a870b015a039c42580a50a220b6c06c868b0f821ea42a3897f14ea08543cb82c48c2f181405680e91026039c42580e312560294037851105b605ac1cc870b094e0d2c15e818d0322))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294040807f011e039404188c1006a20a407480e50fd60ed40c8878281070204052807f011e130401a882908821c3403780d902ee020c27c873b105208642208ff881070204052807f011e0394056888101d21fac01a882904321c3403780e3075e0ea41d988b7117222d42c3854b1122020c0c480c9053203140b140ad80de0294040808f02ee03a407287eb098200d4414821908821c3428180e301b20b340b983af075222dc45c8583066e030c346868f0159030e04780e501d21fac06c8829098205dc0b983af116e160c19b8587112a06342b381630d9e030c25287cc82ef039424c8497066e160c45b4173831a0c1a0b1c0e901ca1fac2b380d909da0ebc45b85870b06225419b8c7f0fa61b3a03fc035014a02044148219088201bc07480e301ca1fd4434849b00fe058c1d783b5124624b405ac58710c209bc01985c480ff038c03f88f701d21fd401a8081014a01bc28182cd016a0ebc1da8a25124624b438287030af2160c0b540b59052038c07487f501ca21a424d821908821c342b3850301b20b5428582cd072a1f4c3db84f908c612f43e58925066e1b6434f80af125a020c2d68f7f0a461c12057c52d1ced01fe07180e90fea029403780e50a2a0b7c03f8a370312061443089070b0e248c1d78163015e16bc2f5407f8102038c0728869093603a43fa8035014a20a410c84410e1a01bc2b380d900fe032425f8097124202d40628163075e0ed41d48923125a24942c385830b4a218419b890704de1b3c14b8fe882c7029404080e301ca032406284bf10d2126c01a882908821c3403785670a22140c16d80d905aa142c16680e70f4a1f443e583370db2156c4f086b70bfe17f43968203085215b2062c2d50a161a3436c8a08816b038c07487f501b214a42a580b4812f0ecc1ea407f8102038c0728869093603a43fa8035014a20a410c84410e1a01bc2b380d900fe025c29480af016b172c49640af8a060b342ef853f0e0a0d2c381409781c603a43fa80d90a2a0b7c04b892d0bd628941ea409781b202361da83d480ff038c0528081105200d403785670a060b3427384bd09762494494807f010624b404687050e06194c32b8f7e811b038c07487f5043211042ca83d9072a1eda041c51505be16b42f5407f81c612ec49484e70ace140c166852900fe177449685df0a7e1c1438186531efd01fe071846301ca21a424d88290432159c16a850b0f6a1eb43cb8c0512421f2c2a283370b461b6201ac081014a01bc2b3851105b603a407180d901ca039c046808f093602443fa882f125e00d403f82270d161ea44908529012e24b421f870f1cee1ed43cb87a5041612fc11785b080ff00d404080a5011a023c0718091125e126c037856701ca145416f860513aa1ac433780c9066e12fc50482730da21f1c73f807f056228dc37785490b2a17aa03fc605011a02940408091011e038c497866f066e09cc24d806f0ace1b443e7877f0f8e39fc07289d50d62032450484bf006a03a43fa851105b601fc15786ed0c5a1a242948549012e1774496407f8c0a023405280810122023c071892f0cde0cdc139849b00de159c36887d30fa203944ea86b1019200d438480e301ce20bc28882db01b20b7c166879718fe248414b854d120e1a242f78176806b0204052808d011e038c048892f01ce20bc07487f5093601bc2b382db01b2039416688f7042a063401a860513aa1ac433780c9066e1c2413986d10f9a1f4c39a8f8718fe020c14989270b62187c48681c7034607fa01ac0a50102023404880e701c6023c07487f5031a24bc03785670a220b6c07286870d16148c04b80af00a600cc01a8861124616242c0851f066e190432286430bee01fc2b68bba815f038c07487f505b6144434580970a52039c417818d042a1cac39787350f6a177449685470d8a248204bc3b5076624b42a38920811b0204052806f0ace144416d80e901ca02d42dd868b011a025c41487eb015e0ed41d988c10a8e22d2057c0e901ca1fac440818d00aa03a407287eb1102063410a82db0a221a2c294872b0e5e1cd43da85dd1182151c36288b4812f0b6c28880810b761a2c29480af0c5a029407480e301ca039c04a80c510be025c1d88876812f038c07380e5014a020404a882501d21f9c03785671cee1eac3da8e7f012e05ec06486950b71025e39c8162811b029404080b505b614442dd868b0a5201bc2b3808d044e025c07480e301b2039441487eb10d2230445a84c10e1e06441da8e77087e1ed439787810f4a014c18a8497092a001c17a409785b6144404085bb0d1614a4052806f0ace03a407180e501ce025c04a87e7104a21dc4358191076a39dc21f87b50e5e1e040298315018f001c00140c58102029407180e5097e12ec064864910e502d607180e51472025443c40af8102144416d85bb0d0d0236040851105b6039404688c30b761ea2046c081014a144416d80e301ca025443c86710f510206052806f0a220b6c07480e5011a22fc3f780b5031a0644445863f010216d43d485490b7a1a22040c06f011a02d405280e5117e03a43f781910c7e1acc1cc81891126161c46784a3075e15ec0c6888b057a0b0c071887501ce20b42b382db01b20b3422080af010201c403980c5115a23843d287a30fa208143df88a3035e197428f40af811a02d4359839901ca) (ReplayFast.packedGroup 6 0x32b22e5c16f1c99171617680028b7b008c65645bb84823c222dcc6b90b2116d62328f5e8b67136438145b1837e03e22d7c007004116b60128ca68b4717bc2d141c98de2033c0e487e08b4b158c7c245a38cfa189a2c2c16f1f59160e2ff8f688b03158c77f457f8d5a15ee150870483b7076c081456f83de3e7a2b6c6290c46153611183e88a931ae40df862886f30dcc1bc454589160a22158c00105620bd229fc2cb02b514b624583428a570a0c3574517847e3bea289c1f305b90cae20c800312e20cac1e944f98d72185227ac419181d13c6015834f06623dcc1e5826489db0fac4c944bf800a12fa273c6f30d6d138e08a81e68983001c25fc023000512ee1ab82f4894b11a41218aa08237046c3aa87b689470d5c80640218042000a07ec0fd0215126e2458344841b0d1c1068308893319ac29c4497848a2c6a24ac1410761118e71b823f1d55117608a850885870b0c4b842ad87d60714156445988020c7417d4457868e0be2225c41906150dee026805b06f5110602b8fbf0a22109a1bcc379013510fe05b8068886b09ec0ad427d83c209f4034409981560262214c3c306f5109635d82450d350fc635d861487b3045407b43d580b6012a1e6c379017f02fc02643b1804e08fc09b43af869e0ad21d4c29b00ad08c61b08230865b19b41964399869e1d721cac34513ae145a1c8c6f30d590d661208d0686970e2c6b8433781ce0394033415782ae053c02b432f8dbe1a62194c16f0fad0c560b78a788627091477d430783de2a22171c4a909620d0a16bc1c51f7501f603e806a859f0e441b08340858b0c34161c383154e0d1215fc39f1fa90af61888f88857312140b18411068904be1f5835481eb04bc07a42b588ce00a419842b186520f42157c40d1d190ab60048f110c2a15bc07c429780123c1a145c02b04df0024001426b88323a32132c34f05ea0bbc0008f6706063dca12fc23f1e6108f61f1873d05d2272211cc2411e6108d600489f884630dac04d422f80fa01e2113ccf11a62086620c81ec8233009c08c421181c20f32105c0db13a5081e13182068407112c1a041c784e6175a052c5210149061e2f98456812f064404b407f830e01fa0d9c21d10a106362af82ce82f71c2c32a4177876a0f6208ec5230239024e291809282e715744fd41718ab206ca0b5c55904bd058e2b182d681b317dc7b640d58bee144a064c6011eed031625387ca81870a8438940b58c0206f2057c601037502b625986da814b177c2a84097876a014c3b083d8812b107418540918bea189a047c4ad0db102360c981748107055407f4081830e176a03fc59b0bb501be6c4838b1add00d628180e301ca0b340378567014a020403f8091012a020c064808f006a138c27384bd10de023443d82690d9e1f3c3bf80970e061c142ad816a812f039407480e30fce16542d683d910ed023607180e5014a020c064808100fe0254048806f011e00d425e886f097621cc04b85a30119025e28182cd0b6e195c382408d85aa142c046408f85aa142c34682b5011b1ac436c4035814a01fc11c80e301ca029401a808100fe02440738095104a086422080e90fce1c3403785670a22036428a8097015a2184132808d0932125c24a887b10da21c42c1808f10ed02363e9856701c6036407284f90d9e023443d40ad81ca03a407187e701b202b427c83af076a21b42c38876815b038c07280ae812f00d4052808100fe024407180e701ca0254412821901d21f9c386806f01b202b44308097015f126424b887b0b1221b204bc0a501ca038c040807f012a036401a870d012203a43f380e7104a08640568861088201bc2b382db05be025c43d808d0f3e1dfc2c288770322172c057877b0a52217c131823c815b09940c48c7e812f00d4052808100fe024407180e701ca02544128219088203a43f3870d00de159c06c82690d9e31fc3e8819103121e9443b8861075e161c4364083806a0294040807f0122038c07380e5012a209410c844101d21f9c386806f0ace036434a84bf051a020c43d849904d21b3c3e887d30f4a31fc1d783b5031221b443b858710c1020e03f828d010200d4052809101c6039c0728095104a086407487e70e1a01bc2b3851101b214540418497092a21b443885830b1221dc4308265011f05c4294852b1fc621aa041c06f014a020403f8091012a023414684bf0d2a1b7c01a80e301ce039441284410e1a0b6c06c82d5059a1ddc73f86ed0c5a18c4317886710e6020c212408d81ca03a407187e7075e0ed4436858310ed020e101860113b608c203fc0350e1a0204052806f01d2038c06c80e51052110410c807f13aa020c047849b0fea1ac406484bf012e020407180e5014a01bc03f89d50106023c35880c9097e03a43fa849b0c0a00d441484410e1a159c06c808d075e0d643d283270f860b8c06a408d81020294041808f01c60394037807f13aa1ac406484bf01d21fd424d803510520864220870d124602d407180e90fea0364046892c8107038c07280a500de01fc4ea86b10192020443484c101d21fac302803510520864220870d0ace036404180ad1182030c15c81891122161c2c288b70d8e0cda061c0e501b203a43f580e310d2130405688c105320c1c1d781630c0e22da056c191076a0c1a041c0a500de01fc4ea808108ba11643cd8c7680ff)) (q (ReplayFast.packedGroup 6 0xb6c16a82df059a1ce4220438181d61ac416d80e3059a16e459b81ff166607bc48c40bf80421ac416d82d505be0b341c680050e7202fc1c08b40871b0084358873917f602fc1c0c30f08950b861f1878e83d303a407180e50ff600bc43940bf81d2039c1704021871a00845b681e90a22140c28a850b0c1202fc1c046098d620e34010836d16da07a43048009000e2cc42dc8b37006a2cca304cb6d00420d1c397450180462cb21c6c02116da142c28a86a106f9058e1a28f2d13c5013e30083ff03a618a201ac1ef0d8d00865b68021000e00d402786ef166e1ac459981ef0719013e07480e50e7500d6010800701d2039436b80350c120084003800912661aa45984021806a013c29686b105b60b5416f82cd004214040b1845516a62f4a010c021006a013c499852d13f22cb2027c0e901ca1cb402788ef00051cbe07280e70e9a0bd2377c0090b7101c62328330806b1bbc01a8933167500d63778035004601c4001441b88ca106a038c00500e11bbe26086a116491b5e00480490b73182c59840718c162fda01ac2d5059a096407180e501421b5c39785b90a160b5403886d9059a096401a84550dde314c5e58c590e6a2a84625855d0b2204ec1d846ef8d621cd479085af177d16e616a82cd04b200d419c8c2f018e16e2038c2d5059a096407180e5014201c436bc6d7165a1a845e546d781d2039436b804916a11b5e07480e5092e04ec0278b248b7330bc3508b3680e30b541668259006a0ce403880c7185d01c6397803508aa1cd40388bcb17ce16e435c869a8b7300d419c8f350ec62f642ae859080e31cd4397803508aa1b5c62c86ef00e21a6c2ae85b88ddf00b437746d78e5e1cd401682d505be1d9c2ae86d70e6a00d422a80e901ca164435c869b0ee604fc4034773965e30223b3c02d05aa0b7c0af8763076204fc5978bfe8ec70d5c0a289b880e31ac407180e7189605140d5890300e220f239ac23f04822f9a358c6b1165603a407286a112e61d8c5d246b18ece1cd45cc8337037e182c3588ba28e6b0cdc39a822b0ee62d845d147738e660ce4305877317351d9e5cd8005066e06fc3b380f88ee7038c07280a104561d523b3c13f173513de00384f68ec71d7c396475b822a03ca3aac13f026d160e29085828ea715842928f48816b078c11580b48ea3039407382f700d11a864b986a112651d3e3af87438e5a25ca304c2d5059a121401a860904ad0e361c683368e771cb4027473981ca039c1fe80688e6f0d9417e46ab8d563f12396cb730e5a04ec583822b0e6a2d5411f860b16c91cd607180e501411cce07180e501451cbe28182d50a160b34397473184562c1a304c0e301ca0b5416689050c111cbe12e849300691cb639682df05aa24cc0ac472d83d20b7c16a815b02b20ddc5b643918bee0e42377c2df05aa1b5e0ac87a101f60cda0f4c6a1068e0b7c16a815903d203941d641e985be0b540ac860b01d20394073833703d201a2350c34701d2039407386a10c160cdc03483ad03d339d41f181e9003d1aa628880e50a16039c19b806903be102a350c6a105aa0b7c0ad836d16e51a8609d8347064a24f409b822b1d2600d22f6c401080a026a2edc5fb0371165e150825c889b113403540918812024227bc35105e912ce0808619020511c636b86dd08e212cc1ca43a98dae1c5c1d486da89d309e412e43c79a760e2c6a142c181f618a2159c5eb0d4217b2125c24b1e99030627b82c1056613a42cb85db0d521bba020c041018106861e381a087ef047c07f4065835a0e5403280a687530fdc0fc40bf92e6026c11880be8437086c1d4472b8da6156c4ea86af09a612a42474729882e07c474f8f8883fb07f40e581b88de30ffc0fc85f307ba168c26786f108551c9e3938e111c0a119470147279cf211ac2348e72872b18041ef42e385c60e522c3c5871f4d0a9605082a503791c9630081b8896f1d9c3f040c1896e03020d0c1a100b907462fa81d1037214c40dd471b8be218a4311845104461a22389c5df0e23163c2c5828309661b62381c51b0a320d0c1ef83e109620e5622183948723157c1c846e18dc20bfa378cbbd0c4d1bae012835106610f161e2858a8dcf0a7c12c46bf84b20a7c05140d38d7e0d8c06983448dc30c0435f83de8da3074c79d46cd824e3c12361c6410cb9128e00384a284231c3c108420b8e12082a15cc5630571071e38581c680ff0e9c03f42cf8ac20b3a03ec70b0d8501e603c807d034d019e05b80668d97122c3be46c7871a040a362c27704ad1af636986ac8c3707bc30d46b3878a3e9a358c23f03511a7e32089f880fb06fc03e469983be1a4609381008d1f11544b546258bde18922cfc59f0c3919ee3698f968ce3177c2a7461d86121874084466f8596095a32fc1df0c5114b62b1852c8937158c24d465d83de000c0d581310219196e15880028cb30e3431446578a463e1232ac63d061e194e33585548ca305bc5b087d50201192e08785528c83106432083ce8c9315842b246458aba1c82321c5ef0cfa188a2a4c1a90a921a6a320c2eb089518fe09380828c6315642c8462f88323bf22e2c46700520f442e283308a7b146c36989d50d5e14f4310c2cb1499187e2ef85528c3b043c7fa461b871a215a30bc23f1e41167e2e4859e8c0f17c47bf457f8da615fc4ea45d98da618a22ebc10f0106) (ReplayFast.packedGroup 6 0x19ec2ad86d30b1a0f042f886230446159c302868d0956026c26984d5099e0064571894715ca1b2428f87c70a7639fc344862d053100661e0842d0956026c23f84cf090613bc27586050d1a10dc21d80190d921f343e787d10f221c7c23683ef05ce0df40168b470066017c020883f0fca062402940339192151c19140199562273442a805f00322394019881e81bf17640e981dd0e8617640ef81d303ba19ec2ad86d30b1a0f042f886230446159c302868d0e9a12ac04d868508a6111c33f83dd0a3e030c357853d091e169c1b685950bc216ac257812b00ae0a1414f80df042a09c6250849f11c9085633783ec81bf285c06f8ae3128e2b944cc88531396060c13884cd042a1b6a337c78d0f2639fc3e886c912a61e6457c45a78cde17aa29ec09d00d1030e2ad86d30b1a030c2d3853c8e9b17640ee855b0da616342f88623044619844ea82a100ae178413387048e8719ec2ad86d30b1a0f042f886230bb2088c27e87430cc21bf416c85e700ad1d0e27e867b0ab61b4c2c683c10be2188c2ec82230906134c357851f0a761a2433782b28e830c7c7a88691024e2eb239dc4cf085614142494739994a051469645878782161a1dcc30105fa0ee4166420d8622083480647198106003c38c4037869e00da023c0b7008d1a561f3871a81571a542d0406d8bf210e201ec03d05ea02ac0364735909201dc41d473387661de237cc8a911b618d446f40df81b6037c41a42d98dea1be434482d90bd50a563848fce833f0a540e4412b833e04aa36dc7091cd90eae26184c5132d08a622982290d110a3e4b28293051e25d2174c3ab093a0ba22bec1c50c2112d625a857d0db50a6614c86ec8e5f009419845d98be2176235ecffd039e041c7e346618be2156c35e439b8a420e6a32fc1bf0e4916ce3328661054216ca019c189006518ee2f9865e85a30b2416881cb04b112ee00384ba87231ae42af85f70de60e443578455045618ec1e842f386220bcc746472d8c020b522dcc5fd05a9136e26d85b88e07074c46346ef839e3eba372c46b1e490e7e1cf83da8dc3133c24946d7883a3a32090c12101fd1b0657a830084c714347d0420784c60694103876b048d086e13a821a89a313441db809a8d530ddc3ab42d3858e0b4c0ba44418a4a1102210c5f907be0f7423784210135034e1fe8f570a3a0d0c06982fe85ef136c26f89bc81a70bdc1ef83db0a3a034a10fc21f0c9e1aa2358c723002a01aa354c5411de906be0b79010835b06b40d782a68d430bf417f83b7059909f613e806a8d3b0034023469b814616e405342f3881a3f5417941b788aa06da30fc34f2019186608a89ac8b7f0c2419d82f08b3b09042e1453187fa3fda297cfff00d1112622480688317131429840338f6200cc0c544418de6157c2df438d8ac60e320fdc209020a07ea02ac3b300a9046e533852f02350726266859d039101fe03f82950881183614884cb019d182e15487008c13162c4f5858e81d30a6c0744339909e1d8419c443d8be610f2279c27309e517b606e84a713fe03122a5c19f0a961b92174c43705d23e9218dc31b05fd0616342809a80ab061402a45d589961eea2dcc29f01ad162622982290d0d14c631a86ec876b1c3c2ea40b1898e01dc0584339876a0ce228ac5f90d81144613a829d00ad142e0d483d10c1a1a6a1cdc5df200d02ce1cd817301661cda281c693026d14062b080e786ce039a273c16f1e1112ce290861e88eb1a7409c86df02ca2082220c989019d109e6e884171b8d104616682fe871b11d41a14381897a0e8c193838e86f30de466d823f199d0de6122824119950ce60c8805485ab0ff416a406589123f7c032876c866f17dc2af84e6862f0c5c17e42f98be60fec16a42ef8bfa3dfa171ce430482389216fcc2100d10b6e18882ee85ab0b541ee41d184ea015a005c00b03a10b5600586e0859b002c2f642b980160b8a118c00b0e05086e005821a81a7002c0694203801612ca0ffc00b06f107a600582b882d3002c11841578016055a0b0c00b10210536005814c820f002c29840fb80161042074c00b0c31039e00582028037002c00d40e5801605a2071c00b020d02ce00580b2817f002c7eb409b8016026a02bc00b00ad00de40e833080431da41e7400b80160ce4399802101ca03a405f875f006d02fe3a180378016009c280403585f20c2a018ce8f0615002e0058002805f0d942ae858a8017008407280e90e9e002c0178031000a2d6a018c0210d620b6c16a82df059a1ce47a882e1168100be01080e901ce0c7c093801e801702fc018800b0c16008439c86b10a22140c16d80e901c6039416680e703fe109c01a803700e6209c01787e2806f03a407288ab005e203201ac6b101d2038c07280e700ee20ac01781608017008405f80eb05ce1ac4288850305b6039416a850b05be0b342dc8739166e2d0421384191b8a002c59981ff0e8207bc4558b470d8e298c1d685890db900c605f8031006e008439c85110a06109c0f480e701d2007c3058035066d00de0108739059a0b6c16a82df16821ac42888503084e10641c0403180421ac416d82d505be0b341c680310e7210645a0403180421d44018403581f61ac420c8c15006a30d2018c0e901c6039401b87e7006221b201bc0e901c600dc01787f6871b11041c681e8888302fc1c0838d8042))) (q (q (ReplayFast.packedGroup 6 0x268c4ca89a7094207ee261821083071b4c02a871b0bb217c4311822904461a242ad858b03061ad419a819180321c8c191804500d1060e02f85f10da6188c2ec822300aa1a2427e82a10e0a16dc59440dd914e18d446640cf83e6196204ec09d1ba5017e369855b0be21abc33086230bb2088c02a86890a1a141438d854d0b16006402f82cb029e0b6424580cb8e460df202fc6d30ab617c4357866109fa14142ec86230446039402f836d013f0f74247405f8bb2006413d805080ab1b4c2ad858b0bb2006413d85f10c4619fc04f805f00aa01d60ff805080ab17642f886d30c46088c00c855b0b1619fc04f805f1f7a09ec02b86f70d5e094c6e986610956134414f851104360a1431685670c0a1a3425c84cf0196037c0628183031601d40ef81590086005406786ed0fba1c7c3bf80551272299c4af405580ee27b45248055101d033e539807712c501d6217807501ba12840c880cf12c62c2438783a70ba9033e38486ed0fbe1d2c3d283a7019e257a0c8ca5515be284c37684b703f5062e21782bb0f8e39fc3a386ed0322062c03b80ce83171c2c43e8961031625120c8c70b14ae22cc0c58a6c830709ec30281df02b200b4021801500a6207c5108ab115e6298c08dc1910235014e15d81c70f9e226c3f688c90e3e060c1d98052818b09ec1118057050a1814062820b128e2b8c5708a5911b6036c38584f3031e08241398fe8818b099c10480c50dda237c50e8aeb15d209cc0fd876501ba0ed2062c7d90fb630143b281fb1132031450d426794ba245c4f2819f149d082e13d822300ae0a1430281df02b200b4021820b1152071c52d420b80ee08243fc8871129a252c0c88a3281bf082c4cc897911f601dc06f420b83261bb43ec87df180a1d2c15d89a312f624044ca80770c19064e4d289ab132e26a4447842f0e16062e1d385ec81bf267c47d896d033e2632065c5d90be21b4c311801904f6088c2ad858b0cfe027c02f80570dee17642f886d30c46088c2ad86af003209ec02b82531ba601a204fc35f06d2026c23f86f50cc1017e00c82cb0be21b4c311867f0ab6162c2ec805f06ea0dbc04d86f50d5e198424182d880bf17c436986230ab6017c13386ae80fb10bc14c405f8be2156c28f809f00be00640cc8193029e17c436986230cfe18b42ad858b0ace181434686470c9e193433080df056611e404e84d101120df41d0807d15c62ac457c8271086e082a03ec0db02f6222446488d51156236c471889b11ce082421b84cb0522166c03e409f80be00640a785f10da6188c33f855b0b16159c34686070c8e193433080df056611e404f809d09a20df44a8893f10e6255449a8953128e0e8438784c9016310dc2f6405f8be21b4c311855b0b1610341598267003217c436986231fee02240cc81930cfe156c316858b0ace18143468661025611e4241809d0136134407183a100be193c28f405f878a10bc05882930196062c02f4293885e036c2638077053229241818a54816310bc058805f01b6131c14c8a5513da067c539405f80be219a058c0b10196062e149818b0fb2301415d89390606250a15dc49f0d91032e4b1817b10f902c621780db098e0a4414c80cb00ea1d1c25080b105761dda1e2c3c5098e0fb403b829101961d243a587650fbe062c4cf81fb14390fb6454817b14b50f16438817b12990a66385849f05310ace00c814f059617c436986230ab61b142e88f490566191c33043c185960b62191c5050a1a0df206fc0df077e0f1216cc1d30d890ace255848f09fe0df214cc779180a1b2210ac0e108621cca0e8c4fb095615fa0e4c07700fd0626154801a82370824082811a830b156c36985f1033a039402b86b50d5e1bec37e86f708f2061428685e50d1106160c285ea8257156c36985f10d5e198425584d5013e123a06fc4510645030e33089d50dfa074200cc55b0da616342f88623003214ec7bf40339a1633cc34f8d38803317640e9867b0066198425580190ab61b4c2c683c1013617c431185d904461a24241818d0d5e09d42d3407591b223d443d889f11620a4c0e440198be21b4c311867b006619842ad86af00320f242ad858d0782114c27e84ab00ea123c1b6852e806719ec2ad86d30b1a0f042f886230bb2088c06184ab0065030e33d855b0da616341e082230be2275413a82a100ae179c2f080c304ce15fa00cc55b0be2006428f40c389fa0b6203ac483013a026c22980688067134c04d86850cfe00cc37d85e103ba015a019c6210bd500662ad86d30b1a17c4311853b00321ad43578647018500662f886d30c46156c2c6853b0cf60f042ec827503a6006422982290c8e0acc33082cb0956026c24182568033006420685f107ba17640ef82750da6188c2ad858d0a7619ec1e08223037e159c346803305960a84129829f0bd60acc2d486610d2a1a24255872309fa123c1b684af053601d46dd8de91b8e18646ec40338bb2074c13a85f10da6188c2ad858d0a76088c02b85e101be00cc33040df8a7a095a03ac42d08a2037c03b8075106620c441280411071037e413805f098e01cc39a8843108a211c38483a50bd9017e48a8913123a010626183a50e1617b2019c6470d1213f42bf40198ab61b4c2c685f10c46176411181dd01be10b400c866113aa0a8402b85e704ce1a2200cc0df09d6139421685d903ba) (ReplayFast.packedGroup 6 0x17041658fa88237001c08d4207804e343a100c0271a1107ee2d885a283a30d3c2bb41cd88963a943c740f181e206a2079c14101e5072635c8fca838f06fc0d6c1e30e49067e206843c832711c413f824a819f074c0674191882e2faa0c7c1cd0491062e1698fc2831306241a486330ef23eac602818b0cf20adc10986cf0c29062e309860f04da1b3a0c4c70b0e1a183a0c2c2210a21060e1208d5283030e0c347417b8cda18e20bbc3670a5905660028caa829f0d1c15a405f80be34e2095c46f0135046e1ab82f0817f073c3778f050bb602fc08140e986220afc16d40e18e56006206fc5590e25037601489b281b700ac3b740cf88121ac2065c24f0549031624380d281871484338409183a6024205fc21d01d102c625584d0813f19f42f7862304fe168a04bc26106ee055404188570a963e3c04b409d82ba0664140409781fe0c0417e87bd0b2616442ac854a80ff389c0f78e1880fb1ce409f8141196501de1a58d9080eb0eec2e3405f82de359202ec44308910156205827c80a70a1c103404180121972016c427083a106474c40198be21b4c2ad8623003200b40ce80410a3e14ec2d44041803200b42ec827b0be21b4c3118223033a015c02e82a10cc2156c02a818500be0104029405f8bb2006413d85f10da6188c111802d033a015c02e82a10cc214ec355405d8ab61b4c2f886af0dee1bec02e853b0a3d01762f5850d0d110156154829d0d5d010641085250d12153428284fd0081014e00c802d0bb209ec2f886d30c46088c0ce8057030a156c28f853b0bd6141c27f850d0d121bdc3268661008309ec0ef83dd02b22774247402d8be21b4c2ec855b0c460104321850f0b161a1401680df0d6a1abc52682cb003209ec03a405189b215ea016c5f10082143c36986430ab600b4028866109b215fa028c02d0be21b4c31180410d0a190c058402d8be21b4c31185d9044600642ad858b0082190c05f80430a1e015429485670c0a1a34028802d074213fc1af83730afe1a9c04e805300ba1be415d87cf0efe027c07281810bba23c4457863511c50176369855b0b1617c40208643017e0064021850f005a0d7c27f857f00a2159c302805c80a71b4c2ad858b0be20104321850f068e014c65c405d82f6022404f40539b3635dc012875c805b17c436986230bb2088c00c855b0b1601043428643017e01fc00d804300a2147c28780550a82033c03e85670c0a1a3404d84b900ba017c269847f013a3d441be802d02ae053c1428077018a062c0294077838e1c2c37c82bb093e014c3e78c0501ba1dfc53382150fe1017e369855b0b1617c431180410d0a190c05f85d90446006404d851f0a82198406186fd029e032c369855b0b1617c431180410d0a190c05f807f0bb2006413d849b03a6095a02ec5f10a1e138426a866080870f0c0cd804300b901462ec85f10da6188c11180190036156c02086430a3e143c02a85410b161a1405f807f019e01f42b380e100be026c25c805080bf159c369855b0b1617c431180410d0a190c05f807f0bb20064067807d0a3e1504111850f00aa006c070852909fe0d7c2bf805f0d4e025c5798a2b14d6257c58480770c6a067a04bc0db012e166c19c40e1955a2954509881b02362b6a028c0410be21b4c311855b0a3e15040288ab306062bca028c5f10da6156c31180410c86147c2a0858b0d0a02fc03f80cf00fa14a42b380db0e46014206dc8170606207a028c18f01b61eac3c48051012f28841818a0480a30e9c2cd838f012e0c9402840df8d6a134c35740db874e1772067c55b0be203062a1851e817f17c4287812a80ff0edc26880bf0cc101f62f886d30c460104342864300fa01fc33080b1899e10aa03fc4d9085501f602085f10da6188c2ad807d0a82147a03ec5f10da6188c02086850c86156c2c580190bb2088c259812b00fa0d7c24d809b08fe030c1e089d480fb17c436985d90ab6188c11180410c8612cc02a85290b1600642b386050d1a017c03f83a1078602c40c480c100fa263c47e89831332268c26580ce80fb01f426184c711f101f606d807d1e72265206dc97911f625b44c681c91335030606d80e10fe502c603f83a102ee0104259805f0be21b4c2ec855b0c46088c32180550a52162c00c85670c0a1a34357801b013a0a3c06083ab01be060c38581910c6a21fc4bb80b112f106460c9899e8183263c4d289831332268c4d080c10992033e21b829880ff0104259805f0e4605dc369855b0b16190c09585f10bb2188c11180550d0a14a400c85670c0a1a3404d84b909a6120c3578dd300360a3c06f837d005a055c1288191131e23f44b789a10e2a033c03f41918306071c447863510fd060e4d5863512f505de02084b30da6156c2c58643025617c42ec86230446006433089d50afe0a8427f8157019504ae2ad85f103a1017e02086d30ab6162c2f884e107ba04aa02ac1ad054e0a6c100401b853a006a028c02d06f90106369855b0b16176400c827b0be2188c11185670c0a1a3402a86890452153438d850d09fa10b402f818303220db424d8dd314ca16647c680410b2a1c1416580508083082c02087ff130e260c4c28981094e07ea020c04104120ecc38584f30bda1f3c3bf81771342130c4c840419006200402088048417221444187e9110e222444684c3074a038414c4209933a)) (q (ReplayFast.packedGroup 6 0x1fc68481150116064e379855f021604240f1816501b23cb42e3408b8bee3dfc34681150212064c2e58115062a022c728407f837a00c40c380359c0e392471381c5034e01fc6d54031806206f4688802506be061c2f780351a2a07f41078b291a1a0844232870707c609042a4421187ca2f945f48e4f0002014a107c5ef07dd07f61e48d111bfe38443938f29048200ac2738e0b1652170c70440358d1a3dfc107803507f6064c22e83151b59064e5e38bc5032638a20dec187004a344419183ed1a2a342408a85fb0216078c0de821103fa165c33443ef822a0fba1f6c5fb1efe063401a83fb00560454084816f085a345a191c35f004a0c8c1f643ef8216078c210870713ee0f8c20682ff07de1992210cdb30c5e39521f6c5fb0527102404881d304b60a4c2748628865f0ddc18043239e9217ec09ec40903a604f412d40359c0e39141918e468063061c01880351c0a38e47128115021607bc6d44035804a086c1af4031830e0d7c0128d110bf600c406780351c7238fc08a84211c860fb40858e3b03c61aec0fe81bd0cd208ac197442197aa2f442fd868d1efe38ec0c9c02b00a500d601285fb06be064c1fe8f5707ba10342118034832700942fd81871efe108468b8d151a22064c2fd802b028210b42af86f30e621aba216c68d17ba2f7c02944218bf63dfc21083151c8910861918d10806317ec70282e707fa00c41ee40df81be0c0220ac7210292102404f84b50c850fee7058e09078305bc1dac38b1f21061e1da835f004a34441e08d11030e347a1e0c18d039a10521dac35f004a34441e083fb085a086c7218e25076a08e471f43b58bde108459483b51c7910b6012835f07f60f0468885fb0436390c21083ed96520fb2213c5fb0b6606f2210ce3b17c6085a1fdc21b1c090f0668885f7031a3dfc1e0821b07f510560528dac87f738f41918e3a878306341e043ef861e1262176c02b00e2000c176870685df08ac17743ed9c8602ac71e4053822a0504084810b02ce1d6c0298136854f078c15343c5828219ca1e0c0a51c150cf6335860e866b2f244f142ef837e3eba16bc38b155d0a5e1c5859e83f700240a081fb07c60a5a114c65707fe1e6c3518642814b0e2c0b7859e804b009471080a51c2e08841af40a5804a38846fe835f1a22029417c8e1f04a2384c0a18da4814b17f47bf8e1b00f63882012c35f004a029470782d71c5a08a4725845d1b6108a672c8d11055208a216bcd11004a029472c835f04a239046d882bf883227da114c1871c8106c60388dcb0e0d061e1148f5081870bfc06184b308023092052c35f04423424012835f014a06c416b8d0906be0094052818704a318041fe8f570e7617420d8c35f004a34240528251030f38e408a810b03ee36a2052c0a505b20aa415f40a59a220bbc0c3872d1c7e029471d86bb063e3d443ab83e3068e183c2b8866b0b92153a052c0a51b51061e1778d110bea27440c3831f0eae0d1c0d88e3b042f00ac1e08f28836306c42bc864a8363143c1e241878bea0fec10b8187099e103401ac493036200d2177c72d1c8509461fd8187042e094437040259a3a0d7c11082ef1a22009419a42d787da0b5c19e43ed9c923074715433587da3dfc19a43ed8bfa17fc15fce3f05ae3892012c02505de0d7c17c8e39022a0fb2012cd1d06be0bbc15f802486972cd407b40259a2216e41a5831f04c23334002802500050fb610783c59fe238f2177c35f1c1e344417782211c090bbe1778e0e86bf0d7c68743c182820eee2818576876b05bc2dd40ab871605bc015813901560cca052c1f71f0602920d0c1a1003d02960528e3c8767090458343ab82763c4a052c10d021605940878569014a1b7c3358638874b05bc1c58a2286fb0d443978fe11e210dce015834f00120dca1afc35f1a110dce17a833107c611541ca436980f6391219ac07b1a2d0aee6888e0105760cd2070c3c90be203841158f368577105c15d81ed1c190aee15d801886bf0a2c688434b80f638ea177c2ef06690d2671382d71c910cf671387591b4d0cd603d8e08864705040158f548643102400c4097812e15642e7401d83be1c8c00e8fc886071cf435d83471fa50bc637f856885b30c7c39142bf9ea20aee1f18354844308841aa406b83be1e84009806a857319ac15340ad8b4602b431242b787c6074c2d142b386160c3c22f42a987fa3d42153c30b1362042a152c1411e250a7e08786530c79041e0e986f0815f073c3928107015d0a6620b8a1484970c7412540319c021034018429385920a6414d85db118e0a4a14cc2c91f5e096c149c589089a1a1a148c6810642153a147c1f103de3792143c02b00e10a1609f81ae850711942358e24850317e41ef82b91ea509e613c8241047e393a13ccec3048a38a20b9c5f9084211ec1ef40ad84f202b2047c383067d00be2ae802f02e6163c141808e84ff04ac1a1426d895609b213ecd850d763602139c27b02bd09c61fe83da84db12c41ed42678a360b5212bc51d05a906660cc841484a317cc2b684ad042d092e18c809a8493133c26b833c84630dbc18c82fc84530f8c38342219d4a3e2210ec46507a211941f18bee843717e416a4215890e08c207ac0f5021101e61f1807884270fac25d4211837a09d40dc412b88f604aa104c209032d082e23182450482388a104c60b0e02) (ReplayFast.packedGroup 6 0x354a010c31f0b72353c20c8020844709841bb820f802201220dcc0091a950626052801f00c603847ef81e31e8209547ef8005001206e41078223031232c2111cfdf04aa160c0c48005044632d2107c2551fbe062465641b984aa3f7c6558189870e1cfc2418b9c814b0f94052801f1a9a007c03180e10eda06fc1ec8d6e827b157c2fb86f30a560ab2068c34d031102961f2801f00c6038405280651a99029600f806301c235b46a6876d1fbe06fc05280f7021e03447488d7081a312cc187844b19f102960f18a891ae5022e0c68d5880e7148c0524063811627e400480630bfa0b546b08cf70eb20c541d28d6880c727e4004808b0bfa007c16a8d5d00c6352c039825f1acd01ce2fe82d507ce083c6b2406393f2002404585fd05aa33dc00f8d5d00c6307c6b24063811203442ca838b037205bc7f9817f02f204f40318efd00e6210203ac55f0de6149403a8440827b05fc0bc805f1211022e00f89f90002002409e8d6d1abe0ad46a7823f04be3cdc6c08d83011606341c58d7e856b27e409e80091abe007c6b68001056a35ec08a85ff01da042c6bf818d19f607dc6c142b58eae0d1c2c18a1f1afd04f619a89f9000a0024000801f06920ad409e846705d33734198421f86620ccc1e883a307121274174830b081e3e9209eccad1a9a35bc2ff811501da35cc09e8d710216078c17d80f2827b098421c830f1f1235da048c5ff012204f43818723043e3f1215ac757068e0ad47a883e30f1e33e21a4cd5d08ce2d4c67b414f829e1d5a19ec1151fa10ab637985f70abe0cdc07dc6af095a1b72073c52311a1035619e80d480c30f146b1401f83d2018400f8d2880c307a40738061003e03ec689852d06ce357c0208cfa81f70d2468940e7803e039c24d852d091603ec1568caf000a197467d43498152353a156c52d091602a424d80fb1a9d039e030801f03d2344a00fc0e706d2007c29683671a4a039c15682c58d8633c2156c0e7003e02a424d83830589039e1b4801f0a5a0d9c1a3849b0706151405480e712e233da073c563140e039c3618cff19fa0ab414c834881cf25c467a401f81ce34241b4801f01ce0fb40048d0e87db0fb4103800287db039c2b183ed1a3233bc3618d0d0b06345408a8fd9031a34721f6c3151a2a33bc20c832903da34743908d1a877305140d7436986d20ee424d838312e233c21dcc0e706d23422077c1ef0cba069c077810a86d3039c25f83b90a5a02a41f6836519520da4000865d19410da63468369164e2c8c659805319610da62b1865706d10fb61dc80a9097e32a465586c319410ee625f80e7194502a6245849b0ac617fc12a80a909ba1ada054cfdf04aa2e7405440e78792039c030861719e10d0e692800719490b164b88db6858710641614299882e0b12073c0610ac60a641a18d290772039c69243b980c234ac1c6c26b19e10d0e14c80610ac6039c6918d291a4a17fc2c18d2f1fe6074c113429980c234a40308d2306860e3403085ff004e34940678d31053234cc076818d1a5d03b60b780ec853334ac6278298871b0184694834300c2348c03085630bfe349438e835f844234ca1a1c0610b5e32920e4c1c90b1903b65448aa90271007e2b1836708c202cc1a1838d08b211fc125809b077a007a030c0ed00c2158c073823503d2357a1a4cd030e423412076c0ed066b009c1a440ed81da01841b3856308c20d0c23f83b881db03b419a89f900120d7c6b48d61062a0e960c68d6486bf3f6408a8d6081db0cd44fc80ed13f200242b186571ad103b60048419004e158c7ec81f701da352c2ff8e9b026d0cd64fc800919ed01860138061066a32a41a4c23f0069018601382350bfe0d7c6558061069232ba030c061046a009c1af8cb1022a32ac7f88cb50ea60da61108cb886bf17fc09f80050ce50d262428f5680c3158c0308657066a32a47a18cb8866b00144fc40618bfe009c11a856313f20014655831f18021cdc0308cb485f706fc7e341939af6138c657409d8a4a064a030c07d1ea9007e1b382fb0ebe012c030809d003d03866858211004a0cd415d80e106923434689811502161ca40f7835f1b610d267028dff1c16149470787291bf903860fe80251c8e38642928e4b03fa0cd471382111c72381c688834901c20da215dcd1105760e9415d82111c2d0cd619a8d0a874b18bc6d24335842207f40128d090576345419a835f8a4a346219acf4103c63f1c0df86191a1e0c8e68982211a390aee684831503fa3452133c51b0a321dd2108c0251a223424145851b05aa343a107cf5d087907f61088d11004a148429181fd1c4238742998e1683fb344401285230a4207f41078e5304470e2c5f189ae841f0094290821103fa083c1108e3c841f083c6884211804a099c0fe420f82de0e2c54485a10c6a3bf20fecd11004a07f42918521041e0a2c70a8e351c660e9471b420f9bfa383c7058a8903ee368a0fecd11004a148429181fd041e0a2c71a8e330a6638c2107c1fd004a148c70782bb1c0907f668880250a4234640158f6e837b04fc33941b99eba17420c3c38b1dfa103419a412d8d0e2fd411181b881e3090401a408b88121b0203fc241005600d600180f1026d00c60df81b4804b342c0c381bd006200946848035022a343422e807f047236ba03fce5702123cc40968aaa804b06f401880251a22)))) (q (q (q (ReplayFast.packedGroup 6 0x34840488d35005e03b4213cd270ac2192418d8d3304ff09fc69140ed805606c469a402f9a6a00bc69182411a4201f67908cf0805f02442248d270ac234c469a81a301da00bc60085011a5a17ec03e84271a6502360b8816b05a6023417d44499a6a0afc67844478482119428544439e4a3e4c09c43cf8482142a18dc1a30635083e1308377016e083a1bac375080a0c021c8c31f01850c6e076852113a103561e78391081a0352166c2cd0636026a21dc56111e500be2ef802e8873145434d41f7883a07dc04a40cd8b9203320e1c0531ac906f612281c2800b00140de443780b2011a218c02719dd10be24b8d12885b0d546d088151a3910a61108d76884f105c7ad873c884b135406b43a989aa1232028c5fd07c20f7c02883e309f106862aa858903410936126833681bf0ddc06f409f8cfa17cc311809f0751108e20487230843005421f405d80ba10aa17bc487016e028c17b869a882b00ac2de43fb9e76113c03342e583ba0b920e1c02908d6070a1f9c333026d0fbe0a085768173015c07280b887db3cc41ca8cde817302e405343d986ee05221e2c4170832331a0e1c1c308e90e96120839485770aec72a439580461d520dec02303790c1e20e865501290a0675a900d1d4d08060a6858e837310742894189890e0a020c3c487142219d44eb839d09f60bdc06285d2820f148c2a940a98a0a13f424640919a5e041c0548187020e02440dc83e4820f349c0548091031207a40dc81a319e234d469080ed02de0ca408382971a620e342918d2d0d763c7c0b141b999e20c1c0dc4189815206241ca82a704010e566788d23060f0c1c69042a7890e278c206839507c60bd4047c30d068e023a0c4c0911a4902a66978d2901220e9469280a9054e18bc6da816f07162abc0c48dbc854f18bc2998dc2815334940d180ed19e20ee40138d27083207b405483c51a66148c6908d310cfa0a9c21340a9803e02a46fe43c5865234821dcccf10c82000a1d2c091074a348c67886c31a410e966dc8e69060e3972100c20100050e36291855d1e910c0e38181e30605024669783870122349a1c3c38b0ad626ba0fac41903e9034e550845501a50cee01181450e890c0e20b82dc85df1aec2b9409181220bbc73283031cdd0bbe69080b301220bbc691830713d20ee465e42ef864a03b41778e650607007c74482411e423702177cd21064a03b41838cf081230cec2fd82ef0122068c19280ed0a461c7416a85810aba0c0c7058e7b1d0a3a24740846908490c0e19d85fb064a068c076871d0aba27a41d242ef815202cc19d81a3064a03b44f48415074a3a147448e8119a6008c0a2813705de0c0a0b1c5db02c6109a19dc33b13d202cc3968387071a0884743438d84420e321dcc0231b6a0cd46df43a59a42329403e81ae871b399c74183b919a90e1e73d8e5f1cfa0ca46dd433b83460c940764163837e19ac30840ed81da349c0b1833b030236da19dc33b02c606046da433b82c60cec1c38d2a86770cec20b8f89061e1c8c6958d31189e285219dc7531a65060620c897103020f4a0b1cd231a56058c690423187ea05ca0b1c1631a5215843008d25155e0cec074416384621584694801f1a1234d412282f91a62058c0598455154234b2118c561057234a2076cd271a4203b46958d2f04620e1e1c68d24846305bc0598cf11a5a10641e783e31e16277c65240ed9a4e03b46948d23090e278c20682311a563a346924231890e0ff41ca40ed9a4e34a469080ed070d07062ae83650462070418043879bfe007c73883131cdd03b66978601040203b21b8c00707c90da60ef8d56869b15bc67d41f7861e07da14fc141092d07de0fb829f1fb10d26120823f1b650d0e0b8860b07350cd60a28f54866700ac0138d1085f718242e6858c85c3091477c42df8232344215cc48702c50ad669d80211a4d08be6b48d391ac207dc11742ad83ee285214bcd33001235a20dcc1b91a450a4e69080091a7105661a1800902b10a4605d8c190852011a146cd051a0e09fe1208f3684cf0754080404f8c021e6c027818f0e2d097e35d81d0845f35a4102ca151acd06ce0d98204844734cc03d8d2c83870e0c4e041c187e609fa048c0910525030e39180c2805f0d9401741ab8002088a0cac523052106161ae8300803b00743d0417b832a0612010c0eb004100f6003803c817713ec05d84730d35045e0f881a7035628540bd810b0386070414684c5022e1b6a0fac2e103e9088e08a80f48313148c14b40e781ce1acc049406386a23c42029c38b1dfa27bc19940518d5a014435a4035882e10646ee4021803e018c070868d0042097c0008189045e029405b8267006a35ec5bd8b770446014c6be4035803e018c070802104be00040c4822f034600d4115877d0e7e2f8423c848301ae092c16382c90e460782133c01f00c60384010825f031208bc3ab8f5106e2102416684830efa08ac7988f211a0508be00480a51abe02dc67b81ef083208bc16f418984be00140048021003e018c0708cab031232c408a810b03e232e404e8ff1196906262988caf195a1d5c1a389af03120e2c65c818d1969097e010801f07ca197467c4189882e07c479b863d0456099c15c40a5816e1224668890509b61df2010c01f00c6038434680a5000200140c481b916c62d9c65480b719ea00846a8822300a6) (ReplayFast.packedGroup 6 0x37e2718cba804b00c4012832f07c6083c067cd11102a35e2012c32f07c6083c21685251b9e0092040c07d005e00c403f86a9010101fe0a98375059a0b642ef850f0ab2037c30182f105a6279c17d407d806202cc03e802f00fe033c0c9841501b6138c65681b11975036e6c482851961033e03f807d005e064c018807f00fa00bc22d80c3068e0bf41878f891972138c6c640c3882a030c2718cad00e232ea061cd6f00e2363a03fc03100fe083c06183331afe36141708d12818701fc0188261061e01f4017844b061201bc18a8d0080ff00c419783e304c20c3c03e80cf005e116c107842d1af6360419e8d8280fb00c4059807f006200bc03e8081011b10543ab83471afe0a143ae8cdc810307343ab8347082a3404142875d197d01fe354803080fb033c06f807d061e0f5c2ef8559011901f622d80c2806300c407580f5023d00c6017807f0062036c0a7808100f9036e018807f005e036c6bd814102b9036e017807d00fe00c408884091e16050406d81ab09c63d043ad8af1034a32a206dc0f3072a32c2018c07f00fa00bc0188d7d0103361c67f831503023642018c0db006204540e68cfc80ff01f44f4811300fe00bc0408eb71dde0e94670411380fe00bc18f87570e460d1c13e8111839a33d468382391a0501fe017811100fe35f2088c07f0103073467f407f819e0c7c3ab8f51068e10040a085750062172408781070aa6155c28d812c80fb01f4040802f0222044c0a4834702da3adc76c807f1ddd05b60b681ab1b2e03c41438eb082db3b741438ef2822700bc040807d0222044a0a7cee91d6e08ec7774113822606ac6cb80f11aa5044e7798ebf04723bc2088c111022610243918149061e0d1c0a083ef0d72053c77682171dad044e0a0811302bb06ac7a0875b15e206946a741139dda3ad411c8eea8223044c0a483470e460c3c204814107de1ae4088814f822a1d6c29c81bf0cd618aa088c1111add044e0a081131e821d6c0d584e3037e2bc411581a51952356c5f084971a19044e0888ee11dbe08e4757411180562bc4079cd8f0482354203ec02f010201f41338d9680fb033c03e80db806204546bd407d828200c408a8111022635bc01580db15e23d540b681411b1e1b8c11983851b162dfc7b182ee806301f40858af103c603cc1158030810302046be80810eae0d1c0a74081863e1c8c3ab8347005e09f4017831f0e461d5c0e68f51080a066442c837f082a1a8424683a107862bc41ac84150eae0d1c0ae8081029f09fc6b840818eae0d1c294814115e20fbc7aa8269026a15d40b6808106721eac404880b0f123dac25e8693071e053c12341998eae0d1c0cc8d7d04fb09f41f741998eae0d1c0cc827f039a378a13fc2871b2d06661f781991aea1aec6bc419980560a1c1988af11f26066211dc1ab01e108760e78101021e02fc04b821d19f63f646c1421d843a105411d82bf1fb235da11dc1b119f1054e1b78316823f047c0a98d531e5633fa08fc11f017e073c11d82679afa35c415f8cfe84770404087821d9a0e3f646d041539bf215bc76140f5805e159c00e80f5023e054c10e824104761404328815e847715bc19d8ca0843b159c08f81d19a9e06ce0e68cf4823f02fc0e7811f0201067e0cf8d4c833335e46e78d1e81eb159c0cc80f5044606cc2b38199047603d605f81cf0206040409d80f504ce10bc6c2419983a206640a941d1817e074410e842884cf004c03341b38366049211dc22304763cac6a7423b9baa37846f6824100561aec55084550ee204dc660813b016e1df408180a304ea1b9a111cebd0ade37c2101c707092e34420dacf9b036907461108da0836704642b78da88333066410e819f8ade33e20ccc21d1a99057e2b78d0082a7356c2b78d06824b3aec7568e25048a0a0c550411f81ea005c0a940f5823e073c081819902be06d416381b281db03b417e8301080a092a076c36306ba092c20840e18ac23002021c75702fa010c3a040d381c20aea027c065009d03361018091824a099a03ec00101e900be0178d2900fa024406683e71a560be406940cd819a34c40178d2900fa17f4048850f1a5634840368d3319e2107415640cd9a4203b403e40c58456270a03ec0cd00fa00bc6948091018a17cc2878d2b01a734940cf8e8c819b01f401782f91a51031669a807d1a420244213802b1a5a01f40178d2905f21e6c69284551e4901f66908d3500fa00bc6948d351a62034c6928091018a1564300850f1a563a340748311081a0d1c2e8806d0e22033469940d3818a00bc694809100da34cc690872d04fd031669881d11a4e0314692802f1a5202442b08d2111e633c469986d71a5614840fb40c59a4e34b40178d29018a342412280d283a300bc6948d311a5a1aec1928771194a088c692834f03a2037409d82911a11088e690822300fb348c120807c844700ac111422780561aec550833114c21a5c11d835307120a52111c02f1a5218041fe83dd1eae103422a830b08ae0cc2017c2231a4200bc692801f056a00ac1dc4223844600bc6928d2101221124693856106360b146914223805e089c692402f81223484017801f056a157c1af85650642088a1afcd311a4200bc34680910b2a2d641af8d23089a06346998117072234aa1afc091089a116c1af444d9a4200bc076c01f056a02440c68222805f)) (q (ReplayFast.packedGroup 6 0x42c0f182af01b102363d0810f03be17c4302808d0166042c2b78ff103ca07c46c68aaf06223a3429c866b0c4e0f8c16d8def081e19dc3dc878907020f42059c7a1021e02cc2b78ff1013a37aa059c62d0f42043c0ef85f10c0a042c7f881e5013a362455783111d1a14e4207866b0cee189c3dc83e30f120f441c082da811b1e84087801d011a3f6c6b4408d8f42043c00e803080fb3d7c1f5832705b501d618283cb1e4901ce00d807500e602c42ca868d011a01f46c1408d8d86023468240b1803a033a046c1f11e6e3e241aa810d02620bac001407380ea02cc00e807300eb007403a818d011a063405c85630bee02c4087810101fe06fc0ea816109221bdc5a140b1831a02c205ccf9f0162043c08280ff027604648088ca281633fc4045c1191a3101d604585f7003601d4087810101fe06fc0ea81610dee12445a185191f7219a203ac01b0116042c0f1807502960fda03ac6e90bee02c408181bf03b2015c37b8074816317dc09d816102a21bdc3348519016208ac07283f2816303ec35b408b811602c4087809c8163040407f827303160674220408b8116043c07f813b1f3e041420a81348117006c2b7807f021205bc6508df3094637da03fc56f008501d6334851909222d0a021c01d19ed00c6084809d00bd006e34c801a804b14842af85c10b8e178c37d80b880370d340588025003614842d28fa30d86341200dc0250a42024400d85df00620594021816b07061872021c14d024205d200dc0b1004a068c00e801b1f463654045807f1b39006e290855f01221bcc06180430036110403a85c70bc60e5c07284d71ef60362058c0250a42007405885a5019d02c600e80cf0abe024437980cd0bbe00c41cd801b0706098c19b80b1061a080420682a301b10336048801d0186006c22085e30232039468740318bbe157c2b4803102e21bec1cb83b70401030e37985f70abe2d0c09e81028037024414e80cd02f6006c07f4025804a158c32b80b30ac6195c00e80cf0186034c0f883550d8e0fac09d81551b3206bc65b40d39b36194408c822b1a3a00e43658cb8819f3e8c6b440b3803a023404bc1191f463472046c563091614b424d89d7073a137c27d85d2804b0074012808d10ba025c05980c39b0600ec6bf40b3805602cc09785851b3502ce6cc803b1b39025e02f8a471ad102362ad8657011735b401fcd771aea00fc1aa40819ae600e42eb8ff0804b0074012807380e600ac2c28d651b32366c0978d7e80e73e8c6bb4025803a148c012808100e63662040c0731aca35fc6c8807f87d60992012cd75004a00fe6b683eb1ab900960be81270d2206fc309866b0aa21acc2aa401d804a16e400e40398046161200ec025004200bc35e81d1004a0084017801d031a020200ec07f003a083c0128021005e05dc35e819f007235f46c881f519fd00e61e0815e803b0094010802f003a00e403f86bd1a9e32a4011803f0166126c6a98383028a3d541868d55082e022a01fc025004200bc35e801d1aae353c6a683871aaa06346ac8417007e354474b8a1480730094010802f007202061a68025004200bc110856f1a0900e60128021005e063401c80b3082a02041c3815e810316146b94039804a063403f8081082a02340128021005e057c0b7838b076a000c65989af00723d52046c4151ae235cc19a8cac810314b41ae8081073a126a03fc025004200bc35e808d00fe353c1108d58811b0094010802f00fe0464191407f804a01fc2b1803f004200bc35e85f7003a1ba407684fd08fe1bd4040868b13c21ab41b286d504923dec33140818bee13ec23f86f50c6d01fe0408025004200bc03f86bd19ea353c27a8d0c81030094010802f00fe1af46a6407f804a008401782df00fe0634191823f1b9e3c8467d407f80fe35fc28b8d1280ff373c68c862f19dd01f66bd8d8116ee045a021c2c703b2033201fc0250042010c0174025804a01f41fe82ff007e0ff4210403f804a00fc799807d06ce0ff417f830f068e02bc040802b00fd020668881191a9901fe1988455073d01f601283fd05fe0c3c79983bf043601fc03e8097010100fe012872d007d020622f8f33077e023201fc02507fa00fc17f830f065e01f61ba824b00fa11f41cf407d87fa0054297403f80fe009403e803f0102009201fc02f07fa117c799827107ba0c741a380e308aa17e423e8211004e0cc401f409790b20dfc282842a811b3ccc4e3827080ff009403f8081881a0aca03fc3fd030a117c138831d025501f61548024807f095c1fe82d506020bfc28d830f06320c741858309081a0e0c13682710136134c0cb806f0e2a0a3c7a0403182e213742b44025806202cc012807d069a00fc6a7407d8062009401f81b3012e15bc20a8cf90362341a01fc025006202cc10e4025804a02cc018402580fa00bc0188025007e064c10783331b0a03c46a7403f80fe0094017808d00fe05e403e8025005e00c410781fd066600fc0bf8d7f02de020475680f11db502061c589c113e608fc75e407f80fa01fc0184025810200bc018802502920d1c1ec80c2804b020403e802f0062009406780d31af203d412083ec81a7034c232841505d1034e06f80da819f0cbc10783e3019e0ccc06980f10e2a1b8a069cdcf01a5009603e8081005e009420a80f31af203c407aceaf09c6335a079c1b11b1e) (ReplayFast.packedGroup 6 0xf603a80c7194100ee03b86c30036007408c803b1ebe11540458cee807737ec6d7824116c201ba012c025001600f400d8025165e00ec0aa813b003a02347568ea71d7a3adc015834f07763c92046c03d00360094597803b00ee04ec0ef80910056046409b822b011a0b8a048cd6d007b006c0128b2f0076055403b813b03be007401e8d4d005604dc115808d041609e41a783af050e38ba046cf3b01161cfc20383a8807b006c59781550276077c00e803d005602341d98119026e08ac5f084f11c9d02360158b2f0276077c1d981191c6e04dc1158be0807b006c03b81191a223cec5e1808a807700f4046802503be007401d8cd91d4e001c1a88691050100ee0128b2f027602340158745007500f60468025165e04ec01d8465007a0ecc3758ca8807b00ec012808d165e04ec00e83b31a9500ee012808d003600ec65d8b2f027600ac0ef8351007902360128b2f027602346a68241082a04da046c0250f42043c00d8eb30a12379a037cf3b00ce113c20584a90962022c0a88c18804b0094037808d012235b401581cf020604ec080810f026e08ac0da40918122025c015801b039e215c6cf84651e4a364a04bc02b039e040c09d810100363d7c04b845508ce04dc115809c812335d40e78103020202fc00d83eb0122025e1f5813b039e3d7c101845500ce1df4112824f02c102461aa8ee6811b030c03780b10056024404b802500ee006c0468eb702aa0f3436c80c901663892064c0dd06260d1c3188eb8811b3c940468124818702c404b80c18056090474e40b381162fb460c40b19ada0246037809705da025c012809110ae06fc48f8d4c812335d40378097004a0fac6a68077003615bc0488de2812f006c111806f004a025c00d80b11d8a186c6fd40b180360fac6ad8857037e006c2b783d103521154115877d0691025e012806f012e006c6cf802b003602c409b813b020606fc0d484f11d8502c611584ed07d6006c1e88455013b1df468f4097803635e2048c4a507a23444046c455011702dc35f877c80ef07640a8810280df01dc00e8025007601bc42b81bf039e247c6a5406f81160074015846500e201bc0e78103027604dc24b822b17c2343a045c01d1abd01be0378ea90b3a3b42037c3cf1a9500ee00e801b1ad5009601281cf017e0404087803b00de022c0468ce51fb23302037c03b004a073c080810f017e006c045806f012216d4674841b198902466648fd919d902360e7810302760d4401581cf0079022e656806f898200ee01281cf0202043c05f801d00763b3c7ec8dd88077009401d81cf0202043c05f801b003a00d44fb8ddf1fb23b52032c22f19ed00ee012801d017e3b2c0e78101021e3f646eb4025804a00ec03284c119c5019600d803b004a019426082ed19d501962608cde8077009401d84c1195d00ee00d83eb007600ac38380c7197500ee2608cac804b006c00e80251da63b34764846516a6376a012c01d1a96006c00e8d6b1aba111c6af401b803607a400d802500ca073c199872503c60324115809c804b009401d801b183e06340378d591aa20c4404a8cf48103001c1a881b70dd501be012807d0077006c2fe8c1f031a00ec0378cd1081a02040458e8d1fee0f8c05284f71961022e00d8c1f031a17f401d8cd101021034746801b183e35ba040c40d003a35a40f88205003a358203bc01d1ab901be0c6809680770ffc21e81df0c4e29041f440258036009401d808b19a21034746806f061901461a780e88077006c2fe801d010201da012c01b00ee022c668840d061a1c5400d84890ab6195c012803b00a206fc3484081810200ac0e1403b807602346cc403b9dc600ec77240778036022c7fb8cd1014a0f8c206841501220c342c28077097632d2048c01b0bfa00740e18d5c81170ccc2c2808b1aa900962fe83ff0f362cbc3d081df0582189c35180c080371af4012801b1a9d02360158584804b1af401280b1011a006c01580c70b0a02446a880b91aaa0af404180b31ab1024631f8ca8804b02c4046801b004a354c0008d50804b02442e2802b0b0a031c6a98d0d1aaa32a47928f67088611541c18165004902e62608ca88167043c05940b1811a006c0588d5104d633d2058c08d003635342b186571ab2105c34881ed06d1027609b813b01f9023600d86bd00fb00746a5407580463282039c02319550006188861f1d1a000403a4031829a0fdc02b401b80e6006c01880b100fa15bc0df85671f4606a40d384c1045a08dc0f28df5155e0c44046810f0106331a046c1091fe214e429b81670e1a0e9c4db87b7171e31fa03ec5670202043c2b7810b02123fc40f281f11b1a2abc1888e8d098614e429b8433074e26dc3d587af0f121e547d5838f083e01f433b403180e6156c00d85f7006202340df81df03aa15bc04e810f010603fc0a684910dee1abc35c80b91d1a103406180cd03c63e7a066c1bf0cc619ac3088dec818706fc7e584c1198902e60df8d7b1f961304673409d8c5a156c2b3810b02123fc404e81e303ca362455783111d1a130c29c8537081a19ac21985c9074e26dc33187ab0f5e1bdc3ca8fab029a107c0e48676811b006c080810f0206042c7f8809d03c636241888e8d0a72103433586630dee1ba40a6403180e60074018810f010603fc09d8f9f003a04148088caa80e701cc00d808c8167))) (q (q (ReplayFast.packedGroup 6 0x2940bb8cf31a7a18bc69d400f801e005400985f91a7234ec6a080511a7d007e00f8d42802f0ffc114809e802b00542fc8523001e005c0528666802f17e407581fd004e005c022401f80a634ea00bc05304de3a5200ac00f002734f407582931a760cac679400f803e003c075801300b20034033843f086a0f8c60c83471e2234e2009c0b7008e012409d83471a8635047fd8d3e801f003c075801f007e02dc02480470b0e0dac00980eb0029004e00980170252019c08e8f80802b024c29185510d06005200fc03300b6007c008c17304620fe4012809a801f016c02c85e90022003c0834033803e00f401940459d42125470e403d86c208c401281688067012c09d83b11a1500562918553032a005402a40258256145200fc0331a7900160128005008a013400f803d001200844fc8d4f1a1a33d43c7841907c60f4c79d845503ba022a00fc025008a0134002801f00ae013c13740578be6121c0fc83e107c610340478f10809f009c686404d804a01140048005003e00f40268d5700de353a026c2f713f2343201fc487016e10e200fc025008a00141458d4c800b009400d803f003e011400480050bea1c0c0e9825b00c2078c115829b15120e54026804f04ba02f417282770d39013e00d8f3b07c60bd41a3805e809b32c40708cb4800b0014026851b0a3a18042fd8009041a013c161843104dd01360048061046a006c00f8d1f1a36345467780e11a322a2419481e31a3a148c1c681630d76345a002c009054e0014026851b0a3a17ec106804f058634140978d02809f33ec6c181f71af5013605b80090036017c1a382f507c601a479d800d037e0eac023400580120a9c002851b0a3a17ec10685bf061e013c161805703ce043c0268cfc80af33141e281ec809f32bc09f81e72022043c6c18d7b19f60414183400585ce0014039826e800b0014657404d8342154a01fc02505ce006c022804d00ae013c1e4826f066601dc2fd85f5007d01de02f83471e220f8c1f58f3b03a635d2027c057003609bc199804f0c0235b2027c04f00be0d1c78883e31e7606fc1528d7080bf013c05b808d1831015e20a826e809f015c0e5808500cd0136012828b008b006c0174025804a01f201ec4bf19510096022801d003600bc0108d6b007a357c0268d63009e35841c68d69004a017c6b28a23070627741428caa804b0e346b484171ad6064468789670049013e00d802f007a357c08a8ff11aca060467b404d803600bc0108d6b007a357c0a084971a1e33dc20c8181097e0f4c02f8cab08aa07ac099403d803600bc0108d6b0c02013c2ae82b9040e343c122804d1ac2143c01e404d803600bc0108d6b048a138c09b8cab02760a241b6804d08aa0262027c01b005e00846b58d630282125c68782b9009e158407c805f037e06b40864061822a0d2c7a04045803a01146ae4057831e02dc065805702ae10da022c0451abe006c01780211ad62dac5b78076808b00ac00d802f008a0184300801b005e00846b580ab1aca143c6b081151e82071c07b40618c020182022c01b005e00846b580ab1aca180467b80911a1e01142878d61037a1d6429282968123006c0ac8601005e00846b5818f016e032c0278d63012204ec023800d00b2019c0e580568123006c0178601004235ac0558d650a1e358408a802b021602d409b404f82b202dc300802f0ace05040278d670e7a0d1c026808d8092066c0464077805601c423284bf07a227dc24e840f00ee087a046c15b086a09dc0dd40838cc20a844ea4031810605340ed80308107048c0eb4073804601cc65b8219194101fe2ae851e80ef119401580ab00e21b8c1d1838913ee1e7c20b8787044e0d6a022c3331ad635746b18d0f048a11ac2e180dc807b017c09c403b80ae05841fb4039824e039c0be40258aba0d14240834280370094057801d003600f201ac36107a9006e01d803500360094048809d1aae00e4041810f024e025c6a8806d0622023201cc035003600e401d8d4d005634346ad86e51aa500ee01a8091007201dc01d4039806a006c01280910e3201dc03f8cf5016200e41c18097059e15844b5834108f604ac1a383f5010e01a4022817d01fe0824087851b1fb203a476040b1806a006c012809100ee01fc21d80979a1a35540138584812300d405c408d9fa2356201cc5271ab100d601c8077012215bc058803519f100e6012856f012e00e4036808c813b01dc0ef879b013a215c38b406b87fe01aa048c0250036024403b807f016315bc08c8cee813b0ffc31d4091811a024400d809703de197442680071975025e00d828c807315bc65080391a010246012855d003601b40c4809106f215bc03a8ef91985024600d8007004619741a481191df236b2046c01b0ade33fc650833b1a0d01fe243808a80cb17e438e403b9a9a00d6015801b01161154792802b003602cc09d81551b2e060c09b4025804a00746af80250076007405f86cd006a002c0324025804a00ec366807f19f635ec36b8d8280ff02fc01d402580760094366800b00fe0fac10c8cfd155e0b6c1c1834717620cfa03fcd0304d6362a01dc03b1a9e0d3401dc01d007600f603f8d4a807700ec3d0810f004a00f47f88d550c9233d47ec8d58807b00ec361803d075a046405b8cee807700ec03e807f007700ec6ab806f843233d201dc6c30076) (ReplayFast.packedGroup 6 0x10fc03384031f01000e05b800b000609dc00d8258803f0054005848d0115006e0108000802b00541fa83f9001602dc052801f00360124006805b00ce026c13d847d0115006e00a801f07ea005c052801b014a002c01182770dcd008e05b877d000611f416382cb03fe056a00dc3f5001602dc39f80a308fa07fc00d401f814a00541fa83f90016002400c8067013611f400ec77d04ea022a00dc2770a7e096200cc0470786306200ac43f00123fdc0058f3b04f6022c23e843f016e0034043804903fe0054165815b002f006c000401584b2000a009cf3b13fa019a008c00d00cd003e0028000801700440004007895212ac0034009801a011a003c43f001a0122001c0a7084a0282000c0071a7a2d740018d3b003e34e40008567001634dc0078d49002600241f583551a8e07b406a8413081e350c158875d05ae0342009c00f1a92000400c83e3000e34f40098bb10105004e00980310001004e0078d49000200641f180071a7a007c69c80031a760a4c32d400f800e34f40018d3b003e0bb469c400b803e34e40018d3b000e34f40058009001e16d46a4400f803e1af4149800307ca34ea005c01f0006005c69d4001800234dc0038d3d000634ec00f8d391a82002c00484ed1a1600dc2328d4904aa11541f58ffd0efa00bc0318ca68017000469b80071a7a007c69c800b1a82000c69d8f07075e003c1f18d0b0da216b2007c0011a6e007c69c8d41000634ec1a780071a7a01c41d78d490f92342a000c01f1a7235040018d3b000e34f400780010d3200bc00f8d39000634ec00a81fb1a9201ec6a3400f9a82003c0038d3d003e34e40018d3b00120fac276803706aa342c22a84651a8e3524009802b0732350c12683370dd2094c01d4013800634ec00f80248003000469f400f803e34e4653804f0007001c69e801f1a72008c6a480131a82000c00e8027194e003c00483eb07e206fc05b8f3b00ce113c20584fb08ee1a6a013c0071a7a084c00480c504b5007600f8d39000e34f40118d491a1611a47af80268027007c69c8003003a004c1c68d46804f003c0044023800e34f42b182c319e5007e0038d3d039a33ca00ecd3f000e007469e400f800e34f400180131a8e003c69f801d84d633ca009c003000e34f415e80131a7d003e15b800e802f002c1f2400f800e34f43c78cf28017002c1494003803a001c69e8cf30832005c0038d3d19e609ac69f8d370bde19140708039005e000c011800f194d007669b8d47000e34f40168cf303e601e41aa4013800e34f467984190026351c14c818103da158c6a1800906063522009c0071a7a1064009801783da0022009c523071a096c0e985810159000e17380028023068c0024009801200746a240099ace0024681802f1a8a0104002400980363512003c007002202bc01740079a6e00240038d47003e3524009848719e6149c0dc838312d6350a009cd0b002204640174011803e35240088d4100260a7c68540138012121c009879b1a89004e004848700260f84206801f1a92001c6a380111a82085428f85611a860b740f183df07c608e41f8865f1a6d004e0048487042a001c6a3801f1a9200446a0851d0c0217cc0c386751a6e35140198347038a1aec39e857107e215f47d881470b920f8c3358d3f194e0f6c2a7844502d100460038d47002218042f98d371a8a050c6794011802200242ae851f042a009c685401181d6000c0e08009801234e4003845f061e004a004c0090c0234dc28d80071a8e00446a28cf3083a0cb40a181f31a7e00bc09383068013007c6a48007002235140048d0b005202ec00b40299a760dc465340179a8e0b9c69d80b719e6004c7c183111a8634fc2878d4104be04ec1bd8046802300246858d3b000e17cc008843d00d61e6c01784cf06fa329c05b805c80230be469c4009801234dc00f8d491a7611ac01480110c020b5469c8f251e46350401e8d428023002469b8089000e007c69f82510095002669d801f1a92090c23580091a8a17cc1ff85488013090c79880c1005d001e0038d3f0012350410d8d390bf2005c653803f027603a41a78d3b006a004201fc0071a7e002410d8d390bf2007c6a4804d1a762abc7468383081a26f424b8d0a802f086c69c80071a7e0c44004811b1a81001e10d8d390bf2005c6538007010234ea003c0091a82051410d8d3906ae001c011801f1a92125c68584870d4a10e200bc21b1a7200246a085f9003e352400b802f00ca1a440be81bf027600fc69d85610072351411e83f0807f007c00b802f02fa04ec6a4802b017e1d1469b4017801235040a0821b1a72007c6a484971a16350400f8d49002e00fc6a28d3b04720dcc69b40098436011400480650aba34ec31f8024801334fc022821b1a720024017871900da0f1c5574045994e086c69c80070bf2011469f852300fe013e1b88d3a8013086c69c8d3f001201162fc82f2803f00842fe801f05aa34e200fc021003e07a469d401f8042011400f8d3e808b0c94022804f155e008403683c6809f00842fe804d80a23502022c04d003f008402285fd183e07a400f404d804234fc2dc804b9a720c440094045804207a40158d3a8043006c010802e807b18042874033872612044b540258056000e1498002802b090429a40139a8e0254679400f801e350c6a084951a16108c6a282391a92)) (q (ReplayFast.packedGroup 3 0x2421f84030026035a004c0030011002e00d800307f6011c00b800b05a209d40f08403001a10fa008c01b00160072003c00900cd000e0058003058e001c3be82530115001e00384d50e7e08ac0008023002a005c09d8021000e135439f822b00220d1c00182c70596056c1bb8f3b07c600bc5838f111d8e1e3c6eb4011800e135439f822b016e01240088005837e00040d48004800f02dc003801e80472d84002401f8042005c00182c70596056c00f82530ab61cfc155820f002617c43d3401385920b1c00b8015001607840094021802e000c16382cb02b60b2400580b705120db44ee8477090201241de800d0136) (q (ReplayFast.packedGroup 1 0x5c017400384de01d42188003000e000c0048c1900220064255809b09aa1cfc11580048013006c0018c19002a141427e83fb002202a41b3800b0e7e) (ReplayFast.packedGroup 0 0x50002001c0018042800f003c00080ef000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31167 : (runProg 6 (evenMask 217) (s31167,get4 s31167 0) p31167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h4 h7 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u134 := (R Z3372 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s31167 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4791,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1408 u83 83),Z5547,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u74 Z2177 74),Z6384,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u113 Z2939 113),Z7401,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z590 u4 4),Z5077,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1559 96),Z5722,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,Z6668,Z2336,Z2336⟩,⟨Z3086,Z7557,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5206,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5866,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R (R (R Z7064 u7 7) u71 71) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3260⟩,⟨⟨Z1201,Z5374,Z1201,Z1201⟩,⟨Z1976,(R (R Z6146 u7 7) u71 71),Z1976,Z1976⟩,⟨Z2770,(R (R Z7155 u7 7) u71 71),Z2770,Z2770⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4900,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1450 96),Z5575,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R Z6435 u83 83),Z2218,Z2218⟩,⟨Z2991,(R Z7421 u83 83),Z2991,Z2991⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5116,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z5749,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6885 u7 7) u71 71) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3133,(R Z7623 u83 83),Z3133,Z3133⟩⟩,⟨⟨Z1028,Z5258,Z1028,Z1028⟩,⟨(R u68 Z1864 68),Z5951,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2602 113),(R (R (R Z7082 u7 7) u71 71) u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3337⟩,⟨⟨(R u96 Z1247 96),Z5404,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R (R Z6244 u75 75) u83 83),Z2030,Z2030⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7172 u7 7) u71 71),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z3760⟩⟩,⟨⟨⟨Z288,Z4971,Z288,Z288⟩,⟨(R u21 Z1484 21),Z5649,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),Z6524,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3026,Z7472,Z3026,Z3026⟩⟩,⟨⟨Z721,Z5144,Z721,Z721⟩,⟨(R u32 Z1639 32),Z5807,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2405 48),(R Z6925 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3167,Z7721,Z3167,Z3167⟩⟩,⟨⟨(R u21 Z1102 21),Z5287,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6074,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2662,(R (R (R Z7102 u7 7) u71 71) u83 83),Z2662,Z2662⟩,Z3454⟩,⟨⟨Z1311,Z5478,Z1311,Z1311⟩,⟨(R u112 Z2070 112),(R Z6299 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2836,(R Z7316 u75 75),Z2836,Z2836⟩,Z3862⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5058,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1518 u85 85),Z5695,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2307,Z6608,Z2307,Z2307⟩,⟨Z3047,(R Z7495 u83 83),Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5178,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5839,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z7017,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3222,Z7807,Z3222,Z3222⟩⟩,⟨⟨(R Z1146 u85 85),Z5309,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1954,(R (R (R Z6120 u7 7) u71 71) u83 83),Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R (R Z7131 u7 7) u71 71),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3566⟩,⟨⟨Z1355,Z5519,Z1355,Z1355⟩,⟨(R (R Z2135 u73 73) u97 97),Z6336,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2870,(R Z7370 u75 75),Z2870,Z2870⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4805,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1418 32),Z5557,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2182 74),Z6398,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2959,Z7406,Z2959,Z2959⟩⟩,⟨⟨Z618,Z5082,Z618,Z618⟩,⟨(R u32 Z1574 32),Z5731,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,Z6680,Z2340,Z2340⟩,⟨Z3103,Z7563,Z3103,Z3103⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5227,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z5871,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2479 112),(R (R Z7068 u7 7) u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u32 Z1215 32),Z5381,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u35 Z1988 35),(R (R Z6156 u7 7) u71 71),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2780,(R (R Z7159 u7 7) u71 71),Z2780,Z2780⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4910,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1458 96),Z5581,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2238 u75 75),(R Z6444 u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z2997 u114 114),Z7439,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5131,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5764,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R (R Z6890 u7 7) u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3150,Z7694,Z3150,Z3150⟩⟩,⟨⟨(R u68 Z1035 68),Z5262,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1880,(R (R Z6032 u7 7) u71 71),Z1880,Z1880⟩,⟨Z2628,(R (R Z7088 u7 7) u71 71),Z2628,Z2628⟩,Z3393⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5414,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2039 48),(R Z6272 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2819,(R Z7300 u75 75),Z2819,Z2819⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5001,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1498,Z5670,Z1498,Z1498⟩,⟨(R u112 Z2275 112),Z6548,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3031,Z7476,Z3031,Z3031⟩⟩,⟨⟨Z743,Z5151,Z743,Z743⟩,⟨(R u96 Z1644 96),Z5813,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R Z6931 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3179,Z7745,Z3179,Z3179⟩⟩,⟨⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z1925,Z6088,Z1925,Z1925⟩,⟨Z2672,(R (R (R Z7106 u7 7) u71 71) u83 83),Z2672,Z2672⟩,Z3463⟩,⟨⟨(R Z1333 u10 10),Z5487,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨Z2840,(R (R Z7326 u75 75) u83 83),Z2840,Z2840⟩,Z3874⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5062,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5702,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,Z6624,Z2314,Z2314⟩,⟨Z3051,Z7512,Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5183,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5849,Z1723,Z1723⟩,⟨(R u48 Z2460 48),Z7034,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3229,Z7818,Z3229,Z3229⟩⟩,⟨⟨(R u21 Z1152 21),Z5330,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1958,(R (R Z6128 u7 7) u71 71),Z1958,Z1958⟩,⟨Z2748,(R (R Z7135 u7 7) u71 71),Z2748,Z2748⟩,Z3589⟩,⟨⟨Z1369,Z5528,Z1369,Z1369⟩,⟨Z2142,Z6347,Z2142,Z2142⟩,⟨Z2890,(R Z7377 u75 75),Z2890,Z2890⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z4848,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,(R Z6412 u83 83),Z2192,Z2192⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7410,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z628,Z5091,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5738,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6692,Z2344,Z2344⟩,⟨Z3109,(R Z7584 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z990,Z5247,Z990,Z990⟩,⟨(R u35 Z1821 35),Z5914,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2483 112),(R (R Z7074 u7 7) u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u32 Z1221 32),Z5393,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,(R (R Z6162 u7 7) u71 71),Z2006,Z2006⟩,⟨(R Z2785 u114 114),(R (R Z7163 u7 7) u71 71),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3710⟩⟩,⟨⟨⟨Z260,Z4927,Z260,Z260⟩,⟨(R u21 Z1474 21),Z5586,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2247 48),Z6496,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3006,Z7446,Z3006,Z3006⟩⟩,⟨⟨(R Z694 u10 10),Z5136,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1629 32),Z5777,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R (R Z6895 u7 7) u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3154,Z7707,Z3154,Z3154⟩⟩,⟨⟨(R u21 Z1056 21),Z5266,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z6046,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨Z2648,(R (R Z7092 u7 7) u71 71),Z2648,Z2648⟩,Z3399⟩,⟨⟨Z1287,Z5429,Z1287,Z1287⟩,⟨(R u48 Z2047 48),(R Z6280 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2823,(R Z7305 u75 75),Z2823,Z2823⟩,Z3829⟩⟩,⟨⟨⟨Z353,Z5035,Z353,Z353⟩,⟨Z1505,Z5681,Z1505,Z1505⟩,⟨(R u112 Z2285 112),Z6556,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3035,Z7483,Z3035,Z3035⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5161,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1648 96),Z5824,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z6946 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3184,Z7760,Z3184,Z3184⟩⟩,⟨⟨Z1138,Z5299,Z1138,Z1138⟩,⟨Z1931,Z6098,Z1931,Z1931⟩,⟨(R Z2676 u114 114),(R (R Z7122 u7 7) u71 71),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3512⟩,⟨⟨Z1342,Z5500,Z1342,Z1342⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6321,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2852,(R (R Z7330 u75 75) u83 83),Z2852,Z2852⟩,Z3878⟩⟩,⟨⟨⟨Z518,Z5066,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5706,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z6640,Z2327,Z2327⟩,⟨Z3056,Z7521,Z3056,Z3056⟩⟩,⟨⟨Z900,Z5189,Z900,Z900⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z5857,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2466 48),(R (R (R Z7054 u7 7) u71 71) u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3236,Z7834,Z3236,Z3236⟩⟩,⟨⟨(R u21 Z1163 21),Z5336,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1963,(R (R Z6132 u7 7) u71 71),Z1963,Z1963⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7147 u7 7) u71 71),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z3614⟩,⟨⟨Z1375,Z5532,Z1375,Z1375⟩,⟨(R Z2162 u10 10),(R Z6352 u83 83),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2924 113),(R Z7382 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4875,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1432 32),Z5569,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u35 Z2204 35),(R Z6425 u83 83),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z2979,(R Z7417 u83 83),Z2979,Z2979⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5108,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u32 Z1582 32),Z5745,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z6704,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7616 u83 83),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1002,Z5252,Z1002,Z1002⟩,⟨(R u68 Z1857 68),Z5938,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2511 113),(R (R Z7078 u7 7) u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3331⟩,⟨⟨(R u96 Z1238 96),Z5397,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2026 u71 71) u99 99),(R Z6234 u75 75),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2796,(R (R Z7167 u7 7) u71 71),Z2796,Z2796⟩,Z3724⟩⟩,⟨⟨⟨Z266,Z4935,Z266,Z266⟩,⟨(R u21 Z1480 21),Z5624,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2254 48),Z6510,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7468,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z703 74),Z5140,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1633 32),Z5788,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,(R (R Z6899 u7 7) u71 71),Z2401,Z2401⟩,⟨Z3158,Z7714,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5275,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z1905,Z6060,Z1905,Z1905⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z7097 u7 7) u71 71) u83 83),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3437⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5455,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),(R Z6288 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2831,(R Z7310 u75 75),Z2831,Z2831⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5053,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1514 u85 85),Z5687,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2302,Z6566,Z2302,Z2302⟩,⟨Z3043,Z7488,Z3043,Z3043⟩⟩,⟨⟨Z777,Z5170,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),Z6985,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3207,Z7798,Z3207,Z3207⟩⟩,⟨⟨(R Z1142 u85 85),Z5304,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1948,(R (R Z6113 u7 7) u71 71),Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R (R Z7126 u7 7) u71 71),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3536⟩,⟨⟨(R u74 Z1350 74),Z5505,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2121,Z6330,Z2121,Z2121⟩,⟨Z2864,(R Z7355 u75 75),Z2864,Z2864⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5070,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1549 96),Z5715,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2331,Z6652,Z2331,Z2331⟩,⟨Z3077,Z7545,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5200,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5862,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R (R (R Z7060 u7 7) u71 71) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3251⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5356,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z1970,(R (R Z6142 u7 7) u71 71),Z1970,Z1970⟩,⟨Z2763,(R (R Z7151 u7 7) u71 71),Z2763,Z2763⟩,Z3618⟩,⟨⟨Z1383,Z5539,Z1383,Z1383⟩,⟨(R u74 Z2169 74),Z6372,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2933 113),(R Z7391 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z4793,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R Z1409 u75 75),Z5548,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u74 Z2178 74),Z6388,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2942,Z7403,Z2942,Z2942⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5078,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1560 96),Z5724,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2337,Z6670,Z2337,Z2337⟩,⟨Z3087,Z7559,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5211,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u35 Z1770 35),Z5867,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2476 112),(R (R (R Z7065 u7 7) u71 71) u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3261⟩,⟨⟨(R u32 Z1206 32),Z5376,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,(R (R Z6148 u7 7) u71 71),Z1977,Z1977⟩,⟨Z2774,(R (R Z7156 u7 7) u71 71),Z2774,Z2774⟩,Z3660⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4903,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1452 96),Z5576,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,(R Z6436 u83 83),Z2227,Z2227⟩,⟨(R Z2993 u114 114),Z7434,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5122,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z5750,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z6886 u7 7) u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3139,(R Z7624 u83 83),Z3139,Z3139⟩⟩,⟨⟨(R u68 Z1029 68),Z5259,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1865 u99 99),(R (R Z6029 u7 7) u71 71),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2603 113),(R (R Z7084 u7 7) u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3339⟩,⟨⟨Z1254,Z5406,Z1254,Z1254⟩,⟨(R u48 Z2032 48),(R Z6250 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2815,(R Z7293 u75 75),Z2815,Z2815⟩,Z3761⟩⟩,⟨⟨⟨Z289,Z4992,Z289,Z289⟩,⟨Z1485,Z5658,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z6528,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3028,Z7473,Z3028,Z3028⟩⟩,⟨⟨Z736,Z5145,Z736,Z736⟩,⟨(R u32 Z1640 32),Z5809,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),(R Z6928 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3168,Z7726,Z3168,Z3168⟩⟩,⟨⟨(R u21 Z1104 21),Z5290,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6076,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2663,(R (R (R Z7103 u7 7) u71 71) u83 83),Z2663,Z2663⟩,Z3455⟩,⟨⟨Z1314,Z5480,Z1314,Z1314⟩,⟨(R u112 Z2071 112),(R Z6300 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2837,(R Z7318 u75 75),Z2837,Z2837⟩,Z3863⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5059,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),Z5696,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,Z6612,Z2311,Z2311⟩,⟨Z3048,(R Z7496 u83 83),Z3048,Z3048⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5179,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5841,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z7019,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3225,Z7812,Z3225,Z3225⟩⟩,⟨⟨Z1147,Z5312,Z1147,Z1147⟩,⟨Z1955,(R (R Z6125 u7 7) u71 71),Z1955,Z1955⟩,⟨(R u113 Z2724 113),(R (R Z7132 u7 7) u71 71),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3572⟩,⟨⟨Z1360,Z5524,Z1360,Z1360⟩,⟨Z2136,Z6340,Z2136,Z2136⟩,⟨Z2873,(R Z7372 u75 75),Z2873,Z2873⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z4808,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,⟨(R u32 Z1419 32),Z5558,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,(R Z6405 u83 83),Z2183,Z2183⟩,⟨Z2962,Z7407,Z2962,Z2962⟩⟩,⟨⟨Z620,Z5083,Z620,Z620⟩,⟨(R u32 Z1575 32),Z5733,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,Z6682,Z2341,Z2341⟩,⟨Z3104,(R Z7578 u83 83),Z3104,Z3104⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5230,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z5872,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),(R (R (R Z7069 u7 7) u71 71) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u32 Z1216 32),Z5389,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u35 Z1989 35),(R (R Z6158 u7 7) u71 71),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R Z2781 u114 114),(R (R Z7160 u7 7) u71 71),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3688⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4915,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1466,Z5582,Z1466,Z1466⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6446 u83 83),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R Z2998 u114 114),Z7441,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z671,Z5132,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5765,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R (R Z6891 u7 7) u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3151,Z7696,Z3151,Z3151⟩⟩,⟨⟨(R Z1037 u83 83),Z5263,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1886,(R Z6038 u75 75),Z1886,Z1886⟩,⟨Z2645,(R (R Z7089 u7 7) u71 71),Z2645,Z2645⟩,Z3394⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5417,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2041 48),(R Z6274 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2820,(R Z7301 u75 75),Z2820,Z2820⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5007,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1499,Z5671,Z1499,Z1499⟩,⟨(R u112 Z2279 112),Z6550,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3032,Z7477,Z3032,Z3032⟩⟩,⟨⟨Z747,Z5152,Z747,Z747⟩,⟨(R u96 Z1645 96),Z5814,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6935,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3180,Z7746,Z3180,Z3180⟩⟩,⟨⟨Z1133,Z5294,Z1133,Z1133⟩,⟨Z1927,Z6090,Z1927,Z1927⟩,⟨Z2673,(R (R Z7118 u7 7) u71 71),Z2673,Z2673⟩,Z3465⟩,⟨⟨(R u74 Z1336 74),Z5488,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨Z2841,(R (R Z7327 u75 75) u83 83),Z2841,Z2841⟩,Z3875⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5063,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5703,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z6628,Z2315,Z2315⟩,⟨Z3052,Z7514,Z3052,Z3052⟩⟩,⟨⟨Z883,Z5184,Z883,Z883⟩,⟨Z1727,Z5852,Z1727,Z1727⟩,⟨(R u48 Z2461 48),Z7035,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3233,Z7820,Z3233,Z3233⟩⟩,⟨⟨Z1155,Z5332,Z1155,Z1155⟩,⟨Z1959,(R (R Z6129 u7 7) u71 71),Z1959,Z1959⟩,⟨Z2749,(R (R Z7136 u7 7) u71 71),Z2749,Z2749⟩,Z3591⟩,⟨⟨Z1370,Z5529,Z1370,Z1370⟩,⟨Z2144,Z6348,Z2144,Z2144⟩,⟨Z2891,(R Z7379 u75 75),Z2891,Z2891⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z4854,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2200 35),(R Z6420 u83 83),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7412 u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z633,Z5097,Z633,Z633⟩,⟨(R u32 Z1579 32),Z5739,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,Z6696,Z2345,Z2345⟩,⟨Z3115,(R Z7585 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z991,Z5248,Z991,Z991⟩,⟨(R u35 Z1824 35),Z5922,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2484 112),(R (R Z7075 u7 7) u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u96 Z1229 96),Z5394,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,(R (R Z6164 u7 7) u71 71),Z2017,Z2017⟩,⟨(R Z2786 u114 114),(R (R Z7164 u7 7) u71 71),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3713⟩⟩,⟨⟨⟨Z261,Z4929,Z261,Z261⟩,⟨(R u21 Z1475 21),Z5597,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2248 48),Z6504,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3009,Z7449,Z3009,Z3009⟩⟩,⟨⟨Z695,Z5137,Z695,Z695⟩,⟨(R u32 Z1630 32),Z5784,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2386 112),(R (R Z6896 u7 7) u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3155,Z7711,Z3155,Z3155⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5267,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),(R Z6050 u83 83),(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7093 u7 7) u71 71),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3433⟩,⟨⟨Z1293,Z5430,Z1293,Z1293⟩,⟨(R u48 Z2048 48),(R Z6282 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2827,(R Z7306 u75 75),Z2827,Z2827⟩,Z3830⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5036,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1508,Z5684,Z1508,Z1508⟩,⟨(R u112 Z2287 112),Z6558,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3037,Z7484,Z3037,Z3037⟩⟩,⟨⟨(R Z773 u75 75),Z5164,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1649 96),Z5825,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6955,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3189,Z7767,Z3189,Z3189⟩⟩,⟨⟨Z1139,Z5301,Z1139,Z1139⟩,⟨Z1932,(R (R (R Z6108 u7 7) u71 71) u75 75),Z1932,Z1932⟩,⟨(R Z2677 u114 114),(R (R Z7123 u7 7) u71 71),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3514⟩,⟨⟨(R u74 Z1343 74),Z5501,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6322,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2853,(R Z7345 u75 75),Z2853,Z2853⟩,Z3879⟩⟩,⟨⟨⟨Z519,Z5067,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5707,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6644,Z2328,Z2328⟩,⟨Z3060,Z7539,Z3060,Z3060⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5191,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z5858,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2467 48),(R (R (R (R Z7055 u7 7) u71 71) u75 75) u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3248,Z7836,Z3248,Z3248⟩⟩,⟨⟨(R Z1173 u7 7),Z5337,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1966,(R (R Z6138 u7 7) u71 71),Z1966,Z1966⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R Z7148 u7 7) u71 71),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z3615⟩,⟨⟨Z1376,Z5534,Z1376,Z1376⟩,⟨Z2164,Z6357,Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R Z7384 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4881,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1440 96),Z5570,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R Z6427 u83 83),Z2205,Z2205⟩,⟨Z2984,(R Z7418 u83 83),Z2984,Z2984⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5109,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u96 Z1599 96),Z5746,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z6708,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7618 u83 83),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1014 u4 4),Z5253,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1858,Z5942,Z1858,Z1858⟩,⟨(R u113 Z2512 113),(R (R Z7079 u7 7) u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3332⟩,⟨⟨(R u96 Z1241 96),Z5399,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u71 71),(R Z6238 u75 75),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2797,(R (R Z7168 u7 7) u71 71),Z2797,Z2797⟩,Z3733⟩⟩,⟨⟨⟨Z267,Z4936,Z267,Z267⟩,⟨(R u21 Z1481 21),Z5628,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2255 48),Z6512,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3022 u57 57) u187 187),Z7469,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z706,Z5141,Z706,Z706⟩,⟨(R u32 Z1635 32),Z5792,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2402 48),(R (R Z6900 u7 7) u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3163,Z7715,Z3163,Z3163⟩⟩,⟨⟨Z1095,Z5280,Z1095,Z1095⟩,⟨Z1911,Z6062,Z1911,Z1911⟩,⟨Z2659,(R (R (R Z7099 u7 7) u71 71) u83 83),Z2659,Z2659⟩,Z3439⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5459,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R Z6290 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,(R Z7313 u75 75),Z2833,Z2833⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5055,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1515,Z5691,Z1515,Z1515⟩,⟨Z2304,Z6568,Z2304,Z2304⟩,⟨Z3044,(R Z7490 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5172,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5833,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z6991,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3208,Z7802,Z3208,Z3208⟩⟩,⟨⟨(R Z1143 u85 85),Z5305,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1950,(R (R Z6114 u7 7) u71 71),Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R (R Z7127 u7 7) u71 71),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3542⟩,⟨⟨Z1351,Z5507,Z1351,Z1351⟩,⟨(R (R Z2131 u73 73) u97 97),Z6332,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2865,(R Z7359 u75 75),Z2865,Z2865⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5071,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1556 96),Z5716,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,Z6656,Z2332,Z2332⟩,⟨Z3078,Z7548,Z3078,Z3078⟩⟩,⟨⟨Z920,Z5201,Z920,Z920⟩,⟨(R (R Z1760 u66 66) u97 97),Z5863,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),(R (R (R Z7061 u7 7) u71 71) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3252⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5361,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1971,(R (R Z6143 u7 7) u71 71),Z1971,Z1971⟩,⟨Z2764,(R (R Z7152 u7 7) u71 71),Z2764,Z2764⟩,Z3619⟩,⟨⟨Z1385,Z5540,Z1385,Z1385⟩,⟨Z2170,Z6374,Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R Z7396 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z4797,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5549,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u74 Z2180 74),Z6392,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2946,Z7404,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z5080,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨Z1572,Z5727,Z1572,Z1572⟩,⟨Z2338,Z6672,Z2338,Z2338⟩,⟨Z3092,Z7561,Z3092,Z3092⟩⟩,⟨⟨Z941,Z5217,Z941,Z941⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z5869,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2477 112),(R (R (R Z7066 u7 7) u71 71) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3262⟩,⟨⟨(R u32 Z1209 32),Z5378,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u35 Z1978 35),(R (R Z6150 u7 7) u71 71),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2775,(R (R Z7157 u7 7) u71 71),Z2775,Z2775⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4904,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1456 96),Z5579,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u99 99),(R Z6437 u83 83),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2994 u114 114),Z7437,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z668 u69 69),Z5127,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),Z5751,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R Z6887 u7 7) u71 71),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3140,(R Z7627 u83 83),Z3140,Z3140⟩⟩,⟨⟨Z1030,Z5260,Z1030,Z1030⟩,⟨Z1871,(R (R Z6030 u7 7) u71 71),Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R (R Z7085 u7 7) u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3341⟩,⟨⟨Z1255,Z5407,Z1255,Z1255⟩,⟨(R u48 Z2035 48),(R Z6254 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2817,(R (R Z7294 u75 75) u83 83),Z2817,Z2817⟩,Z3762⟩⟩,⟨⟨⟨Z293,Z4994,Z293,Z293⟩,⟨(R u21 Z1486 21),Z5661,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2273 112),Z6532,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3029,Z7474,Z3029,Z3029⟩⟩,⟨⟨Z737,Z5146,Z737,Z737⟩,⟨(R u32 Z1642 32),Z5810,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z6929 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3175,Z7731,Z3175,Z3175⟩⟩,⟨⟨(R u21 Z1105 21),Z5291,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6080,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2664,(R (R (R Z7104 u7 7) u71 71) u83 83),Z2664,Z2664⟩,Z3456⟩,⟨⟨Z1316,Z5484,Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z6305,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2838,(R (R Z7322 u75 75) u83 83),Z2838,Z2838⟩,Z3864⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5060,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z5697,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,Z6616,Z2312,Z2312⟩,⟨Z3049,(R Z7497 u83 83),Z3049,Z3049⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5181,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5842,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z7020,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3226,Z7815,Z3226,Z3226⟩⟩,⟨⟨Z1148,Z5328,Z1148,Z1148⟩,⟨Z1956,(R (R Z6126 u7 7) u71 71),Z1956,Z1956⟩,⟨(R Z2731 u85 85),(R (R Z7133 u7 7) u71 71),(R Z2731 u85 85),(R Z2731 u85 85)⟩,Z3575⟩,⟨⟨Z1362,Z5525,Z1362,Z1362⟩,⟨Z2138,Z6345,Z2138,Z2138⟩,⟨Z2878,(R Z7375 u75 75),Z2878,Z2878⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z4843,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R u32 Z1420 32),Z5560,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z6408 u83 83),Z2189,Z2189⟩,⟨Z2965,Z7408,Z2965,Z2965⟩⟩,⟨⟨Z621,Z5086,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5734,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,Z6684,Z2342,Z2342⟩,⟨Z3105,(R Z7582 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5236,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z5879,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2481 112),(R (R Z7071 u7 7) u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u32 Z1218 32),Z5390,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1991,(R (R Z6160 u7 7) u71 71),Z1991,Z1991⟩,⟨(R Z2782 u114 114),(R (R Z7161 u7 7) u71 71),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3707⟩⟩,⟨⟨⟨Z247,Z4916,Z247,Z247⟩,⟨(R u21 Z1471 21),Z5584,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2242,(R Z6448 u83 83),Z2242,Z2242⟩,⟨Z2999,Z7442,Z2999,Z2999⟩⟩,⟨⟨Z679,Z5133,Z679,Z679⟩,⟨(R u32 Z1627 32),Z5766,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R (R Z6893 u7 7) u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3152,Z7705,Z3152,Z3152⟩⟩,⟨⟨(R u21 Z1044 21),Z5264,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6042,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2646,(R (R Z7090 u7 7) u71 71),Z2646,Z2646⟩,Z3395⟩,⟨⟨Z1281,Z5423,Z1281,Z1281⟩,⟨(R u48 Z2044 48),(R Z6276 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2821,(R Z7303 u75 75),Z2821,Z2821⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5008,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1502,Z5679,Z1502,Z1502⟩,⟨(R u112 Z2280 112),Z6552,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3033,Z7479,Z3033,Z3033⟩⟩,⟨⟨(R Z748 u7 7),Z5156,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1646 96),Z5815,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6939,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3181,Z7751,Z3181,Z3181⟩⟩,⟨⟨Z1134,Z5296,Z1134,Z1134⟩,⟨Z1929,Z6092,Z1929,Z1929⟩,⟨Z2674,(R (R Z7120 u7 7) u71 71),Z2674,Z2674⟩,Z3467⟩,⟨⟨(R u74 Z1339 74),Z5497,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6312,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2843,(R (R Z7328 u75 75) u83 83),Z2843,Z2843⟩,Z3876⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5064,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5704,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,Z6632,Z2319,Z2319⟩,⟨Z3054,Z7515,Z3054,Z3054⟩⟩,⟨⟨Z895,Z5185,Z895,Z895⟩,⟨Z1730,Z5853,Z1730,Z1730⟩,⟨(R u48 Z2462 48),Z7036,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3234,Z7822,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1159 21),Z5333,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1960,(R (R Z6130 u7 7) u71 71),Z1960,Z1960⟩,⟨Z2750,(R (R Z7145 u7 7) u71 71),Z2750,Z2750⟩,Z3593⟩,⟨⟨Z1373,Z5530,Z1373,Z1373⟩,⟨(R Z2159 u10 10),(R Z6349 u83 83),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2892,(R Z7380 u75 75),Z2892,Z2892⟩,Z4762⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z4858,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u32 Z1430 32),Z5565,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,(R Z6422 u83 83),Z2201,Z2201⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7413 u83 83),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z634,Z5100,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5743,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6698,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3121,(R Z7589 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z993,Z5250,Z993,Z993⟩,⟨(R Z1844 u4 4),Z5930,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2485 112),(R (R Z7076 u7 7) u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u96 Z1232 96),Z5395,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u99 99),(R (R Z6166 u7 7) u71 71),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2787,(R (R Z7165 u7 7) u71 71),Z2787,Z2787⟩,Z3716⟩⟩,⟨⟨⟨Z262,Z4930,Z262,Z262⟩,⟨Z1476,Z5603,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z6506,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3018,Z7451,Z3018,Z3018⟩⟩,⟨⟨(R Z697 u10 10),Z5138,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1631 32),Z5785,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2388 112),(R (R Z6897 u7 7) u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3156,Z7712,Z3156,Z3156⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5271,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨Z1899,(R Z6052 u83 83),Z1899,Z1899⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7094 u7 7) u71 71),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3434⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5452,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),(R Z6284 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2828,(R (R Z7307 u75 75) u83 83),Z2828,Z2828⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5045,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1511,Z5685,Z1511,Z1511⟩,⟨Z2295,Z6560,Z2295,Z2295⟩,⟨Z3041,Z7485,Z3041,Z3041⟩⟩,⟨⟨(R Z774 u71 71),Z5166,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1650 96),Z5827,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6957,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3193,Z7768,Z3193,Z3193⟩⟩,⟨⟨Z1140,Z5302,Z1140,Z1140⟩,⟨Z1934,(R (R Z6110 u7 7) u71 71),Z1934,Z1934⟩,⟨(R Z2678 u114 114),(R (R Z7124 u7 7) u71 71),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3515⟩,⟨⟨(R u74 Z1347 74),Z5503,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,Z6323,Z2110,Z2110⟩,⟨Z2856,(R Z7346 u75 75),Z2856,Z2856⟩,Z3880⟩⟩,⟨⟨⟨Z522,Z5068,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5712,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z6648,Z2329,Z2329⟩,⟨Z3061,Z7541,Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5192,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z5859,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2468 48),(R (R (R Z7057 u7 7) u71 71) u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3249⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5339,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z1967,(R (R Z6140 u7 7) u71 71),Z1967,Z1967⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z7149 u7 7) u71 71),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3616⟩,⟨⟨Z1378,Z5537,Z1378,Z1378⟩,⟨(R u74 Z2166 74),Z6359,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2928 113),(R Z7386 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4882,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1444 96),Z5571,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2209 35),(R Z6432 u83 83),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2985,(R Z7419 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z654,Z5110,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5747,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),Z6710,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7619 u83 83),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1015 u4 4),Z5256,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1859 68),Z5943,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2515 113),(R (R Z7080 u7 7) u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3333⟩,⟨⟨(R u96 Z1242 96),Z5401,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2028 u71 71) u99 99),(R (R Z6241 u75 75) u83 83),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2807,(R (R Z7170 u7 7) u71 71),Z2807,Z2807⟩,Z3758⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4955,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨Z1482,Z5643,Z1482,Z1482⟩,⟨(R u48 Z2259 48),Z6516,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7470,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z714 74),Z5142,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1636 32),Z5801,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R Z6918 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3165,Z7717,Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1099 21),Z5281,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1918 u97 97),Z6064,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2660,(R (R (R Z7100 u7 7) u71 71) u83 83),Z2660,Z2660⟩,Z3451⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5463,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),(R Z6297 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2834,(R Z7314 u75 75),Z2834,Z2834⟩,Z3860⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5056,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R Z1516 u85 85),Z5692,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2305,Z6604,Z2305,Z2305⟩,⟨Z3045,(R Z7491 u83 83),Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5173,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5836,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z7009,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3210,Z7803,Z3210,Z3210⟩⟩,⟨⟨(R Z1144 u85 85),Z5306,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1951,(R (R (R Z6117 u7 7) u71 71) u83 83),Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R (R Z7129 u7 7) u71 71),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3563⟩,⟨⟨(R u74 Z1352 74),Z5508,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6333,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2866,(R Z7360 u75 75),Z2866,Z2866⟩,Z3884⟩⟩,⟨⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,Z6660,Z2334,Z2334⟩,⟨Z3080,Z7550,Z3080,Z3080⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5202,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5864,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R (R (R Z7062 u7 7) u71 71) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3253⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5362,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z1972,(R (R Z6144 u7 7) u71 71),Z1972,Z1972⟩,⟨Z2768,(R (R Z7153 u7 7) u71 71),Z2768,Z2768⟩,Z3620⟩,⟨⟨Z1390,Z5541,Z1390,Z1390⟩,⟨(R u74 Z2171 74),Z6380,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u113 Z2936 113),(R Z7398 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z4802,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1414 32),Z5550,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2181 74),Z6396,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2958,Z7405,Z2958,Z2958⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z5081,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u32 Z1573 32),Z5728,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,Z6676,Z2339,Z2339⟩,⟨Z3101,Z7562,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5224,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z5870,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2478 112),(R (R (R Z7067 u7 7) u71 71) u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3264⟩,⟨⟨(R u32 Z1210 32),Z5380,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1980,(R (R Z6152 u7 7) u71 71),Z1980,Z1980⟩,⟨Z2776,(R (R Z7158 u7 7) u71 71),Z2776,Z2776⟩,Z3675⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4909,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1457 96),Z5580,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6440 u83 83),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R Z2996 u114 114),Z7438,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5128,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5760,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6888 u7 7) u71 71) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3147,Z7690,Z3147,Z3147⟩⟩,⟨⟨(R u68 Z1031 68),Z5261,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1873,(R (R Z6031 u7 7) u71 71),Z1873,Z1873⟩,⟨(R (R Z2626 u83 83) u99 99),(R (R Z7087 u7 7) u71 71),(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,Z3392⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5413,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2038 48),(R Z6270 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2818,(R Z7296 u75 75),Z2818,Z2818⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5000,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1489,Z5662,Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z6540,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3030,Z7475,Z3030,Z3030⟩⟩,⟨⟨Z740,Z5147,Z740,Z740⟩,⟨(R u96 Z1643 96),Z5811,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z6930 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3176,Z7741,Z3176,Z3176⟩⟩,⟨⟨Z1114,Z5292,Z1114,Z1114⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨Z2671,(R (R (R Z7105 u7 7) u71 71) u83 83),Z2671,Z2671⟩,Z3460⟩,⟨⟨(R Z1330 u10 10),Z5486,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2076 112),Z6307,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2839,(R (R Z7325 u75 75) u83 83),Z2839,Z2839⟩,Z3873⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5061,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5701,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,Z6620,Z2313,Z2313⟩,⟨Z3050,(R Z7499 u83 83),Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5182,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨(R u48 Z2458 48),Z7024,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3228,Z7817,Z3228,Z3228⟩⟩,⟨⟨(R u21 Z1149 21),Z5329,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1957,(R (R Z6127 u7 7) u71 71),Z1957,Z1957⟩,⟨Z2734,(R (R Z7134 u7 7) u71 71),Z2734,Z2734⟩,Z3579⟩,⟨⟨Z1364,Z5526,Z1364,Z1364⟩,⟨Z2139,Z6346,Z2139,Z2139⟩,⟨Z2879,(R Z7376 u75 75),Z2879,Z2879⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z4847,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R u32 Z1424 32),Z5562,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u35 Z2191 35),(R Z6409 u83 83),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7409,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z622,Z5087,Z622,Z622⟩,⟨(R u32 Z1577 32),Z5737,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,Z6686,Z2343,Z2343⟩,⟨Z3108,(R Z7583 u83 83),Z3108,Z3108⟩⟩,⟨⟨Z989,Z5242,Z989,Z989⟩,⟨Z1818,(R (R Z5883 u7 7) u71 71),Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R Z7072 u7 7) u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u32 Z1219 32),Z5391,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2001 u7 7),(R (R Z6161 u7 7) u71 71),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R Z2783 u114 114),(R (R Z7162 u7 7) u71 71),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3708⟩⟩,⟨⟨⟨Z258,Z4926,Z258,Z258⟩,⟨Z1472,Z5585,Z1472,Z1472⟩,⟨(R u48 Z2243 48),Z6494,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3005,Z7443,Z3005,Z3005⟩⟩,⟨⟨Z680,Z5134,Z680,Z680⟩,⟨(R u32 Z1628 32),Z5767,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R (R Z6894 u7 7) u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3153,Z7706,Z3153,Z3153⟩⟩,⟨⟨(R u21 Z1045 21),Z5265,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6044,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨Z2647,(R (R Z7091 u7 7) u71 71),Z2647,Z2647⟩,Z3397⟩,⟨⟨Z1284,Z5427,Z1284,Z1284⟩,⟨(R u48 Z2045 48),(R Z6278 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2822,(R Z7304 u75 75),Z2822,Z2822⟩,Z3828⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5028,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1504,Z5680,Z1504,Z1504⟩,⟨(R u112 Z2281 112),Z6553,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3034,Z7482,Z3034,Z3034⟩⟩,⟨⟨(R Z749 u7 7),Z5160,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1647 96),Z5816,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6945,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3182,Z7752,Z3182,Z3182⟩⟩,⟨⟨Z1137,Z5298,Z1137,Z1137⟩,⟨Z1930,Z6096,Z1930,Z1930⟩,⟨(R Z2675 u114 114),(R (R Z7121 u7 7) u71 71),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3510⟩,⟨⟨(R u74 Z1341 74),Z5499,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6320,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2844,(R (R Z7329 u75 75) u83 83),Z2844,Z2844⟩,Z3877⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z5065,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1533 32),Z5705,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z6636,Z2326,Z2326⟩,⟨Z3055,Z7518,Z3055,Z3055⟩⟩,⟨⟨Z897,Z5186,Z897,Z897⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5856,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2465 48),(R (R (R Z7053 u7 7) u71 71) u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3235,Z7826,Z3235,Z3235⟩⟩,⟨⟨(R u21 Z1161 21),Z5334,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1962,(R (R Z6131 u7 7) u71 71),Z1962,Z1962⟩,⟨Z2754,(R (R Z7146 u7 7) u71 71),Z2754,Z2754⟩,Z3596⟩,⟨⟨Z1374,Z5531,Z1374,Z1374⟩,⟨(R Z2161 u10 10),(R Z6351 u83 83),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u113 Z2921 113),(R Z7381 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z4866,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R u32 Z1431 32),Z5566,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2203 35),(R Z6424 u83 83),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z2978,(R Z7416 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z638,Z5104,Z638,Z638⟩,⟨(R u32 Z1581 32),Z5744,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z6700,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7593 u83 83),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z996,Z5251,Z996,Z996⟩,⟨Z1856,Z5934,Z1856,Z1856⟩,⟨(R u112 Z2487 112),(R (R Z7077 u7 7) u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u96 Z1236 96),Z5396,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z6168 u7 7) u71 71),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2795,(R (R Z7166 u7 7) u71 71),Z2795,Z2795⟩,Z3719⟩⟩,⟨⟨⟨Z265,Z4932,Z265,Z265⟩,⟨(R u21 Z1477 21),Z5607,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2253 48),Z6508,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7452,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z702 74),Z5139,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1632 32),Z5787,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),(R (R Z6898 u7 7) u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3157,Z7713,Z3157,Z3157⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5272,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1900,Z6058,Z1900,Z1900⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z7096 u7 7) u71 71) u83 83),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3436⟩,⟨⟨(R Z1302 u81 81),Z5453,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),(R Z6286 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2830,(R Z7309 u75 75),Z2830,Z2830⟩,Z3832⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5047,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1513 u85 85),Z5686,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2300,Z6564,Z2300,Z2300⟩,⟨Z3042,Z7487,Z3042,Z3042⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5167,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1651 96),Z5831,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z6984,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3206,Z7797,Z3206,Z3206⟩⟩,⟨⟨Z1141,Z5303,Z1141,Z1141⟩,⟨Z1943,(R (R Z6112 u7 7) u71 71),Z1943,Z1943⟩,⟨(R Z2680 u114 114),(R (R Z7125 u7 7) u71 71),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3531⟩,⟨⟨Z1348,Z5504,Z1348,Z1348⟩,⟨Z2115,Z6324,Z2115,Z2115⟩,⟨Z2862,(R Z7354 u75 75),Z2862,Z2862⟩,Z3881⟩⟩,⟨⟨⟨Z531,Z5069,Z531,Z531⟩,⟨(R u96 Z1547 96),Z5714,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,Z6650,Z2330,Z2330⟩,⟨Z3075,Z7542,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5197,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨Z1749,Z5860,Z1749,Z1749⟩,⟨(R u48 Z2469 48),(R (R (R Z7058 u7 7) u71 71) u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3250⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5353,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1969,(R (R Z6141 u7 7) u71 71),Z1969,Z1969⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7150 u7 7) u71 71),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z3617⟩,⟨⟨Z1380,Z5538,Z1380,Z1380⟩,⟨Z2168,Z6362,Z2168,Z2168⟩,⟨(R u113 Z2930 113),(R Z7388 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4892,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1446 96),Z5574,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2212,(R Z6433 u83 83),Z2212,Z2212⟩,⟨Z2988,(R Z7420 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z660,Z5113,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5748,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z6712,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3132,(R Z7620 u83 83),Z3132,Z3132⟩⟩,⟨⟨(R u68 Z1027 68),Z5257,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1860 68),Z5946,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7081 u7 7) u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3335⟩,⟨⟨(R u96 Z1245 96),Z5402,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2029 u71 71) u99 99),(R (R Z6243 u75 75) u83 83),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7171 u7 7) u71 71),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z3759⟩⟩,⟨⟨⟨Z287,Z4960,Z287,Z287⟩,⟨(R u21 Z1483 21),Z5648,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),Z6520,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7471,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z715 74),Z5143,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1638 32),Z5803,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),(R Z6924 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3166,Z7718,Z3166,Z3166⟩⟩,⟨⟨(R u21 Z1101 21),Z5286,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6070,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2661,(R (R (R Z7101 u7 7) u71 71) u83 83),Z2661,Z2661⟩,Z3452⟩,⟨⟨Z1307,Z5476,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z6298 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2835,(R Z7315 u75 75),Z2835,Z2835⟩,Z3861⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5057,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1517 u85 85),Z5694,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2306,Z6606,Z2306,Z2306⟩,⟨Z3046,(R Z7494 u83 83),Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5177,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5837,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z7013,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3211,Z7805,Z3211,Z3211⟩⟩,⟨⟨(R Z1145 u85 85),Z5308,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1953,(R (R (R Z6118 u7 7) u71 71) u83 83),Z1953,Z1953⟩,⟨(R u113 Z2718 113),(R (R Z7130 u7 7) u71 71),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3564⟩,⟨⟨(R u74 Z1353 74),Z5514,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6335,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2867,(R Z7361 u75 75),Z2867,Z2867⟩,Z3885⟩⟩,⟨⟨⟨(R Z588 u10 10),Z5076,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1558 96),Z5721,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,Z6664,Z2335,Z2335⟩,⟨Z3081,Z7551,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5203,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5865,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R (R (R Z7063 u7 7) u71 71) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3254⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5368,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z1974,(R (R Z6145 u7 7) u71 71),Z1974,Z1974⟩,⟨Z2769,(R (R Z7154 u7 7) u71 71),Z2769,Z2769⟩,Z3656⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z5543,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u74 Z2172 74),Z6382,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2937 113),Z7400,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31167 ok31167)

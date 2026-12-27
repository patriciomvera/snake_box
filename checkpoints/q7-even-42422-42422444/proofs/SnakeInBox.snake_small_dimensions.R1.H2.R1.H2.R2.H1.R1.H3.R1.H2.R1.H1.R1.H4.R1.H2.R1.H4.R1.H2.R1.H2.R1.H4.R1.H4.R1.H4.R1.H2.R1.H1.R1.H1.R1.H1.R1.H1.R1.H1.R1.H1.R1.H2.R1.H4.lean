import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s20215 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 7600959365160463040542) (lf 286731) (lf 286731)) (node (lf 26941189316623) (lf 9127362568) (lf 26941189316623) (lf 26941189316623)) (lf 134155184308437) (lf 3473689)) (node (node (lf 43433863667727) (lf 8043699252721969889338) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825541145) (lf 134149948997646) (lf 3825541145) (lf 3825541145)) (lf 16980353181) (lf 3490125)) (node (node (lf 819742003801809042) (lf 1157559253780561928) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1056825) (lf 10335371290) (lf 1056825) (lf 1056825)) (lf 69826572574767) (lf 702640709056036880)) (node (node (lf 87421577519247) (lf 2105394) (lf 87421577519247) (lf 87421577519247)) (node (lf 42336231399437) (lf 999534) (lf 42336231399437) (lf 42336231399437)) (lf 14020102025498824769596) (lf 9372026936926361485336))) (node (node (node (lf 84122371432581) (lf 8855274917277769089064) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703081) (lf 91268860657676) (lf 7583703081) (lf 7583703081)) (lf 122609976631495) (lf 3326247)) (node (node (lf 9346855575561) (lf 9372062984415078187066) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949019) (lf 945833994456023054) (lf 67623924949019) (lf 67623924949019)) (lf 778333) (lf 3228003)) (node (node (lf 50029859676187) (lf 141296773791758) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 135251071254566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727597867061) (lf 837755297094647836)) (node (node (lf 1319069) (lf 17248878696) (lf 1319069) (lf 1319069)) (lf 999913480378695822) (lf 1056881) (lf 8043537106642709839900))) (node (node (node (lf 1812045835) (lf 9372080991117006307372) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412501) (lf 78069889138702) (lf 64324987412501) (lf 64324987412501)) (lf 5973286937) (lf 3424567)) (node (node (lf 7674638256168252850312) (lf 9372081009808703979598) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 16509747220) (lf 12685107381) (lf 12685107381)) (lf 2105561) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 141301337702420) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13826064583) (lf 999474) (lf 13826064583) (lf 13826064583)) (lf 1684412239320891446) (lf 1117002666804314147)) (node (node (lf 1324087980348203042) (lf 141300532330566) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 16174948559) (lf 3350935) (lf 9371783744745506291740))) (node (node (node (lf 95117487743115) (lf 8043618185729653817398) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015642742935) (lf 84671925010446) (lf 105015642742935) (lf 105015642742935)) (lf 122060556427474) (lf 3162439)) (node (node (lf 47830836387863) (lf 88519813898248) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 135249997512726) (lf 8523341855) (lf 8523341855)) (lf 136904835670185) (lf 3187075)) (node (node (lf 990895282853224602) (lf 10335821850) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 119310502125705) (lf 15570108490) (lf 119310502125705) (lf 119310502125705)) (lf 136905775456441) (lf 8043681215233716191248)) (node (node (lf 128105521160359) (lf 5682236760618164142088) (lf 128105521160359) (lf 128105521160359)) (lf 117661972979858) (lf 3375377) (lf 7600842271570151194654)))) (node (node (node (node (lf 1204363) (lf 8043735266125826129950) (lf 1204363) (lf 1204363)) (node (lf 11142112670088899641358) (lf 127552476479496) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 52232641470535) (lf 3326235)) (node (node (lf 113809185431691) (lf 8043735281518988918842) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639145) (lf 78070292037646) (lf 12416639145) (lf 12416639145)) (lf 8523604055) (lf 3277139)) (node (node (lf 1253401) (lf 1157507577001721868) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 134150754304026) (lf 1564849) (lf 1564849)) (lf 1648379043718479918) (lf 918813493921341456)) (node (node (lf 105014031999119) (lf 2105412) (lf 105014031999119) (lf 105014031999119)) (node (lf 120960239378572) (lf 108856617779250) (lf 120960239378572) (lf 120960239378572)) (lf 1153060609204125884) (lf 6641539521041959993372))) (node (node (node (lf 110512261111941) (lf 9371846801737359360040) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702673) (lf 9395847180) (lf 11879702673) (lf 11879702673)) (lf 135804116164759) (lf 3522857)) (node (node (lf 26939175837705) (lf 9371873840927309676616) (lf 26939175837705) (lf 26939175837705)) (node (lf 104466222637210) (lf 78073513754638) (lf 104466222637210) (lf 104466222637210)) (lf 729169) (lf 3178857)) (node (node (lf 32437673615371) (lf 10805690382) (lf 32437673615371) (lf 32437673615371)) (node (lf 680003) (lf 91266847686694) (lf 680003) (lf 680003)) (lf 139104933028053) (lf 900806791724818462)) (node (node (lf 417827) (lf 17248977012) (lf 417827) (lf 417827)) (lf 122059683840142) (lf 2105585) (lf 6862999529118679597084))) (node (node (node (lf 5033385995) (lf 7600959373956556062766) (lf 5033385995) (lf 5033385995)) (node (lf 1499191) (lf 78072707710990) (lf 1499191) (lf 1499191)) (lf 14564384921) (lf 3408193)) (node (node (lf 14161240211) (lf 9371927891819419615318) (lf 14161240211) (lf 14161240211)) (node (lf 16980091053) (lf 8559982887014198624278) (lf 16980091053) (lf 16980091053)) (lf 9445732885817342951584) (lf 3277173)) (node (node (lf 8043618172539877081226) (lf 141303753916436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 44535120453701) (lf 15570108484) (lf 44535120453701) (lf 44535120453701)) (lf 136905775308983) (lf 5829873768000938803216)) (node (node (lf 12215189671) (lf 135250735710282) (lf 12215189671) (lf 12215189671)) (lf 14027399313) (lf 3514795) (lf 9150566931048665137180))) (node (node (node (lf 112711552868493) (lf 9371864823832450269238) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096552431766) (lf 8559982882616152113166) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241869901) (lf 3293511)) (node (node (lf 1252047979033067543) (lf 141296371138568) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292335) (lf 82468338696214) (lf 12819292335) (lf 12819292335)) (lf 136355079848104) (lf 3342715)) (node (node (lf 17044242358287) (lf 1157552657918656538) (lf 17044242358287) (lf 17044242358287)) (node (lf 1044949476249747592) (lf 999498) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 69827377979483) (lf 5829873772398985314328)) (node (node (lf 15637881001) (lf 639585918843469832) (lf 15637881001) (lf 15637881001)) (lf 51132995624981) (lf 3490065) (lf 8043591150937750011934)))) (node (node (node (node (lf 1155205) (lf 9298140884738121613342) (lf 1155205) (lf 1155205)) (node (lf 855780697969049742) (lf 9127804936) (lf 855780697969049742) (lf 855780697969049742)) (lf 65426781003799) (lf 3490077)) (node (node (lf 113811198697611) (lf 8855419042361449857082) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622745) (lf 78070292185102) (lf 12416622745) (lf 12416622745)) (lf 14967070927) (lf 3408225)) (node (node (lf 84628054252200188107194376) (lf 17248124940) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 11140481062) (lf 1548449) (lf 1548449)) (lf 13577380161132323012656) (lf 756688302966595608)) (node (node (lf 8191210140627843104910) (lf 606241) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 52232104534031) (lf 134148203823154) (lf 52232104534031) (lf 52232104534031)) (lf 140204310257855) (lf 7822131141761518780444))) (node (node (node (lf 110512261243017) (lf 9371927866530652176424) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 134149814779916) (lf 11879653521) (lf 11879653521)) (lf 9076770979996205891734) (lf 3359023)) (node (node (lf 82209907429036952849072136) (lf 9298239987019668127816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 409620) (lf 4094124085) (lf 4094124085)) (lf 1827025) (lf 3162479)) (node (node (lf 10404369013426366930954) (lf 88520216395790) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1459212463857246274) (lf 557106) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 138555110105268) (lf 1080956277062172707)) (node (node (lf 12081004712) (lf 115459526115378) (lf 12081004712) (lf 12081004712)) (lf 5436448841) (lf 3219847) (lf 7379535384781250838556))) (node (node (node (lf 84671925944459) (lf 9371927869829187059758) (lf 84671925944459) (lf 84671925944459)) (node (lf 65424633258023) (lf 82472901722126) (lf 65424633258023) (lf 65424633258023)) (lf 16711885001) (lf 3522881)) (node (node (lf 46732801155093) (lf 9372026973210245202010) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 10066739222) (lf 4228341807) (lf 4228341807)) (lf 66528037642281) (lf 3309943)) (node (node (lf 51129237069845) (lf 17248206870) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729796874311) (lf 999492) (lf 57729796874311) (lf 57729796874311)) (lf 1144050661371592886) (lf 8043492064049366286352)) (node (node (lf 57727649128457) (lf 1157559260223012968) (lf 57727649128457) (lf 57727649128457)) (lf 1522266157712302146) (lf 3211529) (lf 9372062967922403770396))) (node (node (node (lf 7527046286980976582794) (lf 9371927874227233570870) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653869361651826838) (lf 747675608435441678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 3162443)) (node (node (lf 118207768879251) (lf 17248092168) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325167) (lf 1098960780235718678) (lf 17114325167) (lf 17114325167)) (lf 2072749) (lf 3441021)) (node (node (lf 52228882915343) (lf 141297579933722) (lf 52228882915343) (lf 52228882915343)) (node (lf 43435877294091) (lf 135254024044626) (lf 43435877294091) (lf 43435877294091)) (lf 1702429936701104218) (lf 6862900447727854010392)) (node (node (lf 1351112876781576204) (lf 9076437670186895654920) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 64327672045637) (lf 3293461) (lf 7527109338470707314718)))) (node (node (node (node (lf 40134926082057) (lf 9371765736944066543656) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 9395404812) (lf 3288719377) (lf 3288719377)) (lf 135804250415315) (lf 3162407)) (node (node (lf 927837190414786698) (lf 9150666026733141884986) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622809) (lf 8560181040999756775438) (lf 16711622809) (lf 16711622809)) (lf 17114587351) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 141296640311308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105529) (lf 115459861659686) (lf 2105529) (lf 2105529)) (lf 16175145137) (lf 1080947480969109528)) (node (node (lf 270365) (lf 14094180434) (lf 270365) (lf 270365)) (node (lf 61029271330831) (lf 127550731649098) (lf 61029271330831) (lf 61029271330831)) (lf 2105473) (lf 9150296715071022415900))) (node (node (node (lf 900812294652502148) (lf 9372080988917983051816) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1378131176279400482) (lf 76970780557324) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 5973401625) (lf 3277107)) (node (node (lf 114908697059469) (lf 9372026965513663807564) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107765) (lf 14093533204) (lf 8389107765) (lf 8389107765)) (lf 1810641) (lf 3309935)) (node (node (lf 120407060603027) (lf 1318932) (lf 120407060603027) (lf 120407060603027)) (node (lf 1468220762355195970) (lf 15570108466) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2023543) (lf 900818886352863267)) (node (node (lf 1368103) (lf 141300532297796) (lf 1368103) (lf 1368103)) (lf 5436416017) (lf 3285391) (lf 8043618171436002656284))) (node (node (node (lf 42333143965709) (lf 8043618184630142189620) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 8559964868217642598414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 50033349713947) (lf 3227973)) (node (node (lf 1243039680132481045) (lf 9298276037806919712880) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228309023) (lf 115458787917846) (lf 4228309023) (lf 4228309023)) (lf 1621361843598065704) (lf 3449251)) (node (node (lf 85837127663781805736280084) (lf 1157559254720086038) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99135754527527676485861384) (lf 134153707094086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 113643749955258445950812216) (lf 8855220860888101011472)) (node (node (lf 12416524455) (lf 141303753949302) (lf 12416524455) (lf 12416524455)) (lf 120410819158163) (lf 3195149) (lf 6862963501421172195358))) (node (node (node (lf 43431850270731) (lf 8043681238323460374586) (lf 43431850270731) (lf 43431850270731)) (node (lf 8120639543) (lf 9530064910) (lf 8120639543) (lf 8120639543)) (lf 14832853197) (lf 3293515)) (node (node (lf 100615985488019) (lf 1044923633363648520) (lf 100615985488019) (lf 100615985488019)) (node (lf 516145) (lf 91269800181786) (lf 516145) (lf 516145)) (lf 16174915757) (lf 3359103)) (node (node (lf 86441664234464075638292494) (lf 91270270238758) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12175202411205714526218) (lf 135255500439656) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 14020102025499227619420) (lf 7379508360984463310872)) (node (node (lf 12684992653) (lf 675614715862499336) (lf 12684992653) (lf 12684992653)) (lf 134704738771155) (lf 3293463) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 141841429446666) (lf 8043681222930297585694) (lf 141841429446666) (lf 141841429446666)) (node (lf 61026184060967) (lf 108860778528776) (lf 61026184060967) (lf 61026184060967)) (lf 1761367) (lf 3490073)) (node (node (lf 9961593097067841052682) (lf 8043708259921224646714) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639529) (lf 135249460641806) (lf 8120639529) (lf 8120639529)) (lf 6376087639) (lf 3162451)) (node (node (lf 963857191877664914) (lf 1107974028146950152) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 115459056353306) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 62129856700463) (lf 756683904920084496)) (node (node (lf 105014032031895) (lf 557089) (lf 105014032031895) (lf 105014032031895)) (node (lf 12249052440094493458444) (lf 135256305746036) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16980549853) (lf 9372080980121890029592))) (node (node (node (lf 110510650499205) (lf 9150422822457658785832) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 9395650572) (lf 7583703057) (lf 7583703057)) (lf 135804653068499) (lf 3408169)) (node (node (lf 26939175854093) (lf 9372080998813587701818) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751533025091610) (lf 9076743918260092289038) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 778329) (lf 3260771)) (node (node (lf 32437539397643) (lf 693632410155433998) (lf 32437539397643) (lf 32437539397643)) (node (lf 565315) (lf 11141070886) (lf 565315) (lf 565315)) (lf 66528305913909) (lf 900805692213190684)) (node (node (lf 1319065) (lf 901153) (lf 1319065) (lf 1319065)) (lf 114363102445710) (lf 2105599) (lf 9371702679952213475356))) (node (node (node (lf 5033271307) (lf 7600878309163263246382) (lf 5033271307) (lf 5033271307)) (node (lf 16443187381) (lf 78070291791886) (lf 16443187381) (lf 16443187381)) (lf 8120901657) (lf 3359035)) (node (node (lf 7674638256168252833928) (lf 9372026969911710318676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058221) (lf 999444) (lf 12685058221) (lf 12685058221)) (lf 1777825) (lf 3506545)) (node (node (lf 8043618172539944263826) (lf 141302814277652) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 14362935495) (lf 13288128580) (lf 14362935495) (lf 14362935495)) (lf 1684415537855774774) (lf 1144024264971190307)) (node (node (lf 100617059377319) (lf 1044943976006484038) (lf 100617059377319) (lf 100617059377319)) (lf 14027448465) (lf 3416479) (lf 8043699236229295472668))) (node (node (node (lf 112709673787531) (lf 9297996782744185028662) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802505322663) (lf 693632412504244238) (lf 135802505322663) (lf 135802505322663)) (lf 999920078253867162) (lf 3211591)) (node (node (lf 47832447000599) (lf 88520082333708) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 10067329046) (lf 12819325111) (lf 12819325111)) (lf 136355549880520) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 17248239642) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595147913) (lf 901194) (lf 128106595147913) (lf 128106595147913)) (lf 9445854497302812229816) (lf 9372026932528314974224)) (node (node (lf 11879653513) (lf 78074452492296) (lf 11879653513) (lf 11879653513)) (lf 119860996235410) (lf 3408145) (lf 8043564129339985739806)))) (node (node (node (node (lf 9799024772) (lf 8043744273325080887326) (lf 9799024772) (lf 9799024772)) (node (lf 91277957943850287122137102) (lf 9127706632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 52232641470487) (lf 3375389)) (node (node (lf 113811198713999) (lf 8043744288718243676218) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 945833992576712718) (lf 12416639129) (lf 12416639129)) (lf 6376054815) (lf 3293523)) (node (node (lf 13745439023113) (lf 1157516373094875148) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564833) (lf 135250265948186) (lf 1564833) (lf 1564833)) (lf 1648386740299874350) (lf 927820693310300176)) (node (node (lf 122606218043535) (lf 13288128545) (lf 122606218043535) (lf 122606218043535)) (node (lf 1695823) (lf 108859033698354) (lf 1695823) (lf 1695823)) (lf 69827243729007) (lf 6862900449926877265948))) (node (node (node (lf 92919001391241) (lf 9371864816135868874792) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 115458116829196) (lf 16174686383) (lf 16174686383)) (lf 135804653068487) (lf 3391789)) (node (node (lf 82208726765350394861289480) (lf 9150539933640156676168) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 104466222637210) (lf 10066509844) (lf 104466222637210) (lf 104466222637210)) (lf 106390194915959185433296928) (lf 3211625)) (node (node (lf 50029859659787) (lf 891801246435426318) (lf 50029859659787) (lf 50029859659787)) (node (lf 11953868503918762827842) (lf 1098969576328740902) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 139104933028021) (lf 981871586225709086)) (node (node (lf 12148121769) (lf 17248993398) (lf 12148121769) (lf 12148121769)) (lf 5436465229) (lf 3162371) (lf 9371756723147742019612))) (node (node (node (lf 9597722763) (lf 8855337970971087274030) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1107963581577723918) (lf 31339772796967) (lf 31339772796967)) (lf 14564368585) (lf 3440961)) (node (node (lf 115459056910483) (lf 9372026971011221946454) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091037) (lf 91269531746326) (lf 16980091037) (lf 16980091037)) (lf 23757078562) (lf 3211639)) (node (node (lf 1286173) (lf 10805526548) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 901188) (lf 48933166964805) (lf 48933166964805)) (lf 139654621749462) (lf 6862891436130552741904)) (node (node (lf 12215238823) (lf 17247977546) (lf 12215238823) (lf 12215238823)) (lf 16174948497) (lf 3547567) (lf 9298140883638609985564))) (node (node (node (lf 6346382602072256233604) (lf 9371873831031705026614) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974287311014) (lf 693632415322816526) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8389369947) (lf 3342663)) (node (node (lf 1252047979033116695) (lf 725162012505718792) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292319) (lf 945838390623420438) (lf 12819292319) (lf 12819292319)) (lf 1117024664621220008) (lf 3375485)) (node (node (lf 34636696870935) (lf 141297579835418) (lf 34636696870935) (lf 34636696870935)) (node (lf 1044953874296258696) (lf 127557442535506) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 69827377979451) (lf 6862891440528599253016)) (node (node (lf 15637749897) (lf 7748272096877392019464) (lf 15637749897) (lf 15637749897)) (lf 64327135158341) (lf 3522833) (lf 6863008537417445982238)))) (node (node (node (node (lf 1122313) (lf 9371927861033094037534) (lf 1122313) (lf 1122313)) (node (lf 104465417232550) (lf 945830694041976840) (lf 104465417232550) (lf 104465417232550)) (lf 52232641372183) (lf 3359007)) (node (node (lf 113811198828687) (lf 9150566947541339553850) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 1044913185855406094) (lf 16711622837) (lf 16711622837)) (lf 17114587355) (lf 3440993)) (node (node (lf 101715094462601) (lf 141296639819788) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105533) (lf 11140628518) (lf 2105533) (lf 2105533)) (lf 111225898279995991730552880) (lf 810731499300347928)) (node (node (lf 8191210140627843072142) (lf 1318986) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 61028197556239) (lf 8187887666) (lf 61028197556239) (lf 61028197556239)) (lf 140754603131102) (lf 7895918118056491204636))) (node (node (node (lf 756688309946753156) (lf 9298239969427482083368) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686377) (lf 135249326424076) (lf 16174686377) (lf 16174686377)) (lf 9076798002144061472918) (lf 3440943)) (node (node (lf 82209907429036952849055752) (lf 9372026963314640552008) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 557076) (lf 4094124061) (lf 4094124061)) (lf 2105567) (lf 3211631)) (node (node (lf 10404369013426501148682) (lf 1157559254183215118) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1630279) (lf 13288128562) (lf 1630279) (lf 1630279)) (lf 136355885252788) (lf 1144006672784883747)) (node (node (lf 11544100996) (lf 17247879218) (lf 11544100996) (lf 11544100996)) (lf 7583965261) (lf 3227907) (lf 7600896313666168111132))) (node (node (node (lf 1155085) (lf 9372026949020989390894) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 675618013994729486) (lf 65424633258007) (lf 65424633258007)) (lf 16711884953) (lf 3547567)) (node (node (lf 46732801187861) (lf 9298276025712291807322) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 10066886678) (lf 4228341791) (lf 4228341791)) (lf 62129453998121) (lf 3375481)) (node (node (lf 33537051025421) (lf 88520752971798) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259986953) (lf 13288161350) (lf 57729259986953) (lf 57729259986953)) (lf 139654554370230) (lf 9371702673355143708688)) (node (node (lf 10920940896786848227366) (lf 141303753916526) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 1522266157846519874) (lf 3260681) (lf 9372080982320913285148))) (node (node (node (lf 7527046286980775231620) (lf 9372026953419035902006) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974220062870) (lf 9529868302) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6241755165) (lf 3195211)) (node (node (lf 100615985504407) (lf 141296371531784) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325151) (lf 1107967979624677398) (lf 17114325151) (lf 17114325151)) (lf 1679533) (lf 3473789)) (node (node (lf 52231030431771) (lf 11141390374) (lf 52231030431771) (lf 52231030431771)) (node (lf 50032947060747) (lf 14093860946) (lf 50032947060747) (lf 50032947060747)) (lf 1702428837122097210) (lf 7379409281792660979736)) (node (node (lf 1351112876781576204) (lf 639585922064695304) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 51132995510293) (lf 3326229) (lf 7600896314765679738910)))) (node (node (node (node (lf 1188989885655154697) (lf 7379535391378320605224) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3288702993) (lf 76970780164108) (lf 3288702993) (lf 3288702993)) (lf 135804250415303) (lf 3211559)) (node (node (lf 927837191354318991) (lf 9298239979323086733370) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 891790799732785166) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 3539297)) (node (node (lf 972878685320454280) (lf 1157559254048997388) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1450145) (lf 127554489745446) (lf 1450145) (lf 1450145)) (lf 1153054011328954544) (lf 1116976278524944408)) (node (node (lf 270361) (lf 17248698450) (lf 270361) (lf 270361)) (lf 114912858267791) (lf 1056895) (lf 9297870667660967264284))) (node (node (node (lf 900812294652559497) (lf 9371765739143089799212) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1378133375302656034) (lf 693632409685622798) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 8120901717) (lf 3309875)) (node (node (lf 114908697043081) (lf 9372062994310682837068) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094009373) (lf 15570108436) (lf 4094009373) (lf 4094009373)) (lf 2105565) (lf 3408241)) (node (node (lf 102814874558603) (lf 2105364) (lf 102814874558603) (lf 102814874558603)) (node (lf 1468220762757849154) (lf 901170) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 66528440148023) (lf 900819985864507427)) (node (node (lf 30239724216359) (lf 10805133380) (lf 30239724216359) (lf 30239724216359)) (lf 7583965201) (lf 3293443) (lf 8855274910680699322396))) (node (node (node (lf 42334217805837) (lf 9371864822732938641460) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 675618016813301774) (lf 101717107859607) (lf 101717107859607)) (lf 67626072694811) (lf 3260741)) (node (node (lf 1243039680132513813) (lf 9372063014101892137072) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8523341879) (lf 127553416003606) (lf 8523341879) (lf 8523341879)) (lf 136905372803273) (lf 3473785)) (node (node (lf 85837127663781805736280076) (lf 1157560354231730198) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107132035271) (lf 135253218738246) (lf 128107132035271) (lf 128107132035271)) (lf 113643749955258445145505848) (lf 9371729694952907980816)) (node (node (lf 11342766217) (lf 76974940848136) (lf 11342766217) (lf 11342766217)) (lf 120410953375891) (lf 3244301) (lf 8043555122140730982430))) (node (node (node (lf 25840603766799) (lf 8855337977568157040698) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 115458251046926) (lf 3825639465) (lf 3825639465)) (lf 14832853149) (lf 3342667)) (node (node (lf 118208171532435) (lf 1157552656710696968) (lf 118208171532435) (lf 118208171532435)) (node (lf 499769) (lf 10335174682) (lf 499769) (lf 499769)) (lf 16980222125) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 1157552658723962918) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12175256454401242972170) (lf 15570255976) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 14020102025499227619388) (lf 7379535382582227583000)) (node (node (lf 1548461) (lf 84671522357256) (lf 1548461) (lf 1548461)) (lf 134705007206611) (lf 3326231) (lf 9150422816960100646942))))) (node (node (node (node (node (lf 1138821) (lf 8043699237328807100446) (lf 1138821) (lf 1138821)) (node (lf 61027123585063) (lf 9127411720) (lf 61027123585063) (lf 61027123585063)) (lf 48934106587207) (lf 3522841)) (node (node (lf 9961593105863934074890) (lf 9150512904345811009594) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639513) (lf 9530458126) (lf 8120639513) (lf 8120639513)) (lf 8523604059) (lf 3195219)) (node (node (lf 963870386017198226) (lf 88519813840904) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 127553684439066) (lf 1564861) (lf 1564861)) (lf 69826438094895) (lf 774698303698001936)) (node (node (lf 105014032031887) (lf 1318980) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027432077) (lf 16509780086) (lf 14027432077) (lf 14027432077)) (lf 16980549821) (lf 6198817663272125448220))) (node (node (node (lf 92919001325701) (lf 9297996775047603634216) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702701) (lf 9395798028) (lf 11879702701) (lf 11879702701)) (lf 135804116164807) (lf 3457321)) (node (node (lf 44531361898509) (lf 8855365006862502707272) (lf 44531361898509) (lf 44531361898509)) (node (lf 104466222637210) (lf 1044913186258354190) (lf 104466222637210) (lf 104466222637210)) (lf 761945) (lf 3309923)) (node (node (lf 50029725442059) (lf 693632416597884942) (lf 50029725442059) (lf 50029725442059)) (node (lf 581699) (lf 91264431570982) (lf 581699) (lf 581699)) (lf 1675405039931916340) (lf 954848888546943004)) (node (node (lf 1319057) (lf 1319022) (lf 1319057) (lf 1319057)) (lf 122059751022734) (lf 2105597) (lf 7600842270470639566876))) (node (node (node (lf 1812062219) (lf 9371765740242601426990) (lf 1812062219) (lf 1812062219)) (node (lf 16443220149) (lf 945833992576466958) (lf 16443220149) (lf 16443220149)) (lf 14564384981) (lf 3350935)) (node (node (lf 10403111059) (lf 9372081013107238862932) (lf 10403111059) (lf 10403111059)) (node (lf 12685058205) (lf 6125012669280108625942) (lf 12685058205) (lf 12685058205)) (lf 2105553) (lf 3539313)) (node (node (lf 8043618172539944263818) (lf 17247879188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14362984647) (lf 606276) (lf 14362984647) (lf 14362984647)) (lf 140204444672215) (lf 1144026463994478627)) (node (node (lf 100067236446375) (lf 1157552660871446598) (lf 100067236446375) (lf 100067236446375)) (lf 14027432137) (lf 3449251) (lf 9371873816738053865500))) (node (node (node (lf 86321394720901) (lf 9371783759039157452854) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802505322647) (lf 7305604285601620901902) (lf 135802505322647) (lf 135802505322647)) (lf 122060556427418) (lf 3227975)) (node (node (lf 1252030385236410391) (lf 134151224172660) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325087) (lf 891795194289471510) (lf 12819325087) (lf 12819325087)) (lf 136355549880488) (lf 3244411)) (node (node (lf 990895282853224588) (lf 141297579540506) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1044953874766045382) (lf 16375513162) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 9445854497302006923448) (lf 9372062961325334003728)) (node (node (lf 15637815465) (lf 639585918440816648) (lf 15637815465) (lf 15637815465)) (lf 119861130453138) (lf 3440913) (lf 8855220868584682405918)))) (node (node (node (node (lf 9463472261) (lf 8855419026968287068190) (lf 9463472261) (lf 9463472261)) (node (lf 97318524477583) (lf 134149546344456) (lf 97318524477583) (lf 97318524477583)) (lf 65426781003847) (lf 3391773)) (node (node (lf 96217938911371) (lf 9298122885732774887482) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622839) (lf 78072707956750) (lf 16711622839) (lf 16711622839)) (lf 8523603999) (lf 3342675)) (node (node (lf 84628054252200188107210772) (lf 9395511308) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105535) (lf 10335764506) (lf 2105535) (lf 2105535)) (lf 1974385) (lf 954842291477176336)) (node (node (lf 8191075032088930599054) (lf 13288874054) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 61028197556295) (lf 127550328750130) (lf 61028197556295) (lf 61028197556295)) (lf 69826975227999) (lf 7379409283991684235292))) (node (node (node (lf 110511187435657) (lf 9298086847040151207976) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 127552744914956) (lf 11879686289) (lf 11879686289)) (lf 135804116066455) (lf 3457325)) (node (node (lf 82209907356971112272592904) (lf 9298140907827865796680) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12617998490) (lf 10334978068) (lf 12617998490) (lf 12617998490)) (lf 1827037) (lf 3309929)) (node (node (lf 50031738740763) (lf 88520216100878) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459208065542299714) (lf 91267652993062) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 136905641074869) (lf 774711497837576227)) (node (node (lf 12148088965) (lf 1319034) (lf 12148088965) (lf 12148088965)) (lf 7583965263) (lf 3187075) (lf 6863008536317934354460))) (node (node (node (lf 10403029131) (lf 9371846805035894243374) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 5682272792713718054926) (lf 34638307680295) (lf 34638307680295)) (lf 16711885013) (lf 3473729)) (node (node (lf 29139004497941) (lf 9372081014206750490710) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 747680006481952790) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3252619)) (node (node (lf 15944730714125) (lf 1157509776696098838) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 16375513156) (lf 57729259987013) (lf 57729259987013)) (lf 139654621749430) (lf 6862900443329807499280)) (node (node (lf 1384489) (lf 1157552661676752978) (lf 1384489) (lf 1384489)) (lf 1728595) (lf 3383707) (lf 9371927859933582409756))) (node (node (node (lf 7526974222789667537028) (lf 9371900852629469298742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974287310998) (lf 693632416128122894) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6241869853) (lf 3490121)) (node (node (lf 87421443301523) (lf 9127075848) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325175) (lf 1044917583901966358) (lf 17114325175) (lf 17114325175)) (lf 1974477) (lf 3391869)) (node (node (lf 52228882915351) (lf 1157559254988521498) (lf 52228882915351) (lf 52228882915351)) (node (lf 8560262142083443769480) (lf 14093762642) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68727731871803) (lf 7379400274593406222360)) (node (node (lf 8560118009301034123400) (lf 8559928836122088685576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734814781461) (lf 3178773) (lf 8043600158137004769310)))) (node (node (node (node (lf 22541666230281) (lf 9372026940224896368670) (lf 22541666230281) (lf 22541666230281)) (node (lf 104465417232526) (lf 6124958620587021942796) (lf 104465417232526) (lf 104465417232526)) (lf 65426780905495) (lf 3408159)) (node (node (lf 783713206245908618) (lf 9298140900131284402234) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416524441) (lf 78072708104206) (lf 12416524441) (lf 12416524441)) (lf 14967070879) (lf 3473761)) (node (node (lf 828750302635278472) (lf 1157540562351046668) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515697) (lf 108862791794726) (lf 1515697) (lf 1515697)) (lf 13577380161131920359472) (lf 900803493189935128)) (node (node (lf 1318945) (lf 2105418) (lf 1318945) (lf 1318945)) (node (lf 52232104501263) (lf 1044943972181033030) (lf 52232104501263) (lf 52232104501263)) (lf 1153061708849987774) (lf 8043492070646436053020))) (node (node (node (lf 900803498022609028) (lf 9372026945722454507560) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686353) (lf 9396240396) (lf 16174686353) (lf 16174686353)) (lf 9076798001593970114710) (lf 3162419)) (node (node (lf 79724190736521) (lf 9372062992111659581512) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 13288128532) (lf 8389107771) (lf 8389107771)) (lf 1826977) (lf 3244399)) (node (node (lf 87421711769747) (lf 141296774627342) (lf 87421711769747) (lf 87421711769747)) (node (lf 47834058006599) (lf 606258) (lf 47834058006599) (lf 47834058006599)) (lf 138554908508340) (lf 900815587817930787)) (node (node (lf 12080971908) (lf 141303619682354) (lf 12080971908) (lf 12080971908)) (lf 5436448785) (lf 3252619) (lf 7822257242551085383708))) (node (node (node (lf 42332338626571) (lf 9372080992216517935150) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633159703) (lf 675618014397382670) (lf 65424633159703) (lf 65424633159703)) (lf 1794139) (lf 3178821)) (node (node (lf 1243022086335823893) (lf 9372063002007264231514) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341883) (lf 108861718052886) (lf 8523341883) (lf 8523341883)) (lf 66527500509225) (lf 3408249)) (node (node (lf 51129237069837) (lf 1157552657650221078) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729259970569) (lf 115462009143366) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 7379481334988652527632)) (node (node (lf 10920940896786848227336) (lf 17247977582) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 120410953392339) (lf 3293449) (lf 6862945487022662680606))) (node (node (node (lf 7527046286980976582788) (lf 9372062982216054931510) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1515577) (lf 9530015758) (lf 1515577) (lf 1515577)) (lf 8389369885) (lf 3244363)) (node (node (lf 118208171548823) (lf 891801246032773128) (lf 118208171548823) (lf 118208171548823)) (node (lf 9371806279240076607646) (lf 82471559970838) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16980517069) (lf 3506557)) (node (node (lf 52228882882575) (lf 17248337958) (lf 52228882882575) (lf 52228882882575)) (node (lf 50033081278475) (lf 15570157672) (lf 50033081278475) (lf 50033081278475)) (lf 1702429936633724986) (lf 8043492068447412797464)) (node (node (lf 11879686285) (lf 9126969352) (lf 11879686285) (lf 11879686285)) (lf 64327672045589) (lf 3211543) (lf 7822257243650597011486)))) (node (node (node (node (lf 1188989886728896521) (lf 7600896320263237877800) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703085) (lf 82472767504396) (lf 7583703085) (lf 7583703085)) (lf 119311441649815) (lf 3260711)) (node (node (lf 927837191354310794) (lf 9372026955618059157562) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67624059232307) (lf 1044913185855455246) (lf 67624059232307) (lf 67624059232307)) (lf 14966972575) (lf 3162467)) (node (node (lf 1269787) (lf 1157560353560641548) (lf 1269787) (lf 1269787)) (node (lf 2105521) (lf 11140972582) (lf 2105521) (lf 2105521)) (lf 2007157) (lf 1134990677302861848)) (node (node (lf 270353) (lf 15570108449) (lf 270353) (lf 270353)) (lf 122609439662223) (lf 1056893) (lf 9371657643955939688476))) (node (node (node (lf 1138699) (lf 8043618180232095678508) (lf 1138699) (lf 1138699)) (node (lf 1378133375436873762) (lf 9529622542) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 5973385241) (lf 3326259)) (node (node (lf 7674566190327676371080) (lf 9372081008709192351820) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 901140) (lf 8389107757) (lf 8389107757)) (lf 1810593) (lf 3441009)) (node (node (lf 102815008776331) (lf 17247535124) (lf 102815008776331) (lf 102815008776331)) (node (lf 118211393167559) (lf 16375513138) (lf 118211393167559) (lf 118211393167559)) (lf 1684415537923154006) (lf 927851479636181027)) (node (node (lf 1324083581899038754) (lf 141302814277700) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14027448525) (lf 3318163) (lf 9150422815860589019164))) (node (node (node (lf 9887797112474236461066) (lf 9372026952319524274228) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 135802102669479) (lf 9076473702282449567758) (lf 135802102669479) (lf 135802102669479)) (lf 67626072629275) (lf 3293509)) (node (node (lf 1237015) (lf 9372081028500401651824) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 10067230742) (lf 4228243487) (lf 4228243487)) (lf 136905372803241) (lf 3506553)) (node (node (lf 85837127663781805736230924) (lf 10335035418) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912455614601) (lf 13288554566) (lf 114912455614601) (lf 114912455614601)) (lf 113643749955257345633878072) (lf 8043618164838932889616)) (node (node (lf 15637749927) (lf 630578719588712456) (lf 15637749927) (lf 15637749927)) (lf 119861130461395) (lf 3211535) (lf 6862972508620426952734))) (node (node (node (lf 43432789811215) (lf 9298059835337991585850) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 127552879132686) (lf 3825639449) (lf 3825639449)) (lf 14832804045) (lf 3391821)) (node (node (lf 118209782145171) (lf 88519813742600) (lf 118209782145171) (lf 118209782145171)) (node (lf 499761) (lf 10335322138) (lf 499761) (lf 499761)) (lf 138554572898476) (lf 3539327)) (node (node (lf 86441664369572614550798350) (lf 1157559255793827878) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12175256455500754599946) (lf 16375513198) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 114852675792889672658288700) (lf 8043618169236979400728)) (node (node (lf 1417357) (lf 91268592222216) (lf 1417357) (lf 1417357)) (lf 120960776315090) (lf 3408153) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 1204357) (lf 8043708244528061857822) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 115457848393736) (lf 61026049777679) (lf 61026049777679)) (lf 48934106488855) (lf 3277083)) (node (node (lf 9961593105864873598986) (lf 9371873833230728282170) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639157) (lf 891790796242960398) (lf 12416639157) (lf 12416639157)) (lf 6376087583) (lf 3227987)) (node (node (lf 963870386419851410) (lf 141296639574028) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564857) (lf 10335666202) (lf 1564857) (lf 1564857)) (lf 1648386740367253550) (lf 900799095143424016)) (node (node (lf 122606218076303) (lf 1056836) (lf 122606218076303) (lf 122606218076303)) (node (lf 14832738445) (lf 4966613042) (lf 14832738445) (lf 14832738445)) (lf 16980353213) (lf 6346391615862070296604))) (node (node (node (lf 110511187370117) (lf 9371783751342576058408) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702697) (lf 108861046964236) (lf 11879702697) (lf 11879702697)) (lf 118211661586583) (lf 3506473)) (node (node (lf 26939175854089) (lf 9298086864632337252424) (lf 26939175854089) (lf 26939175854089)) (node (lf 12752224443) (lf 1044913187063660558) (lf 12752224443) (lf 12752224443)) (lf 761937) (lf 3342691)) (node (node (lf 50031738724379) (lf 9529729038) (lf 50031738724379) (lf 50031738724379)) (node (lf 614467) (lf 1044926379994988582) (lf 614467) (lf 614467)) (lf 1675407238955171892) (lf 981870486714081308)) (node (node (lf 319523) (lf 2105454) (lf 319523) (lf 319523)) (lf 999913480378695822) (lf 2105593) (lf 9371729701549977747484))) (node (node (node (lf 5033287691) (lf 9371783754641110941742) (lf 5033287691) (lf 5033287691)) (node (lf 134153036562613) (lf 1044913185855012878) (lf 134153036562613) (lf 134153036562613)) (lf 14564384969) (lf 3375425)) (node (node (lf 14161207443) (lf 9298140915524447191126) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 84672461881366) (lf 16980091061) (lf 16980091061)) (lf 1712289) (lf 3178869)) (node (node (lf 8043618171440365453450) (lf 141303619682324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 14093533252) (lf 1646665) (lf 1646665)) (lf 140204444672183) (lf 1144050653250650147)) (node (node (lf 11678318759) (lf 141301337702474) (lf 11678318759) (lf 11678318759)) (lf 16174948553) (lf 3482023) (lf 8855419025868775440412))) (node (node (node (lf 112710479126669) (lf 9371846809433940754486) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968320663) (lf 693632412906897422) (lf 135801968320663) (lf 135801968320663)) (lf 6241869909) (lf 3260743)) (node (node (lf 1252047977422454807) (lf 1157502079175065608) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 17114325179) (lf 945838390623223830) (lf 17114325179) (lf 17114325179)) (lf 131957033337000) (lf 3277179)) (node (node (lf 1302559) (lf 1157540563290570778) (lf 1302559) (lf 1302559)) (node (lf 972891882211819656) (lf 16509747274) (lf 972891882211819656) (lf 972891882211819656)) (lf 9445854496202495295672) (lf 9372080975723843518480)) (node (node (lf 12416524425) (lf 7305550239107557474312) (lf 12416524425) (lf 12416524425)) (lf 1744981) (lf 3457297) (lf 6862999530218191224862)))) (node (node (node (node (lf 1122437) (lf 9150566932148176764958) (lf 1122437) (lf 1122437)) (node (lf 105015105872015) (lf 135249057988616) (lf 105015105872015) (lf 105015105872015)) (lf 47834326425623) (lf 3473693)) (node (node (lf 113810124955787) (lf 9371909862027747311674) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622761) (lf 891790796243107854) (lf 12416622761) (lf 12416622761)) (lf 14967070935) (lf 3318163)) (node (node (lf 84628054252200188107210760) (lf 10805673996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 8560235090792355086362) (lf 1548465) (lf 1548465)) (lf 62129856913457) (lf 1080943082922598416)) (node (node (lf 8191210140627843104918) (lf 17248600134) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 43435743043599) (lf 7382581298) (lf 43435743043599) (lf 43435743043599)) (lf 115457138711704186634616894) (lf 7600770212876601507868))) (node (node (node (lf 110512261177481) (lf 9298140890235679752232) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 9396142092) (lf 16174686381) (lf 16174686381)) (lf 9076798002144061571222) (lf 3506477)) (node (node (lf 82209907429036952849072140) (lf 9371927884122838220872) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12752216218) (lf 11140382740) (lf 12752216218) (lf 12752216218)) (lf 1827033) (lf 3342697)) (node (node (lf 50031738707979) (lf 1157552657113350158) (lf 50031738707979) (lf 50031738707979)) (node (lf 1459212463588810818) (lf 9076743931454231822374) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 138555110105300) (lf 900812289282998307)) (node (node (lf 12148121733) (lf 2105466) (lf 12148121733) (lf 12148121733)) (lf 5436465169) (lf 3195139) (lf 9371765730346996776988))) (node (node (node (lf 10403045515) (lf 9298140893534214635566) (lf 10403045515) (lf 10403045515)) (node (lf 30239992635415) (lf 6124994650483552600078) (lf 30239992635415) (lf 30239992635415)) (lf 14564368537) (lf 3506497)) (node (node (lf 46731190542357) (lf 9298239996915272777818) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 7748380190965030502422) (lf 4228341815) (lf 4228341815)) (lf 66528037642313) (lf 3277175)) (node (node (lf 33537051025429) (lf 10805755926) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 16509747268) (lf 40136939708425) (lf 40136939708425)) (lf 136356019486902) (lf 7379409277394614468624)) (node (node (lf 57727112241161) (lf 141301338030162) (lf 57727112241161) (lf 57727112241161)) (lf 1522263958689046594) (lf 3178761) (lf 9372026939125384740892))) (node (node (node (lf 7527046280383705464964) (lf 9298140897932261146678) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107986675685179542) (lf 91268994875406) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 6241820701) (lf 3539273)) (node (node (lf 100615582834835) (lf 10805641224) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226783) (lf 82470754664470) (lf 12819226783) (lf 12819226783)) (lf 1974445) (lf 3416479)) (node (node (lf 34636696870927) (lf 1157560354500165658) (lf 34636696870927) (lf 34636696870927)) (node (lf 1044953874766045320) (lf 134154512400466) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 69827243499579) (lf 8043483061248158040088)) (node (node (lf 1417261) (lf 639585921259388936) (lf 1417261) (lf 1417261)) (lf 64327135158293) (lf 3277077) (lf 7379535385880762466334)))) (node (node (node (node (lf 40133852274697) (lf 9372080983420424912926) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 78074720927756) (lf 3288719405) (lf 3288719405)) (lf 119311441748167) (lf 3522847)) (node (node (lf 927828394321764490) (lf 9371927876426256826426) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622825) (lf 78073513410574) (lf 16711622825) (lf 16711622825)) (lf 14967038159) (lf 3490145)) (node (node (lf 972878685320454294) (lf 1157552656979132428) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1515681) (lf 11140677670) (lf 1515681) (lf 1515681)) (lf 16175145169) (lf 918817891967852568)) (node (node (lf 270367) (lf 14093533217) (lf 270367) (lf 270367)) (node (lf 61028197523471) (lf 1044943972583931974) (lf 61028197523471) (lf 61028197523471)) (lf 140754602934462) (lf 8855148809891132719132))) (node (node (node (lf 900812294115631236) (lf 9372062974519473537064) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32439284441139) (lf 76970780409868) (lf 32439284441139) (lf 32439284441139)) (lf 8120901719) (lf 3195187)) (node (node (lf 97316511015053) (lf 9372081006510169096264) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074909) (lf 606228) (lf 4094074909) (lf 4094074909)) (lf 1810649) (lf 3285391)) (node (node (lf 102814874558611) (lf 270356) (lf 102814874558611) (lf 102814874558611)) (node (lf 1468216364308684866) (lf 14093533234) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1135043461982617780) (lf 918829986595848227)) (node (node (lf 12081004676) (lf 141303753916466) (lf 12081004676) (lf 12081004676)) (lf 7583965257) (lf 3260675) (lf 7896044218846057807900))) (node (node (node (lf 24740957921293) (lf 9371765743541136310324) (lf 24740957921293) (lf 24740957921293)) (node (lf 93694038668630720082395158) (lf 7748308128972945932302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 67626072694859) (lf 3195205)) (node (node (lf 1243039678521868309) (lf 9372081016405773746266) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228309039) (lf 10066935830) (lf 4228309039) (lf 4228309039)) (lf 1621357445551554600) (lf 3424633)) (node (node (lf 51129237020685) (lf 141297311399958) (lf 51129237020685) (lf 51129237020685)) (node (lf 99135754527527676485877768) (lf 127556637229126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66528440393833) (lf 7600842263873569800208)) (node (node (lf 11879653543) (lf 135250735743094) (lf 11879653543) (lf 11879653543)) (lf 118211795902611) (lf 3326217) (lf 8043537107742221467678))) (node (node (node (lf 1171471) (lf 9372080996614564446262) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 108861181181966) (lf 3825655833) (lf 3825655833)) (lf 14832853205) (lf 3260747)) (node (node (lf 118209782161559) (lf 1157533965012746248) (lf 118209782161559) (lf 118209782161559)) (node (lf 516153) (lf 8560235088593331830806) (lf 516153) (lf 516153)) (lf 16980517037) (lf 3539325)) (node (node (lf 86440483642843358226989070) (lf 141298384650278) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12175256455500821782594) (lf 134155988795496) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2072701) (lf 7600842268271616311320)) (node (node (lf 1450157) (lf 82472499068936) (lf 1450157) (lf 1450157)) (lf 64327135043605) (lf 3277079) (lf 8043618172535514284062)))) (node (node (node (node (lf 1188989886728962057) (lf 8043618178033072422952) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288670225) (lf 84671790792716) (lf 3288670225) (lf 3288670225)) (lf 135804250415255) (lf 3309863)) (node (node (lf 1187857) (lf 9298276008120105762874) (lf 1187857) (lf 1187857)) (node (lf 67624193450011) (lf 8560235084195285319694) (lf 67624193450011) (lf 67624193450011)) (lf 17114587295) (lf 3195235)) (node (node (lf 32437673631771) (lf 88520082276364) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 134151559610406) (lf 2105505) (lf 2105505)) (lf 68727597867093) (lf 711654507528044572)) (node (node (lf 1319071) (lf 15570575464) (lf 1319071) (lf 1319071)) (lf 122059751022790) (lf 1056889) (lf 6862945485923151052828))) (node (node (node (lf 1006739467) (lf 9372026947921477763116) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 78068681179150) (lf 1482805) (lf 1482805)) (lf 8120901705) (lf 3359031)) (node (node (lf 7674638256168252850316) (lf 9371927887421373104206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 16375513108) (lf 8389107741) (lf 8389107741)) (lf 1777873) (lf 3457393)) (node (node (lf 120407194820747) (lf 10805133332) (lf 120407194820747) (lf 120407194820747)) (node (lf 117661570236615) (lf 16509747250) (lf 117661570236615) (lf 117661570236615)) (lf 1684415537923153974) (lf 1080973869248479267)) (node (node (lf 1324087979945549858) (lf 141303619682372) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 14027448521) (lf 3326211) (lf 9297996768450533867548))) (node (node (node (lf 9887797121270329483274) (lf 9372080995515052818484) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 135802102669463) (lf 6125012664882062114830) (lf 135802102669463) (lf 135802102669463)) (lf 121510733439131) (lf 3342661)) (node (node (lf 30238650343447) (lf 9372081032898448162936) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 134150485868566) (lf 8523341871) (lf 8523341871)) (lf 132506789159081) (lf 3539321)) (node (node (lf 121506572230797) (lf 10805788698) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107668906183) (lf 14093533258) (lf 128107668906183) (lf 128107668906183)) (lf 136905775554793) (lf 7600959357463881646096)) (node (node (lf 128104984289447) (lf 5534662808028219293704) (lf 128104984289447) (lf 128104984289447)) (lf 981902380739747986) (lf 3244303) (lf 7379481342685233922078))) (node (node (node (lf 43433863553039) (lf 9371846811632964010042) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 9530359822) (lf 8120639541) (lf 8120639541)) (lf 14832738461) (lf 3457357)) (node (node (lf 118209782210711) (lf 1098966828892192776) (lf 118209782210711) (lf 118209782210711)) (node (lf 466993) (lf 108861986488346) (lf 466993) (lf 466993)) (lf 69826572574799) (lf 684626310546522128)) (node (node (lf 86441664369572614550765582) (lf 1318962) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1679437) (lf 16509747310) (lf 1679437) (lf 1679437)) (lf 14020102025499227422780) (lf 9371783742546483036184)) (node (node (lf 1433647) (lf 9127215112) (lf 1433647) (lf 1433647)) (lf 1098999269854716114) (lf 3424537) (lf 9371783745845017919518))))))
set_option maxRecDepth 524288 in
private def p20215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25442d185a90c161e04259831f06320c3403b8193102a037c134862c985f066c08880b30bfe1b642f2460b98a2182c2d485a30b4e236c0768c5301e203bc06288150f9e232c31685510a7631744b7460b98aa314406e80530b52168c18f8313061a002c025804d185e04ec3e7881518be18b407b88cb0916316c2d285a30b52237415f847503320c4c186815b0c161734309817b05a6316262fc5a50b4616a446e82bf08ea066425d84b305b2317c0ad860b0b9a184c0bd848718c311944684c5f8b4616a462ec313061a316e08f8c59854a227262bc31906261474290824710b93156260831f0632003408d4c5389760c7c1898c51018a0582617c4bb063e0c4c6174c51863e0c642608116989f1314626c4bb071130e636e8c358d32180a4c7c989131e0d344d049b985b20c0a4dac2bf02b921a6290886891e730e447989b906a626f24bec9b512fa0c64186895904d230d261fc5a70b4a14ba414c5a90b4620a42678c3e905316a42d188291165312e2ff86d90d25171e2e385e698930444613815c8d971b8c3654c4783b606d2622c04d0275310e2d385a306320c34134826b085a152a11cc1a704713106030800a987323cc1aa8c38987f135441a482989a220a261ec5a50b46169c46f85a911ba1314260836f116e133c00b88fa9877169c2d285a311be14ec466434b8b4a168c259830d063e064c40b85a711be166426284c106ca24bc4de89c512aa22dc0ba834b095615742e2869298730d3c4e24c378b52169c27585a311b61e0441a88b309aa006447d4bcf8a422f3a61ac24f0c5930ce2e585ea986305a44974bad975a132a617c04d02c130b6262831f063a00bc0614c2b8b4e16a42724c198b52169c45dc1dd09c922e613582510c591a7634e84ca90b710dc2ae482b8b4e168c45d85a91172169427e885b0356139441584d11341216e2d285a30b4e22ec45e885b183230a62d385a50a61309e30686ef0bf91afe2e386be984b16a42d384e50062138a611c5a90b4e2744610c1eb09d523de2d385a30a9923ce47b88f3069a23ea60fc0c900151eae06880cf0f553076008800a98370c7418c81ed17f7003c00549c78b9618a24a4c0c5001521d65dd866090e71474200487184460eec059486d88ba271a435c22307761452434c2b90b01219e15f84750aba160436a88578dde1bb232ec68f0cb920ee2e58604903300a4005462d8b46169c43a85a510ee18b428e851f179a21b2400c9490aae250a3d7c80109f918b640c88570b4616a443985a510ee166426284c10976014c0fe883b10ce087415e81f30c5618b42e185c70d761bcc2c084a708ea11ac28885150f5e21c443584cd17f62edc1b7481990ae168c2d388750b5221cc2d288770b32131425d831f062605943d78475057e160437685c30d7626a4297880109fa21a40d583b310320884268851490af168c2d388750b4a21dc42b8531183314844d448678b46169c43a85a910e6219c2718c17899e268260ac1270ada25c25f4cbe90da9304e196865589961954370869c90d7168c2d48873098a12cc18e830d042a0e94422850310d5304625d831f06260592607c327008e0de2606c04f0291302e26284c1001a0dba604c01d0c3318642e7c6e10b9d301e213834485cb03240c8c04f001504f6172813d0321301626e85669807167c21b8483095504ee18684b3032104de09d813700153006026806e97ff0b145fec1a102c12fee16281a1027205820a2c44b07fd050e0a280090285200623e83888fbf1924181407f900201fc03e87de9003200403d884897f301340354bd38b961a6a2facbd30be917162e286d697ef1bbc31546978b921a5c25546818d321a0237cc6fb0df12fd637185f497e713842b34bf1834604642608320822b068c08a4bef878a0dba5f6c98112fe0c824bac97312ea0c825efcbdf0be924ee49c893b064104660d181188d0f19d43434beb8d9a177a321c6fb0c852fa6377860c91571684289882386061afc360864c9043186c0de469f8d3e132a30ec61d0bef1adc2fb481b8b52169c411881b099e2082334c68f0cd118862d384c10976147420083f7115517062e0862097cf188419d85c10cd52f8e1948be28bbb1b8c2ee4be5884e041a31cc6690d1e187a2dcc6390b7216de2db800297c70cec1e98be18cc62f7e37186848ceb1b3433a4bdd866216b632a85ad0b5716ac0014bcb834e2f2a1e8c32907a12f6e5dd86828bdb1b842f641318082053409841c1834e0702345c68f0d151a8e35184ca97b3132c1e886a38d461a2635b86888c37132c30d86e30d3d2f5e19483d3047a2f56345868f0c75070610381c097a71b8c31b4bd1834e09445e3c4cb178e08f25e7c0d1128d2f3626084bb080116c60a680da847308e431b85b10c3606fa5e5c25104792f2635184ca978f1a8c5e2c6b70c7116ce36685b2977f2efc1be4bc386260c3415246798d1e19e22dac37b0cea16d45e0c5b300052efe5d48674977b19c45ddc6e10ca92ee62d385a3084a152a5d7cbaf0c3516f626586a50b7716f42dd8002976f00345dac04b00152ece19d8bb18cc62ebe2d885af8b5e000a5d6c69f17571b8c3314ba98b6a1a8635084ca974f109c1f24ba58d9a1a825d1c6e30c352706192832713812e860d381c0973f06a411c4b9d876e0884269851297371314260833d06c9) (ReplayFast.packedGroup 6 0x245c4a1855b029a0292012c5a30b4e16a446d80a3119601ec42e80a7015a0a0c0128834815b168c2d4807b10ba028c4658649033216942d185a911ba0afc2cc86d5014e0c0c34884c1063e0c6408d800f0632168c2d385a911b610dc2cc8313015a002c07782470a3a1562056c5a30b4e16a446d84370b4a237423a819900c6166405688150916084425540ad8b52168c259831f01e618b416782d7113a214c046813c804b0c7c18c84c10236004c2d185a70b52236c21b86910bc6169446e847503321664018802511660ee42558c030162122c4688077102a03b409d813f0015028e2d185a90c92169446e82bf0332169c46d859901ea03dc40a862d04f20b6418185a30b5201ec42e86150332018c2d388db098a130418f831d0632046c05180a70ec600ac05f825909d601dc4a18917029a05da053c5a90b46087c10d8835035620fa051c5a90b4600b40188763043e20d203dc6490c2a17f42d285a30b52237415f819900c6169c46d8599098a0c7c18e827f00f61e0405684a3086e10fc46588b318a203d407b88150c5a0b64181817f00ee02fc3b180a70b52168c260831905f2087c051883502fe00c440a80f50231029e2d185a90b4e236c056843f116610dc46584a30bfa01ec3c0827f0c9218542d288dd057e06640318599121203d407b88150c5a0b64181817f043e029c41a803111cd02b62d185a90b4e236c2fe807b0f0209fc2d288dd0a4208fc36a85e303321664260831f0632157408d801302f605e412c8763043202b4059421980c608461da8c4f105502b600985a90b460c74186821f043220d4429803111660ee462380ad00ee084212cc02b005a20a20bcc31f0632168c2d485a711b617f403d87810982096408b827f0b4a237429085990daa15643248615057e066403184c5063a053405288cb01ea03dc40a862d05b205dc181807701460aaa052c6910c2a16942d185a911ba11d40cc80630b4e236c2cc84c5063e0c7429d862d01e6205424584ab02f201dc05282ab817e1d8a077c5a30b4e16a407788da84b3168c2d385a911b6169446e8521047e30a44a340ef81e203bc465853b0c5905ee0138025105101ee13f81990886033408640638b4a168c2d488dd0b4e236c029860b0f02066c221828500c621741558259055600442d185a900f620543058781033612ec18f831302c2047402681370572002c44e86eb02720b4c2e688d10c26121c0bd42b98b4a168c2d488dd0b4e236c031885d0a420ae40088599009a04dc005889d02722344235856d0af90aae2d285a30b5223742d388db00c62174290801100f620543058781050a110c029859906320c3406e80df0c5a09b429c85590daa170c306864b0f9e18fc026800b01920aaa325c19b08ea03344da463f89760c7c18981608bff25a42ab896e81f320044a3406380c6306407c85ff0022018c30584c509820c74186836f006602d410a81c68c57066c62445ff8022182c01c8c368a6f109413640f980c630640ed81ab01f10af60628217809a002a07cc5a50b4616a446e883f057a01ec40a80630b4e236c3058781050a066c0298599098a13041b788b311e60d0407c81c310a60b7410b83030c9207ce2e1862b03e503e62d285a30b52237415e807b102a018c2d388db0c161e0414284430336166431681cb01be0b6407c87630436005c181810f0c960ffe36c85fe81f3131418f831d0116030203dc1d106320c3403d83ff04da03e460e43ff83a20ffc60e42ab8b4e169426084bb05560ff429b43ff8b4616a418684b3063e01ec0318267031e047429c85a711b6182c3c082850886066c02985a511ba166409a80c90f9e0aac23a82bf0a3a056c5f4855880f7168c2d3854d00f50aae2d285a30b5223742d388db098212ec18c8313048e0ffc49a407b8c5a074403d8c1c84b31f3c23a80cd136a309c08640fb8c960c0a03dc5a30b4e16a446d84c109660c7c186807b0a76232c07d842f0192063a0e8c31f0096311203dc5a30b52182c3c084c1096601ec06280c912b610bc5e7407b89660c7c186807b031d04d625d831f062604d40b0407b81ba018c0dc85a30b4e16a446d860b0f020a14221859906260c343d5851d0ab21b4c2e6863f04b20b3c62c40638b52168c2d388db00222544031800b018a01ec40a80f901f618b446585510a7625bc4db8bc313b20a8444e407b8b4a168c2d488dd0626254400880630016031425d831f02c21f3c15f860b0f021eac28e80dd0b4e236c14284430336166418e8319061a01ec2e185fd0c921b54087855d0ab2004c266853903da09ac41a862d03a226e203dc5a50b4616a446e831312a20044031800b018a12ec18f81610f9e0afc23a860b0f02031c0cd8053096618340ad812108c62342031c5a90b4a168c18f831d061a012c02682ab042204ec429881500f61d8c031806109f91eae2d285a30b5223742d388db098212ec18f83190626031c062824707fe058442e88c30f5614844a349518022168c2d4860b0f020c64189895118a60aac005897d048e16a42d385a50b4613042598319061a09a4297862d01c6232c1eb88f7085d25f62d485a70b4a168c42e85310b4a168c2d488dd0b4e236c290897c979f038c465493591862f3c42e42ab8b4a168c2d488dd097612cc189830d009601341558465126a22742b688d098a7)) (q (ReplayFast.packedGroup 6 0x6ac420821d0a29018e2d185a5063e0c64260811b0f06169c03140a780ca1304262836680c7152c2d285a306320c3403140658b4e00a42d484e2805316942d185a711be009418f84c109760c64189802902c2059402680a702361e0c09d88b7099e250c47d801702161d9c4aa8065129104ee26080a7098a0dba053c31309760c7c014816502c201342d285a70982003400580c902b100a62d185a502ee217c2d388df004a0c7c26284c1063a0c64014811b06de1e0c45b8c3d099e23cc3b38943027623ec02880c10032042c025883912aa031c0d6800a8053168c2d2817710be1f4c0cc851d0b4e237c0128599098a130418c830d0026056c1428443014e133c26888b710720d94014802f00a21d9c0298223077602cc2f085e90bce1bec34c86c10c621b743008559021e14e406e81570016074440b80e101be233443b8b9b04e2070c46081b910aa01f416e85030415055e00481ab00d5029e2d285a30b4e237c0ad8443050a004c3e981990a3a166418f84b3061a250c09d855d019e1b7446286990c06043c06e80a7001a055c00580c907b2063c4b488d70242205a0abc5a50b460744026804b102e30c44b440a782f616942d185a711be056c221828500261f4c0cc851d0b32157436e86990c06043c06e813b137a250c26284c100a2029c48b8365138a03240ab88b706920d2c02781db183505ee2d285a30b4e237c28e815b050a110c2cc855d0db61b043128013004a20e411081d482b7004c2d285a30fa6066428e85a711be00942cc831f098a130418c8783022e056c1b2802d006201443b3883900a6088c1dd84d1050602cc09d85e9084e1a6446686dd10b5056e2d185a50b4e237c0ad8024827716942d184c109760ff409d88c482f30a0c142883900621e0a0bbc23f1851018e136806282c7013460f415b982e22da09dc943137a0fb44e6406380c621da08cc475136a04ec2c040ef884e040a028c0510b52169462784fc80c716942d18c3b01de2332028c05100c6046400580c90b4e169426084bb02b30ff4297413f83360a14221810d1872157209dc6f50d32184208cc1af185103be071895a80c72f0c03140ad815a1f343e0812d0f3902b607787ff0242225a053c91712d205344a14063897612cc23285a300f6225c25d8313063e058c03184c109660c6418680a712e2259422b8967014a045c0c7894d0efe1ffc06f80e10c5a14dc44740a78b46225c259831f061a04843ff818f014a029c4e784591395029e22d8915029a2502052c0c7174d01ee4b189af05422602031c5a50b461f4c3e687c10ada26ba028c51d0b4612ec18f8313061a018c0b1805102320a940ac813f015a029403d808d014e1f343e0879d025a258a053c313061a0a940ac85a30276225c3ff812112d2029c07940a586260c3415284bb063e058c01285a3014a05dc44385031232056c4b5417789760c4c18f8163061a0a9405285a3004a258c09388bf0a0624640adc14d128902962d180250b4a1f4c3e287cd0f82140c052413f86260c34152815900ee16942d1808f012201ec09f87d30f3a1f343e0856d025a25c20acc4bb0966119209fc313061a0a9409d81990b4a168c2cc88a3112e1ffc23a82bf0b02121c16e81210dee05f409ec5cb0c2d04ee2d180ef12c504662d485a70b4a13143d7852e81eb208c28a40f3804a169c2d188a109a2209a077c127023e204a056c5a90b4e1394053c1ab18510146031805080f7168c03d87a6814b15b44ea407b8b4a168c42a8851182a211a031c0250b52169c2d285a3098a12ec259831f063a0c4c186804f017e0594627882b076630a427e81ab074a085415384e5038e310c316854d00c60674111807b00b2242c4898251123901ee01285a70b4a168c3e887d30f821e8c3e287a704f20ad416784d10a0622aa031c0250b4e168c3b287530eb613440dd897a804b16a42d184bb063e0c4c031802502ca1f3a012c0630b4616a4262831f063a0c64189830d004a037403d80c317e21d8c3c080a510560164473810b120d02962628063189901ee03184c5097601ec1c4882a80f7168c2d481990b4a237423a82bf0026029c46180a501e6056c02d883f015a1e042d388db08860a1407780cd10ba01ec28e802501ba166418c830d0b0206ac37685c30daa156429c826d0c5a0724129825512ed01ee2d185a90026029c03d40f38b4616a400980a71186130425d88730c22172437a85a30b52169446e8475057e16642c040ef833203ba052c02501ba16a42d184c109660c7c18c830d023a063c40a8121014a2342053c02501ba168c2d484bb09660c7c18680a7023a063c40a812118c1029e2d185a70b52236c2d288dd004a037415f847509820c7c18c80a70876066414280cf01df0444613815881db0c4c18682a6815b009406e8c50814b0294053c1170f0102962d185a9061a12cc01280dd063e063c40a84bb01c2232c1ea8462804b16a42d185a511ba169c46d82bf004a170c37684750b32315c2c040a3809e252203dcbcd118500962d185a90332018c2d388db0b32131426084bb063e0c742fe86d5004a1e042218285021e043400980cf0186230c3b1801711660dbc200851d099a1572012c4c1063e0c6408b86d500c6168c2d385a911b61664262831f063a028c4658437004a1d8c0618259005600b441a84eb0506) (ReplayFast.packedGroup 6 0x21b44b3436988b6115c4b2434b8b4e168c01288d509a220c21a4c4bb096611940648460831f063c0bf85a50c5a063c2b5886e867b16a42d28025119e15ac448431f905a134c45342f98a120ae433242dd864a2f9c5d042d78b52168c0b241d18b4a168c0e8817f111e15a444642b98d9a1ad20e8c5a50b46074444542ab8aea2ea437242a583522f1a0d7c21d0b52169c0d7856b1036226426a887a835f16a42d385a5035d08762d385a3004a20a410e84d311690a0e0628181020d09fe1928bb284b31a8c1e9422d8c3606fa110c9ab063a0c3418c831312ea22e45f6421d8b4e168c41488368433162c285421183020272105c6e30d650746463856b119106ee35384ca835f236441984d51161063e2d2862d10c215a4431417f8ade15b4014417b89fe1d6403e87e482f31414281802482eb069c4104165909222a428088a482c301fc3af415b82d2021c00185b30bbd055e0cc80cf050204420a2c22d017d04fe28483790cf21ae209cc50709a214fa09bc3cb046a030209ac369097e0daa07cc5a10a2503de1e480be814f1694149852b0ac5019e0d0816480c70afc2bf402b81ee0a2c015402f850a110c2558c4b021900ae22481168053018c008802b009601dc2d285a3004a0c7c25d83130052004c05a800b0ece00bc0ce8223077602c43e985e102c204dc09a81390df60474451881711ae184c169848702f900a601483190626168c2d284c10976100446285a711be05142d185a5063e0c64260811b0f0600a425d8401118a00441898901128e033c08587d312b20af40b040638b4a168c60887d3005f00a42d285a3098212ec18c83130802231401780d3027d00be2d285a30052130425d8401118a169c46f8319062605144a3402b805600a42d285a30b4e237c012831f098a0c740318767018200bc45b84cf02ae308a017c0290b4a168c2d388df004a0d8c0178157107213444e84063805600a42d285a30b4e237c012831f098212ec1898067001e018c0b287d3014e0d8c2008157118a27444a3891b01a6134402b885f107206ac42040a78b4a168c0338013004a0eec01583330b4e237c2cc88b7099e10fc1ab866d0d321b0c4354063802600941dd8223033a00ac19985a50b46169c46f8053016617ac2f386530d821a6c337860100c622dc267843f06ad018e009802b005216942d185a711be00942cc831f098212ec259830d06c61004462843b01f2055c49989d1137e13441f98839095600c43c180a7050a018c08741578b4a168c2d388df0052130425d8401118a0c64189814481f3251c49e80f907d62ee44a04067805216942d185a711be130425d83190626055c0088067128e100446281458a4604fe123885e80cf16942d18053028a22dc18f83190982046c3c180290976019c09f41458b46169418f83190982046c3c180290b4e237c0128017028a24040ad88e882af168c2d2831f0632130408d8783005212ec189816502ae04fe09f87d28057168c2d284c5005616a42d384c106ce22dc27188f282af241c47480a11241051622183bb04460674267801701660d642f586530cdd019e01485a50b460c7c26084bb06320c4c08d81610f06013400580c9028a091c46280d110bd00ae2d285a30b4e237c01284c5098200ac26684cf06ca22da015c5a50b46169c46f802b02f200ac0ab817500ce168c2d2801302f61b14329862903aa07ac41c417b804a166428a41778c4e0752034c0cf08de18aa033c013005216942d185a711be009418f84c5098212ec18e84a9094e0eec1d98767117a02fc017802d00d2019c02988390f0621043e98283057618ac09fc0cf027d05d60158159898a13041b24157804a16942d18221044620e401787668057004c01485a50b46169c46f80250b3222dc1db843f02ae1e0c0ac89d1125e27144a1815b06b219b434c86c302ea144c5ce8223107200ac3b341758b4a168c26284b3072e05d20adc0290b4a168c26084bb07ee04fa0abc5a70b5230842d285a30b4e237c2cc8285116e10fc009815701ba066c0878025076e1814329866f06ae1a6c26284b3125e056c255839502eb0e9c460415b804a16942d188b7076e004c2d388df087e03740cd8285021e1814329866f06b2166430186990dba157401484c109760fc409f41578b4a168c45b801300520c7c259830d0326205c628878302b22744497815712a905662d485a71841055e0ba81970b4a168c2d388df087e009426783b70052166426084bb09660a1407088cd086614e42ad86d70dba1b6434c86930c0612ac08883f5027f1004462413b8d3217a2032c223077602ba031c19302ea205a014c0290b4e16a4031813b00ca04fc0ab8159185a13920acc1eb0065055e0148c2500c504fe01480630b4a168c09f8c250f0504fe0298063002600a4266851d0b4a168c2d388df004a16640cd82850886157436b86d90bca04fc4388766827f169c031802900ca16a401784e48277003c031c029099a14742d285a30b4e237c2cc831f098a130418c811b0f06019403180dd027e0d9c0288011014f168c2d28783063e130425d8313057a05843e980cf118a0ff4063842700160744081406380ca16942d185a711be147418f83190982046c3c18285005213342cc84430aba1b5c36c86bd014e30ac031833d118200941d68c29005213342d285a30b32))) (q (q (ReplayFast.packedGroup 6 0x26544d583270c4226a410a8213134e1d8c012815900a2302c025800b069203b403d81d1068a0e2c10c82b90e8e134429d86a10c5a070c39947478b4e168c46a817f114101ee07685a70b4a01ec1eb852e80f7168c26084b3085e266c051845700f6225a310c6210b16269a310c557132a0c9c01485a70b461d1c5e4869f075a159429f84d90492073418e830d0392084a1eac98907aa0c7418c8313061a26ac2ab862087ab26a4189830d0eca1d4c3c083430b4e169429783d50b4622bc3b189a68f0312ec2598313061a11843c182a70f011e0e189830d0ecb0a9c0bf85a50b461d923c0c5a50b4621e4457856b11591d9643f856910f91d4e4e084cd063a0c64189830d0eca26544c489a917da06a434e8bbb0f0207f448883810ea51e062d485a509fa30fc1bf83e706551d964d58557063a0c64189830d13121886310893a8cab19a41b543b784da07221b4c31f0ae9088610381bc82f301142dd40fd8caa0cba014c9af0052269a011c023018500a60bc8319061a00a43b18221039603f41364029861a0c4c18c831d17da265415381790b4e16942d184bb09662ee447b854b08c2266c124840308ae0cf41db83d30d1a175c5cf823f06d200a429889a886d314043b240fd98320c4c18682a70b46131426084bb0966071c0ed836f06820d0c1d280ff01fa109c2308c0d00f60da444b477f88ae0f4a3b3c3ad17911d962b5884e8bfb00fc2fe4763935e162c4d540298b4e168c01488d50a42147c5cf875f97aa0f423adc56509b1138e5d781be872b0e5433941798b4e16a427181788eb3172c33542d783b6071a0bcc9a7098213141b284b3073e263c2d485a305ae05e442584ff10991d4e4e084cb0cba26244c7832c89c7131426084e309ca07ac1b346fb90ea0daa33ec36b0cfa1982377c34d18251bb614684ce8dcf11dc23246e5813a025c11480c28c0f07fc30346e386de12c421746e1871a0de236ec1dd0d4a07240da828705d209b236dc3470685112608381010892046a36cc8570fbd1b5e12881be8dab100c369c3e707c11b3e11281b28d9b0c3c18a82468d93094c11e46c787ee0cc2360c2c3044a0c8203ac32700e91af62ab84d88d7309445cf46b7847e06d235ac2510d6706fc336c1cd0cda06d2355ca63069e2782354c40d06711a9e1e083408d4b07740e346a3851e07b234dc6030bd11a660f48695848606d2349c01117691a460f5836309cd17d61e7834708060d0a03acbc10b5a19d42fa407180ea0014038468f88ce0cc2139c28d095109be139830704dd19fe0e781be8beb0d1c2fa467d97760cb2337c347068116b62d6832c83c3078412d81c88cdb08fc5cf466386fa194e34383d08ca319a419c464f84aa2e82326c45506f9192e5d683388c930d3419c4647816a00da2f9c5f30995191619c864197c20f3a31fc10b01d217dc2db463d8b7618c631d8b9e8c57060404a4629851209b2313c24303b206d2312cb9f01a20f3a30bc241173d18560eb81c68c272eec19546118bae2e7a306c38f04fd182e08580d48c130d3c19c45f58bea0d02303c249039518161be860388060e2c1a2460187de09041e78bd5173d17c61f685f08bfb02845e0856700bd17ee1bc8bbd0659150634f86cb0a8117e619480028beb0e2c1bc45f38d160f3a2f8c3cf17b60cc22f7cb9f0bea03a22f5c011057917a622c83d28a0b1afc291413f864e04fa0bdc50502f500be0cd802e8233066408c45e78b3a219a034c43d00d1055e21e815680c7167403145e38b3e21a22f0c5a71809177e2d38bf286630c8c198455d8b3e15722adc59f0ab505760cc815c8b1f166c2c740ab833a02aa195c32306550cbe191832e865b0c8c196457b8b3a15ea19cc325067102ce0ce80b2815f067405745158b421452088c19b022104360cd810c821f066c087457d8b3a15f22c0c59d0b0115e62ce85788aff16742bf4379864e0de21bdc32706f50dde193837686fb0c9c1be45118b4214422edc6990cd9000e32280028baf191431e45d58c8a18222e8c6450bf5173632285f28b9719142eb45c98d1e17e22e1c68f0be116fe34785d48b671b0433f45998db219022cbc6ef0cf9165635b86c88b271adc30345898d6e17ba2b3c6cd0bb5159637186aa8ac71b8c2e845598dc21b1a29bc6e10d51132e35284ca89571a6c25545238d2a12aa28dc6930955144e34884aa8607193c181450b8c9a0c0a001c5bf00050f3e19483ce87a70ca41e9417d832e05f2058c19d016108ee0d4823a837f069c0df41bd834e06f219dc325067505160d2814481ef069407b4065833a0192283c5a110d513ae0078c468187069406140bd834a02f2060c1a5018102fe0d280be8327067c0c944d58b52146a08dc1a30235045e0d1811689a7169c2b344cf8b4e1592254c5a70ac506360cf818c894f168c2cb448b8b461652237c5a30b2510fe2d28588826f069409b402b834600aa21dc30309562f4c32844378c8e0c0a219c3030ca619421fac181012d0fc602580b500dd0f6606281811819084602782108753132c5d286b487470ea425883a2876f06a45eb42ab8b160aaa1d9c00d05790cde5d8833682b701140ad43ad8d6e1b3a18fc6b70dcd08764e989b304a6255a0d7c1af043a13fc0d785a70b4a0c7c2b5881d09a2221211ec1a904790e56371866306d70c9419b436986d2) (ReplayFast.packedGroup 6 0x1ebe0808009018a01ac385c48117f91c0e0d48a7316662cec1cb872d0e062ce41a9836b0cc214dc3858ad10f5e07340eb81d909ae14343e08bed0f8b09840e547af838e1cb2385c1a916720d4c1b586610b9e1cb40d487af038d1c0e352872c806706a45398b3316760e5c396800114461c0c1a3836b0cca2fac01989ff01421c2c04283bf074e07fc25786a506d900ce39681db001e00cc0da808b0522071c360872d03b6009417481c88f03076c00786a5036a022c3a9c1c905d20a1c01247038e5a06a438189ff001e076c01b47038e5a06a400980a10e0e0d4c59c81dd0e6617fc38140ed801e03b407bc28b039103b601980f701d91cc61b783428e1f1d4c3878393072e2e22387cb8f071e2e2a0d6c1ad038d0e8e38783a30e611c0e05086ff0e0e00643814753951a2a1c1c68a888e73077414681c88e5b06a40d38b108e4b0e04196466388ae198a391c45707a117ee00085fa8e2b030c25c83c900ce1ce438a80cd0e451ab600a80170e5a0cbc02b865f0b9a036a338c355065917562ea867a8cb706a40d38b110f9a27fc1a383410cb32ccc2cac34f16610ff61a08345078a0ff2293c341068a0ff6223836e861f06a40d38b110ce20e2c59d87ab039207343d183fd166a0e34599830f068911e61e4836e861f06a459d81fb167211e40d38b110f9a27fc1c5830f0a4e12fc22384d5068213f45998b3106fe1e02293c40303522ce40fd8b3b034e2c443e6838b061e149c356866906722ccc1a0858717de13f22c3c3c709a9149e0fd84790352135c28684fd06fe1f1223cc38b0d8200040d486570cb2159433a84d70a1a13f41bf8b3516820e341bd845d08ae2ccc57d8b3706820d140648421078a111c23c832087fb06a40d38b110f9a07243d181cd03f61eac59c89ff0aee161c1658585058e1d4c59e81b70cae196c00385630aca16545588b31003e13641fb810b0212155c2938ad1167e03340828429083e0ff439247cd801e076c16147cb8f0600723d1c1a9034e2c440ee8b3903b61e8c4ff47c5865a2cc23d3c10b15610b0e0d982c3036919c60d481a7162207240d481a7162207ec3d58b39011627fc0e686710f470d5459846718f4606a40d38b1103f61eac59c808b13fe1f041b58b330f4e19c43df8585058e1d4c59e81b70cae001c2b185651562007c26c810b0212155c5688b3f0f8710b408247bf800206a43df47a7835207ec5dd87530f4e2cc23e0c1fb000206a43308665177619d43a987bf89fa0dfc1bc8b348ea706a42c28b3d0ea62ac23d7c1cd0eca2ac23d1c1a9034e2c443d587a303951eae0ee81c88f4706a40fd81a71622022c4ff830f16722cc41aa87a28f4f00040d484fd06fe17ec59a47a38bb213541e3873c8f3b0ef41d247878936129a3c1c5cb0cbd1e061a7832c8ecf0d4c3b2c10b003d1c6622b87188ec71744074475f87260df238cc37d093b1a1c1e943a3802a1c620c9c2eb093a0e8c1d28193077e03fc1a1475396621d1e1fb832e8e67077427446b183522cf4558838b03fe15543a3850d0a121ccc3584747800206a427e837f166a0de433887338ab214941fb8b308d8306a44bf46b7834a068c00781db00651abe1988bdb07a119be15381408bb30f0411584d48ba31744335405f80be00742b185d88c5b11741be4621864e2efa271c1a7049e138a2efc0c708520f8214bc2970bbd17fe229829902350cf60e784d9067a06fa2e2c453022d1326216834488f311e423e83e2804b00943604321804a1322157c02506410ab61568305055d0f5e1eb88108b6b04843df45a9807e16ea2d3c5d7047516960e681b48b470c8c2de45418bee039229ec7c3100a047c440453b8f0e1f6c09387d88a3702d401a44c58022058a116c1a7045913060e781bc80f70c9c350867517921a2403d837689770c9c5ec407b871601ec1a243f5809e0fd2259c32303750fc6216826a87af225408f87ca87ab177404243a9801a0fc21cac45907a10d26024837c863b171428d42198752086218cc3eb065d0c4e3b38050861b2f245e28b9e84b30dfc03941c1834e186c0e0421d882209620d7c3250b79063e2b487fe82ff0e3c1ca8c0e82b3094c2a040ed801e076c01c408b801e0c7203dc40307a501462c5853c8053070c0d9402582b226841868025068e00a41a1805107aa131425983a501160244076800b01e200d403d405180520c341ea84c509660e940488051001603b60ac800f1342009403dc98906aa23c2028c30d02fe00a403d81c301da0d240038025068e0d0c1ea84c509660e942d385a3098212ec18c83130a9a06bc21782e517fa091c0db81fd135e00a41ea84c509660e940498159031e01443b1821c80f703b41a4815900f626821eac66f00490c760ed81b2861b05644c78025804a05644d041af8b4e169426084bb0a5e0f5c1fe4159983205fa03dc07b135d009601284cd0052169c2d184c5097612cc18e8313061a153410981c3054e26bc03d846117720e7c0ac81af134d0d2e3af823a867b17043574025804a26ba0e8c3270b6903ce0e686b680f701ec079417f80520c74186821281e703cc0bf834a80f716a42d385a500f605fc2b4889b113e1344412407b8b4a0cf403d84d1105e15ac40f407b8b4e1694469856b1125014602887470b46050c05685ff12d900961ea84cd005207fc2d1831d061a)) (q (ReplayFast.packedGroup 6 0x9f43eb87e90a5a0a5a2bec4c3062e067c37e86f70b1e14e4254851d0a52188a2a2c4b5061615142454273833e068416782d50fda03ee2a380ac81f30a0410f8015060603ec09d85fa814f067c0d0811f0a8e02b40d2875107760acc2618317032a029c26782730b2a2044266851d13ae15f437986f50d7e1a5c2c680f88a8f12d418585470915188e2be88108c2b005c1dc860b822217ee0a680b281f7005410f80fb0221178e0d2819f0e9a088c3fc45d3833e06843fd81210f79143e0cf81a10a1d16e60cf81a103461dac09087708b6b01940a6810c8b331f2408f880e8b2b047c23a88108b0f067c0d081a30eea047c3b7431d8b3e0a14221831d0ab515a60cf81a10ade15ac1eb4517833e06842b4850f8b6a1ff2284c4ff0e61140e192834d0c950a4e149852d09a514060228002834f069c00144e7808e139a27fc343077e0d12273c32707262efa24fc49f0915135e1f683d088fb10941a2444b86522f62187c44b061d11c60ee84e6889706940d0803d03fa00440354445800e01b21f8c317033e0c2c0d1810107e2040a21ac31106160a9a218c09b12510f660d2819f012d0f161a380348783032433740ef833e068c06380ee8747157c298430f921e010c4c940fb87fe03ea06fc0df129d0be62dc823c85130d541a688f480670a3c0194275864616ea12bc01103fa06da104c04f03020f640628067828211ec03341f586c60d020f6c97904aa254a07cc223077603e20e9c435095e10c207fc289044e070c0f640c188b60f42042c44b088a0d0a02fc5530a9a106c269405b895a12e41d2402b83f607dc157402983ea07e4157400183522cc40d480ff0022288c02d87bf03520044511802b14e6003c4ff80a115621cb4014805f038e07fc000832d0cae158c2ee801b010a042c1c58ad1068a301c20185f1166d016e0d480ff001e27fc02f805b018103fe396805f038e1b3c17c402b8e5a017c0e3805b03520834598802b07162cd417c8011001e288c4ff83810bf603061a3835504ad02f65ed832e80571cb4014834500be071c10681c905d2016c17c80050022003c01585270186139404b87390a9203fc136402b8352003c4ff872d00520d1402f81c900562ac40028341088e016c1e4835b012e0e8c59c80ff15a2042c38884d10e361524376405f83522cd4598872d0f46076c4ff81d903ae073400080bd018207bc0fe81fb14462fb41c0805f041e17ec04f81cb07160bac04d40c1817a06a459a8b310e5a00a43d18b3b03ba2ce40ed81cd0182288c1c085fb065a0e2c32b83410a4e159425883c509ae13fc28187450e6e083c25340c1817a06a459a8b310e5a00a43d181db03ba012c060837f070a17ec1c58526818300440db823f0e5a1e8c0d481db13fe073402d84fd00de01cc163809f0296120400e8ab117fa174c2f585890c162b4205ec1a9166a2cc439687a31676076c0eb805b14e60e4c2fd837f0702288c00881fd036e13f416380bd061e030205ec01100e23004385405b8e5a00a402d81d703ba02a62c386a709a9016e3968029038e08ac36081a9167608244ff82cd05f200445118ab1166202a428b81fb018606c411f82c7058a091459e83f703a602f435687070e1a1c14380835f0802016c23e870883a707ec39683470cb61ac439940a983521cb401481c704560b3417c8ab10022288c26686c1041227fc0e482e9034e2fb413a873903c20a1c14584e915a206c41a3810b0e2a1c4438986ff0e3613dc27c80a90e3a1c5c0e984710bc6215c31142f98e5a071c0e482e903520b0c38181b4859b08ac2ec85870681082600787810b0e13541e5803680531cb41048029059a083c16b42cd84121cb400781db0f9a1e9c0e442098e5a00a4360820903ba1a94107820d059a139c272873908a20abc1b383c503f606c416384fc859b1cb410486a503fe06a44ff82cd16762ccc2868b35071a0be41b54209835227fc166820916762ccc59a838d026a1cf2104c38b03522cec4ff872d1666082428683c1059a0dac33282b90a1207fc352861509a90b360d48658841306a44ff8b3304120d1c1a987a304af139c59c4209871606a4599836b0cc21f042e78b310cfa08243d780110f9d082639688bb03522cec4ff802900ee1cb40d38b39026a1cfc3a0850f09a21cbc00f8595050a0b3410787350a0208243a1863305da0bcc2cc873b0e52037c12b47af83522ccc1c58b310cfa0dac33085370e5a00a436085550f5e2ce426c81cd036607f43e7ca230f7f0e0459a47af83ba1a9439c81b3041e089415747a7835216540d981b503ee1c0e1438bec8b2b1cb40d481d703b22fb21e1c5cf0039051620783ce817b0fdc19780d9010f173432f4033850e0722014c1a914e62ccc3968b3b072e00a40198087061e051404580bc861f0f241e1873c810f1cb436081a9068e021c59c81dd0f0204dc273408783520c3a019c72d0d8206a40198b39010e0c3e1a68b30810f1cb4008809f035229cc59d839706d619842e781fd011606cc4ff81cd003900ce00881dd0f0206cc09b81f509ce0f24060402983521cb401489ff011607f40194029806606a45998703005206a42ca402983fe06a45398b3b072e00041b586610cca173c5f586750572021c284850d03fa004439680290e5a07241878167002206a40e6801f02121efc3d787a715a1) (q (ReplayFast.packedGroup 6 0x2bc1eb859500c61bc437986f707fe171c07a811102da043c0a683af02b602aa07ac143005e047c0cf81a50ea2161c05380cf00ca0bdc14f80af0b2a0f5c03186f50bf6200c37986bf05a21f8c16787ed002600543eb80ff099a137c283864a815f050c0178587023e029c067806504e61664221819f03420b443f182cf0fda06943a882b3096a065426380f50c960eec07c853b09f6201402c8473029e1b0c09d86810d2e02bc1c1839100ee04320a7c1a5033e1d441dd831b0616145426887d70233070c10940f98776015c0f8862f17ee04ec35d80b30a2a004c00a84cd01fe1f5a07ac19f034a1d440d084f509ee20140388059121d033e0d2819f028600bc08f8751034216842ce864b102213d427b880500e2016447140a7834a067c0a1802f023e1d440d0821b044614ec277864a80cb067c0a1802f023e0acc2c3819503420c4425e80650946129421c843d0886110440588090b32200c2a2858d015a10cc2be85690a5210fa032c19f028600bc08f85870342019413b828504fa1fb42cc87e90a8e02b406783d70b2a15a403186f50dd61be407a84891016152431180a70c9503d60d2819f028600bc08f8751032a1a5c1dd858f0c9614e431140cf862212f4295843e80cb06940cf8143005e047c3a882b30b0e130c0ca81a1098e142c3ef83030d7e30d42fd880300ca03e406781190876165423981510a7a044427a80130c960dbc26680f48233050c017811f033e1f5c40184c706360464288864b09be135208cc077033e050c017811f096a131c1cc810d874a201a067c195005e0acc3ef806508661bdc28585c7034a067c0a1811f0ea212d40d0830b02a602bc250805700b214ec29e84fb07ae15fc253816e80cb06940cf8143005e047c3a882b303420ed41dd853d0c9613e429d805703e500be0a181a5033e06540d084c70636068c3fb877d0eba053c032802f019e16642cf84430c1602b4170810d023222420a9c50b0876171c0aa80ae8233046426684d48233167c2f3855d112a1b7c27b8433043620f2067c02f00ca053c0d2875d03461df40a184c3062e065416c80cf11ca134c26680f51122178426d881f0076005447f40cf82860b640178065029e06943ae81a30efa067c3fb81950342182c056859b019e2244111810d0866129421e86f7111216042948894819f067c0d081430c161854056402f80ca053c0d2875d03461df40cf87f7028606540d0830104ee0a1413e85b50b3221642a380ad091a00bc295852d07ae222423a843d019e160408c86f500ae016434b883d0a7a0eec27c8890805f068c3be82850b320a0440f82ff09860c5c18884bd0bc2224421f802f07ad019618884bd0a3a019421f889480cb01940a9859880cb14740d2875d00ca20f410d802f112216740a781a30efa050c2618317032a134c16c85e109b6207c43c82810bf60c0a0a9c51d098612f428f84011111019628e81a50eba130c18b806507ae054c10f8223103e22442f085990a4206ac42c4153834a1d7403283d7005e224427c888100b207f4487402f88ea16740a781a50eba068c3be819f0fee050c2618317032a068401783bb0b32134c16c84cd0a0e1b0c36286bf027610cc32c8277103e16d414b854710f202b4220848d0a4501960a781a50eba068c3be84f709f62244440805908e60194307815d02a6033442c4153862e0c441234065834a1d741dd8223096a131c2e385b30d7e01941c1851100ee0e4c1d28882829f050c17d82fd0576054c15b814f057e20f442c889509ee22440b581a50eba0eec0d1877d098602cc617813b087a110c36188890b321454266829282d720f442c81a50eba068c0b5877c81eb088c1dd80f48a0b0eec282850688d70ed402c85130b2e0e0a16ac19f02860ad406881210b7214a43fa80cf08d503460a182b50b7214740cf81a10c1602b416a85290a561ed43d480d108d7252c22e893e85ab067c0d0878b05c2121c0d2874b0b72130c18b81a30a1e145c23585790dd61bcc37c86bf0b1e14e426784cd0a0e1eec26e84db0c661e7a15ac51d0286130c18b81a5033e06840d18127025a1d243b4860b015a15bc24282d50cb61e6c15a857b0dd61bcc37c86bf0b1e14e426784cd0a0e1e5c26e84db0c661e1232dc19f034606843b485290a561e443c480d11295192e0cf81a10f8e047c4064623833e06840a184b50616122c05684c3062e133c2c381a50346137426d803b0c96188c00a80190ec1192e0cf81a10f42047c3eb46158c2a192a32cc015050202cc0a984328c97130c18b84cf034a1d740d1877d09ba136c40f863380760054311c9051206162c47e4615898e0c6c2af84d48c1712d418584a68b33050c2cc889287af050c0cf81a107ad16660cf81a10b3116d60a1819f034221843f581210f5915b60cf81a3000e040a2b5c38b0c4112762c58542831f07ac0d941738abe13920b8c49d06f505be0b7856d0ad6204a0b7c18f0fed050e0cf81a10286257a0b6c83b1866182a0b5c0150356207a086c16b0776088c21d830302a2055409d8c3500ca05a4086416b844605aa017c22308860a1415f802f02d705cc0b8816d060604ec61a85b4805f0afc23a83bb0446110c142843b095605bc0b58c3300ca053401742d9833e1fdc0d082e105b202b42a388608bf730d409d84410c291636261819f0502) (ReplayFast.packedGroup 6 0xcbc43a8293881e0ce2037c06b00de11fc5fe4285870e0c82140c4910dcd09f60248a6084ef197434585f5065d09ce0038363007105be1a6816e817b05141a780bc84472f541e740bb870a02ec037421f8cd60ce20efc309062a077c1db421b85e215320f9c2e3055d07c60e58629038d07561b0834280b712e402d852683872e7c07180d8834f12b42578400831b12540c6419594ce29ac1c68a6482ef105c1af834282df0d3c4f6416d88b20dea0a9c34702a60d0a0b5c4cb0376197425d833106e617e20aec35f083a0d0a0acc0490005055e084801e82ab1bec1974153880604820a8c3630685053e33d837a828703fc0dd413b88ae112a097c463002504b6150845b069504a60d4830c824f06a40ac4121865217ca08fc3230b590466023860c822f066c18e411183521402076c1db01d904361918bc081ff0c940d340fb801a146a00ac443002903e6024862c81eb113414940d185e6127a067c6b70f01033614c85c481671aa420686408163115420183e4815f0d5419740ad801600d406280ab852a045a03ec245036101a61cb820705b901961f7844a80c7105419c405784ce072a01dc01103fa06ca017ca99154a0e3454e40178926129a00ac2850ab5004e0a1802f0026049c096812f033e068438f8064802700ec2cf802f028606940cf8195034216e4221828500ae1474031812108da1d3430580ad090a004c00b83b90162005434b82fd04361bd42c0853b09ee143a009c02f033e06840a1805700c6048430580ad090a06943a6846d0a3a00ec2dc84430b3e0654009837f076a0164235869708ba1bd448f857900e213c42874013805e050c0318121033e068430580ad090a11b401d85b9050a110c2cf87f1002613b400ac19f034a1d340ca87f90bc60eec0574013833e1fbc0d2874d0886167c26184c7002600543ea807d06dd018e0178143033e0684031878a80af0684017814300ae0484031c7210256019202bc03b028600bc2dc8285098606940cf81a1097a1d343c580b30faa00543058063076a0eec3f887f909f214ec15d805700d202aa059c19f034a1d340a181a10166178c10d853b09f21fc41da860b00c502ce017819f03421e2c23681a50e9a00ec0a185b9050a110c2cf81950c1602b424280b10fde01f40598063076a0eec1d787f10ff21fcc27c84f50bb214ec28787dd057615fc16f86d880c7050c017819f034202b405984850f1611b401d85b90886167c0ca8311097a1a5c37a806281670c4425e843f0a2d01f60cf81a50e9a065426684df00f902c600b83b9015f05b4255407d8a0a1fe2031c063087e143a01dc02f0286130c18b81a5033e06540d081a30076048423681270e9a1dc43fd80af01620a5c26985e10fde133403e87f90bc611042d085070d8617ec34b8277090a03ec2da40b1815e00bc0a1803b0242067c09387fb098e0c6c05885e309ba1352058c51d0076050c01781270242067c3fd82d50a1e0afc23685810de61afc37586f90342182c0568517090a02bc0d2874d09860c5c05882f70b1e14e426784cd09ba01f428a87f88163147401d8143005e049c090819f0ff60b5428782bf08da160437b81a10c1602b42cd80af032a10cc05882db0b6902c62cd819f032a0c6c185843305be04643ee40af805e050c01d8121033e049c3fd81a30ee206943a6846d03421f5400a80af0a3a182c16a80ad0a1e145c15f85810de20ffc0ab87f50a5a1f9c066894a815f050c017803b024e068c0cf81210ee206943a68015043e1fec26183170342134c03e80af0166015c02c853b09e61fc2057c19f034a1d3426181a30ee2005425e85e507fe055c055c4010fe901f61dd83b90ff2136c3f7403b805e050c2618317034a068406780d1015e134c05580f90b721d2c01d807d07760ee43dd84db0f6101f60d281a10e961e7c00a821f01fe02c201dc1a503421d2c3cf8015043e0a040cf878b062e130c26984cd00ee05a403e87b3007603d43dd403b896a069426381a309b600ec1d388eb085a0d0a07fc1a503421d2c3cf8015043e067c3c58487062e130c26984cd032a12f40d1813b18661b0c28a87bb09b600ec3d888e1088212ac23384010f6903e618b84c3005e034426984cd028606940cf81a1034604b43a487690f0a0a0410f801501f21e5c26d803b0f1a23f40bb81a1034a067c3a483b903461da422084b5098e04ec2ed80b106ae01dc1998397074e1e3a07cc19f034606840a1802f025a1da40d28749002a087c14080f58a0e1b144e381d48157050c01780cf062e130c06884d3099a02ac14b80f50d8206940cf8195034216e43a587210f161eec3d8812b090e16841dd85070882005c36185db0d2e0d64234846717b903d618b84c3005e034426984cd02861b040d2819f032a06840d1812f025a1d2438f87690f2e1e342d083bb0a0e110400b86c30d7e176c1ac80030cbe03d429184690d1d03d60178143033e06842428483015a15143c940cf833e06842e9812d0f3102be01784c3062e034425440ab805e130c18b81a101561ef406885e0815700bc0a184c3062e067c0d0812d0f320ad42f040a786360c2c10a40658d8216f2017c1a1005e1ee40a1819f0f2a1b0409487270b76068401787270d82132a017c1430d8206940cf802f0b0e047c3a8872b014e033c03282f7053e0b4413985990886))))) (q (q (q (ReplayFast.packedGroup 6 0x6a60d482f8846f07ac00781b482f3184c341416b8b821ad2090c40d0241054e191816a824305e41e786850d1a2e8c2eb82230d7103f632182a281f703ec09084cd02422b8c0008153081e0d7c07e4153824212a206bc19901ad048607d80fd07da04840a94223847e08dc23a40d78336035a0bcc40d04462f2a0a9c00102760e62090c0fd07da04840bc80fd02a60fb4090c40f02410b6e12786b282a703f42428152855306d40db81d90051070e131820f0395054e1f68153000e2c545a9845709ae1a0c5dd808b131a280c23f80af16ad03960cb819b01c90486000812082f3054c59941258116280a08bc3ed048218040e18617081618ec31a85c30cba156406d80d9065e149423983b1022d03f607d82db08c600041ba8ab681f70aa45a084cf000e0c8c07d8b23158603f41a7808b142103ee15484cf00022d0419184cb02f22a145e486890b12050c17b8a3515860fb407e84d7068e0d3c0928a1101f6035a267c2a90953054c5ae42a98552116c00084a9156112b612b8a328553116c15082a900020c8c225846b17910bfe19182fe8553116c00082a908b62afc254c3ed089511ae1f3843f978a0c7c11d843f0ae5119e0f5803a88c7054c55a43d7881e115c1c68be282a70f340a943b58b1615c21b9c047007e28da1b0c52b09f90d260218a1e8607126423742cf8abe0ed2155c4590d1a19ec34d834884e7115c26b415380da100455840f1859e15d2036c27300da03c415581b90952054c1428a2b00862d7a139c0f116320aac06e806d07ae09cc15580f10352118a155c30301e201b40d4832316e20e145b982ab16bd0c0e078846a85ef0c8c17b427381e209cc06e836106050a1612b803b047308fc0e6823882a706a4191800702a616da139c0f1074d08761f68ab682a72f1433684e281e303c4242828482a3042c07440f182a6087455740cd819a05440f580f104e508760a9806d050a087406e83d7157508761428007011601b455b81a90b460c8c265865d158227d41aa821d06e60cb21ffc68b0efd0f5e00386dc850b054c14242d783ba06ca142c1a906460b6c265868b156e17a422c8049095901b61eb83ff03520c8c003828507ae0ffc03681a9000e06e416b8463800e022c1918b6b140e0d5426584670b7e07343b243d782a601b61ff80dd06c201b2142c463163101b6036830282db07f405583a881971164329816c80f706a4142406d87ae0ffc06e80cb01ba06a41918ac313ea24e455b84cb08ae19e4345807b07a60e042018a19068a01b41c58a3d008e0df2036c41d03aa02ac03643d795860ffc0d48323000e0f5c2318aae87af06a41918007156e24e422b847f15760d5426583d70d3a1a2c0e6853707a613642018555076912ee11f8256825b0fb409644ad880615ac1a243ff895a0314264838b07fe2c0c5b981a909762d7a266c0c516190ffe25684c9071603140d4832307fe132c33c8aad158603e455b44ad95b20d8425642a987d6112a097c2a9025d12ee024845d0c4112e632e80ae895b06a41ff82da8953093c1298b2e894301140b484a10b6d12961e9856f0a85128e1f384a2826701140b481330b6d0ede1db854a8947155429944a18bee03aa24fcbc9075a1272045c6b7011512360238a6e83870fb40e144898abe14ca036c41d000e00240ea806c890f157c2a541c38482070a066c1eb06c6033413942d79632266423f40cd819a13a2045c7cd05ae076c04581c9036a08941748033055d121600080070646118a241c1b50586091a23fc6a503ba06d43a981b288eb16940df4025806600921dac54f0a960ed41a2446d8352118e30d846288cf001c0da81b30392071c1eb803305d2119a235cb03018a2b62234c04714f5119e4d8802488c7093c09480f3037d113602485a28883032458043d7836a0f5c0e4443f8aee08fc29a42ab88ba0a84155443d8002140221ccb6b018e2b6a1c2cadd018e2db217cc24f0c790a1612782f8823f0d5408f415f848204a2055c385050901b605a80ab00da0d740af443382160362215c04916690e761aa876487370e741cd8320883b10ac1ce834488370e04198415f82be0c82056c0ad006d000e0008002880300041ffc3230776132a099c5930265070e2f883310cbe17342eb81c283ab106c0ea43d7849208fc09443bb87da09da0a9c3ed03520c8c0a980fc87730a845ae43b78a9e0ed61768786875f0d4c08581cf003d06be00081ae82db01240b6428d851a134a1bac40f064a132c334868b053e0f4c1ba85bc874f2aac0638ab887332b5c0628b0085b70b6c555439195be031c5b7438395a6031c5a34361823a032a07ec1a907da03f21afc3ed0241043e08780c9018e2b22087cb0f018a2bda00ac0151872043a091c12304750c0e1818aac86b319ec3704357864a1bba07dc10901f50c761f583f715710c360648af88607032455c43018b8616c20a2c3eb02890bfe020800285fb0a4c5f0814485f717b431a42f7808216ea041c5dd01050b8e31d823a85c30fe41ee42df8aaa13620bcc32502f10b7605a806a85b7031455642d9839a1b5a16ac10901b10b4613381c8859f175c37442bf869e1d1a14bc34f07da0a5a055c0b5000e02aa15dc34f06d502ae07d80ab006d0ade1a78154856b0fb455a42b382160d540578783003d0a7e207833a85330fac1f68abe852f) (ReplayFast.packedGroup 6 0x1b4c1974435871a19541af44318a4a156427a440b89220e921f8c04907df010451442d3808614420bec2d302f90f6e21080c7014a125408141d188ae0742009c2e9002503be19280ef0d510f6612a841501d10da61b484f6879711441df828a878b060408043c181de0daa1d0c32709e22eac0a1837106d50e26193850e863b0c741c48b6e87372cc45a882a115f90c7618e8b4707de2aca1c4c29916990dee2488344831f040c083844f031d0d8e0c0810282bb301c052842702ba124414084ff08be0a2a19dc24f1742187407543318c6e1a1431242cb89020b2c5fe428187c20a041f24321801a01640f580cd188200de1b180368637115c2854317808e0e3c38c4025837a18e419d401380260092188c013081507ce00981f2861f004c26742a980260aa20b6c01302d902ae00980aa8617004c23f42af80260e6a014c013005100ae009802a8517004c190421780260aba0b8c45702e107b602781870dc90696191833103472eec27a41a1801a085a0cfc103031f0a2c08d409b85d2026a0a7c45706f504ce08584f90b12035202cc00f031d004e25e84c700260e2426f804d00b2067c0d08435028101660d281a1000e0162097c45d026503860f6837a814f0c8c0014035882201a2009c12f06220c2c1538013096a067c0d084bd006a137c0a083cb121e053c009830f08aa26144c98381014d00d6222890f06220c2c153897f00260f6c0648035062e067c0d0831106360c2c0d189ad1276257c150814d0ed61e2c07087b686db01742b384fa80b301645fc4035806a253a19ecba309e109c61938043051109a60208288843f173c2804165981206fa034c32900d103be5d584f080d3084c1e94035825e03bc4c684c7098604bc077821f06ca059401a8069061e031c0cf81a304d2040a0b2c12f0ada100c077821f061e0c94007806902c9087e09780ef04e2087c00284dd06360c2c10a86a484ff0a243184271825e031c18b819f0616068c0818101085209ac02c82d684d3100c1928164843f04bc0638317033e0c2c0d1856d020210a4135421380061a320bdc323051218ea0b2c003043d053e19183271375029e001814e80ff0e0428a405986360c2c25a84c7014e0e7c0bd821500b21adc26186a506da1354253806900fe24b4498851b02c905ee0d2819f012e013c26f40a780b2029c0978425068a12d426383a504261a94048817a84270164053812f084a1adc2618508814f029c26f804f02f507b633a810c814f016418b830b014e07b413681ca83db029c02c86a50d6e24a4477899f03da2634077812e83db130c25a84c706660d4c1d0836d00fd05862ab833c81bf0eb427b406982c2261202cc05901be09a400481ed00d225ca0f6c03d04d20c6c1858213096a131c1cf819f0346264c4d2898d129e0e3c0f687770fc2038413f4069833e068c08081030492100c4d28069131909a60d2819f096a131c1cf831b0616084c218417b89be05ec097417f86d6000c335405981be12d418b81a503420c44263831b0616068c1cf821307b207f44c989a512ea2634494890f0a36081c3d2875701420164477817f001e0f1206fc0df134904be25a8311097a0c2c15384610025037e26f80df025e013c494417b833e0684188830b078104be18d830b042606940cf80951251037e25a84c700ee0e9406f84c9062e0c4425e830b04d2129c15385530026109423040df825e13bc06f412f81de0fc425a8311097a0c2c062812e81bf0c2c25a848b03da131c03b83a50636084c18b819f034609c40bd87770fc2037c42141ed862e0c4418d830b0a3d05ee18b830b04e206940cf839302f627240f688448a3f081c4ba4445834a068400484448a370e341c9892a8a2f0e3c1b544df896a12f423284de8a2b0c8c1fb8510800300042d4433780020cda0a9c00102a50bfe00082fe893f000424f42f780020bda0a1c0010285144e00085a289670004259413b800204ea226c0010899047e000811e86eb00041ba44a1800212821afc00106bd0d5e00083568a2300045ee431580020c520acc00102b1140e000850280cb0004032450f800216f208cc0010231139e00084e688970004225450b8002188210cc00104310c4e000831283a300040e84075800201d2086c0010219141e000863e8a0b00042d74501800216aa27dc001178113e600085b6837700040dd44f780022f2227ac0010d3913ce00086a08997000426544f180021a7a0adc00102b509fe000827e84eb000413a4133800204ca276c0010bf901fe0d2819f00fd00d60d281a30069137e21a8012851300042dd4161851223e41a789c280ff01fc0b0875501021d3a0b0c1a5033e058226ec4b5034a067c263839f012d136e07d8b12885f0d0c1a08497085d134607d8ab2899f12a40e582ef055d13362e883388953072411381ca818708c406143cb809a119205fc3cb017d12161fd83e283e70a1c0f944758cfe073c30c839c85230a4408041d383a610bc223834088e70f2c26a40bf846a02fa231cb9f0c6e2eac031440b85d208ac15743cf83ba13bc0d843b18296050219bc353066d0e66021838106f50aa600882a886eb0c9c0dd435f864e132a18ac3250b75056619381588177003405d40ed862a03b213ec04704f90be600686468547011453e4239836e08e40d94285849e0a12030c061006d)) (q (ReplayFast.packedGroup 6 0x2eac2fb8330820b10a42ef810507ce0b52280c39d0b9e14022c2c0fb1691008e01181d28b032d542bfc06d168d0d6e210835a8897010c50e40238302008a10ec21d0895152e2a582928afb011c5a2457b81f62cc22aec03f145112d6023803f1471106e1f6841a84430e342ae40258442009430f84030cf20f9422a84b48af3100c36d86bc8aeb0e041f682d287870f0c280457383fe0262211c041008a285a1e8c0fb16850d661ac83d085c3105c17041a78846069c1ee457186a610d22b7c04304fd119623282ba8adb0e3c19b456b84a604a22b4c253054901a602380690a15127618d84cb07161a2c24e834480eb0e0403a44e788ae139a2aec15506d60f9c33283e30cea19322adcbab05751566023835c86b70a2c1ad83968aa70e3418d42cf884a0b3a13bc277099512de01e835c85bf092416f4465975613c21fcc4b7095e11941fc4175840e05d22a5c7590ec910b62af84c9085a0eda259c04709650d6634484f881ff03fc1ac43c1977613d2191c3230781087e191821e81cf0c8c07340df8646037a19ec323067904ce191813289030c8c24042d386460b4a1b4c32306d1070619181c084ff0c8c13f4269864609a2000c323000106a619181a8893f0c8c24f407b864601ea236c32308d9128619184a082bf0c8c0af443d864610f2088c3230221138e19184e2824f0c8c093421986460862189c3230625141e19185068a0b0c8c28245018646140227dc32309f513e619184f883770c8c0dd44f7864613da27ac32309e913ce19184f289970c8c26544f1864613c2001c323000513b619184ec82b70c8c0ad42a586460a92221c32317a100562218014803f16fc00f4519839e08b226cc3ed02a51276201877e88ef0d341d0c3a106ad114e021831485130c8c14443978a960d0a190c42708ed055e08281cd02ad0846208821109390b6619181c7039207fc12482190c06127a0fac40d0c1104e60e681c7039207fc1248138804b0e5c1038024817f04142a781090aaa036407984d881130c8c128827f051208fc30f82d9036900de00781eb03ea0c843488037011202fa1d1c3a303d2085c28c8172886710b43e1850908a6153a116c3230459068e19181a3057d04a6191812888630c8c21843d982160f62043c087086511de06384770149152e2a2834087bf0f9c22a83de80d3180c03443df884e031c1ef4393869a05fa017c02f07262e641c78b9687270e5c1c98b948a8f09441278af2854f0c241534175864605d2033c0670291151620b82ae88df126c2374543892e0a2a287c0fb14010d76191850e864f0d7414540a78092029a191c32706462d12146c54b051a154a0cfc427018e067a173c2e7094d14f622a843e8a770a8411d45379632081c53d452f818e2f920cfc19f020d14b65798aed0aae2bc21dcc58b01e108a659983b915fd084636885c902a1008e051804f0422025c11480228a572ab4558823b05422b0a0bcc17907a10f4e1e98bdf02a114a61858b6a865b0c8c0d1832c897b12f410b452583ae076410b42a983ae076428f82a88a47003c0d944e997420e2c27443c7864e0f1a290c40305bd05fe023838f02fd146e201864889d307fc10844b188060a0a075c40f01d51266023838f069e146a22cc3ed08b21aba06fc55701be14fa1fcc3f908320f72198c33101d1039e0b480450216039a07bc0f70229087e10f801e852b297c0248a7081ef0a5407b42ab85560a842d3447388b201921c4c049071105660ac82aa878f011c14440178abe121c2a782ed002d07a61d181e903ca085a1b3ca1f14460a8451a43258abe05cc27483c706cd047e0218381023d05fe192817e83db12c40f6412f864e04ba1b1c0c506c5022e007808a8037006c4c54143864a050a223c54f093215321d1c2450b0a0e8a166c2cd038d0bbe0858ab282030bbc1748100886f111c1e4828a802b093c1288014846b08d423940fd81fa10da28fc245042d035e32880d68a370c8c0bf451584c6097410b40f181e21b22288c323069e0e340bf44ef86a6195406b44df80da002a23ac24f08e9111614a811484db105408583530ec6018a117c26d042e08bc0b94337864a0cda1dfc0630cd2035a1b6c6cd03610be64ed819d80860e220cdc5850a5d020e21680830bbd06660198216832f0efc1e4809682bb0d3422286488107021428480c702b9006e0cd808311da06744c1834f003616fc06bc3250995020e04180d7132e065c064895d009226420cbc0831322010c023890d176e249a041c4df032e020c4934197833223b44c1836d069a26741a38197121a07ac17c436d86da2eac1b584df93220e344d1436d864a14120ccc983064a066c0ce834f09bd065e4c18325033206741b6899081070c940ce81970105137e10f801a89bb04142ff854e81af035c4c142df85be153a259c38f0635035e49b80d70b9a12ca073c50517ea039a06bc3ed01ad0db61c0836c89ab1d6415d44cf839206d40e380130365131e0e184a9042d130e10787c487830d341e0446384a6118a25ec1e5036512d6023875e8107020c2824495800e1246212848b87ca11de1f0834509fe124423b8085051507ce16081f28653001c18542db8c3e18ec16d421388b20f44024832904250bee5cf82fb086512062ab875b09e111fe1c08c0e889f094433f416186aa09440b044458806) (q (ReplayFast.packedGroup 6 0x1d4588400d801a2b740068ae101be0034072803705ca2b6c56b83750b82113c00789f681cb003403a8aca81bf00340a58ac6801b01d40068b4b163a2dfc5ba80df16fa0584505800f08d9037e58e824f023a2d8c0938138801b00dc06f82e500ea00345908b4f16f2003c5608475141d003603a80df001a039412980f1006e0b940078139034d03c65a48b51033e2d32072c25301e1037e03a80df16422c2c0958b8481bf003403a825301e2037c5b4848d1601037e12980e50712162c58280df161103c60788b2281fb057c56040e584a6110c11684f709e204a413d85f717460ac4072864f040a080c1c4896101f905ee0af8aae8133078c291400d80ea003401b83310192013c0938098827313c41ae8ba3008604e433f84c5145904e626289da813300dc24583970806105c2108545086e0dbc0cb809902ce07fc19d8b2108be2c8a093c33101920862006c075024e2c5c5b08b451602151c0dd822d05fe073c514800d1409049e03a812702722c2c2268b4e8273094c1c48b0515f214644fd412b849e0a92093c07506ba01241698af9001b00342364075824e01d459d412780ea04ac5a58b7f15ba094c0938b7d02be2af2095c07515ba01d408ecb07170212345bf407580ea0474570813915c5047603a811d006e2b1c5708ae315a62b6c02780c915ae13dc1af84f1075a19742b281ef15be0cc42458545072e100c20b817b0a4e0d1c23c8313032e0cbc04c8555030a0f9c106819b033214ca03ac12b00ea2d0459f813983ba0b6203ac12b00ea03245a08b3916622cfc59a84f706be0b6427883ad0b7e07342b281ef167a0cc4245817b13fe0e74558412b80ea04ac09784c503ba1eac124813904162d9c5c18a3300fe2b02105c1c105b2132c51a804304e904e65a28b4d144a2acc120856e825f03241ad8036825701d401b82e5001e1314095803705ca003c262825305c2094c27b81bb09e2132c0948127075a172c2b2820b00ba04bc09c827114590b865a28a2500860fe2093c253025208fc265865d006e0324198848b072e100c1a3812709460cba095c12b169d04e62c581ef02722afc1ce8a0c825f04bc0218a34843305ec2454075823a2bec08e8b0b1602094c57e8569025208fc12b836705a601d20bdc421082e00dc1938396823b04740a5cad715a22b8457182a10b1611741b4411d823a2e145a78b67167e012422e817702f6052a0bbc39905fe19ea08ec11d02ee081e215835c82ef12342268b68825f2da403a8a34823b04741cd8b5116620ee45a2412b96ce283c5bc811f146503c658d8b21033e2c7a068c2a10b161b2406880f10c7604ac13a40d184a6162c3f580d110c9033618384a6810700fc50f4037806e12b202ecab704822d9201bc17700ba0334097803716d22b5c5b18083180e081c10c8b6682ef01740bb80cd825e0334247412f80ba04bc1908ad6825f01740978177966a093c0bb41c18376175c5b28617156d069e5b08b3516ca0584502417783822d8a097c12f00ba2c5c02e81a716cd04be02e812f084e2c5c0458176825f0174170812f16522b345938b2516562cb42c5825301bd04be29c805d011605dc201812f15de2bd4296831282ef05dc1a2412f80ba04bc58084c508162e3c5c68b911726155c18942e180ba0b845948acd164a2cb42c5825309e213dc2b4849f02521b2c18f82a1080608fc29f8b010aaa03241da853085c3017404582e108062b5c0978b01098a102c1b9835c8817094c265835d0b9200fc0748a1b02162772097c045025e144c5c342e1868a142427f840b05c112b602e8a7884330e2c10c44a18476126e5e284f6891f017458b448d854215a2242c04514f1056e303815a82ef13fc0bb8508854b0a8415240f3845a03cc09440f984a208e202ec05d0ab2294407c80c7007a121400540f9891a156407c8a74891b156402e8a50890b004414a405d80ba15641ae8a73050a0a521e0c3c1065d11fe27181cd036a08fc0d443f9800e003c2458ab31402100c28343df8216087a1dac57707ca11541da437b8972132a15cc04303510a560218047142d064e0238a74825f094c250405d825e01740d3819283bf126c1d241a78922032421284ff0686022c0d383f906dd069e21284ff08fa0e9420581a6832704bc2ac819303be29ca0f7c4f30572155c2c58313027215e20efc08b06422a0c4f18a5114ea094c08f81290976285a0cfc58b01bd064e2ac805d14f905de25783a4829712b4519823f002208ec0b182a1161504be2ac8a6e81f3132c33c865d084e0d0c603834707160cbc1ef837c80bb0174066c03701990176588803700ba03360bb87ab061612540668c070326067a066c7ab03ba071c17481df04290176589805d019a010c0238a15149e17ac14a40cd800619ec02e80cd16462b2c57c8c07071603e2066ca6f1596301c2f5838b08fe288202ec05d162500de066803680bb123402e8b2314de04bc57c405d819200dc242805c806f003c01b800a80bb032400184f909f619ec5e2856714de27f459082530d9209fc14d823f04ae28840508381073213b402e845503de052c0db8005028d01fe021807e8693123c1bd42d380920d2213cc38105a5005613c801486b70cc4245841706b512160648490877311741dc412f854204ba198c0c90661117e129849e8663117c24242d58cce) (ReplayFast.packedGroup 6 0x13645b54001800a003c265816d03420b94000416d899606740b681e30003050c000419d968601d40a1416d800a06ec2eb800f08da05b40ce81eb046e0b0c11f823b0536082410881a8833b132c32e866908da07cc0a180f3008606741248b610a360a0a0f9cb55156a106c5a941a9809e2fea0d3c23f0941068610182e503c506762258ad680eb01d45a2418781362d120c1c24f030d00160028a25000a0d740218b4482db286451584d9145101ee2148016800b001403d8a27146a28640068a2b07da04ec514407b800a01ec0b5c00d033a2d4a03dc00500f60d72078cb55156a2d741398b5280f7010c5a98b5f08022ada002c00500f60be44ee407b833a2812002c00500f6080c1ae407b8192053200bc01707c9001600280fb000e2d7c5158b37140e010c288807b070900160028a0714562d7c021851116d903065d58ba309d20aea002c0050406000c34680c1155a113455b400582d60fb400280fd13b500160b583ed000a05b40788279140903c628e834f017a0dec32280b3080603c4001865f06560e0456b8b6116ce157c243854f05da097c1d140f183c6010c56b80f1034d05ae50c8ac301c22ada002c23f000a05ac101800305121a3431d852b01830fb426b80c11602115c586416b94562dcc59b816b16050016002814880cf0d341114005847e05b41228243000a019c0c18a2b16be0ae456c418389362e7c1278aab143a15d456b416d863a05b40a981a1078100160518209054e0012033cab1166e27fc14b8ad0800b085c002818300ce07cc224416d9572281c0d18b6e80f7010c22981a9043a01ea07ac4290bbe03d42a8414983c60d720a0c2f5029205042c8816c84470d3c50442218bd60aac57e40e18702010c22b80e0843b187c11140a1940229d40508a24807f289401f8a74843300a40d9421181f62b62000ca27000229da022c0450511082e01584bc840f11b456a40c1872a03045b44205896629f2101c3f105a62c020f1c2950aba29e20eacae30bd62c320e0c00d085d011602281c0830303140c040df81be2c5a041c00d09bd0116022808283a70124242406d801a01b2082c0c7020907460068b4282bb197c335815c834f2d940d38b668383108c53040b1871e02c203cc01d00f20daa0d3c48916c106861a78a04833f1064192405586aa16fc32e801d00aa19c20c0c1810281066e1a68462816f02dc0374199811e2ada0b8c381008605c20cbcb4508ae2d420c7c10b0a8213e20c5c4d916a1035e1a980d6830f103c1e9417b899a0542028c40d00a105de1228534824f031c093411d818e0472054c2cd046602a2098c45d07321754098416d88f611820b5c2a104d20b8a0b0c34d044102c602381190162142a099c1330a9d028601f80a082af0d340a5414d869e052e2788bab06721b541e0413987ce11541f1413388061912097c26702ae0b42095c2490961049e21483e4823b099c21484dc814302841ea85048227093c149840f05a9040e1f683c081fb0d3c1e040cd8716027c2b940a584a60842047c0431431009e02189da8043008459a8021004e003401bcb3101f62cda013c0210062003c005803d1662009c0d08a23070207445a04027804200dc57d402180420034013806d16890086010800d00da009e00784b7001500860528027001e03340108075011e03f4264838b06362d4207ec47f15a5023e5a88457169e023c346867b0c0a1dfa066c3b3050a2b4a052c03715f9009e066808b004e0292016c4570059009e006806d0342009c06f8a2116460e040e840a5811600dc57c409b80ea0d72049c04f001a0fd41a28097030e074a01bc09b012600dc5b4845b0439026e01b8b44812700dc0068b5e8123002400780b503fa095c1d4806b070e2ffa01bc159006d023e2eb816a806f11340104031801a2cda016c3810d5d009e0068b1880432d1c006c0fd006e003421380c70922009c01080a507c20a04373833f03160f6c2978113005a026c13540218302013c05183630506044c010826b05d20252013c00d084e0d0c1a280c7006e00c40058819004e071c0498102806300342138343068a031c01b808f0122040c01881c681fb00340638427006e02941f083490dce03c60c0818e819b022c589400d806e0034212841d08fa12541a183b701e2114406640f1806e00342128343083a11f41db83cb08a2125417280f116020b3c2c183fb0a1214d4045816d047e2cd458b8ad707de06a2066c0fd019903c600684250686125423e80f1076e0b3c07ec56109c2120a078c00d084a0d0c23e80f1076e114428440f1801a00dc24a82e508fa0e2c212841d03aa0abc1db80cd07f60f740b6845505a6142a066c28d019a134a072cb67008628ca06fc043144103460a6813280eb010c512400d801a2cd41ae842b00862bec2628a22801b01d4570807501a200341278b6701be04bc07e8b8281bf2e145858b4f08ba05dc1428a3280eb0344128800d00ea09bc06f812f038204bc1ae8043098a28c40af8a1881bf094406f82ad01e22d8c5b48b010b160392078c251045a0d740e6803b05a5034603a8b2100ea2b2c129800d00ea09bc068817b163d0396150886481bf0c0c237834481a32c74591812f15f20ab40688b12801b0034568800d01ca037c01b82e516722cfc12a822d039e003c4ff40e5801a081c57d40df801a)))) (q (q (ReplayFast.packedGroup 6 0x1e400881fd004a03e400d8073050a2bca039c079007601840f5801500de00940fe801b0022157c142823915d62ba44fc824907da0d3c099406180de009402e8079002200940fe806f003608e4124806116c22d145af834d01f60fb4322832f0806195c32f85650b9a02fa037c079002207f401280f900362d9c00a807300fe01ba039c079002207f401280f900362d9c012807903fa095c008806f0852049c0638239049203d4083849305e6129a037c079004a006c030c28515ad017600d807900222d7c5b3812107da2d12025c2e90435009600d8b34803b004434c802903e606dc0f2851e8037007400d84cb078e29da00ec01b16ba01e40088015003a1a6405e801b004a095c122820b047e012c5aa8b4308ae0fb407d80f106961a0c14d82290bda06141d880da804b00441118206803b006c03c804b017a004400a801d00e602d412b81fd017609140378099030a025c1cf84af06ca02b200ec04b002a06e400e82570076091412186a30612089c118862b016d00761428ad4803702f403c801d00c2009400d8467012201ec02e8477040901760088457002a2d2453a898703260e3c18b866306fa1024202803b03fa0f9c1f486730cee073411c8bab174610fc126824b0a2e06f414e8351040210ea012c01d00f2119c1e68061017a01e4008805d050a00ec0e6847716ea29f421c802480bb29d41e6805d016102465bd8a8507262d42030c079003a119c03c801d012202f4030818b16e50186008807b0286012403084f701e604ec344824907da1dfc56984b115f901ee5a3847716d5007605e807900f6007404f80a301562a1424c8b50815702ac2598a7507da02e2055c46906b9028e03c80bd00f6007404f801101460d3c05583ed0226191420180b915c607f411c824904260a0c58640b9869e115c391817906b21a141b8855a8157012c00880150d320a1412b81fd15b2091407c823904162dc412481890abe153422382f1013a025405c839e81472d4403d8079017a007404f8011168e115c0a1804915fa060c0518ad2813f027c00880151422281c22b8a01089a0fb407d84d713f604843418a0f050a095c01d81e90bda27dc11f826501b204241e2401d80f6007404f810501fd027e50889e30966281a00ec07b013e00740b6834f0741007603c80bd013e012c00880c11692007402480a315f900762828ba30039027e0658a0080f702f403c8011002a033404f80ab02320d3c0bf812b018e07f407c807b150504ae008816304fa04aa08cc119018e02c44f140ab813e00541118119002204ac0248285158e07f4064833101f208e457082490abe005c223841901560a2c05c8c008257144423f8adc8233004423689f6813f046411180c7013d0466008801514022b4c127847f05b601242e48afd07b205440648b4f0806005a066c0bd00f2033411180ff019604161a7817f074229f207fc19314022d242b68a74819b004406080cb069e0e841428ada8197032c50440c194022d2456983af0b7e0b6a05ecb3300f203342338b3101fe2d044ff8b37089a0fb425980bd15f61c8c5398ad10d0a2eac060812b0c1103fe598807901fe2b4411180c714e600ec0e68025167503fe4ff834f0076073459d8765071a1352066cb3108ee2ce2048c01105ca0242065c067074101e60008b33000201e203fc0c700f501e659a80011662288c021838101fe2cea00ec5050ac60d4c0e783370982033400e407383ce1a52038c3530cd216fc03c406b808e0d62030c40f07fe0b6a02ec46d0705005603f825700760a3c12382c7058a01ac5b28b45166a017455b83f7166a004400a8061043a2d4a00ac3f709ea057c21883c1034617b41a6801501b101ae035831d00e22acc0a98ab880e301fc008806b04ae00ec0fe8155050a0a3c12382c505820b1c065831d020a01860fe8011034a0f041bf834709fa01c4039823500c204da082c07f00d6095c01d8155050a0a3c12382c505822d1c5698b4d00ca06a422a804d018a051a065c31d009601cc1bf81a5168e2b4c065818115f901ae0aa807f079a01ac01d8285039a0e9c3498a3d02ea2af2035c07f007607340358155001a0f340828a8116b2011c1c781190a16138c201845507220f92082c07f04ae00ec1478247058a07f4035815500220a140dd810507ee000c0d2803d04b1041600683cd16860e0c04fc0b114e901ae03f804b02aa004412b803b03fa07341478247058a08640358073013e0dfc082800d169a2d64506834f02ca0f0c12780490459041612b823f03fa0044142823901f209240dd84cb0b9a19743638b4f020a2b4a0aacab1167a2cc41fb815502a62cda0aacb3d15622cc41fb807f001a2ccc11b8a73071e055415b834d13fe119c59c4237801a2ccc59e8ab1166201fc008804b04ae00ec0fe81cd051e091c162821900d627fc04f82bf069e1f2a119c42b15f508b658480a315bd088e0638692843b01b45da421980960b72048c091176d01fe0008a2315622cf459a807f16610846515838116bd08262008b4483e7004410c41a9969a2acc2398afc834312bc146419d88ae1c8c343837680c300440f5806100b102de0258011005202dc10b4131951e2a641bd89e68133085c014809880030004002c021000900060008203028600045a18ab5144e2d4c57f822902622d720b6cb491576) (ReplayFast.packedGroup 6 0x7e0068b33001a2ad40e880c9001a00dc06e8007003e08fc1208b1516b20c2c0da84eb16ae07345018135088a042c1aa82b307ce034c29a82cb0ed9007e0068037162a007c2b58b5a803f0034003830b16ae032457f803701ba022c09280f7026a042c01d802f06aa289c1fb877916b200cc012805100b601140b487728027018403c80070616020c0458b4716aa281c5b58013036e06d40e681d906ba132c038805514f628ac0e18028802701e45aa808b168e001c185806716d62cdc503823f002606cc0e680370a0604a426580e3003d020e03c8b55010600dc04384eb047e2d1c5b8819b166d021e5b88083006e105428180d71425020e003852880f315fc59b40138356072400981c680db11a40288a2a80932c5c02481ae806f000403680c700f200dc58c40798002136c01bc06d018e00dc03c80fb00da03140638b0300f2022c04180fb00da031c003830b00ce0f040dd84cb063a0bdc0888a2b00f629ea041c07901f601b4063858080f7130c012407980da03141ae8afd00922d12036cad300da01ec07d844115d501b603d80fb00da001c00080790616043c00bc4cb002e0a2203dc1bb014e2b5a03ccac501922b3a037c001159501b656980fb0012001c036808315a901b6573800d15c9018e2b184f080bf0d3c1ae80b307da023a011c00d012607b41a083450792008a02dc30505d60c3a02bc73909c901460e1802480770104068403188ae194c0a7402f810e02ba010c0df06b9001628486e30381000e018808b0006004453a8a7713c629fc53c81e30a21000e0028021150200c4045800303ba29d453b89e314fe29e4017851080630034002401b80b6149c1d284af0a861422002ca7b147a29d42008a7700da29ec0108a810c4e0144031808b00be078c01d802502de03ec018826314fe0fb417e801b00ae0014080406383ba0e8c13181c880bf022c02f405180a20d7202fca7900be27cc5548511152d017e2a98a7e80a30ccc045802f039a07740f1825703a608fc0488a7f057a01e456d8aa7153a0f5c54f403b83262a42017c03b03c5008628e802f03b613ac3e6803b004100be4f1805f0112026402884cb0cd20dac031807b066600bc0a4803b039a025a031c05f01120264265866906d60ce4201809f0112132c334805f00c613c42b28333005e1c3c541806f04ae00ec11f81cd05be04a204fca5514b215c452d408983ba00ec0a440518116017c04f801103fa0b5c265865d09ee0eb4344808900a2279454885711525027e02f8089013e00fc0d7409f80be13dc2658689075a1974028ca7b028a0c641a3816f069e1ccc0ee89df13e61554168805113e1022655089ef152a0fac07e405f80be01b6008814880bf29dc28e830b00be13dc27883ad0aca29f453f8a8303de2a1202fc30b0152022c02f825d04c60224292802b00da0b1c27e83fd077a1e740ef84970341017e0e481d90952072c10a82f100bd025e2408a828113071c174821503ee0db203cc089154627c4525807914b9022604b89eb148a2a2c0448a56812f103428189e514a60d4c2318079147d01fe208807e80df078c18a4003808a03240068097007a01bc0018a7680df003403789e6800714145d58003001a02641b5802f02ba29d204bcc1f008b003453b800d008a001c0008a6f0616025c09a80c70c4e0454539809f124624945368a63147629344f08a690d560d5c281837b0646042c201840708260f9c1f983ab09ee0f742558455031a04f421f817d0ee5027e006800114de011406380070616025c313811514e604d41568a85054228f44f18a510132042c3bd40319482291c0188a4281330d3c1a98a92812f00040458a6e8123298c534819506450226129826c80e71054129817a808b29cc530800114de01cc18587ab0022092454282a1047a011431d4073800229bc006807315360a8427b8bc50a7608fc275813107ce14f41f1407380e602240a68a928113055c53a407380e62a5c0ab8aa680e7000453782a100e6069c275407393ca27b40b7807302720f0203fc2530bdd01ee045811c80f30d4c2a54073869a13dc23583c080df27b44f289e902c227ba026c04d183901b60da81b703f61492035c1cd099d007612d801c80c3000426d8b1880bb0a1c148405980022c52025c001162500960088627055207ca010c0ed048d0076130802a80372b6c1a6843515ad005e191837106ad00560cf8016800b046c2ff841f0a9d00060028ab7002a00040258021000a006c0088ab3043a0a14555842d003900860258021000207f4008800500362acc142806d01f208e4012824908662aaa025c005000207f4025805915662af455a838d08ca27d2025c00515662af455a838d06462aea018c34d064610d41c78a48804b0014560401d8022012c0448ac08003000400dcab1000b006c002800d04122d7a002c00504ae08fc008801b004a00741428031043a0fb4109804b06b2115c0ea404b808e09f415e8a5080632d441108ad2803b00ec0e681b90022003400e8b47043a14145d181bd0a6e2db2012c0050022006c0188b3101f60fb45da8b4114e6115c035401d801a11a410e8b46800b001400dc01b16a60094037805d00e601e400d8061002a0074037802504ae08fc2af82650096153422382e705e601ec5808b4516d204b45af407b84ca0134062814080e7)) (q (ReplayFast.packedGroup 6 0x28bc0528a1c8027077400984e500560d840d8401783ba000411580168033000c004800d0f561a94174824903ba00440078001000a002c1158007002f00745028b6916c6029456b40078002001422c8006801707742388013068e00ac19581b10cbe08fc308400783fe0004286822b042a001c1698043004628d41c5819c800f00040188b81161a001c09f40098002001414c802f0002001414c8011001e00141e08513069e009c5024003800200140088003157628b41f68005034a0e045b04003801e004400280010996000c081806707760092001c005099619744fa8a1906aa1c9455b4001800600140008b19166e00245b78017140e2ae418e800b06f62daa005c00b0f55005e001800101162c62004c00300022c640458008802b09840f086a5009200ac03e400986ba000c0008b1900122d7c021846900f628aa004c003000a281c59b8ad9001200941a78ab900e62dc41ae8b5f0006000458c800d16d6001408f806c8013000c55c800300022c6456c8005140e0024008801900720c2c00b8b6b00d61402004c003140e2b640018a2b00022c640028b5f002a047c0218b6b021a13e43d586750bee09241bc860302a100160018b4700022c4c0458a0100120094002835300022c4c27a84f101de173c5d58b4f06720a4c201802915a500265a2809b02b200e457e40059692012c00d8b31000a2894008830a800b001456980cf1402014c5598253082201d4283400583ba07840e38005009207ec00181dd038e0784024830b0022289455987ab049206c403e823f05820b1418e8b9f001218ec1808afc800b1eac12481dd038e0ba41858011007e085413f82250009006e00181dd169e0b44569800d169a2cc406787ab04922acc18e801a805f09dc012cb4300062d5415a800316aa2d4c09d8b5c8037090408b82fb140100360ee82d102e6072412e8263079e091411783110019005e0e9827d160100560018210801b06b416b400b8492057a001c003008d001611f81b08007001400b80330016000c006808b14022d141c784ef1691002e002801b030d001600b8033000a002c00a802f00ce0092005c35d007a002c00881e2805f003c017800a803b007403e804080672cd45988001162200cc1c68b3a8067119419189ff019e2ce2017c00f03b606cc16181b5003a0714024808d0075007e25b800a802b00143d5824903ba007401981b0801b00143d5826104920c2c00881dd0d4a01dc10a8225036208fc0f1827e800b00bc0028011061600bc02380050036000c006817f168a00dc5b0400d805e011c04580050036000c033857d035d00160268075003e010c023820303c600140078ab7140a0d3c0228a05005e011c006803716c2077400a81a316c90116023820303c600140078a05156e011403980e4803f289400f8a2d006e011a00fca25005e011c067801f13b501360d7804782d60d740068a2716a6006c0238a76809308341078216805f005c0068058802f0004010804913fa005c537802f162d008600080208093000400f8b12808b2b5c037808b15a601144fb834f08ca0d741b8832c808b003456a404184b6098410b4005800a064201dc00500b900e6002804c806f00140ab4015800a0052017c005016100a6002812e804b00140a5401f800a053200dc0050d2500660028bb4802f00145db400b800a002a009c1d900ad00260278180800f0e2c01140058002004c26d8017004a004c00f80190036001c0e58249079a00ec01b80dd03e2022c00284bf05d6002404a80c30066095a00dc01900260f34045803701ba007c0128005097e006a003c007047e00dc009808b003e005c07d8a01169e0bbc03f4007807607fc0038525041e095c00f8013079a0064045802501f600dc06e8005097e149c1c580a0800f004c00381b703f203ec0c3401f800e007c0db81fb003e004c07d8019005200ec0ec84c714ea2d4412b8b45096a127200fc029003e004c01d81d901f609142638a7516962d442738b448053007c01d81d70a2a091400381b7003e006401d81d70116009428a82c902ee14c404285490a11007e00f8029002603ec0328b4c8053004c07d81968033004c1e8802f003200a2017c08b002600dc2658669052600e41a9802e8073143c009402f804a1614009402989b6004a012c0130652000426d401f89a2004a00cc017006e093c19e8ba1037e132c0e681ff006e004c2078017049e03ec00380090cd2172419c829f01d603a41a3838b02ce02040848019013a00e44f240178af6004e0008013003e0094014802f002e0114003830b006e022c02a8a0916f200ec0e6804100920f7a020c05b000e0c2c0208a2d00a22ddc0d18b4880b700ec0e680370216001c1858a7d0546039c0b4821f066a056c0c740558116001c1858037141201cc024c067169101160228049069a022c5004049809200ec0e680550116132c0dd8a0d04d2276c21e805113c501560af84f104922eac2b285210671012601b83bf0116283a022c045047e0122022c037000e06d40e68044809300dc08581af037617342eb812301a901160318766802f00a40038013003e0c2c0648017160900ee00384ce802f2c0400b8afc806708fc094402f957a004c00f8029005e022c4fa8571156d00be003830b157500a6009801f00920c32012c013003e06bc00980c90465) (q (ReplayFast.packedGroup 3 0x82000c003001200343d582490022003c00380250016004c5b38005069e00040fa840d0166199c1f68bc50d120eb45618ab1094a08f2009ca0500170004002800b13b62844507840d02e1002e000800500be2e140708a32800f000c004800d0f5607740088001000a001c1f68ac315822adc0cc845700d200d451e80151555001e0088001000a002c0038b41144600b459a400b8002001450c8ac3156e06641c08030800f000c004800d00262d9c0018009001a00440098a330f561a941748249001e00141c080070015004e00480030f561a9417481dd0022003c000800500320dfc009822b002e00741c089db146a) (ReplayFast.packedGroup 0 0xf80010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20215 : (runProg 6 (evenMask 217) (s20215,get4 s20215 0) p20215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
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
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h82 h85 h89 h98 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s20215 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5269,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1154,(R (R (R Z6819 u21 21) u85 85) u98 98),Z1154,Z1154⟩,(R (R Z2188 u74 74) u98 98),Z3436⟩,⟨⟨Z320,Z5720,Z320,Z320⟩,⟨(R u32 Z1430 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2390 112),Z3677⟩,⟨⟨(R Z559 u67 67),Z6020,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1638 32),(R (R (R Z7426 u21 21) u85 85) u101 101),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2796,Z3977⟩,⟨⟨Z761,(R (R (R Z6452 u21 21) u85 85) u89 89),Z761,Z761⟩,⟨Z1931,(R (R (R (R Z7684 u21 21) u85 85) u119 119) u125 125),Z1931,Z1931⟩,(R Z3184 u54 54),Z5053⟩⟩,⟨⟨⟨Z178,Z5369,Z178,Z178⟩,⟨(R u32 Z1219 32),(R (R Z6959 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2226,Z3506⟩,⟨⟨Z354,Z5751,Z354,Z354⟩,⟨Z1485,(R Z7154 u119 119),Z1485,Z1485⟩,(R u48 Z2456 48),Z3769⟩,⟨⟨Z622,(R Z6104 u74 74),Z622,Z622⟩,⟨(R u96 Z1658 96),(R (R Z7576 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2959,Z4147⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6472 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R Z2025 u101 101),(R u48 (R u32 Z3284 32) 48),Z5083⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5508,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1317,(R (R Z7043 u74 74) u98 98),Z1317,Z1317⟩,(R u48 Z2260 48),Z3575⟩,⟨⟨Z404,Z5837,Z404,Z404⟩,⟨(R u96 Z1546 96),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2482 112),Z3830⟩,⟨⟨Z665,(R Z6208 u74 74),Z665,Z665⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R (R Z7642 u21 21) u85 85) u89 89) u125 125),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z3023 u51 51) u57 57),Z4577⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6572 u101 101),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u112 Z2064 112),Z3328,Z5147⟩⟩,⟨⟨⟨Z276,Z5658,Z276,Z276⟩,⟨Z1403,(R (R Z7070 u21 21) u85 85),Z1403,Z1403⟩,(R (R Z2342 u101 101) u125 125),Z3642⟩,⟨⟨Z519,Z5875,Z519,Z519⟩,⟨(R u32 Z1582 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2674,Z3866⟩,⟨⟨(R Z720 u74 74),(R (R Z6303 u21 21) u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1853,(R (R (R Z7661 u21 21) u85 85) u101 101),Z1853,Z1853⟩,Z3087,Z4863⟩,⟨⟨Z1024,Z6733,Z1024,Z1024⟩,(R (R Z2133 u97 97) u121 121),Z3392,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5293,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1169 u21 21),(R (R Z6823 u21 21) u85 85),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2200,Z3449⟩,⟨⟨Z330,Z5733,Z330,Z330⟩,⟨(R u96 Z1444 96),(R (R Z7120 u89 89) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2407 48),Z3703⟩,⟨⟨Z565,Z6040,Z565,Z565⟩,⟨(R u96 Z1645 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2810 u51 51) u53 53),Z4013⟩,⟨⟨Z767,(R (R (R Z6456 u21 21) u85 85) u98 98),Z767,Z767⟩,⟨(R (R Z1972 u98 98) u101 101),(R (R Z7697 u89 89) u101 101),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,(R Z3207 u125 125),Z5060⟩⟩,⟨⟨⟨Z183,Z5381,Z183,Z183⟩,⟨(R u96 Z1235 96),(R (R (R Z6974 u21 21) u85 85) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2231,Z3515⟩,⟨⟨Z365,Z5767,Z365,Z365⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R Z7169 u119 119) u125 125),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u48 Z2465 48),Z3793⟩,⟨⟨Z632,(R (R Z6122 u21 21) u85 85),Z632,Z632⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7608 u101 101) u119 119),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2984,Z4213⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6484 u21 21) u85 85),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z2029 u101 101) u119 119),(R u112 (R u96 Z3310 96) 112),Z5116⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5543,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1360,(R (R Z7049 u74 74) u119 119),Z1360,Z1360⟩,(R u112 Z2275 112),Z3615⟩,⟨⟨(R u65 Z450 65),Z5856,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1560 96),Z7301,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2487 112),Z3847⟩,⟨⟨Z670,(R Z6228 u74 74),Z670,Z670⟩,⟨Z1819,(R (R (R Z7646 u21 21) u85 85) u98 98),Z1819,Z1819⟩,Z3035,Z4751⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6622 u101 101),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2074 112),Z3337,Z5184⟩⟩,⟨⟨⟨Z289,Z5679,Z289,Z289⟩,⟨(R Z1407 u89 89),Z7076,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2350 48),Z3649⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5964 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R (R Z7354 u98 98) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2678 u114 114) u115 115),Z3872⟩,⟨⟨Z735,Z6328,Z735,Z735⟩,⟨(R Z1867 u98 98),(R (R (R (R Z7666 u21 21) u85 85) u101 101) u125 125),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z3108,Z4904⟩,⟨⟨(R u82 Z1030 82),(R Z6740 u101 101),(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2143,Z3397,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5305,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1195 u85 85),(R (R (R Z6828 u21 21) u85 85) u125 125),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2205,Z3456⟩,⟨⟨Z342,Z5743,Z342,Z342⟩,⟨(R u96 Z1451 96),(R (R Z7129 u98 98) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2429 112),Z3759⟩,⟨⟨Z591,(R (R Z6056 u21 21) u85 85),Z591,Z591⟩,⟨(R u96 Z1650 96),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2864 u54 54),Z4057⟩,⟨⟨Z774,(R (R (R Z6461 u21 21) u85 85) u101 101),Z774,Z774⟩,⟨Z1992,(R (R Z7709 u89 89) u101 101),Z1992,Z1992⟩,Z3256,Z5066⟩⟩,⟨⟨⟨Z187,Z5411,Z187,Z187⟩,⟨(R u96 Z1244 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2239,Z3536⟩,⟨⟨Z378,Z5784,Z378,Z378⟩,⟨(R u32 Z1520 32),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2474 112),Z3818⟩,⟨⟨(R Z643 u9 9),(R Z6154 u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R (R Z2994 u114 114) u121 121),Z4297⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z6506 u89 89),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,(R u48 Z2041 48),Z3320,Z5138⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5580,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1375,(R (R Z7056 u21 21) u85 85),Z1375,Z1375⟩,(R u112 Z2285 112),Z3619⟩,⟨⟨Z475,Z5865,Z475,Z475⟩,⟨(R u32 Z1574 32),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2646,Z3856⟩,⟨⟨Z678,(R (R Z6248 u21 21) u85 85),Z678,Z678⟩,⟨Z1824,(R (R (R (R Z7651 u21 21) u85 85) u98 98) u125 125),Z1824,Z1824⟩,(R Z3050 u115 115),Z4779⟩,⟨⟨Z1008,Z6664,Z1008,Z1008⟩,(R (R Z2108 u9 9) u57 57),Z3352,Z5191⟩⟩,⟨⟨⟨Z297,Z5701,Z297,Z297⟩,⟨Z1411,(R Z7099 u101 101),Z1411,Z1411⟩,(R u48 Z2362 48),Z3661⟩,⟨⟨Z542,(R (R Z5984 u21 21) u85 85),Z542,Z542⟩,⟨(R u96 Z1607 96),(R Z7374 u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 (R u117 Z2769 117) 118),Z3876⟩,⟨⟨Z739,(R Z6348 u125 125),Z739,Z739⟩,⟨Z1875,(R (R Z7671 u21 21) u85 85),Z1875,Z1875⟩,(R (R Z3126 u53 53) u57 57),Z4926⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z6746,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,Z2153,Z3418,Z5259⟩⟩⟩,⟨⟨⟨⟨Z161,Z5362,Z161,Z161⟩,⟨(R u32 Z1209 32),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2218,Z3498⟩,⟨⟨(R Z349 u67 67),Z5747,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1458 96),Z7139,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2433 112),Z3763⟩,⟨⟨Z616,(R Z6088 u119 119),Z616,Z616⟩,⟨(R u96 Z1654 96),(R (R Z7571 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 Z2879 118),Z4105⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6466 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1997,(R (R Z7804 u101 101) u119 119),Z1997,Z1997⟩,Z3264,Z5070⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5417,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z6993 u98 98) u101 101),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u48 Z2249 48),Z3559⟩,⟨⟨Z383,Z5813,Z383,Z383⟩,⟨(R u32 Z1532 32),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2478 112),Z3824⟩,⟨⟨Z651,(R (R (R Z6186 u21 21) u74 74) u85 85),Z651,Z651⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z7637 u21 21) u85 85) u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2999,Z4429⟩,⟨⟨Z936,(R Z6536 u98 98),Z936,Z936⟩,(R u48 Z2048 48),Z3324,Z5143⟩⟩,⟨⟨⟨Z262,Z5603,Z262,Z262⟩,⟨Z1385,Z7062,Z1385,Z1385⟩,Z2313,Z3635⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5869,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2652 u50 50) u51 51),Z3861⟩,⟨⟨Z694,Z6284,Z694,Z694⟩,⟨Z1844,(R (R Z7657 u21 21) u85 85),Z1844,Z1844⟩,Z3075,Z4822⟩,⟨⟨(R u82 Z1017 82),(R Z6712 u125 125),(R u82 Z1017 82),(R u82 Z1017 82)⟩,Z2116,Z3373,Z5211⟩⟩,⟨⟨⟨Z304,Z5712,Z304,Z304⟩,⟨(R u32 Z1420 32),(R (R (R Z7110 u21 21) u85 85) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2376 112),Z3668⟩,⟨⟨Z550,Z6006,Z550,Z550⟩,⟨(R u32 Z1629 32),(R (R Z7411 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u118 Z2776 118),Z3880⟩,⟨⟨Z746,(R Z6418 u101 101),Z746,Z746⟩,⟨(R Z1894 u53 53),(R (R Z7676 u21 21) u85 85),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z3179 u54 54),Z4981⟩,⟨⟨(R u82 Z1138 82),(R Z6771 u101 101),(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2165,Z3428,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5272,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1155,(R (R Z6820 u21 21) u85 85),Z1155,Z1155⟩,Z2189,Z3437⟩,⟨⟨(R Z322 u3 3),Z5727,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1431 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2402 48),Z3697⟩,⟨⟨(R Z560 u67 67),Z6022,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),(R (R Z7427 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2797,Z3985⟩,⟨⟨Z762,(R (R (R Z6453 u21 21) u85 85) u98 98),Z762,Z762⟩,⟨(R Z1948 u54 54),(R (R Z7685 u21 21) u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 Z3201 118),Z5056⟩⟩,⟨⟨⟨Z180,Z5370,Z180,Z180⟩,⟨(R u32 Z1221 32),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2227,Z3509⟩,⟨⟨Z356,Z5752,Z356,Z356⟩,⟨(R Z1490 u21 21),Z7156,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u48 Z2457 48),Z3771⟩,⟨⟨Z626,Z6109,Z626,Z626⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7577 u21 21) u85 85) u125 125),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2962,Z4149⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2026 u101 101) u119 119),(R u112 (R u96 Z3300 96) 112),Z5087⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5524,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1348 82),(R (R Z7045 u74 74) u101 101),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u48 Z2261 48),Z3589⟩,⟨⟨Z405,Z5849,Z405,Z405⟩,⟨(R u96 Z1556 96),(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2483 112),Z3831⟩,⟨⟨Z667,(R Z6212 u74 74),Z667,Z667⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z7643 u21 21) u85 85) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z3025 u51 51) u57 57),Z4585⟩,⟨⟨Z967,Z6578,Z967,Z967⟩,(R u112 Z2065 112),Z3331,Z5160⟩⟩,⟨⟨⟨Z277,Z5661,Z277,Z277⟩,⟨Z1404,(R Z7072 u98 98),Z1404,Z1404⟩,(R Z2344 u125 125),Z3644⟩,⟨⟨Z522,Z5879,Z522,Z522⟩,⟨(R u96 Z1599 96),(R (R (R Z7342 u21 21) u85 85) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2675 u114 114) u115 115),Z3868⟩,⟨⟨Z721,(R (R Z6304 u21 21) u85 85),Z721,Z721⟩,⟨Z1854,(R (R (R (R Z7663 u21 21) u85 85) u101 101) u119 119),Z1854,Z1854⟩,Z3101,Z4900⟩,⟨⟨(R u82 Z1027 82),(R (R Z6736 u21 21) u85 85),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R (R Z2134 u97 97) u121 121),Z3393,Z5230⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5298,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1173,(R (R (R Z6825 u21 21) u85 85) u119 119),Z1173,Z1173⟩,Z2202,Z3451⟩,⟨⟨Z336,Z5738,Z336,Z336⟩,⟨(R u96 Z1445 96),(R Z7121 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2408 48),Z3704⟩,⟨⟨Z567,Z6052,Z567,Z567⟩,⟨(R u96 Z1646 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2813 u51 51) u53 53),Z4017⟩,⟨⟨Z768,(R (R Z6457 u21 21) u85 85),Z768,Z768⟩,⟨Z1977,(R (R Z7701 u89 89) u119 119),Z1977,Z1977⟩,Z3222,Z5062⟩⟩,⟨⟨⟨Z184,Z5389,Z184,Z184⟩,⟨(R u96 Z1236 96),(R (R Z6975 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2232,Z3528⟩,⟨⟨Z374,Z5771,Z374,Z374⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u48 Z2471 48),Z3794⟩,⟨⟨Z633,Z6134,Z633,Z633⟩,⟨(R Z1734 u2 2),(R Z7609 u101 101),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2985,Z4235⟩,⟨⟨(R u82 Z920 82),(R (R Z6488 u21 21) u85 85),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u48 Z2032 48),Z3317,Z5126⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5547,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z7051 u74 74),Z1362,Z1362⟩,(R u112 Z2279 112),Z3616⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5859,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1561 96),(R (R Z7320 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3852⟩,⟨⟨Z671,(R (R Z6230 u74 74) u125 125),Z671,Z671⟩,⟨Z1820,(R (R (R (R Z7648 u21 21) u85 85) u98 98) u119 119),Z1820,Z1820⟩,(R (R Z3046 u115 115) u121 121),Z4757⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6628 u101 101) u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2076 112),Z3339,Z5185⟩⟩,⟨⟨⟨Z294,Z5686,Z294,Z294⟩,⟨(R Z1408 u89 89),(R Z7078 u119 119),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2351 48),Z3651⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5966,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R Z7370 u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2679 u115 115),Z3873⟩,⟨⟨Z736,(R Z6336 u119 119),Z736,Z736⟩,⟨(R Z1868 u98 98),(R (R Z7667 u21 21) u85 85),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z3109,Z4910⟩,⟨⟨(R u82 Z1031 82),Z6741,(R u82 Z1031 82),(R u82 Z1031 82)⟩,Z2144,Z3399,Z5247⟩⟩⟩,⟨⟨⟨⟨Z141,Z5306,Z141,Z141⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6841 u98 98),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,Z2207,Z3460⟩,⟨⟨Z346,Z5744,Z346,Z346⟩,⟨(R u96 Z1452 96),(R Z7131 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2430 112),Z3760⟩,⟨⟨Z599,(R Z6060 u89 89),Z599,Z599⟩,⟨(R u96 Z1651 96),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2865,Z4069⟩,⟨⟨Z775,(R (R (R Z6462 u21 21) u85 85) u101 101),Z775,Z775⟩,⟨Z1993,(R (R (R Z7711 u89 89) u101 101) u125 125),Z1993,Z1993⟩,(R (R Z3258 u119 119) u125 125),Z5067⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5413,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1245 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2240,Z3539⟩,⟨⟨Z379,Z5785,Z379,Z379⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2475 112),Z3820⟩,⟨⟨(R Z644 u9 9),Z6160,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1765,(R (R (R Z7634 u21 21) u85 85) u89 89),Z1765,Z1765⟩,(R (R Z2996 u114 114) u121 121),Z4309⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R Z6520 u89 89) u119 119),(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,(R u48 Z2044 48),Z3321,Z5140⟩⟩,⟨⟨⟨Z247,Z5583,Z247,Z247⟩,⟨Z1376,(R Z7058 u98 98),Z1376,Z1376⟩,(R u112 Z2287 112),Z3620⟩,⟨⟨Z478,Z5866,Z478,Z478⟩,⟨(R u32 Z1575 32),(R (R (R Z7333 u21 21) u85 85) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2647,Z3858⟩,⟨⟨Z679,(R Z6262 u101 101),Z679,Z679⟩,⟨Z1828,(R (R (R Z7652 u21 21) u85 85) u101 101),Z1828,Z1828⟩,(R (R Z3051 u115 115) u121 121),Z4798⟩,⟨⟨(R Z1011 u18 18),(R Z6696 u119 119),(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R (R Z2109 u9 9) u57 57),Z3355,Z5192⟩⟩,⟨⟨⟨Z298,Z5704,Z298,Z298⟩,⟨(R Z1412 u89 89),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u48 Z2363 48),Z3663⟩,⟨⟨Z544,(R Z5992 u98 98),Z544,Z544⟩,⟨(R u96 Z1608 96),(R Z7375 u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 (R u117 Z2770 117) 118),Z3877⟩,⟨⟨Z740,(R (R Z6402 u21 21) u85 85),Z740,Z740⟩,⟨Z1880,(R (R (R Z7672 u21 21) u85 85) u125 125),Z1880,Z1880⟩,(R (R Z3130 u53 53) u57 57),Z4927⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z6747 u125 125),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,Z2154,Z3420,Z5260⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5363,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),(R (R Z6909 u74 74) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2223,Z3500⟩,⟨⟨(R Z351 u67 67),Z5748,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1466,(R Z7144 u125 125),Z1466,Z1466⟩,(R u112 Z2435 112),Z3764⟩,⟨⟨(R Z617 u74 74),Z6092,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1655 96),(R (R Z7572 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2891 u119 119),Z4109⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6468 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2010,(R u48 (R u32 Z3274 32) 48),Z5071⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5453,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z7038 u74 74),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u48 Z2254 48),Z3560⟩,⟨⟨Z392,Z5815,Z392,Z392⟩,⟨(R u32 Z1533 32),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2479 112),Z3827⟩,⟨⟨Z652,(R (R (R Z6188 u21 21) u74 74) u85 85),Z652,Z652⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3009,Z4473⟩,⟨⟨Z941,(R (R Z6538 u98 98) u101 101),Z941,Z941⟩,(R u48 Z2050 48),Z3325,Z5144⟩⟩,⟨⟨⟨Z267,Z5624,Z267,Z267⟩,⟨Z1394,(R Z7064 u119 119),Z1394,Z1394⟩,Z2314,Z3637⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5870,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z7337 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2671,Z3862⟩,⟨⟨Z695,Z6288,Z695,Z695⟩,⟨Z1850,(R (R Z7658 u21 21) u85 85),Z1850,Z1850⟩,Z3077,Z4825⟩,⟨⟨(R u82 Z1018 82),(R (R Z6719 u21 21) u85 85),(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z2122,Z3375,Z5217⟩⟩,⟨⟨⟨Z308,Z5713,Z308,Z308⟩,⟨(R u32 Z1424 32),(R (R Z7111 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2378 112),Z3670⟩,⟨⟨Z551,Z6008,Z551,Z551⟩,⟨(R u32 Z1632 32),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u118 Z2780 118),Z3881⟩,⟨⟨Z747,Z6428,Z747,Z747⟩,⟨(R Z1896 u53 53),(R (R (R Z7677 u21 21) u85 85) u125 125),(R Z1896 u53 53),(R Z1896 u53 53)⟩,(R Z3180 u54 54),Z5002⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),(R (R Z6781 u21 21) u85 85),(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,Z2168,Z3430,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1166,(R (R (R Z6821 u21 21) u85 85) u101 101),Z1166,Z1166⟩,Z2191,Z3439⟩,⟨⟨(R Z323 u3 3),Z5729,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1432 32),(R (R (R Z7117 u21 21) u85 85) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2404 48),Z3699⟩,⟨⟨(R Z562 u67 67),(R Z6026 u125 125),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),(R (R Z7428 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2807,Z3989⟩,⟨⟨Z764,(R (R (R Z6454 u21 21) u85 85) u98 98),Z764,Z764⟩,⟨(R u118 Z1966 118),(R (R (R Z7687 u21 21) u85 85) u125 125),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 Z3202 118),Z5057⟩⟩,⟨⟨⟨Z181,Z5371,Z181,Z181⟩,⟨(R u96 Z1229 96),(R (R (R Z6972 u21 21) u85 85) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2229,Z3512⟩,⟨⟨Z357,Z5764,Z357,Z357⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7159 u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2461 48),Z3773⟩,⟨⟨Z627,Z6111,Z627,Z627⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7580 u89 89) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2970 u50 50) u57 57),Z4161⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2027 u101 101) u119 119),(R u112 (R u96 Z3306 96) 112),Z5107⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5531,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 Z1351 82),(R Z7046 u74 74),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u112 Z2269 112),Z3613⟩,⟨⟨(R u65 Z443 65),Z5852,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1557 96),Z7294,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2484 112),Z3832⟩,⟨⟨Z668,(R (R Z6220 u74 74) u119 119),Z668,Z668⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R (R Z7644 u21 21) u85 85) u98 98) u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3031,Z4617⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6580,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2067 112),Z3333,Z5171⟩⟩,⟨⟨⟨Z284,Z5662,Z284,Z284⟩,⟨Z1405,Z7073,Z1405,Z1405⟩,(R (R Z2345 u101 101) u125 125),Z3645⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5943,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R Z7344 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2676 u114 114) u115 115),Z3869⟩,⟨⟨(R Z723 u74 74),(R Z6320 u101 101),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1865 u98 98),(R (R (R Z7664 u21 21) u85 85) u101 101),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z3103,Z4902⟩,⟨⟨(R u82 Z1028 82),(R Z6738 u98 98),(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R (R Z2135 u97 97) u121 121),Z3394,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5303,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1180,(R (R Z6826 u21 21) u85 85),Z1180,Z1180⟩,Z2203,Z3452⟩,⟨⟨Z340,Z5741,Z340,Z340⟩,⟨(R u96 Z1446 96),(R (R Z7124 u89 89) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2411 48),Z3706⟩,⟨⟨Z588,(R (R Z6053 u21 21) u85 85),Z588,Z588⟩,⟨(R u96 Z1647 96),(R (R (R Z7433 u21 21) u85 85) u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2840,Z4021⟩,⟨⟨Z772,(R (R Z6458 u21 21) u85 85),Z772,Z772⟩,⟨Z1989,(R (R Z7706 u89 89) u101 101),Z1989,Z1989⟩,Z3228,Z5063⟩⟩,⟨⟨⟨Z185,Z5395,Z185,Z185⟩,⟨(R u96 Z1241 96),(R (R Z6976 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2235,Z3531⟩,⟨⟨Z375,Z5781,Z375,Z375⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u112 Z2472 112),Z3799⟩,⟨⟨Z634,(R Z6138 u101 101),Z634,Z634⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z7611 u101 101) u125 125),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z2988,Z4253⟩,⟨⟨(R u82 Z923 82),(R (R (R Z6490 u21 21) u85 85) u125 125),(R u82 Z923 82),(R u82 Z923 82)⟩,(R u48 Z2038 48),Z3318,Z5127⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5550,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z7053,Z1371,Z1371⟩,(R u112 Z2280 112),Z3617⟩,⟨⟨Z471,Z5862,Z471,Z471⟩,⟨Z1572,(R Z7324 u101 101),Z1572,Z1572⟩,Z2628,Z3854⟩,⟨⟨Z676,Z6236,Z676,Z676⟩,⟨Z1821,(R (R (R Z7649 u21 21) u85 85) u98 98),Z1821,Z1821⟩,(R (R Z3047 u115 115) u121 121),Z4773⟩,⟨⟨Z989,Z6632,Z989,Z989⟩,Z2083,Z3341,Z5186⟩⟩,⟨⟨⟨Z295,Z5692,Z295,Z295⟩,⟨(R Z1409 u89 89),(R Z7081 u125 125),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2352 48),Z3658⟩,⟨⟨Z539,(R (R Z5981 u21 21) u85 85),Z539,Z539⟩,⟨(R u96 Z1605 96),(R Z7371 u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 (R u117 Z2763 117) 118),Z3874⟩,⟨⟨Z737,Z6340,Z737,Z737⟩,⟨Z1869,(R (R (R Z7669 u21 21) u85 85) u119 119),Z1869,Z1869⟩,Z3115,Z4911⟩,⟨⟨Z1040,Z6742,Z1040,Z1040⟩,Z2145,Z3412,Z5253⟩⟩⟩,⟨⟨⟨⟨Z158,Z5309,Z158,Z158⟩,⟨(R (R Z1198 u85 85) u119 119),Z6888,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2209,Z3462⟩,⟨⟨(R Z347 u67 67),Z5745,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z7133 u98 98) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2431 112),Z3761⟩,⟨⟨(R Z612 u74 74),Z6076,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1652 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2866 u54 54),Z4081⟩,⟨⟨Z777,(R (R (R Z6464 u21 21) u85 85) u101 101),Z777,Z777⟩,⟨Z1995,(R Z7770 u101 101),Z1995,Z1995⟩,(R Z3260 u125 125),Z5068⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5414,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1247 96),(R (R (R Z6981 u21 21) u85 85) u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2241,Z3553⟩,⟨⟨Z380,Z5787,Z380,Z380⟩,⟨(R u32 Z1523 32),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2476 112),Z3821⟩,⟨⟨Z645,(R Z6168 u125 125),Z645,Z645⟩,⟨Z1770,(R (R (R (R Z7635 u21 21) u85 85) u89 89) u101 101),Z1770,Z1770⟩,(R (R Z2997 u114 114) u121 121),Z4381⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),(R Z6524 u89 89),(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,(R u48 Z2045 48),Z3322,Z5141⟩⟩,⟨⟨⟨Z251,Z5586,Z251,Z251⟩,⟨Z1380,(R Z7060 u101 101),Z1380,Z1380⟩,Z2295,Z3632⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5867,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),(R (R Z7334 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2648,Z3859⟩,⟨⟨Z680,Z6272,Z680,Z680⟩,⟨Z1834,(R (R Z7653 u21 21) u85 85),Z1834,Z1834⟩,Z3052,Z4816⟩,⟨⟨(R Z1015 u18 18),(R (R Z6700 u119 119) u125 125),(R Z1015 u18 18),(R Z1015 u18 18)⟩,Z2110,Z3357,Z5197⟩⟩,⟨⟨⟨Z299,Z5706,Z299,Z299⟩,⟨Z1413,(R (R (R Z7108 u21 21) u85 85) u98 98),Z1413,Z1413⟩,(R u48 Z2364 48),Z3665⟩,⟨⟨Z545,Z5994,Z545,Z545⟩,⟨Z1624,(R (R Z7376 u101 101) u125 125),Z1624,Z1624⟩,(R u118 Z2774 118),Z3878⟩,⟨⟨Z742,(R (R Z6404 u21 21) u85 85),Z742,Z742⟩,⟨Z1886,(R (R (R Z7674 u21 21) u85 85) u119 119),Z1886,Z1886⟩,(R (R Z3131 u53 53) u57 57),Z4932⟩,⟨⟨(R u82 Z1133 82),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2155,Z3424,Z5261⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5365,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),(R (R Z6920 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2224,Z3503⟩,⟨⟨(R Z352 u67 67),Z5749,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1473,(R Z7146 u101 101),Z1473,Z1473⟩,(R u112 Z2436 112),Z3765⟩,⟨⟨Z618,Z6096,Z618,Z618⟩,⟨(R u96 Z1656 96),(R (R (R Z7574 u21 21) u85 85) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2946,Z4113⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6469 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2021,(R u48 (R u32 Z3280 32) 48),Z5072⟩⟩,⟨⟨⟨Z194,Z5459,Z194,Z194⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u48 Z2255 48),Z3561⟩,⟨⟨Z401,Z5816,Z401,Z401⟩,⟨(R u32 Z1534 32),(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2480 112),Z3828⟩,⟨⟨Z658,(R (R Z6196 u74 74) u98 98),Z658,Z658⟩,⟨Z1796,(R (R (R Z7640 u21 21) u85 85) u89 89),Z1796,Z1796⟩,(R (R Z3020 u51 51) u57 57),Z4557⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z6548 u98 98),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u112 Z2058 112),Z3326,Z5145⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5649,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1395,Z7066,Z1395,Z1395⟩,Z2315,Z3639⟩,⟨⟨Z512,Z5871,Z512,Z512⟩,⟨(R u32 Z1580 32),(R (R (R Z7339 u21 21) u85 85) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2672,Z3863⟩,⟨⟨Z697,(R (R Z6301 u21 21) u85 85),Z697,Z697⟩,⟨Z1851,(R (R (R Z7659 u21 21) u85 85) u125 125),Z1851,Z1851⟩,Z3078,Z4854⟩,⟨⟨(R u82 Z1019 82),(R Z6723 u101 101),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R (R Z2130 u97 97) u121 121),Z3384,Z5224⟩⟩,⟨⟨⟨Z309,Z5715,Z309,Z309⟩,⟨(R u32 Z1425 32),(R (R Z7112 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2385 112),Z3672⟩,⟨⟨Z554,(R Z6014 u119 119),Z554,Z554⟩,⟨(R u32 Z1633 32),(R (R (R Z7424 u21 21) u85 85) u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u118 (R Z2786 u114 114) 118),Z3886⟩,⟨⟨Z748,Z6440,Z748,Z748⟩,⟨(R Z1897 u53 53),(R (R (R Z7682 u21 21) u85 85) u119 119),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3181,Z5007⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),(R (R Z6806 u21 21) u85 85),(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,(R (R Z2184 u74 74) u98 98),Z3433,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5287,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R (R Z6822 u21 21) u85 85),Z1167,Z1167⟩,Z2198,Z3446⟩,⟨⟨(R Z326 u3 3),Z5731,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1440 96),(R Z7119 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2405 48),Z3701⟩,⟨⟨(R Z564 u67 67),(R Z6036 u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1644 96),(R (R (R Z7430 u21 21) u85 85) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2809 u51 51) u53 53),Z4009⟩,⟨⟨Z765,(R (R (R Z6455 u21 21) u85 85) u98 98),Z765,Z765⟩,⟨(R u118 Z1970 118),(R (R (R Z7689 u89 89) u98 98) u101 101),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u118 Z3204 118),Z5058⟩⟩,⟨⟨⟨Z182,Z5372,Z182,Z182⟩,⟨(R u96 Z1232 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2230,Z3514⟩,⟨⟨Z359,Z5766,Z359,Z359⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7162 u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u48 Z2462 48),Z3774⟩,⟨⟨Z628,(R (R Z6121 u21 21) u85 85),Z628,Z628⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7606 u101 101),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2971 u50 50) u57 57),Z4171⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2028 u119 119),(R u112 (R u96 Z3309 96) 112),Z5114⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5541,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7047 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2273 112),Z3614⟩,⟨⟨(R u65 Z447 65),Z5855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1558 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2485 112),Z3842⟩,⟨⟨Z669,(R Z6224 u74 74),Z669,Z669⟩,⟨Z1818,(R (R (R Z7645 u21 21) u85 85) u98 98),Z1818,Z1818⟩,Z3032,Z4725⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6604 u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2073 112),Z3335,Z5183⟩⟩,⟨⟨⟨Z288,Z5671,Z288,Z288⟩,⟨Z1406,(R Z7074 u101 101),Z1406,Z1406⟩,(R u48 Z2349 48),Z3647⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5956,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R Z7346 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2677 u114 114) u115 115),Z3870⟩,⟨⟨Z724,Z6324,Z724,Z724⟩,⟨(R Z1866 u98 98),(R (R (R Z7665 u21 21) u85 85) u101 101),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3104,Z4903⟩,⟨⟨(R u82 Z1029 82),Z6739,(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2136,Z3395,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5304,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1191,(R (R Z6827 u21 21) u85 85),Z1191,Z1191⟩,Z2204,Z3455⟩,⟨⟨Z341,Z5742,Z341,Z341⟩,⟨(R u96 Z1450 96),(R Z7128 u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2428 112),Z3756⟩,⟨⟨Z590,(R (R Z6054 u21 21) u85 85),Z590,Z590⟩,⟨(R u96 Z1649 96),Z7468,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2847,Z4033⟩,⟨⟨Z773,(R (R Z6460 u21 21) u85 85),Z773,Z773⟩,⟨Z1990,(R (R (R Z7708 u89 89) u101 101) u119 119),Z1990,Z1990⟩,Z3234,Z5065⟩⟩,⟨⟨⟨Z186,Z5410,Z186,Z186⟩,⟨(R u96 Z1242 96),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2238,Z3533⟩,⟨⟨Z377,Z5782,Z377,Z377⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u112 Z2473 112),Z3800⟩,⟨⟨Z638,Z6148,Z638,Z638⟩,⟨(R (R Z1736 u2 2) u50 50),Z7616,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R (R Z2993 u114 114) u121 121),Z4273⟩,⟨⟨(R u82 Z926 82),(R (R (R Z6492 u21 21) u85 85) u125 125),(R u82 Z926 82),(R u82 Z926 82)⟩,(R u48 Z2039 48),Z3319,Z5137⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5579,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1374,Z7055,Z1374,Z1374⟩,(R u112 Z2281 112),Z3618⟩,⟨⟨Z472,Z5864,Z472,Z472⟩,⟨(R u32 Z1573 32),Z7325,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2645,Z3855⟩,⟨⟨Z677,(R (R Z6246 u21 21) u85 85),Z677,Z677⟩,⟨Z1822,(R (R (R Z7650 u21 21) u85 85) u98 98),Z1822,Z1822⟩,(R (R Z3049 u115 115) u121 121),Z4774⟩,⟨⟨Z999,(R Z6652 u125 125),Z999,Z999⟩,(R (R Z2107 u9 9) u57 57),Z3351,Z5189⟩⟩,⟨⟨⟨Z296,Z5700,Z296,Z296⟩,⟨(R Z1410 u89 89),(R (R Z7095 u21 21) u85 85),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u48 Z2361 48),Z3660⟩,⟨⟨Z541,(R (R Z5982 u21 21) u85 85),Z541,Z541⟩,⟨(R u96 Z1606 96),(R (R Z7373 u101 101) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 (R u117 Z2764 117) 118),Z3875⟩,⟨⟨Z738,Z6344,Z738,Z738⟩,⟨(R Z1870 u98 98),(R (R Z7670 u21 21) u85 85),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z3121,Z4916⟩,⟨⟨Z1095,(R Z6744 u119 119),Z1095,Z1095⟩,Z2146,Z3417,Z5258⟩⟩⟩,⟨⟨⟨⟨Z159,Z5312,Z159,Z159⟩,⟨(R u32 Z1203 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2217,Z3467⟩,⟨⟨(R Z348 u67 67),Z5746,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z7136 u98 98) u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2432 112),Z3762⟩,⟨⟨(R Z614 u74 74),Z6080,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1653 96),(R (R (R Z7570 u21 21) u85 85) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 Z2878 118),Z4085⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6465 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1996,(R Z7783 u119 119),Z1996,Z1996⟩,(R (R Z3261 u119 119) u125 125),Z5069⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5416,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1255,(R (R Z6984 u89 89) u101 101),Z1255,Z1255⟩,(R u48 Z2248 48),Z3555⟩,⟨⟨Z382,Z5788,Z382,Z382⟩,⟨(R u32 Z1531 32),(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2477 112),Z3823⟩,⟨⟨Z650,(R (R (R Z6185 u21 21) u74 74) u85 85),Z650,Z650⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R Z2998 u114 114),Z4385⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),(R Z6528 u89 89),(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,(R u48 Z2047 48),Z3323,Z5142⟩⟩,⟨⟨⟨Z261,Z5597,Z261,Z261⟩,⟨Z1381,Z7061,Z1381,Z1381⟩,Z2312,Z3633⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5868,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),(R (R (R Z7335 u21 21) u85 85) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2651 u50 50) u51 51),Z3860⟩,⟨⟨Z689,(R Z6280 u119 119),Z689,Z689⟩,⟨Z1843,(R (R Z7654 u21 21) u85 85),Z1843,Z1843⟩,Z3054,Z4818⟩,⟨⟨(R u82 Z1016 82),(R Z6710 u125 125),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2113,Z3359,Z5203⟩⟩,⟨⟨⟨Z300,Z5707,Z300,Z300⟩,⟨(R u32 Z1419 32),(R (R Z7109 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2375 112),Z3666⟩,⟨⟨Z548,Z5996,Z548,Z548⟩,⟨(R u32 Z1628 32),Z7377,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u118 Z2775 118),Z3879⟩,⟨⟨Z745,(R Z6408 u89 89),Z745,Z745⟩,⟨(R Z1892 u53 53),(R (R Z7675 u21 21) u85 85),(R Z1892 u53 53),(R Z1892 u53 53)⟩,Z3158,Z4971⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),(R (R Z6767 u21 21) u85 85),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,Z2156,Z3427,Z5263⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5368,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),(R (R Z6934 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2225,Z3505⟩,⟨⟨Z353,Z5750,Z353,Z353⟩,⟨Z1482,Z7152,Z1482,Z1482⟩,(R u112 Z2437 112),Z3767⟩,⟨⟨Z621,(R Z6098 u125 125),Z621,Z621⟩,⟨(R u96 Z1657 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2958,Z4123⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6470 u21 21) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R Z2024 u101 101) u119 119),(R u48 (R u32 Z3283 32) 48),Z5077⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5505,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R (R Z7042 u74 74) u89 89),Z1307,Z1307⟩,(R u48 Z2259 48),Z3572⟩,⟨⟨Z403,Z5831,Z403,Z403⟩,⟨(R u32 Z1535 32),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2481 112),Z3829⟩,⟨⟨Z659,(R (R Z6202 u74 74) u101 101),Z659,Z659⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z3021 u51 51) u57 57),Z4573⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z6560 u98 98),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u112 Z2061 112),Z3327,Z5146⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5652,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1396,Z7069,Z1396,Z1396⟩,Z2328,Z3641⟩,⟨⟨Z518,Z5872,Z518,Z518⟩,⟨(R u32 Z1581 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2673,Z3864⟩,⟨⟨Z706,(R (R Z6302 u21 21) u85 85),Z706,Z706⟩,⟨Z1852,(R (R (R Z7660 u21 21) u85 85) u101 101),Z1852,Z1852⟩,Z3080,Z4860⟩,⟨⟨Z1022,Z6732,Z1022,Z1022⟩,(R Z2131 u97 97),Z3385,Z5225⟩⟩,⟨⟨⟨Z310,Z5716,Z310,Z310⟩,⟨(R u32 Z1426 32),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2389 112),Z3675⟩,⟨⟨Z557,Z6018,Z557,Z557⟩,⟨(R u32 Z1636 32),(R (R Z7425 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2795,Z3973⟩,⟨⟨Z749,(R (R (R Z6450 u21 21) u85 85) u89 89),Z749,Z749⟩,⟨Z1924,(R (R (R Z7683 u21 21) u85 85) u119 119),Z1924,Z1924⟩,(R Z3182 u54 54),Z5011⟩,⟨⟨Z1148,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1148,Z1148⟩,(R Z2185 u74 74),Z3434,Z5267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20215 ok20215)

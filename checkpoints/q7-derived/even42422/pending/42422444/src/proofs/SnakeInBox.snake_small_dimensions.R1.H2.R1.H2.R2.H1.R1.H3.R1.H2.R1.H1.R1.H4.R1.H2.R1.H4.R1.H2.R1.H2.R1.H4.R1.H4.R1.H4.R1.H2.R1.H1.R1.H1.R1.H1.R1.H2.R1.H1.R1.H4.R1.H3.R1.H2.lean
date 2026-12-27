import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s10327 : Store4 := (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 120957017759884) (lf 9372026936926361485336) (lf 120957017759884) (lf 120957017759884)) (node (lf 48933166964805) (lf 882794047046451212) (lf 48933166964805) (lf 48933166964805)) (lf 2105561)) (node (node (lf 84122371432583) (lf 3326247) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384613) (lf 9150512894450206359592) (lf 1384613) (lf 1384613)) (node (lf 5167947789) (lf 141304022384654) (lf 5167947789) (lf 5167947789)) (lf 1892551)) (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 127554691563656) (lf 9372026963314640552008) (lf 127554691563656) (lf 127554691563656)) (node (lf 64327672045637) (lf 1157562556342026308) (lf 64327672045637) (lf 64327672045637)) (lf 139654084739278)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105505) (lf 9372063002007264231514) (lf 2105505) (lf 2105505)) (lf 135804116164807) (lf 2056315))) (node (node (node (lf 13221568645) (lf 3490065) (lf 13221568645) (lf 13221568645)) (node (lf 122056529404054) (lf 9371864810638310735902) (lf 122056529404054) (lf 122056529404054)) (node (lf 57729259970569) (lf 1157559254048997388) (lf 57729259970569) (lf 57729259970569)) (lf 1876163)) (node (node (lf 110512261111943) (lf 3350935) (lf 110512261111943) (lf 110512261111943)) (node (lf 161630893957154) (lf 9372062974519473537064) (lf 161630893957154) (lf 161630893957154)) (node (lf 990906280989720716) (lf 1157552657650221078) (lf 990906280989720716) (lf 990906280989720716)) (lf 66528037642281)) (node (node (lf 13758505101) (lf 3228003) (lf 13758505101) (lf 13758505101)) (node (lf 7583703081) (lf 9298276018015710412876) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400518164) (lf 141302814310504) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16443547861)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 141296371245064) (lf 1613893) (lf 1613893)) (lf 9076798002144061472918) (lf 69827243499579))) (node (node (node (lf 10134560903) (lf 3473689) (lf 10134560903) (lf 10134560903)) (node (lf 270353) (lf 1134999473396072488) (lf 270353) (lf 270353)) (node (lf 128106595131529) (lf 141298250317838) (lf 128106595131529) (lf 128106595131529)) (lf 15638241477)) (node (node (lf 110511187435657) (lf 3375433) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 1117012562409111610) (lf 22542605918217) (lf 22542605918217)) (node (lf 122059751022790) (lf 141300532297766) (lf 122059751022790) (lf 122059751022790)) (lf 9150666052579048063176)) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 2015382) (lf 9372026966613175435342) (lf 2015382) (lf 2015382)) (node (lf 1098999269854716100) (lf 141304022384748) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 205616728432726)) (node (node (lf 972865490711134344) (lf 1135019264605519907) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 7822338331541218279556) (lf 141296371138568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8120901657) (lf 2105473))) (node (node (node (lf 22541666230281) (lf 3359007) (lf 22541666230281) (lf 22541666230281)) (node (lf 303139) (lf 9371846801737359360040) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 141301337702414) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15369543845)) (node (node (lf 7379454317793767399556) (lf 3162443) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 1144050653250650170) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965257) (lf 141304022384678) (lf 7583965257) (lf 7583965257)) (lf 8255283307)) (node (node (lf 114359947894920) (lf 3342711) (lf 114359947894920) (lf 114359947894920)) (node (lf 8389107771) (lf 9372026971011221946454) (lf 8389107771) (lf 8389107771)) (lf 65426781003847) (lf 113643749955258445950943288)) (node (node (lf 1786014) (lf 9371864802941729341456) (lf 1786014) (lf 1786014)) (node (lf 113812943986823) (lf 141296639574028) (lf 113812943986823) (lf 113812943986823)) (lf 8389369885) (lf 2105585)))) (node (node (node (node (lf 13020217476) (lf 3383707) (lf 13020217476) (lf 13020217476)) (node (lf 34636696838159) (lf 9372080980121890029592) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259987013) (lf 1157532865769537548) (lf 57729259987013) (lf 57729259987013)) (lf 2105553)) (node (node (lf 92918464454791) (lf 3506473) (lf 92918464454791) (lf 92918464454791)) (node (lf 15369314469) (lf 9298140890235679752232) (lf 15369314469) (lf 15369314469)) (node (lf 7315496973) (lf 141300532297748) (lf 7315496973) (lf 7315496973)) (lf 16577781959)) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 1351821) (lf 9372081006510169096264) (lf 1351821) (lf 1351821)) (node (lf 51132995510293) (lf 1157552660871446598) (lf 51132995510293) (lf 51132995510293)) (lf 13577380161131920359472)) (node (node (lf 10671562903) (lf 3473785) (lf 10671562903) (lf 10671562903)) (node (lf 2097312) (lf 9372063014101892137072) (lf 2097312) (lf 2097312)) (lf 118211661586583) (lf 69827377979483))) (node (node (node (lf 11074117765) (lf 3522833) (lf 11074117765) (lf 11074117765)) (node (lf 270367) (lf 9372026940224896368670) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 1157562552583929868) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1892547)) (node (node (lf 92919001325701) (lf 3547567) (lf 92919001325701) (lf 92919001325701)) (node (lf 161630893957154) (lf 9372080988917983051816) (lf 161630893957154) (lf 161630893957154)) (node (lf 1695823) (lf 1157552658589745188) (lf 1695823) (lf 1695823)) (lf 62129453998121)) (node (node (lf 918820095555379332) (lf 3342691) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583703057) (lf 9372062994310682837068) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 1157559260223012968) (lf 134704470319301) (lf 134704470319301)) (lf 1135043461982748884)) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 117111747322053) (lf 141302814277665) (lf 117111747322053) (lf 117111747322053)) (lf 8120901719) (lf 17047716091))) (node (node (node (lf 13355786375) (lf 3490073) (lf 13355786375) (lf 13355786375)) (node (lf 1319071) (lf 1144006672785031208) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769540) (lf 17247289358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241445)) (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241189) (lf 1135039055815114810) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 141302814277670) (lf 7583965263) (lf 7583965263)) (lf 9150666052579048063144)) (node (node (lf 82209907429036952849072136) (lf 3506545) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 9372081009808703979598) (lf 8120639529) (lf 8120639529)) (lf 48934106587159) (lf 1144050661371723990)) (node (node (lf 118757994471560) (lf 1144026468625399884) (lf 118757994471560) (lf 118757994471560)) (node (lf 8412634141899923931268) (lf 1157532865501102088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846119123) (lf 2105599))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 40133852274697) (lf 40133852274697)) (node (lf 319523) (lf 9298077839840896450600) (lf 319523) (lf 319523)) (node (lf 1486246156383649802) (lf 141302814277646) (lf 1486246156383649802) (lf 1486246156383649802)) (lf 1908967)) (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 11342741640) (lf 9371864833728054919240) (lf 11342741640) (lf 11342741640)) (node (lf 7583965201) (lf 1157533969039278148) (lf 7583965201) (lf 7583965201)) (lf 893035)) (node (node (lf 936836693155217544) (lf 3375481) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8389107741) (lf 9372081014206750490710) (lf 8389107741) (lf 8389107741)) (lf 47834326425623) (lf 113643749955258445950812216)) (node (node (lf 10478164998020239958036) (lf 9372026932528314974224) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 118210990497927) (lf 1157507577001721868) (lf 118210990497927) (lf 118210990497927)) (lf 106390194915959185433296928) (lf 3350935)))) (node (node (node (node (lf 9463472261) (lf 3440913) (lf 9463472261) (lf 9463472261)) (node (lf 52228882882575) (lf 9372026939125384740892) (lf 52228882882575) (lf 52228882882575)) (node (lf 40136939708425) (lf 1157552656979132428) (lf 40136939708425) (lf 40136939708425)) (lf 23757406242)) (node (node (lf 110510650499207) (lf 3522857) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342749829) (lf 9371927866530652176424) (lf 11342749829) (lf 11342749829)) (node (lf 120960239378628) (lf 141301337702420) (lf 120960239378628) (lf 120960239378628)) (lf 1908841)) (node (node (lf 9731940485) (lf 3539297) (lf 9731940485) (lf 9731940485)) (node (lf 1343628) (lf 9298239989218691383372) (lf 1343628) (lf 1343628)) (node (lf 64327672045589) (lf 1157562556476244038) (lf 64327672045589) (lf 64327672045589)) (lf 2007157)) (node (node (lf 10268893319) (lf 3506553) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 9372081028500401651824) (lf 1614019) (lf 1614019)) (lf 9076798002144061571270) (lf 69827377979451))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 270365) (lf 9372080983420424912926) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 17247141902) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15436906690)) (node (node (lf 110511187370117) (lf 3293511) (lf 110511187370117) (lf 110511187370117)) (node (lf 19730325538) (lf 1144026463994478650) (lf 19730325538) (lf 19730325538)) (node (lf 5302181903) (lf 1125990077601628196) (lf 5302181903) (lf 5302181903)) (lf 66527500509225)) (node (node (lf 43432789811215) (lf 3441009) (lf 43432789811215) (lf 43432789811215)) (node (lf 2007205) (lf 9372081008709192351820) (lf 2007205) (lf 2007205)) (node (lf 990910679573217476) (lf 1157562558757945448) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023543)) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111478853765) (lf 1157502079175065608) (lf 117111478853765) (lf 117111478853765)) (lf 8120901717) (lf 139654890217690))) (node (node (node (lf 13355901063) (lf 3522841) (lf 13355901063) (lf 13355901063)) (node (lf 1319069) (lf 7600959370658021179432) (lf 1319069) (lf 1319069)) (node (lf 7969930299079227113608) (lf 141300398063630) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443547845)) (node (node (lf 110512261243017) (lf 3490121) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 1144046255204073530) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 17247862822) (lf 5436465169) (lf 5436465169)) (lf 9150666052579047833768)) (node (node (lf 82209907429036952849055752) (lf 3539313) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 9372026969911710318676) (lf 8120639513) (lf 8120639513)) (lf 65427317907539) (lf 66528440393833)) (node (node (lf 1294492) (lf 1144046259834699888) (lf 1294492) (lf 1294492)) (node (lf 179226167279687) (lf 1157533965012746248) (lf 179226167279687) (lf 179226167279687)) (lf 1126021967399051474) (lf 2105597))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351717) (lf 9371864816135868874792) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 141303619682318) (lf 1679437) (lf 1679437)) (lf 15638257863)) (node (node (lf 122891) (lf 3391829) (lf 122891) (lf 122891)) (node (lf 15570641060) (lf 8855365006862502707272) (lf 15570641060) (lf 15570641060)) (node (lf 120410953392339) (lf 1157552660737228868) (lf 120410953392339) (lf 120410953392339)) (lf 1007723)) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 9298239996915272777818) (lf 4228341791) (lf 4228341791)) (lf 65427317907479) (lf 113643749955258445145505848)) (node (node (lf 10478164998020239958028) (lf 9372080975723843518480) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118211393151111) (lf 738678858970333196) (lf 118211393151111) (lf 118211393151111)) (lf 2105567) (lf 3416479)))) (node (node (node (node (lf 11074084997) (lf 3457297) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613844549654) (lf 9372080982320913285148) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 57729259986953) (lf 141296640294924) (lf 57729259986953) (lf 57729259986953)) (lf 1892581)) (node (node (lf 92919001325703) (lf 3359035) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351813) (lf 9372026945722454507560) (lf 1351813) (lf 1351813)) (node (lf 120960239378572) (lf 141302814277652) (lf 120960239378572) (lf 120960239378572)) (lf 66528037642313)) (node (node (lf 10537279629) (lf 3195235) (lf 10537279629) (lf 10537279629)) (node (lf 3288670225) (lf 9372026965513663807564) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 1157552661676752978) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867093)) (node (node (lf 14429659287) (lf 3539321) (lf 14429659287) (lf 14429659287)) (node (lf 1630403) (lf 9372081032898448162936) (lf 1630403) (lf 1630403)) (lf 8191327264458147414166) (lf 68727731871803))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 270361) (lf 981877083783774248) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 141297310679054) (lf 110514274869385) (lf 110514274869385)) (lf 16443580645)) (node (node (lf 92919001391241) (lf 3342663) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 1080983764853276730) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 1157562554194542628) (lf 52232104501263) (lf 52232104501263)) (lf 128108608430249)) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 1999012) (lf 9150666037728258162766) (lf 1999012) (lf 1999012)) (node (lf 1098999269854716114) (lf 141303619682412) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827109511255)) (node (node (lf 118757994471574) (lf 3383707) (lf 118757994471574) (lf 118757994471574)) (node (lf 125907840311429) (lf 141296371089416) (lf 125907840311429) (lf 125907840311429)) (lf 8120901705) (lf 68727732084845))) (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 1319065) (lf 9150485872852442087464) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769480) (lf 141300532297742) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443547813)) (node (node (lf 7379454313395251101828) (lf 3539273) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 1135043453861691450) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965261) (lf 141303619682342) (lf 7583965261) (lf 7583965261)) (lf 9150666052578913616040)) (node (node (lf 114359947894924) (lf 3252619) (lf 114359947894924) (lf 114359947894924)) (node (lf 172627486801979) (lf 9372081013107238862932) (lf 172627486801979) (lf 172627486801979)) (lf 52232641470487) (lf 113643749955258445950943320)) (node (node (lf 14631026844) (lf 1144052856904466556) (lf 14631026844) (lf 14631026844)) (node (lf 118211393167559) (lf 1157552656710696968) (lf 118211393167559) (lf 118211393167559)) (lf 6241755165) (lf 2105593))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 19596091426) (lf 8855364989270316662824) (lf 19596091426) (lf 19596091426)) (node (lf 7315497029) (lf 141303753916430) (lf 7315497029) (lf 7315497029)) (lf 2023655)) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 15570641032) (lf 9150512912042392404040) (lf 15570641032) (lf 15570641032)) (node (lf 46734814781461) (lf 141300398391364) (lf 46734814781461) (lf 46734814781461)) (lf 1892559)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 516153) (lf 9298276025712291807322) (lf 516153) (lf 516153)) (lf 65426780905495) (lf 113643749955257345633878072)) (node (node (lf 85837127663781805736230924) (lf 9371864807339775852568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 1157515273583230988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2105565) (lf 3449251)))))
set_option maxRecDepth 524288 in
private def p10327 : Prog := (q (q (ReplayFast.packedGroup 6 0xb60378280805700ac04180c4805700e4016802b03fa08f40fa81f303f20b940bc808304ea07dc1718183030205fc07080b1025203a407582d5038e05b40a4805d06b20a02058c02d00720114003808303f207cc13a807f06ae0bea03fc1f903e609d4020827b004a000a027c0cd061100e6016818301c2020c0f981f9006f03640278007014200dc1af8038805b07e40f9802b03fa01fc16a802d01c2060403980a1016101fe0f981f903060384041805b04f608f410b81f505ca05e404681f705c605fc0e3816d01ba01fc0a4804101d204a405740dd83f207cc0c080e100ba01cc140402d83e607e40c180e10106016c13d802b03fa085c0fa82e501b605e4046802d01d60114020807c805b06040bf80cd02a100ae0f981f9011a020c0fb82e303060384106825d00560a040b880d500d6005c02d827b00320a9c05081f1019e03040e281a503bd00ae0c080e100de07cc0fb81f905c600b4069802b054d00b60f981f900ce0b640f981f903e209740fb82e302d60604070807301ba001c01680cf038a077a06ec1f303f209d41b2402b81c20604039835f03e607e413a802b0005036602b827a805b00b4015820081af07dc0fa814a810707cc0fc808304ea000c0fc827903ee060c0c0800b000a003405d80b1060604540ce8288818f0014001408383e607e413c8281018e07cc0fb81f905c603540b881f1030605f407080590022009401180890402061c14583290636034404181cd03ba096c101822703ea07cc0fc82e5056a036406b40c783f207dc06380fb0052083c05c819b01ba06c2107c0c7018602f207dc0c701f602fc0ffc1f903ee066c0d88193017503ee0f981f904f20a0413d80c701f6060c1b581af02fa04c409ac1f903e6070207dc00103f207cc0fb817d01c2005404480bf01760a2c0ce819301f606c416c832f00c20b44026830e818f07cc0fc827b000209e4140808f007e0a9c00c80c704fe02c410781ff040a015409a82d1065e0a62107c01903e607dc0fc82e301aa05c404781f103060604107825f00d6017c14e8117034a07740e680d0853b00040fc81f302fa038419782d105de0224026828a84ff07cc0fc827b054e031c13c8281003207dc17180d502e2023c01f81f505ca07c40c0817d01c200440098089051609fc02a820503fe083c12f806b01a201840e682d903b6059c0e381b505a909fe0f981f9030609fa07dc1f903e6060c07080fd002603ec1688059058209ec00d804d05dd0a660f981f90306038402c827b04ff05f409a813105a109e61af827303f207cc13a800284e70604070800500e50926070818100dd00760d5801c80ff036c03f4105820a0bcc19d8107067908060fc81f30402069c124420183f207cc10082c0821306a41b8410585e604240824249835a0a9a032c2ab034e0192100c1a90531007600e82f6836f07d40f981f705ce07e417281830302046416181a700360bda080c1f503e605f40708089051a07dc17381f103060604089831b067a0d0c19482c3010a04040bd81df05fe0902082c105068502c60fc81f7030e07cc1718281054e0b040d68065803e0bda022c0650402071405881a505ea07dc0f982cb03f20b1c0f8804506be09fc0b881df04be07fc1268249036e09e4133c0cb0276070a124c0b10402063c0fc8368808b07cc0228273000501960f9804504e607dc16580d3053a0194001420185ea033a0dbc023017501960fb81f30596060406a827f004e01941ad41b5827a01e2057c2f50189011617a80c5015e02c40d282f503ee07cc16581f9058e07c40c080e1007e00140da82e900e609fc0b880d5008a077c13c8267019604ec02a8201041502be00b82f503e602bc05d829c815f005c0f9818303020384057805b036d02be0fb80af002e02c417a81f9001a0924144c1b301bb063c06740b185ea07dc0f982cb03f20b1c062836f053a06a40588303000a011415d82f7003a09e2058c1f703e60b2c0fc82c706de0a740d482f5065609cc00180dd00220bdc058833281bb07cc0fa82cd05ea07dc16581f9058e0dbc14e81a904e60ab406c836504fe05c406981f102fa03840448289036a03740ef80d706aa096a1b8c01905ed0dbe17a80bc86db060c070805886d700a405f42f583e607dc16581f9058e0bd40d480a105390da60fb836885eb0bd40c981f703f202841b4c19b03650bd60f981f5059a0d24066834b03de08bc1a6423b8076046e0c2823b023506de13c8019036d09b610b826d041906de039827e836b071406740a78006029c00280c4830f06dc0c381b485e70bd4179810305ed0d9e0ef810d04c60944119436586be000a1acc35900dd0d8e0fb81f5032a072a1b0c0eb03950d7e0c080e100de0044039435d807a046a181c18303020034002811883f708840fd80f486030c0418180e2865f039c07c800285ff07fc12f42fd81420bfc17e80e2865b0cb419780e2812f025c1ad818101c50d6e04b807082af06840c6415382ae054c0bd435584de089a054c35501510d660c1817f0022000c0048005025108be0fa81f303d507ee0fd822e86af00440014355830a0874135824684d300340014249830e07e40fb81830302067408a81b68297052c0e5421b84d2086a11dc2490475095e012805882c307dc0f9816103a5092612b824886a704e406481ab0385) (ReplayFast.packedGroup 6 0xa40088089051a022c0098017005607dc17380250586069c09c81f903e2008c0c3827d004e032c14181c303ea07cc0fb82e701aa05bc01581a7027207c40c0817d049e094c128824304c6084411a81dd00d6042c01bc1cd02be00e2014c02b03ea07cc0fb82e7004a0b0c0d380e10306060402c827d006e00540388283003600a417b4037805607d40f981f705ce009416181a7030605f401b831b068604c409682d2806f0094014c1f903ee07fc0c34025830605f401280f9026100960f981f503f2060c0c082d30052009400a811703360702012c1f503e60b4c014802504fa03840c0817d00e20224141828d009a0bbc00c82ab06d606bc09a4029805604cc0f981f5004a09f4065809103ee0b9c0f880e102fa005c008802901120aac14681a9009a070c029825304860822012c0e10306095a00fc1f503e607dc173802b03e2071400f81a5006e0d7c14180d502e2077c12f8261049a008c133827c804707e40fb80e1030601640128023030d00e60b482da806f01bc02181830302025c01b811501da0d8a01bc097003e00dc01c8045001602ea021c1f7003e07e40c380cd0175007e0fa81f303ee0b9c13b802b01c206040bf801f0102012c02d80730506018c16181a705ee006c13e80430005018e0fa81f301c2012c0bf801f010209dc181800280b7012c0bf80e1003e01fc040404b81c207140fa81f303ee0b9c01581f102fa0d7c141808f01aa012c00b801300220224146805b058604e40d38065064e0ca407480610202019c16d8143036a0b5a02dc04b0022004c0fa81f303ee0b9c0158183030205f40898029009e0aac0b381a900f9012e0f981f506be0a0c0fb82e7005603840c1808d05860dac155810900c5007e0fa81f303ee0b9c01580e10306007c1af828300ee023402582c300b60dac13e8109055501de0fa81f303ee0b9c00f835f0506035414381c5005607c4070817d002e004c0088089051a01ec16181a700ca0c9c19480e900ba018403382d705b604f403b407b8306060403d8112809707cc0fa801f06be0a0c00080e10306021c04682c301620164025408d83e607d41af8283010e03a40fb82e701aa071401581f101c2060c032801b00c5021e0fa81f301c2060c0db806380b209f200fc1f303ea07dc1738277005603840c1818100c601bc039811905060b0c0d382f7003e0aac06080a5000501fe0fa81f304ee031a037c1f303ea09dc053406783ea07cc0c0817f029a01fc16b406383e607d4143808d038a07dc173802b03e203840c080e9009e035c1618139034e05bc1a380d9002e019408680df01aa08c411a828304de090c037821904ca017c033806303ae0b6c1468155010d036601581f503e607dc17381a704ee03840c1818100e60bdc141801b04fa09a402d40d783e607d414382770306060403d811704d200e2058c03703ee07d41b0407b83ea07cc0fb82e700f602be06980d5055600d4141407b821e005c02781c503ea07cc0fb82e7005607c40c0817d015e0a0c0b880b103520aac019827d019604ec06b81db039a059416d80d9059a03ac16b805d064a01ec19140d9811a05dc02080550416081c1158251048a08440bd815d00d5035e015813b019607d40f981f705ce05c4046825f04ca0984121820504260154036804100ba0b3407582d6816307d40f981f705ce02bc1418171021e005c027808d038a00ac0f8818102fa0c9c1a381df00ba097c13282d704c2090c075824104260b34035813702ee017c0a9816705b502be0878017009e023401b81c503ea07cc0fb82e7005607c4018803504fa0aac065813b03520d1c1a1807b03b2097c0e5826101d60814166804100a901ee0fa81f3030205f40e6815902ca0b6a032c139034e05bc1b340378392065c0c7803700ca07d40f982d700f6025a032c1f503e607dc173802b060609cc00282c305060304032407b831e065c0fa81f3015e004c03d836d04f902be0fa81f303ee0b9c1af828301aa023c0c78195038a00ac0c1818102260b0c0828139034e0044193833d0286040204bc1f503e6020e13b800280ff0c9c19e813f068d01f61a183470652056c16d401d803a0b0a03dc1f503e607dc173802b01c2060400a8013017a01c41558109050501a61838121067d013e0ca80d6808b07e40fb819d036500e601b80e702ad00de0cb80c4805b00ac0fb81f3057206a4149402b83f207cc0bf80e1010600ac04082848057020c0f981f903060384015805f005a016c04b827b050200dc022804105da01a417c40378306020c0bf8126805b00b404180cd018900b604681f503e607e4172817901b6005c01682d5007201f413a818102fe05440678009033200dc022807f01e500de0f981f9002e00b416a818102fe054406780830306038407580368073020c0c1817f0072049c057403983e607e400b802d05aa06040bf8039038a033c0a881990012020c13a811d01e6013c03f8306809f07cc0fc827503ea0b9400b802d05aa06040bf81c502a2033c0cc8009023a03cc0a7808303de01fc185817303d900e610b81fd04ba07cc0fc8039050207dc171817101aa020c0f881df018a0284100804f010605fc0c18127008a0314003807e805b07cc0fb81f905c607d4172802b00be036c0bc818101c200b40b6808d01aa0174036826d00f500e6015805f0491)) (q (ReplayFast.packedGroup 6 0x1d2000c0e30032000c00081f903e6001c0e0812b03ea07ac1a88321065a06ec002834d032200941ae82390436007a002c00106a206ec19c8003002e0cb2001c0c30045000601180c303f207cc0038009038207dc001800101fa074c01040038012003c0118003000a02ec00681bd03c2001c0bf817d019e063c181801102c605d40058349067a047c014400f82fa0074068801300f1003600a8023001207cc00381f9038207dc0c0817f032a003401381d3001e03dc00d402780460034010c0090042034200ac1f903e6001c00481c103ee009c00a80fd03a60342014c1f903e6001c0e0812b06660c6c04d803d0235009e0c1817f024a03bc0014025804a0d42001c1890005006e0a7801a804708bc01140178166005a011c0c503f207cc00381c1025606640cb802900460d3c18481bb007600b419b40238056028c0c1817f024e0664014802703e6001c0fc81c1025600bc1a88339061606ec011402f83e6001c0fc81c1025606f40f7830700460cd2016c09b023500ae0cc80290326060c0bf812703e6001c0fc81c1025607d41a48305069a06ec0f7803b04e2046a014c06902460c0408f8068804f07e40fb81f5058a0a6c0d482c8804b047c1a04019804a0022009c009001e05fc0be822f02e9002e009802d00160062009c1f903ee07d4009800b03c60acc15b81a90521004e0fa8013004e06a415181e5051d009e0fb81f505be0794158402581ce001c0c64023813608ea010c0e7002a000a00ec0930111006e07280f08023039c07f4009800e07e40f9818302fa04c40e04007800e066c0cf801d01a1001e003819b00120ccc0d08331037e0084096801a8013066c004822f069a026c008824704d608740564021833e008c0684009813606840cf819b037e034405680210442006c114824b045e026c003812d00120d1200dc1f9003600940d681a9057900960fc81f7059e06ac15f401f8132027a008c0110691006e0fc81f70035001e0d08006803307dc0f9802b05c206a4152401383f207d401582dd03ca0aba008c1b9030900260de8184800f067c18b800706320c7c0ac831300260342003c31703360c6c18f831303ee0044068801f0046001c0048019039e0a5a009c09b03360c6c00380130013062c0818107062a00241774011813602b4110822904b2087c11f822d06360c7c07a81d1020600440278314804706840cd80218316060c0c08113022e00260048356803f066c00ec18b017a02fc0528356800f062c05980b506220bbc003835680370a7c15081a7052900660fb81f304020aa2005c1e903ce002a00bc09b0151004e0fd80aa8017002c0104011863a0c6c0ea831e801700440fa81f304ee03840c1800b04fa01640038002801707d40f9800b000e0044041400f83460582005c01103ea07cc13b800f0016000a007c1f303ea03840c0807305060274007801f005605fc0408023050e017416b81510332004c02082cd014203ac15580450039004e0fa81f305da006417e82aa801f00440fa81f304ee000c00b81f303ea060c070801300b209f40bf8081050e006c007802080470be417880510619005e00881f503e609dc00b8002803707cc0fa80e1030201cc141801f030605fc08a815105860b5c00d805d05e1005e0058020802707cc0fa802b03ee0b9c00981a90556028401581f303ea07dc173801303520aac0d280bc802707d40f981f705ce004c0578013004a009c01481f303ea00bc13e8091002e00c4121820900aa00d412a822b044a00cc01182aa806b00ac0f881c2806700fc05b809d018900c60098029004a00ac0f88253038500be00980270222009400b801f03ea07cc0fb82e701c2060c02b803300620aac14180d3011e05c401782d7008e0a1c02e806d0426090c0678223013a02da017c01f030205fc0a8402983ea07cc01580e1030604ec09b827d059a012402b40278026009401581f503e607c40c1817d004e070c0998036804f004c00f8025002e07d40f981f705ce093c12a8251045608940138283006a0aac06980b7013a033a013c21104c60bac1a181f503e607dc17381f1030205f406a817103ba01ac0e6815f00be00e2012c02b03ea07cc06480cb055600cc13e4013802e007c0fa81f303ee0b9c01581f1058604e40b780130506009c1a58327004a043411a824304a6070c1a980cb055600bc13e4025803e07d40f9818102fe03a40a38042802707dc0fc802503ea07cc0fb82e703e20354161816f002e004c02f808f00d600ac09c8215045608dc0858245030605f418d802902f604bc01bc13105a500a601581f503e60b0c09c801703ee0b9c0b7805f011e03540358215045608dc08680e903e2084c121826503be007c0c0817f0282010a009c1f503e60b0c00b801f01c205f4044828d04920a0c013834b0636004c194402783f207dc012c187004702e4010c01f019d004e042804a8023007c0fa81f303ee0b9c01581f101c206040be8025058604e40d3816f0052005c009801101120a34011834b06360d0c194808500960a0c010802704fa0aac06580d30386093c1288263006e0772025c08b03ea07cc0fb82e702de00ac0d38139003e07c40c0817f02fa035403082db02d207340ee825f04c60994130825104860904119821302f60434036814501d2010e0a882d6804707d40f9817d01c2) (ReplayFast.packedGroup 0 0x8093012a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10327 : (runProg 5 (evenMask 217) (s10327,get4 s10327 0) p10327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h77 h85 h89 h117 h118 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u93 := (R u89 (R u85 (R u77 Z1509 77) 85) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93) u117 117)
  have u87 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93) u117 117)
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u119 (R u87 (R u85 Z1178 85) 87) 119)
  have u83 := (R u119 (R u87 (R u85 Z1187 85) 87) 119)
  have u95 := (R u119 (R u87 (R u85 Z1189 85) 87) 119)
  have u71 := (R u119 (R u87 (R u85 Z1190 85) 87) 119)
  have u90 := (R (R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93) u121 121)
  have u91 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93) u121 121)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u96 (R u91 (R u90 Z1440 90) 91) 96)
  have u94 := (R u96 (R u90 (R u86 Z1556 86) 90) 96)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s10327 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z723 u74 74) u94 94),Z5053,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1820,Z6062,Z1820,Z1820⟩,(R u112 Z2482 112)⟩,⟨⟨Z172,Z3506,Z172,Z172⟩,⟨(R u90 (R u86 Z920 86) 90),Z5394,(R u90 (R u86 Z920 86) 90),(R u90 (R u86 Z920 86) 90)⟩,⟨(R u37 Z1931 37),(R Z6168 u71 71),(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨Z262,Z3760,Z262,Z262⟩,⟨(R (R Z1041 u88 88) u92 92),Z5785,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2153,Z6568,Z2153,Z2153⟩,(R u119 (R Z2834 u117 117) 119)⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨(R u96 Z1657 96),Z5867,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2229,Z3105⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z775 u71 71) u95 95),Z5284,(R (R Z775 u71 71) u95 95),(R (R Z775 u71 71) u95 95)⟩,⟨Z1834,Z6092,Z1834,Z1834⟩,(R u113 Z2509 113)⟩,⟨⟨Z177,Z3613,Z177,Z177⟩,⟨(R (R (R Z959 u3 3) u23 23) u51 51),Z5416,(R (R (R Z959 u3 3) u23 23) u51 51),(R (R (R Z959 u3 3) u23 23) u51 51)⟩,⟨(R Z1976 u118 118),Z6272,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2646⟩,⟨⟨(R u86 Z289 86),Z3769,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u32 Z1219 32),Z5814,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2162,(R Z6656 u118 118),Z2162,Z2162⟩,(R u90 Z2992 90)⟩,⟨⟨Z567,Z3866,Z567,Z567⟩,⟨Z1712,Z5874,Z1712,Z1712⟩,Z2240,Z3121⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z5371 u93 93),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1860,(R Z6116 u71 71),Z1860,Z1860⟩,(R u113 Z2551 113)⟩,⟨⟨Z185,Z3652,Z185,Z185⟩,⟨Z992,(R Z5744 u93 93),Z992,Z992⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6416 u83 83),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,Z2675⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨(R (R (R u91 (R Z1411 u83 83) 91) u92 92) u95 95),Z5834,(R (R (R u91 (R Z1411 u83 83) 91) u92 92) u95 95),(R (R (R u91 (R Z1411 u83 83) 91) u92 92) u95 95)⟩,⟨(R Z2188 u74 74),(R Z6688 u118 118),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R (R (R Z3023 u27 27) u51 51) u57 57)⟩,⟨⟨(R Z616 u92 92),Z4613,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1760,(R Z5964 u74 74),Z1760,Z1760⟩,(R u48 Z2261 48),Z3264⟩⟩,⟨⟨⟨Z158,Z3460,Z158,Z158⟩,⟨(R u49 (R u1 Z840 1) 49),Z5381,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1870,(R Z6144 u71 71),Z1870,Z1870⟩,(R u113 Z2558 113)⟩,⟨⟨Z193,Z3661,Z193,Z193⟩,⟨Z1031,(R Z5751 u93 93),Z1031,Z1031⟩,⟨(R u48 Z2047 48),(R Z6448 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u49 Z2686 49)⟩,⟨⟨(R (R Z404 u71 71) u88 88),Z3857,(R (R Z404 u71 71) u88 88),(R (R Z404 u71 71) u88 88)⟩,⟨(R u32 Z1523 32),Z5859,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2203,Z3074⟩,⟨⟨(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),Z4875,(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93)⟩,⟨Z1798,(R Z6036 u74 74),Z1798,Z1798⟩,(R u48 Z2364 48),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3341,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z741,Z5056,Z741,Z741⟩,⟨Z1821,Z6064,Z1821,Z1821⟩,(R u112 Z2484 112)⟩,⟨⟨Z173,Z3514,Z173,Z173⟩,⟨(R u86 Z922 86),Z5410,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 Z1934 37),(R Z6200 u74 74),(R u37 Z1934 37),(R u37 Z1934 37)⟩,(R u113 Z2615 113)⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨(R u86 (R u85 Z1127 85) 86),Z5788,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨Z2154,Z6580,Z2154,Z2154⟩,(R Z2865 u55 55)⟩,⟨⟨(R u91 Z544 91),Z3862,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u96 (R (R (R (R Z1658 u88 88) u92 92) u94 94) u95 95) 96),Z5870,(R u96 (R (R (R (R Z1658 u88 88) u92 92) u94 94) u95 95) 96),(R u96 (R (R (R (R Z1658 u88 88) u92 92) u94 94) u95 95) 96)⟩,Z2230,Z3108⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5309,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,Z6100,Z1843,Z1843⟩,(R u113 Z2513 113)⟩,⟨⟨Z181,Z3620,Z181,Z181⟩,⟨(R (R (R Z960 u3 3) u27 27) u51 51),Z5417,(R (R (R Z960 u3 3) u27 27) u51 51),(R (R (R Z960 u3 3) u27 27) u51 51)⟩,⟨Z1977,Z6380,Z1977,Z1977⟩,Z2647⟩,⟨⟨(R Z295 u69 69),Z3774,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1221 32),Z5815,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,Z6664,Z2170,Z2170⟩,(R Z2993 u121 121)⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,⟨Z1749,Z5930,Z1749,Z1749⟩,(R u48 Z2248 48),(R (R (R Z3153 u93 93) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z5372 u93 93),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1865,(R (R Z6120 u71 71) u83 83),Z1865,Z1865⟩,(R u113 Z2552 113)⟩,⟨⟨Z186,Z3656,Z186,Z186⟩,⟨Z993,(R Z5748 u93 93),Z993,Z993⟩,⟨(R u48 Z2038 48),(R Z6428 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2676⟩,⟨⟨Z378,Z3831,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5837,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2193,(R Z3046 u121 121)⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4620,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1761,Z5992,Z1761,Z1761⟩,(R u77 Z2340 77),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z159,Z3488,Z159,Z159⟩,⟨(R u49 (R u1 Z846 1) 49),Z5388,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6148 u71 71),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3665,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R (R Z1036 u83 83) u88 88) u92 92),Z5760,(R (R (R Z1036 u83 83) u88 88) u92 92),(R (R (R Z1036 u83 83) u88 88) u92 92)⟩,⟨(R u48 Z2050 48),Z6536,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u49 (R u37 Z2687 37) 49)⟩,⟨⟨(R Z405 u88 88),Z3858,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u32 Z1535 32),Z5862,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2204,Z3075⟩,⟨⟨(R Z694 u13 13),Z4900,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1800,Z6040,Z1800,Z1800⟩,(R u48 Z2471 48),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3394,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z742,Z5189,Z742,Z742⟩,⟨Z1822,Z6080,Z1822,Z1822⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨⟨Z174,Z3515,Z174,Z174⟩,⟨(R u90 Z923 90),Z5411,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6208 u74 74),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z2628⟩,⟨⟨(R u86 Z285 86),Z3764,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),Z5812,(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118)⟩,⟨Z2155,Z6600,Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u91 Z546 91),Z3863,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2236,Z3109⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5312,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,(R (R Z6104 u71 71) u74 74),Z1844,Z1844⟩,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,⟨⟨Z182,Z3649,Z182,Z182⟩,⟨(R (R (R (R Z962 u3 3) u23 23) u27 27) u51 51),(R Z5724 u93 93),(R (R (R (R Z962 u3 3) u23 23) u27 27) u51 51),(R (R (R (R Z962 u3 3) u23 23) u27 27) u51 51)⟩,⟨(R u37 Z1990 37),Z6398,(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z2648⟩,⟨⟨Z309,Z3828,Z309,Z309⟩,⟨(R u90 (R u89 Z1342 89) 90),Z5816,(R u90 (R u89 Z1342 89) 90),(R u90 (R u89 Z1342 89) 90)⟩,⟨(R Z2184 u74 74),Z6672,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z2999⟩,⟨⟨Z591,Z3875,Z591,Z591⟩,⟨Z1753,Z5956,Z1753,Z1753⟩,(R u48 Z2254 48),(R (R Z3155 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3439,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5374,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1866,(R Z6132 u71 71),Z1866,Z1866⟩,(R u113 Z2556 113)⟩,⟨⟨Z187,Z3658,Z187,Z187⟩,⟨Z999,(R Z5749 u93 93),Z999,Z999⟩,⟨(R u48 Z2039 48),(R (R Z6432 u83 83) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2679⟩,⟨⟨Z379,Z3832,Z379,Z379⟩,⟨(R u32 Z1432 32),Z5849,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2201,Z3054⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),Z4720,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5996,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2342 u101 101),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z160,Z3500,Z160,Z160⟩,⟨Z883,Z5389,Z883,Z883⟩,⟨Z1924,(R Z6160 u71 71),Z1924,Z1924⟩,(R u113 Z2604 113)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3708,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R (R Z1037 u83 83) u88 88) u92 92),Z5764,(R (R (R Z1037 u83 83) u88 88) u92 92),(R (R (R Z1037 u83 83) u88 88) u92 92)⟩,⟨Z2110,Z6548,Z2110,Z2110⟩,(R u49 (R u37 Z2698 37) 49)⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨(R u32 Z1575 32),Z5864,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2208,Z3077⟩,⟨⟨(R Z695 u13 13),Z4903,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1809,Z6046,Z1809,Z1809⟩,(R u112 Z2475 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3395,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z747 u13 13),Z5192,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1828,(R Z6084 u118 118),Z1828,Z1828⟩,(R u113 Z2506 113)⟩,⟨⟨Z175,Z3589,Z175,Z175⟩,⟨(R u90 (R u86 Z926 86) 90),Z5414,(R u90 (R u86 Z926 86) 90),(R u90 (R u86 Z926 86) 90)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6212 u74 74),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z2645⟩,⟨⟨(R u86 Z287 86),Z3767,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u32 Z1218 32),Z5813,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2156,Z6632,Z2156,Z2156⟩,Z2958⟩,⟨⟨(R u91 Z548 91),Z3864,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2237,Z3115⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z5368 u93 93),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,(R Z6108 u71 71),Z1848,Z1848⟩,(R u113 Z2550 113)⟩,⟨⟨Z184,Z3651,Z184,Z184⟩,⟨Z989,(R Z5743 u93 93),Z989,Z989⟩,⟨Z1995,Z6400,Z1995,Z1995⟩,Z2664⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),Z5832,(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94)⟩,⟨(R Z2185 u74 74),(R Z6680 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3005⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z3881,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1757,(R Z5960 u71 71),Z1757,Z1757⟩,(R u48 Z2259 48),Z3163⟩⟩,⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨(R u112 (R u96 Z822 96) 112),Z5379,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1869,(R Z6136 u71 71),Z1869,Z1869⟩,(R u113 Z2557 113)⟩,⟨⟨Z190,Z3660,Z190,Z190⟩,⟨Z1015,(R Z5750 u93 93),Z1015,Z1015⟩,⟨(R u48 Z2044 48),(R Z6440 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2680⟩,⟨⟨(R (R Z403 u71 71) u88 88),Z3854,(R (R Z403 u71 71) u88 88),(R (R Z403 u71 71) u88 88)⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z5852,(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,Z2202,Z3073⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4732,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1796,Z6008,Z1796,Z1796⟩,(R u48 Z2363 48),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨(R (R (R (R Z908 u2 2) u22 22) u26 26) u50 50),Z5393,(R (R (R (R Z908 u2 2) u22 22) u26 26) u50 50),(R (R (R (R Z908 u2 2) u22 22) u26 26) u50 50)⟩,⟨(R u37 Z1930 37),(R Z6164 u71 71),(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R (R (R Z1040 u83 83) u88 88) u92 92),Z5765,(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨Z2145,(R Z6552 u118 118),Z2145,Z2145⟩,(R u119 (R u87 Z2832 87) 119)⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R u32 Z1628 32),Z5866,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2209,Z3078⟩,⟨⟨Z697,Z5028,Z697,Z697⟩,⟨Z1815,Z6048,Z1815,Z1815⟩,(R u112 Z2479 112),Z3333⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10327 ok10327)

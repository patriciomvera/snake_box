import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s40783 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3408255) (lf 8560181047596826542106) (lf 1204363)) (node (lf 31889461510195) (lf 9371927866530652176424) (lf 31889461510195) (lf 31889461510195)) (node (lf 8781650092566125297806) (lf 1107974028549603342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7583932461) (lf 7453376395475658784780) (lf 7583932461) (lf 7583932461))) (node (node (lf 927837190414786698) (lf 9371783738148436525072) (lf 1126035154961088548) (lf 927837190414786698)) (node (lf 94905178124558541550665754) (lf 7600977388355065577518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470319253) (lf 1157532866709061658) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 891790796242960398) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 49481915793435) (lf 6641602571436743295004) (lf 9224317901636362715206) (lf 49481915793435)) (node (lf 1450145) (lf 9298122885732774887482) (lf 1450145) (lf 1450145)) (node (lf 67626341195803) (lf 141303619682354) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134010) (lf 1044916484390027284) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 29140078370853) (lf 7600842271570151194654) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509478091) (lf 9372081016405773746266) (lf 129206509478091) (lf 129206509478091)) (node (lf 14966972575) (lf 5682236762817187397644) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 111055640870934) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109962438312080) (lf 1144021519950659638) (lf 9224443978236673507354) (lf 109962438312080)) (node (lf 134702591025301) (lf 9150395803058917769260) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 891794098737430548) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090799) (lf 9224470992137856385036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 8043483061248158040088) (lf 1044946171204288562) (lf 10403094675)) (node (lf 8389107757) (lf 9371765743541136310324) (lf 8389107757) (lf 8389107757)) (node (lf 52232641470487) (lf 1157560354500165658) (lf 52232641470487) (lf 52232641470487)) (node (lf 65978684325942) (lf 7453376396575170412558) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 8043618172539877081226) (lf 8855247889082935050268) (lf 9003083080138081812562) (lf 8043618172539877081226)) (node (lf 125908377215173) (lf 9298113886230101524552) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245066907) (lf 909835981346619425) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609204125884) (lf 7748515297854340235284) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15637881001) (lf 8855256897381701435422) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 137449759055994) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810641) (lf 7453151215494289850380) (lf 1810641) (lf 1810641)) (node (lf 3359035) (lf 945864778902454294) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95117487743115) (lf 7822122127965194256400) (lf 1044942872669356068) (lf 95117487743115)) (node (lf 16577454263) (lf 7600977387255553949740) (lf 16577454263) (lf 16577454263)) (node (lf 133605361377491) (lf 10804822038) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584210993) (lf 78068681195534) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339658901) (lf 7822230218754297856024) (lf 1126035154961088562) (lf 99516339658901)) (node (lf 8523341883) (lf 7379535399074901999670) (lf 8523341883) (lf 8523341883)) (node (lf 1108007568621101266) (lf 115459526115364) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440393833) (lf 9224317870850037137422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572181645) (lf 8043681221830785957916) (lf 121506572181645) (lf 121506572181645)) (node (lf 117661570228418) (lf 9298239989218691383372) (lf 117661570228418) (lf 117661570228418)) (node (lf 6241869853) (lf 945866983227408458) (lf 6241869853) (lf 6241869853)) (node (lf 140204578824383) (lf 8560235087493820203028) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12617908397) (lf 8855355976573503766558) (lf 12617908397) (lf 12617908397)) (node (lf 936861435992506508) (lf 945844441829752844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16443580645) (lf 7305604284502109274124) (lf 16443580645) (lf 16443580645)) (node (lf 3539287) (lf 1108019656671526934) (lf 3539287) (lf 3539287)))) (node (node (node (lf 5301739535) (lf 6641602564839673528336) (lf 1107996566926999588) (lf 5301739535)) (node (lf 16711622837) (lf 9298122878036193493036) (lf 16711622837) (lf 16711622837)) (node (lf 46734814781461) (lf 130852689133590) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 8559982882616152113166) (lf 2007157) (lf 2007157))) (node (node (lf 387339256781275159) (lf 6346391615862070296604) (lf 9003056050843736145988) (lf 387339256781275159)) (node (lf 516145) (lf 8043681238323460374586) (lf 516145) (lf 516145)) (node (lf 14564384921) (lf 137449758998564) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302006923448) (lf 1098959680723664916) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614550765582) (lf 9372062967922403770396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14564270279) (lf 9372026969911710318676) (lf 14564270279) (lf 14564270279)) (node (lf 6376087639) (lf 1157562557281550418) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 1071941381091704854) (lf 3449251) (lf 3449251))) (node (node (lf 1071961176731410574) (lf 9298239963929923944478) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967755) (lf 88520215904270) (lf 131405666967755) (lf 131405666967755)) (node (lf 128108474212521) (lf 1125976880844144652) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375481) (lf 945840589646479386) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 188431) (lf 3539327) (lf 9224263834251578359834) (lf 188431)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 88520618328084) (lf 5436465225) (lf 5436465225)) (node (lf 7516815404) (lf 9002902897670079692812) (lf 7516815404) (lf 7516815404))) (node (node (lf 26939175854093) (lf 9371909838938003128336) (lf 1044942872669356082) (lf 26939175854093)) (node (lf 137451705696443) (lf 8855364992568851546158) (lf 137451705696443) (lf 137451705696443)) (node (lf 121510330671253) (lf 1157533966220705818) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513076) (lf 1071934784022134798) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120407060603027) (lf 8855211860285916020764) (lf 9076897071433748742214) (lf 120407060603027)) (node (lf 1614019) (lf 9298140900131284402234) (lf 1614019) (lf 1614019)) (node (lf 67626072629275) (lf 891820487016497220) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372076526007534436538) (lf 1125981278890655764) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3490021413) (lf 9297942726354516951070) (lf 3490021413) (lf 3490021413)) (node (lf 129206375243915) (lf 9372081032898448162936) (lf 129206375243915) (lf 129206375243915)) (node (lf 761945) (lf 7305550241306580729868) (lf 761945) (lf 761945)) (node (lf 3473693) (lf 134148203626518) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10403045515) (lf 1144052856904466556) (lf 107756703334436) (lf 10403045515)) (node (lf 1098981675520925844) (lf 7527109346167288709164) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027399313) (lf 1157540562887917588) (lf 14027399313) (lf 14027399313)) (node (lf 140203773485263) (lf 666610813532012558) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 7600770210677578252312) (lf 1126010965704917042) (lf 1220629)) (node (lf 12685107357) (lf 9298059832039456702516) (lf 12685107357) (lf 12685107357)) (node (lf 65426780905495) (lf 17247387684) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 9002902898769591320590) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 51129237069845) (lf 51129237069845)) (node (lf 1026932878649893058) (lf 9298276015816687157320) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 120410684874907) (lf 945864784204152902) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243663455) (lf 9076680871163843870740) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 376876) (lf 7527109338470707314718) (lf 376876) (lf 376876)) (node (lf 44535388872717) (lf 88520081457164) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105561) (lf 693631310174011404) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 945866977925742614) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552835723) (lf 6346391609265000529936) (lf 1126007667169984548) (lf 112711552835723)) (node (lf 8120639543) (lf 9150503889449974857772) (lf 8120639543) (lf 8120639543)) (node (lf 8043744303020015894674) (lf 107756703195158) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 945833992576483342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954848893111279762) (lf 7527109335172172431384) (lf 8781541999571487998020) (lf 954848893111279762)) (node (lf 8523341871) (lf 9371864823832450269238) (lf 8523341871) (lf 8523341871)) (node (lf 5973401685) (lf 127554154201124) (lf 5973401685) (lf 5973401685)) (node (lf 66528440295481) (lf 9076897040647423164430) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1302559) (lf 9298077833243826683932) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 8855392031758801862734) (lf 57729796874309) (lf 57729796874309)) (node (lf 6241755165) (lf 1157555959674814538) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099197104318) (lf 9003056024455457079316) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103365905588364) (lf 9150512888952648220702) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695823) (lf 1098966829160628236) (lf 1695823) (lf 1695823)) (node (lf 1908841) (lf 8781343810401557757964) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 882790193923653658) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5301854223) (lf 7822194185559232315408) (lf 1098993765584617508) (lf 5301854223)) (node (lf 1531963) (lf 9371927868729675431980) (lf 1531963) (lf 1531963)) (node (lf 64327672045589) (lf 134149076582422) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 9224065669270903930894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210772) (lf 6862900449926877265948) (lf 9076870048736472842308) (lf 84628054252200188107210772)) (node (lf 1564861) (lf 8043699252721969889338) (lf 1564861) (lf 1564861)) (node (lf 16711885001) (lf 108862456250418) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979451) (lf 693635709831168020) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999903581619609754) (lf 6420241643651337650206) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14564270277) (lf 9298140915524447191126) (lf 14564270277) (lf 14564270277)) (node (lf 8523604055) (lf 1126027460996972648) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 3355738134) (lf 3383707) (lf 3383707))) (node (node (lf 3288670225) (lf 9371765736944066543656) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 1157532865903755278) (lf 122609439695047) (lf 122609439695047)) (node (lf 136904835670185) (lf 945832893065084940) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473785) (lf 1107970178647736346) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 11342651537) (lf 981891931620196380) (lf 8781596019677272358938) (lf 11342651537)) (node (lf 33538661834773) (lf 8043564137036567134252) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965261) (lf 88520618442772) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 8781559983183671934988) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10035389090458612408334) (lf 9298275985030361579536) (lf 909835981346619442) (lf 10035389090458612408334)) (node (lf 137451705688218) (lf 8855419035764380090414) (lf 137451705688218) (lf 137451705688218)) (node (lf 8117540287063797563540) (lf 1157540563290570778) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040562678857908) (lf 7305793436785970806798) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008776339) (lf 6715398554930970476572) (lf 9002956974950468698186) (lf 102815008776339)) (node (lf 1613893) (lf 9372026955618059157562) (lf 1613893) (lf 1613893)) (node (lf 121510733439179) (lf 1157540566109143108) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615709) (lf 945837291111596052) (lf 8389615709) (lf 8389615709))) (node (node (lf 1491118) (lf 7600869293167915466782) (lf 1491118) (lf 1491118)) (node (lf 8634058124478226456770) (lf 141300398063649) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 729121) (lf 8781289767206029213708) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 909834881834975254) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 7526956208386795044880) (lf 127550328553508) (lf 1155085)) (node (lf 1499191) (lf 8855274919476792344620) (lf 1499191) (lf 1499191)) (node (lf 49483795300435) (lf 1157555956050935828) (lf 49483795300435) (lf 49483795300435)) (node (lf 1144046262788374734) (lf 7748299121773691174926) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46182978224149) (lf 9297870665461944008728) (lf 1126015363751493682) (lf 46182978224149)) (node (lf 16980091061) (lf 8855392017465150701620) (lf 16980091061) (lf 16980091061)) (node (lf 135804250415315) (lf 141300398063652) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 8560199055398266290190) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736280084) (lf 7600896313666168111132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 8855392030659290234956) (lf 47834058006599) (lf 47834058006599)) (node (lf 8191345281055680184474) (lf 1071965573770756166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634747966) (lf 8560181044298291658772) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 401453) (lf 8043618172535514284062) (lf 401453) (lf 401453)) (node (lf 114912724082829) (lf 88520081571852) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445732885817342951584) (lf 909804095509020684) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424585) (lf 1126010965704917014) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112711552966797) (lf 7526983229984559317008) (lf 1071965570347876388) (lf 112711552966797)) (node (lf 8120639529) (lf 9298086849239174463532) (lf 8120639529) (lf 8120639529)) (node (lf 1744981) (lf 108862456250390) (lf 1744981) (lf 1744981)) (node (lf 1153054011328954544) (lf 1107963581577740302) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 2080579607) (lf 9298122867041077215256) (lf 7748542345840383574084) (lf 2080579607)) (node (lf 12819325087) (lf 8855419040162426601526) (lf 12819325087) (lf 12819325087)) (node (lf 8120901717) (lf 141303216980004) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 81366276554772) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696870927) (lf 8043744272225569259548) (lf 34636696870927) (lf 34636696870927)) (node (lf 12101532535098593321028) (lf 9372026966613175435342) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16980353243) (lf 1157552661676752978) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 9224470996535902896148) (lf 1056893) (lf 1056893))) (node (node (lf 7449600047) (lf 8043744273325080887326) (lf 7449600047) (lf 7449600047)) (node (lf 52232104534087) (lf 1157562552583929868) (lf 52232104534087) (lf 52232104534087)) (node (lf 66527500509225) (lf 882782497342259212) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473761) (lf 1044919782924910618) (lf 3473761) (lf 3473761)))) (node (node (node (lf 113809185431691) (lf 9297933711458680799248) (lf 1099005860212703268) (lf 113809185431691)) (node (lf 34638576115739) (lf 9298276000423524368428) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974726248130400518164) (lf 141304022384662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68177573347380) (lf 909805195020763150) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 14563877013) (lf 7822131141761518780444) (lf 8781560015069509140550) (lf 14563877013)) (node (lf 2105535) (lf 8043708259921224646714) (lf 2105535) (lf 2105535)) (node (lf 51133398278219) (lf 111059332055090) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277555056698) (lf 9002704743684521541652) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 270367) (lf 7527046288075924013086) (lf 270367) (lf 270367)) (node (lf 8560262142083443769540) (lf 9372026971011221946454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523603999) (lf 1126030759531855982) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 115454224138262) (lf 3440913) (lf 3440913))) (node (node (lf 11879702697) (lf 7600959370658021179432) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 1157536164438687758) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117020815994978472) (lf 1125976880844259340) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391869) (lf 7748515301152875118618) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 11275534480) (lf 981891931754414110) (lf 9076843004048964386842) (lf 11275534480)) (node (lf 64324987412501) (lf 6862999537914772619308) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 882794047583322132) (lf 14027448525) (lf 14027448525)) (node (lf 69276749652014) (lf 8781596011980690964492) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 14026940559) (lf 6715317487938654404632) (lf 1098987168514752562) (lf 14026940559)) (node (lf 8389107771) (lf 9298276001523035996206) (lf 8389107771) (lf 8389107771)) (node (lf 9003002018649834291348) (lf 1157555956453589018) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528440148023) (lf 8781532962685419290638) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8043492070650799079562) (lf 8043564128240474112028) (lf 9224444004624952574026) (lf 8043492070650799079562)) (node (lf 5637734469) (lf 8855355999663247949896) (lf 5637734469) (lf 5637734469)) (node (lf 121510733373595) (lf 1157559257807093828) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 1107966880112853012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1333122668064800809) (lf 9150395795362336374814) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 8634058124478159274122) (lf 141303216980001) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1827025) (lf 666609713080860684) (lf 1827025) (lf 1827025)) (node (lf 3375413) (lf 1098986069003108374) (lf 3375413) (lf 3375413)))) (node (node (node (lf 42334217805837) (lf 6346382602065745772560) (lf 137447141163044) (lf 42334217805837)) (node (lf 65424633258007) (lf 7527172396562072010796) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 1125988427461771284) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144045712696787118) (lf 9076464695083194810382) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117108257235091) (lf 7527046284777389129752) (lf 1108016358136594482) (lf 117108257235091)) (node (lf 9298010295745849426076) (lf 9150666023434607001652) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804116164807) (lf 141300532297764) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 9224281842053018107918) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 103914386186389) (lf 8855274910680699322396) (lf 103914386186389) (lf 103914386186389)) (node (lf 47284235075655) (lf 9298122895628379537484) (lf 47284235075655) (lf 47284235075655)) (node (lf 9224371956382669815962) (lf 1107994370789785670) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578889967) (lf 9224263830953043476500) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 368653) (lf 9371783745845017919518) (lf 368653) (lf 368653)) (node (lf 114912724033677) (lf 1157532865769537548) (lf 114912724033677) (lf 114912724033677)) (node (lf 1990891) (lf 1125976880844029964) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 1126015363751493654) (lf 3391829) (lf 3391829)))) (node (node (node (lf 918828892453707914) (lf 9150296708473952649232) (lf 945866977925742628) (lf 918828892453707914)) (node (lf 12416639129) (lf 9298113870836938735660) (lf 12416639129) (lf 12416639129)) (node (lf 51132995625029) (lf 115459526115350) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846348531) (lf 7231817309306648477710) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447000599) (lf 9372026936926361485336) (lf 8781596042767016542276) (lf 47832447000599)) (node (lf 17114325175) (lf 9298276005921082507318) (lf 17114325175) (lf 17114325175)) (node (lf 8120901657) (lf 141303619682340) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 909808493555531796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52228882882575) (lf 9298140883638609985564) (lf 52228882882575) (lf 52228882882575)) (node (lf 13490512069) (lf 9298140914424935563348) (lf 13490512069) (lf 13490512069)) (node (lf 14832803997) (lf 1098993768604794962) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 891797393312530454) (lf 2105597) (lf 2105597))) (node (node (lf 16040468655) (lf 9150566932148176764958) (lf 16040468655) (lf 16040468655)) (node (lf 52232104534031) (lf 725164211931660302) (lf 52232104534031) (lf 52232104534031)) (node (lf 65977744687144) (lf 1044912086343516172) (lf 65977744687144) (lf 65977744687144)) (node (lf 3457393) (lf 1125984577425539098) (lf 3457393) (lf 3457393)))) (node (node (node (lf 113811198697611) (lf 9371765723749927010320) (lf 1108016358136594468) (lf 113811198697611)) (node (lf 3959840795) (lf 8043618181331607306286) (lf 3959840795) (lf 3959840795)) (node (lf 134705007206611) (lf 141297579229210) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 1098956382188896270) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 32437673631771) (lf 9150296715071022415900) (lf 8560235114981610897478) (lf 32437673631771)) (node (lf 2105533) (lf 8043735281518988918842) (lf 2105533) (lf 2105533)) (node (lf 52232909905995) (lf 127554154201138) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067163867) (lf 882786895388770324) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319071) (lf 9297933719155262193694) (lf 1319071) (lf 1319071)) (node (lf 5235114059) (lf 9298239996915272777818) (lf 5235114059) (lf 5235114059)) (node (lf 14967038159) (lf 1126035157578367094) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 135247849357334) (lf 3408153) (lf 3408153))) (node (node (lf 16174686381) (lf 8855364989270316662824) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 1071945231530573838) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250187) (lf 8781532961585907662860) (lf 16846250187) (lf 16846250187)) (node (lf 3506557) (lf 9076680874462378754074) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 1597579) (lf 3441023) (lf 8781541976481743814682) (lf 1597579)) (node (lf 3624304691) (lf 9298239969427482083368) (lf 3624304691) (lf 3624304691)) (node (lf 8781650092566125265038) (lf 1157560353694859278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389238829) (lf 7748524300655548481548) (lf 8389238829) (lf 8389238829))) (node (node (lf 927837191354318991) (lf 7600977371862391160848) (lf 891820483057057842) (lf 927837191354318991)) (node (lf 138001394393243) (lf 8855355985369596788782) (lf 138001394393243) (lf 138001394393243)) (node (lf 134704738771141) (lf 891797393312587802) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 909805195020877838) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 49481915809819) (lf 6862963500321660567580) (lf 9076843028238220197958) (lf 49481915809819)) (node (lf 2105521) (lf 9371909862027747311674) (lf 2105521) (lf 2105521)) (node (lf 67626072694859) (lf 141303753916466) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501002938) (lf 1071938082556903444) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 28590255439909) (lf 8043564129339985739806) (lf 28590255439909) (lf 28590255439909)) (node (lf 113813212455051) (lf 9298276037806919712880) (lf 113813212455051) (lf 113813212455051)) (node (lf 17114587295) (lf 639588115316588556) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 115454224252950) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597722763) (lf 981891933633462330) (lf 9076897047244492931098) (lf 9597722763)) (node (lf 134702859460757) (lf 9297969755648862617644) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948557) (lf 909815645347594260) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735759) (lf 666610811652964366) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161191059) (lf 9371648634557661675544) (lf 1071967769371164722) (lf 14161191059)) (node (lf 8389107741) (lf 7822257255745224917044) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003847) (lf 1125988427864424474) (lf 65426781003847) (lf 65426781003847)) (node (lf 69277219209270) (lf 7748524301755060109326) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 1286173) (lf 9297969746852769595420) (lf 9076870056433054236754) (lf 1286173)) (node (lf 125908377247941) (lf 8855419050058031251528) (lf 125908377247941) (lf 125908377247941)) (node (lf 138003676356811) (lf 909835987185123398) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 8560172037099036901396) (lf 2089087) (lf 2089087))) (node (node (lf 1908905) (lf 9297978755151535980574) (lf 1908905) (lf 1908905)) (node (lf 6241755211) (lf 725157614727577612) (lf 6241755211) (lf 6241755211)) (node (lf 2105565) (lf 7748299120674179547148) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 1071965570347876374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112709673787531) (lf 8043483056850111528976) (lf 1071964470836232228) (lf 112709673787531)) (node (lf 135252682408119) (lf 7896125292435443646508) (lf 135252682408119) (lf 135252682408119)) (node (lf 120410953375891) (lf 17247272982) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584161873) (lf 882783596853772302) (lf 7584161873) (lf 7584161873))) (node (node (lf 117108525703317) (lf 7896026202248525037592) (lf 7453376426261984362564) (lf 117108525703317)) (node (lf 4228309023) (lf 8043618185729653817398) (lf 4228309023) (lf 4228309023)) (node (lf 1108004270019068102) (lf 115457378631716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528440393817) (lf 9076842997451894620174) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117414157133615939732) (lf 9371846795140289593372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646665) (lf 9372026965513663807564) (lf 1646665) (lf 1646665)) (node (lf 8389369941) (lf 1157540566511796298) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 8781596016378737475604) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11812577420) (lf 9298077834343338311710) (lf 11812577420) (lf 11812577420)) (node (lf 990906280989769868) (lf 1157540562351046668) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638241477) (lf 7453178237092054122508) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 1126034055449444374) (lf 3359067) (lf 3359067)))) (node (node (node (lf 25840603766799) (lf 6862963493724590800912) (lf 1126010965704917028) (lf 25840603766799)) (node (lf 12416524441) (lf 9371909854331165917228) (lf 12416524441) (lf 12416524441)) (node (lf 64327135158293) (lf 141303216979990) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 8781343811501069385742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759301653) (lf 6420178592157042720796) (lf 9076843027138708570180) (lf 31337759301653)) (node (lf 1056831) (lf 9298059835337991585850) (lf 1056831) (lf 1056831)) (node (lf 14564368585) (lf 141304022384676) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 1107966880112623636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014032031887) (lf 9372080982320913285148) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012103) (lf 9298276022413756923988) (lf 15638012103) (lf 15638012103)) (node (lf 6376087631) (lf 1157555961688080488) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 1098962979258581014) (lf 3482023) (lf 3482023))) (node (node (lf 3288719377) (lf 9372026940224896368670) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 141296774037518) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803273) (lf 882782497342373900) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408249) (lf 1044919782925025306) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 581647) (lf 878288798419763216) (lf 8560199061995336056858) (lf 581647)) (node (lf 31339638579237) (lf 6862972516317008347180) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 141297176461332) (lf 7583965263) (lf 7583965263)) (node (lf 8322121772) (lf 9224263826554996965388) (lf 8322121772) (lf 8322121772))) (node (node (lf 44531361898509) (lf 9150666003643397701648) (lf 1071964470836232242) (lf 44531361898509)) (node (lf 1126004373065261210) (lf 9150512897748741242926) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134705007206549) (lf 909815645750247450) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618382004) (lf 1098956382189010958) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102814874558603) (lf 9150359765465805717532) (lf 9224471024023693590598) (lf 102814874558603)) (node (lf 1630403) (lf 9371927876426256826426) (lf 1630403) (lf 1630403)) (node (lf 104576584825608357357961290) (lf 1157533969039278148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 882786895388885012) (lf 2072701) (lf 2072701))) (node (node (lf 12282355881) (lf 9371729702649489375262) (lf 12282355881) (lf 12282355881)) (node (lf 129207314800843) (lf 88520216551438) (lf 129207314800843) (lf 129207314800843)) (node (lf 761937) (lf 7453124193896525578252) (lf 761937) (lf 761937)) (node (lf 3490077) (lf 135247849472022) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 108856349179940) (lf 13624270987)) (node (lf 134152768102548) (lf 7600896322462261133356) (lf 134152768102548) (lf 134152768102548)) (node (lf 16174948497) (lf 1044923634168954900) (lf 16174948497) (lf 16174948497)) (node (lf 140203773485231) (lf 7231790287708884205582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004497941) (lf 8043492068447412797464) (lf 1044950569250865202) (lf 29139004497941)) (node (lf 16980091067) (lf 8855355988668131672116) (lf 16980091067) (lf 16980091067)) (node (lf 103367511432038939215151126) (lf 107756703219745) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672183) (lf 9076689875064563744782) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 9371765730346996776988) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276696404162) (lf 9372081006510169096264) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 138003407855771) (lf 1157540566243360838) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 9224254823753788719124) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 475180) (lf 7600896314765679738910) (lf 475180) (lf 475180)) (node (lf 6241755205) (lf 141296639590412) (lf 6241755205) (lf 6241755205)) (node (lf 1777825) (lf 76968230043660) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 1071967769371164694) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95118293082253) (lf 6420178585559972954128) (lf 909835981346619428) (lf 95118293082253)) (node (lf 3825639449) (lf 9298077842039919706156) (lf 3825639449) (lf 3825639449)) (node (lf 8929188018558074372242) (lf 107762944606230) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 1044913185855029262) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 954862087250813074) (lf 8043618169236979400728) (lf 9002902928456405270596) (lf 954862087250813074)) (node (lf 8523341855) (lf 9371900852629469298742) (lf 8523341855) (lf 8523341855)) (node (lf 5973401673) (lf 127552006717476) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 9224470993237368012814) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 17044242358287) (lf 8043708243428550230044) (lf 17044242358287) (lf 17044242358287)) (node (lf 99135754527527676485877828) (lf 8855419053356566134862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389369885) (lf 1157559258209747018) (lf 8389369885) (lf 8389369885)) (node (lf 9445881518900173848766) (lf 9003083046053221351444) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1433647) (lf 9298086841542593069086) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1157559254048997388) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642313) (lf 9076491715581447454732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375457) (lf 891797393312612378) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5301985295) (lf 7895981161854204739600) (lf 1108000964973576228) (lf 5301985295)) (node (lf 4094124059) (lf 9150666019036560490540) (lf 4094124059) (lf 4094124059)) (node (lf 64327135043605) (lf 141303619682326) (lf 64327135043605) (lf 64327135043605)) (node (lf 68177774944340) (lf 78068681310222) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 10330573028833030774806) (lf 7379409283991684235292) (lf 9224444001326417690692) (lf 10330573028833030774806)) (node (lf 1564857) (lf 8855355991966666555450) (lf 1564857) (lf 1564857)) (node (lf 14564270233) (lf 141300532297778) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 7231817312605183361044) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843104910) (lf 6641602572536254922782) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638012101) (lf 9371927891819419615318) (lf 15638012101) (lf 15638012101)) (node (lf 6376054815) (lf 1157562558757945448) (lf 6376054815) (lf 6376054815)) (node (lf 3424519) (lf 107756703219734) (lf 3424519) (lf 3424519))) (node (node (lf 7583703081) (lf 8043618178033072422952) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 891801246435426318) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621449416) (lf 1071933684510507020) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3506553) (lf 1125984577425653786) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 13490135185) (lf 878297595452440606) (lf 9002956948562189631514) (lf 13490135185)) (node (lf 64325524299827) (lf 8855220876281263800364) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965257) (lf 141297176576020) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 9002920912068589207564) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10035389090458612408332) (lf 9372080975723843518480) (lf 945864778902454322) (lf 10035389090458612408332)) (node (lf 4094124085) (lf 9298140893534214635566) (lf 4094124085) (lf 4094124085)) (node (lf 9003002018649834406036) (lf 1044923634571608090) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 7453367389375915655182) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820755) (lf 6862972507520915324956) (lf 8781695125257353756746) (lf 120407194820755)) (node (lf 46734412161093) (lf 9298276008120105762874) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003542139091) (lf 1157552660737228868) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615677) (lf 1044916484390141972) (lf 8389615677) (lf 8389615677))) (node (node (lf 1384489) (lf 7822230222052832739358) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 141300800765985) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 106390194915959185433296928) (lf 9076437672385918910476) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424553) (lf 945863679390810134) (lf 3424553) (lf 3424553)))) (node (node (node (lf 24740957921293) (lf 7822104113566684741648) (lf 130849266090020) (lf 24740957921293)) (node (lf 65424767508531) (lf 9150422824656682041388) (lf 65424767508531) (lf 65424767508531)) (node (lf 5772050515) (lf 1098966829697499156) (lf 5772050515) (lf 5772050515)) (node (lf 1144046262788374702) (lf 8559955861018387841038) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46182978256917) (lf 9371657641756916432920) (lf 1071984262045827122) (lf 46182978256917)) (node (lf 12684992669) (lf 9298113875234985246772) (lf 12684992669) (lf 12684992669)) (node (lf 135804250415303) (lf 108856349065249) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 8781559984283183562766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280076) (lf 7822257242551085383708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5302198343) (lf 9150539935839179931724) (lf 5302198343) (lf 5302198343)) (node (lf 9224371956933029675162) (lf 1157555959406379078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634616894) (lf 8781541973183208931348) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3020201997) (lf 8855274911780210950174) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 141296639705100) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925349) (lf 945832893064855564) (lf 1925349) (lf 1925349)) (node (lf 3457353) (lf 1044950569250865174) (lf 3457353) (lf 3457353)))) (node (node (node (lf 774704907479523466) (lf 7600770206279531741200) (lf 1098987168514752548) (lf 774704907479523466)) (node (lf 8120639513) (lf 9371873825534146887724) (lf 8120639513) (lf 8120639513)) (node (lf 48933972369477) (lf 141300532297750) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1125977980355657742) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 8855419023669752184856) (lf 8560199085085080240196) (lf 30238650343447)) (node (lf 17114325179) (lf 9150666024534118629430) (lf 17114325179) (lf 17114325179)) (node (lf 5973385241) (lf 134148203511841) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 81367216078868) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915343) (lf 8855401011470265925660) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912455614661) (lf 9298276019115222040654) (lf 114912455614661) (lf 114912455614661)) (node (lf 14832853149) (lf 1071972167417741345) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 84664811470870) (lf 1056889) (lf 1056889))) (node (node (lf 7449468943) (lf 8855401012569777553438) (lf 7449468943) (lf 7449468943)) (node (lf 61028197556295) (lf 725160913396727822) (lf 61028197556295) (lf 61028197556295)) (node (lf 65978214719560) (lf 891789696731217932) (lf 65978214719560) (lf 65978214719560)) (node (lf 3490145) (lf 1071941381091786778) (lf 3490145) (lf 3490145)))) (node (node (node (lf 96217938927759) (lf 9371720687753653223440) (lf 1108013059601661988) (lf 96217938927759)) (node (lf 4228341787) (lf 9372062976718496792620) (lf 4228341787) (lf 4228341787)) (node (lf 119311307530437) (lf 84664811528218) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 945833992576598030) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14564139161) (lf 7895918118056491204636) (lf 9002920943954426413126) (lf 14564139161)) (node (lf 1548473) (lf 8855364999165921312826) (lf 1548473) (lf 1548473)) (node (lf 67626206978123) (lf 141300800766002) (lf 67626206978123) (lf 67626206978123)) (node (lf 68177976049722) (lf 9076491719979493965844) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 270365) (lf 8043555122140730982430) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 9298276023513268551766) (lf 1663051) (lf 1663051)) (node (lf 14967070935) (lf 1157562559160598638) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 127550328438806) (lf 3457297) (lf 3457297))) (node (node (lf 11879702673) (lf 9298059825442386935848) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 945844441963970574) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117024664621220008) (lf 7305793435686459179020) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3416479) (lf 8560172040397571784730) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 13423018128) (lf 1080971123556745246) (lf 9224416956638909235226) (lf 13423018128)) (node (lf 64325524299813) (lf 7527082324569524437036) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 1157532866306408468) (lf 14027448521) (lf 14027448521)) (node (lf 61580100878382) (lf 9002956940865608237068) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 11879456909) (lf 6862891440528599253016) (lf 1107994367903711282) (lf 11879456909)) (node (lf 4094074909) (lf 9372062977818008420398) (lf 4094074909) (lf 4094074909)) (node (lf 1761367) (lf 1098966830100152346) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 9002893891570336563214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8043618172539944263826) (lf 6862999529118679597084) (lf 9076897073632771997770) (lf 8043618172539944263826)) (node (lf 5637767237) (lf 9298077857433082495048) (lf 5637767237) (lf 5637767237)) (node (lf 138003542139035) (lf 1157560357318737988) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245757) (lf 1125981278890770452) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1450153) (lf 9297969747952281223198) (lf 1450153) (lf 1450153)) (node (lf 1679437) (lf 141303619682337) (lf 1679437) (lf 1679437)) (node (lf 2105567) (lf 666609714020384780) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 1107993268392067094) (lf 3391797) (lf 3391797)))) (node (node (node (lf 41784394776589) (lf 6420169578360718196752) (lf 891820483057057828) (lf 41784394776589)) (node (lf 93696104730989123407855638) (lf 7896107278036934131756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211795902611) (lf 1157562553120800788) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974385) (lf 9224038647673139658766) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 8855211858086892765208) (lf 1126030756914511922) (lf 99516339626131)) (node (lf 4228341815) (lf 9298239976024551850036) (lf 4228341815) (lf 4228341815)) (node (lf 135804653068487) (lf 111061479538724) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371592886) (lf 8781596013080202592270) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121506572230805) (lf 9150422815860589019164) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 8855419052257054507084) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241869909) (lf 1157560357452955718) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889951) (lf 7748542319452104507412) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 4094009381) (lf 8043681222930297585694) (lf 4094009381) (lf 4094009381)) (node (lf 121509793800333) (lf 891801246301208588) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925315) (lf 693631310845132812) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 1099005860212703254) (lf 3424597) (lf 3424597)))) (node (node (node (lf 918828892453732493) (lf 9297870661063897497616) (lf 1044946171204288548) (lf 918828892453732493)) (node (lf 16711622839) (lf 9371900847131911159852) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045651) (lf 141301337702422) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 7305604285601620901902) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 9298275989428408090648) (lf 9076743947946906239044) (lf 5838725143)) (node (lf 12819226783) (lf 9372062982216054931510) (lf 12819226783) (lf 12819226783)) (node (lf 14564384981) (lf 135247849357345) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238713) (lf 945837291111366676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431767) (lf 9371927859933582409756) (lf 52231030431767) (lf 52231030431767)) (node (lf 128107132035271) (lf 9371927890719907987540) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980353229) (lf 1157559258746617938) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 909811792090447894) (lf 2105593) (lf 2105593))) (node (node (lf 12819226767) (lf 9298140884738121613342) (lf 12819226767) (lf 12819226767)) (node (lf 61028197556239) (lf 1157509776159227918) (lf 61028197556239) (lf 61028197556239)) (node (lf 132506789388457) (lf 1071933684510392332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3482023) (lf 882790193923768346) (lf 3482023) (lf 3482023)))) (node (node (node (lf 113811198828687) (lf 7527109330774125920272) (lf 1126030756914511908) (lf 113811198828687)) (node (lf 8254873651) (lf 8855274920576303972398) (lf 8254873651) (lf 8254873651)) (node (lf 121510330785941) (lf 88521021210650) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028021) (lf 1107963581577854990) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50029859676187) (lf 9297870667660967264284) (lf 8781596043866528170054) (lf 50029859676187)) (node (lf 1515697) (lf 8855392020763685584954) (lf 1515697) (lf 1515697)) (node (lf 67626341195859) (lf 141302814277682) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578791643) (lf 891794094777729044) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319069) (lf 9371720695450234617886) (lf 1319069) (lf 1319069)) (node (lf 6040420427) (lf 9372026973210245202010) (lf 6040420427) (lf 6040420427)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 137447141048342) (lf 3424537) (lf 3424537))) (node (node (lf 11879653521) (lf 9150512894450206359592) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491791) (lf 1157555955648282638) (lf 131406606491791) (lf 131406606491791)) (node (lf 137454927306954) (lf 9002893890470824935436) (lf 137454927306954) (lf 137454927306954)) (node (lf 3539325) (lf 9224254827052323602458) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 1597587) (lf 3473791) (lf 9002902905366661087258) (lf 1597587)) (node (lf 3892740147) (lf 9372026945722454507560) (lf 3892740147) (lf 3892740147)) (node (lf 1712209) (lf 1125988427059118094) (lf 1712209) (lf 1712209)) (node (lf 8322416716) (lf 8560181039900245147660) (lf 8322416716) (lf 8322416716))) (node (node (lf 927837191354310794) (lf 8855364976076177129488) (lf 909834881834975282) (lf 927837191354310794)) (node (lf 138001528610971) (lf 9298077843139431333934) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311307415701) (lf 891801247240732698) (lf 119311307415701) (lf 119311307415701)) (node (lf 134705544077493) (lf 945833992576712718) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 87421711769747) (lf 7527046286976412385308) (lf 9076870049835984470086) (lf 87421711769747)) (node (lf 2105505) (lf 8855419042361449857082) (lf 2105505) (lf 2105505)) (node (lf 50033349713947) (lf 137449758998578) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034554964132026) (lf 1098959680723779604) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2953117733) (lf 8855220868584682405918) (lf 2953117733) (lf 2953117733)) (node (lf 129207314784459) (lf 9372063014101892137072) (lf 129207314784459) (lf 129207314784459)) (node (lf 778329) (lf 639588116256112652) (lf 778329) (lf 778329)) (node (lf 3391773) (lf 127550328553494) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403029131) (lf 1135039060579942512) (lf 9224470999834437779482) (lf 10403029131)) (node (lf 103366442524820) (lf 9371756731943835041836) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027432081) (lf 1157536164841340948) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735727) (lf 5682263785514463297550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 6420178589958019465240) (lf 1098989367538040882) (lf 14161240211)) (node (lf 12685107381) (lf 7896044232040197341236) (lf 12685107381) (lf 12685107381)) (node (lf 47834326425623) (lf 1157562553523453978) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538391) (lf 8560181040999756775438) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 9224471046013926146158) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 9298239987019668127816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610245001371) (lf 909835985037639750) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243729007) (lf 8781532965983954173972) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3959808045) (lf 9371765731446508404766) (lf 3959808045) (lf 3959808045)) (node (lf 5167996941) (lf 1157503178955145228) (lf 5167996941) (lf 5167996941)) (node (lf 1810593) (lf 9002677717688710758412) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 1098987168514752534) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293049483) (lf 9150287701274697891856) (lf 1098986069003108388) (lf 95118293049483)) (node (lf 3825655861) (lf 8043699245025388494892) (lf 3825655861) (lf 3825655861)) (node (lf 133605092909203) (lf 10804936726) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584161841) (lf 891790796242731022) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136316053) (lf 9297978751853001097240) (lf 7748524331441874059332) (lf 117110136316053)) (node (lf 8523341879) (lf 9298059833138968330294) (lf 8523341879) (lf 8523341879)) (node (lf 1108007568621101254) (lf 141301337702436) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440393785) (lf 9224416950041839468558) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117414157133615939724) (lf 8043699236229295472668) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 9298276018015710412876) (lf 57729259987013) (lf 57729259987013)) (node (lf 6241820701) (lf 1044946175029739594) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106302) (lf 9002956945263654748180) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103365905588364) (lf 8043708244528061857822) (lf 103365905588364) (lf 103365905588364)) (node (lf 990904631520952460) (lf 1157552656979132428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443547845) (lf 7748326142271943819276) (lf 16443547845) (lf 16443547845)) (node (lf 3391835) (lf 1126035154961088534) (lf 3391835) (lf 3391835)))) (node (node (node (lf 43432789811215) (lf 7527046280379342618640) (lf 1044950569250865188) (lf 43432789811215)) (node (lf 16711622825) (lf 8855419034664868462636) (lf 16711622825) (lf 16711622825)) (node (lf 64327403610181) (lf 134148203487254) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867061) (lf 9002704740385986658318) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48929945346069) (lf 6641539521041959993372) (lf 9224416979728653418564) (lf 48929945346069)) (node (lf 466993) (lf 9371846811632964010042) (lf 466993) (lf 466993)) (node (lf 16711885013) (lf 107762944606258) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1125981278890541076) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 6862945487022662680606) (lf 122606218076303) (lf 122606218076303)) (node (lf 128107132035269) (lf 9372081013107238862932) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523604059) (lf 1157559260223012968) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 1107970178647539734) (lf 3514795) (lf 3514795))) (node (node (lf 3288703017) (lf 9298275992726942973982) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 882794047180668942) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803241) (lf 891789696731332620) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424633) (lf 1071941381091901466) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 581655) (lf 878288799225069596) (lf 9002920919765170602010) (lf 581655)) (node (lf 64325255864371) (lf 7527055302971760164908) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 725164212334313492) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 7748542315054057996300) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512728588) (lf 9298239956233342550032) (lf 1107993268392067122) (lf 10035389081661512728588)) (node (lf 1126004373065261210) (lf 9298086850338686091310) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134704470204565) (lf 1157536165243994138) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 1107963581577969678) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407060603019) (lf 9297933718055750565916) (lf 9224480031222948347974) (lf 120407060603019)) (node (lf 1663171) (lf 9150666026733141884986) (lf 1663171) (lf 1663171)) (node (lf 104576584825608357357961242) (lf 1157536168062566468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615733) (lf 891794094777843732) (lf 8389615733) (lf 8389615733))) (node (node (lf 1425576) (lf 6862999530218191224862) (lf 1425576) (lf 1425576)) (node (lf 120410416439435) (lf 88520619204628) (lf 120410416439435) (lf 120410416439435)) (node (lf 729169) (lf 7748272099076415275020) (lf 729169) (lf 729169)) (node (lf 3522845) (lf 137447141163030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624369291) (lf 5829855753602429288464) (lf 111055640870948) (lf 13624369291)) (node (lf 134153036538004) (lf 7896044227642150830124) (lf 134153036538004) (lf 134153036538004)) (node (lf 1728595) (lf 1157552657516003348) (lf 1728595) (lf 1728595)) (node (lf 131407411798191) (lf 7305577264003856629774) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46731190542357) (lf 8855148807692109463576) (lf 1071972167417741362) (lf 46731190542357)) (node (lf 12685058221) (lf 9298077846437966217268) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215052822) (lf 107762944606244) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775308983) (lf 9224263827654508593166) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069837) (lf 7379535384781250838556) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026937276964839618) (lf 8855365009061525962828) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 138003407790235) (lf 1044943976006484038) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227967) (lf 7453376399873705295892) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 475182) (lf 7822257243650597011486) (lf 475182) (lf 475182)) (node (lf 5167947789) (lf 725164211797442572) (lf 5167947789) (lf 5167947789)) (node (lf 2105553) (lf 76969169567756) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 1098989367538040854) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112710479126669) (lf 6641539514444890226704) (lf 945864778902454308) (lf 112710479126669)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 8929206032956583854226) (lf 107760797122582) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731804336) (lf 1071934784021905422) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 954862087519248530) (lf 8855355973274968883224) (lf 9076689904751377694788) (lf 954862087519248530)) (node (lf 12819325111) (lf 9298122883533751631926) (lf 12819325111) (lf 12819325111)) (node (lf 8120901719) (lf 141302814277668) (lf 8120901719) (lf 8120901719)) (node (lf 66528305946681) (lf 9224480000436622770190) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 34636696870935) (lf 8043735265026314502172) (lf 34636696870935) (lf 34636696870935)) (node (lf 12101460473106039095364) (lf 9150666037728258162766) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14832853205) (lf 1157560357721391178) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 9224443974938138624020) (lf 2105473) (lf 2105473))) (node (node (lf 3288719375) (lf 9371873817837565493278) (lf 3288719375) (lf 3288719375)) (node (lf 61028331806795) (lf 1157560353560641548) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528037642281) (lf 9224065668171392303116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408225) (lf 909811792090529818) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43433863667727) (lf 8043555114444149587984) (lf 1126015363751493668) (lf 43433863667727)) (node (lf 67624059232283) (lf 9298239971626505338924) (lf 67624059232283) (lf 67624059232283)) (node (lf 102762089264516544363790356) (lf 141303753916438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68177774944308) (lf 882783596853886990) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 10330573028833030774804) (lf 7526983236581629083676) (lf 9224480030123436720196) (lf 10330573028833030774804)) (node (lf 1564849) (lf 9150503897146556252218) (lf 1564849) (lf 1564849)) (node (lf 16711884953) (lf 111055640870945) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 7305604288900155785236) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999903581619609742) (lf 6862963501421172195358) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 15638077641) (lf 9150666042126304673878) (lf 15638077641) (lf 15638077641)) (node (lf 8523604047) (lf 1157559260625666158) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 108856349065238) (lf 3375377) (lf 3375377))) (node (node (lf 7583703057) (lf 9297996775047603634216) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 1157533965415399438) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621449384) (lf 1098955282677383180) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3539321) (lf 7305793443383040573466) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 13490266257) (lf 878304192522305566) (lf 9224317877447106904090) (lf 13490266257)) (node (lf 29140480991253) (lf 9297942734051098345516) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 88520618557460) (lf 5436416017) (lf 5436416017)) (node (lf 69826438094895) (lf 9076707888363561631756) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9731956877) (lf 5829873772398985314328) (lf 1044943972181000242) (lf 9731956877)) (node (lf 4094124077) (lf 9150666020136072118318) (lf 4094124077) (lf 4094124077)) (node (lf 9002984002601856041108) (lf 1157552657918656538) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827109511255) (lf 7748515294555805351950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073868947) (lf 7527055294175667142684) (lf 9224416983027188301898) (lf 120409073868947)) (node (lf 46184589230149) (lf 9372062984415078187066) (lf 46184589230149) (lf 46184589230149)) (node (lf 121510733439131) (lf 1157555959272161348) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389566557) (lf 1071938082557018132) (lf 8389566557) (lf 8389566557))) (node (node (lf 57727649128485) (lf 8043591150937750011934) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 141301337702433) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1827037) (lf 9224011624975863758860) (lf 1827037) (lf 1827037)) (node (lf 3506473) (lf 1044942872669356054) (lf 3506473) (lf 3506473)))) (node (node (node (lf 42333143965709) (lf 9371630615761105649680) (lf 134148203626532) (lf 42333143965709)) (node (lf 65424767508503) (lf 9297996777246626889772) (lf 65424767508503) (lf 65424767508503)) (node (lf 6040485971) (lf 1157559254585868308) (lf 6040485971) (lf 6040485971)) (node (lf 1080995317913600174) (lf 8781316789903305113614) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 86321931657363) (lf 6641602569237720039448) (lf 1099005860212703282) (lf 86321931657363)) (node (lf 16980091053) (lf 8855419039062914973748) (lf 16980091053) (lf 16980091053)) (node (lf 122609976631495) (lf 108862456250404) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822294) (lf 9002920913168100835342) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 85837127663781805736230924) (lf 7896044218846057807900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5839069255) (lf 9298113888429124780108) (lf 5839069255) (lf 5839069255)) (node (lf 9224371956933029609626) (lf 1098987171535028294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711704186097745982) (lf 9002902902068126203924) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 368677) (lf 9150422816960100646942) (lf 368677) (lf 368677)) (node (lf 112713566560397) (lf 88520081686540) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990885) (lf 1044912086343401484) (lf 1990885) (lf 1990885)) (node (lf 3490121) (lf 1071972167417741334) (lf 3490121) (lf 3490121)))) (node (node (node (lf 918820095555379338) (lf 8043492064049366286352) (lf 1107994367903711268) (lf 918820095555379338)) (node (lf 12416639157) (lf 8043735273822407524396) (lf 12416639157) (lf 12416639157)) (node (lf 64327403610195) (lf 111061479538710) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 693632410356760590) (lf 16846332147) (lf 16846332147))) (node (node (lf 47830836387863) (lf 9371927857734559154200) (lf 9224281871739832057924) (lf 47830836387863)) (node (lf 12819292335) (lf 9298239977124063477814) (lf 12819292335) (lf 12819292335)) (node (lf 8120901705) (lf 134151224066084) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 882786895388655636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52231030431771) (lf 8855419025868775440412) (lf 52231030431771) (lf 52231030431771)) (node (lf 119310502125765) (lf 9372062995410194464846) (lf 119310502125765) (lf 119310502125765)) (node (lf 14832804045) (lf 1071972168693039186) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 84665750994966) (lf 1056881) (lf 1056881))) (node (node (lf 11142328850567662002190) (lf 9298122870339612098590) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 43435743043599) (lf 88520215674894) (lf 43435743043599) (lf 43435743043599)) (node (lf 65978214719528) (lf 909804095509135372) (lf 65978214719528) (lf 65978214719528)) (node (lf 3514795) (lf 1098962979258662938) (lf 3514795) (lf 3514795)))) (node (node (node (lf 113810124972175) (lf 7527055287578597376016) (lf 1126027458379579428) (lf 113810124972175)) (node (lf 8254906427) (lf 9372080991117006307372) (lf 8254906427) (lf 8254906427)) (node (lf 134704738771155) (lf 88521021095962) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 1044913185855143950) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878685320454292) (lf 8043492070646436053020) (lf 9076707920249398837318) (lf 972878685320454292)) (node (lf 1548465) (lf 9298086856935755857978) (lf 1548465) (lf 1548465)) (node (lf 51133398212635) (lf 115459526115378) (lf 51133398212635) (lf 51133398212635)) (node (lf 69277487677498) (lf 9224065672569438814228) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 270361) (lf 8855211861385427648542) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 9372081014206750490710) (lf 50033081294923) (lf 50033081294923)) (node (lf 14967070927) (lf 1157560360539963508) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 130849265975318) (lf 3490065) (lf 3490065))) (node (node (lf 16174686383) (lf 8855355982071061905448) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491847) (lf 1157540562485264398) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846282987) (lf 7748515293456293724172) (lf 16846282987) (lf 16846282987)) (node (lf 3441021) (lf 8781532969282489057306) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 13423149200) (lf 1135014319085289502) (lf 9003083049351756234778) (lf 13423149200)) (node (lf 64324987297813) (lf 7822230229749414133804) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948559) (lf 891794094777704468) (lf 16174948559) (lf 16174948559)) (node (lf 69276682272814) (lf 9224317869750525509644) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14026940557) (lf 7526974227183351070744) (lf 1126008766681628722) (lf 14026940557)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 48934106587207) (lf 1157559254988521498) (lf 48934106587207) (lf 48934106587207)) (node (lf 69277286588502) (lf 9076680867865308987406) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8043618172539944263818) (lf 7822230220953321111580) (lf 9224471026222716846154) (lf 8043618172539944263818)) (node (lf 117111747322053) (lf 8855365006862502707272) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610245066955) (lf 1126007669787672644) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067049149) (lf 7305793440084505690132) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15637815465) (lf 6863008537417445982238) (lf 15637815465) (lf 15637815465)) (node (lf 5436448843) (lf 141303753916449) (lf 5436448843) (lf 5436448843)) (node (lf 1826977) (lf 7231790286609372577804) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 1126007667169984534) (lf 3359031) (lf 3359031)))) (node (node (node (lf 41784394874893) (lf 6862891436130552741904) (lf 909834881834975268) (lf 41784394874893)) (node (lf 11437512784544570728470) (lf 9150485875051465343020) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 133605361361107) (lf 88521021014038) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211049) (lf 693632409685639182) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525670547) (lf 9371720692151699734552) (lf 1108019656671526962) (lf 117108525670547)) (node (lf 4228341807) (lf 9372026952319524274228) (lf 4228341807) (lf 4228341807)) (node (lf 9076798002144061571270) (lf 141300800765988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 9002956941965119864846) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 121506572230797) (lf 9297996768450533867548) (lf 121506572230797) (lf 121506572230797)) (node (lf 113263121064130) (lf 9298140910026889052236) (lf 113263121064130) (lf 113263121064130)) (node (lf 6241869901) (lf 1126008767151816774) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889919) (lf 8560199058696801173524) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3020201997) (lf 7600977379558972555294) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769924) (lf 1157533965281181708) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1990851) (lf 693631311784656908) (lf 1990851) (lf 1990851)) (node (lf 3359063) (lf 1126027458379579414) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1171471) (lf 9371657637358869921808) (lf 1071967769371164708) (lf 1171471)) (node (lf 12416622761) (lf 8855401020266358947884) (lf 12416622761) (lf 12416622761)) (node (lf 51132995624981) (lf 127554154201110) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 7453178238191565750286) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447049751) (lf 9372080980121890029592) (lf 9224317900536851087428) (lf 47832447049751)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (node (lf 14564384969) (lf 135248588226596) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 1044916484389912596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614550798358) (lf 9298239962830412316700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027399367) (lf 9150666041026793046100) (lf 14027399367) (lf 14027399367)) (node (lf 14832738461) (lf 1157560358258262098) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 945840589646282774) (lf 2105585) (lf 2105585))) (node (node (lf 16040583343) (lf 9371927861033094037534) (lf 16040583343) (lf 16040583343)) (node (lf 61028197523471) (lf 88520215789582) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835899593) (lf 1098955282677268492) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506545) (lf 891797393312727066) (lf 3506545) (lf 3506545)))) (node (node (node (lf 783713206245908618) (lf 7822257235954015617040) (lf 1108019656671526948) (lf 783713206245908618)) (node (lf 67623924949019) (lf 9297996778346138517550) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704470319301) (lf 141297579343898) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 1125977980355772430) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738724379) (lf 9371657643955939688476) (lf 9002956972751445442630) (lf 50031738724379)) (node (lf 1515681) (lf 8043744288718243676218) (lf 1515681) (lf 1515681)) (node (lf 52232909905947) (lf 141303216980018) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791611) (lf 909808493555646484) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1319065) (lf 6641611579735509680158) (lf 1319065) (lf 1319065)) (node (lf 6040436811) (lf 9298276025712291807322) (lf 6040436811) (lf 6040436811)) (node (lf 14967038111) (lf 5460875833932270125068) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 107756703334422) (lf 3473689) (lf 3473689))) (node (node (lf 16174686377) (lf 8855419032465845207080) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 1098966829294845966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533773) (lf 9076680866765797359628) (lf 8389533773) (lf 8389533773)) (node (lf 3359103) (lf 7453376403172240179226) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 13020315786) (lf 3506559) (lf 9076689881661633511450) (lf 13020315786)) (node (lf 3892756531) (lf 9298275998224501112872) (lf 3892756531) (lf 3892756531)) (node (lf 5436465229) (lf 1157562552718147598) (lf 5436465229) (lf 5436465229)) (node (lf 8322416684) (lf 8781541968785162420236) (lf 8322416684) (lf 8322416684))) (node (node (lf 1187857) (lf 9371900831738748370960) (lf 945863679390810162) (lf 1187857)) (node (lf 104466222637210) (lf 8043708253324154880046) (lf 104466222637210) (lf 104466222637210)) (node (lf 134705007206597) (lf 891797397272313882) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 1044913185855258638) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 102814874558611) (lf 8043555121041219354652) (lf 9224444002425929318470) (lf 102814874558611)) (node (lf 9445588753034933305504) (lf 9150566947541339553850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626072694811) (lf 141304022384690) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 1107966880112738324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3489988645) (lf 9150368773764572102686) (lf 3489988645) (lf 3489988645)) (node (lf 120410282221707) (lf 9372081028500401651824) (lf 120410282221707) (lf 120410282221707)) (node (lf 778321) (lf 7231763265011608305676) (lf 778321) (lf 778321)) (node (lf 3440925) (lf 130849266090006) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624254603) (lf 1144046259834699888) (lf 9224480007033692536858) (lf 13624254603)) (node (lf 134153036562613) (lf 9371765739143089799212) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 945844442366623764) (lf 16174948553) (lf 16174948553)) (node (lf 132507191861423) (lf 666610812592488462) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 115459056894099) (lf 6862900447727854010392) (lf 1107996566926999602) (lf 115459056894099)) (node (lf 12685107373) (lf 8043618184630142189620) (lf 12685107373) (lf 12685107373)) (node (lf 65426781003799) (lf 10804936740) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 8781541969884674048014) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 33537051025429) (lf 7896026204447548293148) (lf 33537051025429) (lf 33537051025429)) (node (lf 954875284611965122) (lf 9372026963314640552008) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 138003407855819) (lf 1157536168196784198) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243728991) (lf 9002893894868871446548) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3892690988) (lf 7379535385880762466334) (lf 3892690988) (lf 3892690988)) (node (lf 5436448837) (lf 725160913262510092) (lf 5436448837) (lf 5436448837)) (node (lf 1777873) (lf 9224038646573628030988) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 1126008766681628694) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479093899) (lf 9371648630159615164432) (lf 1107993268392067108) (lf 112710479093899)) (node (lf 3825655833) (lf 8855355984270085161004) (lf 3825655833) (lf 3825655833)) (node (lf 8929206034056162730178) (lf 17247387670) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991730552880) (lf 909805195020648462) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 810733705035423890) (lf 9371765728147973521432) (lf 8560181070686570725444) (lf 810733705035423890)) (node (lf 4228243487) (lf 9371846809433940754486) (lf 4228243487) (lf 4228243487)) (node (lf 1108007568553951430) (lf 127550328438817) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295513) (lf 9003083042754686468110) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8117414157133615890572) (lf 8855355975473992138780) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874311) (lf 9372081008709192351820) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389369933) (lf 1157552661139882058) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 9224317874148572020756) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12617883788) (lf 8855364983772758523934) (lf 12617883788) (lf 12617883788)) (node (lf 990906280989720716) (lf 1157555955514064908) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 134155989721284) (lf 8559982881516640485388) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490139) (lf 84665751076890) (lf 3490139) (lf 3490139)))) (node (node (node (lf 43433863553039) (lf 7600833256674315042832) (lf 1071972167417741348) (lf 43433863553039)) (node (lf 16711622809) (lf 9298140892434703007788) (lf 16711622809) (lf 16711622809)) (node (lf 64327672045637) (lf 134151224066070) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 9076491716680959082510) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 48932092846101) (lf 6715326497336932417564) (lf 9003083072441500418116) (lf 48932092846101)) (node (lf 96718788214909369626001440) (lf 7822338323837052616762) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564368537) (lf 141300398063666) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979483) (lf 693635708891643924) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 999887088878043278) (lf 8043537107742221467678) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 14027399365) (lf 8855419057754612645974) (lf 14027399365) (lf 14027399365)) (node (lf 6376087583) (lf 1157560359734657128) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 1125984577425457174) (lf 3547567) (lf 3547567))) (node (node (lf 3288702993) (lf 9372080983420424912926) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 882783600947789838) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789159081) (lf 909804095509250060) (lf 132506789159081) (lf 132506789159081)) (node (lf 3449251) (lf 1098962979258777626) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 144040721039374) (lf 878304192388087836) (lf 8560235090792355086362) (lf 144040721039374)) (node (lf 33538661834789) (lf 7600842279266732589100) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 1157509776561881108) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 8560199054298754662412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072140) (lf 9372026932528314974224) (lf 1126007667169984562) (lf 82209907429036952849072140)) (node (lf 137451571470490) (lf 9371873826633658515502) (lf 137451571470490) (lf 137451571470490)) (node (lf 9003002018649834406084) (lf 945844442769276954) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 1125977980355887118) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120409073885339) (lf 9371720694350722990108) (lf 8560235117180634153034) (lf 120409073885339)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 104576584825608357357895706) (lf 945863684692525124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 909808493555761172) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1491112) (lf 7527082316872943042590) (lf 1491112) (lf 1491112)) (node (lf 129207314768011) (lf 88521021857818) (lf 129207314768011) (lf 129207314768011)) (node (lf 1056857) (lf 8559928838321111941132) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 891820483057057814) (lf 3359007) (lf 3359007)))) (node (node (node (lf 909811796654784651) (lf 6346364587667236257808) (lf 115454224252964) (lf 909811796654784651)) (node (lf 1098981675520925844) (lf 8043618180232095678508) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 50033618231379) (lf 1071945231933227028) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773255855) (lf 7453151216593801478158) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 9150296712871999160344) (lf 1098993765584617522) (lf 46732801155093)) (node (lf 12685058205) (lf 7896161325630509187124) (lf 12685058205) (lf 12685058205)) (node (lf 119311441748167) (lf 107760797122596) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 7748542316153569624078) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 51131384569877) (lf 7527109337371195686940) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 9298086866831360507980) (lf 1630279) (lf 1630279)) (node (lf 9224371956933029675210) (lf 1157552660871446598) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634747998) (lf 7748524305053594992660) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1417261) (lf 7896044219945569435678) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1157509776025010188) (lf 114912724082885) (lf 114912724082885)) (node (lf 1712289) (lf 891789696731103244) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 1107996566926999574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 6862900443329807499280) (lf 1044943972181000228) (lf 112711552868493)) (node (lf 3825541145) (lf 8855364991469339918380) (lf 3825541145) (lf 3825541145)) (node (lf 8929206034056095482002) (lf 141300398063638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731607728) (lf 1098956382188781582) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 954862087519273109) (lf 9298077831044803428376) (lf 9224263857341322543172) (lf 954862087519273109)) (node (lf 12819325103) (lf 9371909859828724056118) (lf 12819325103) (lf 12819325103)) (node (lf 5973401625) (lf 130852689133604) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950812216) (lf 693635708220522516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915351) (lf 9371900838335818137628) (lf 52228882915351) (lf 52228882915351)) (node (lf 12101532535098593321030) (lf 9298239990318203011150) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14832853197) (lf 1157562556744679498) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 9076897043945958047764) (lf 1056895) (lf 1056895))) (node (node (lf 7449485359) (lf 8043735266125826129950) (lf 7449485359) (lf 7449485359)) (node (lf 44535523139599) (lf 1125988426924900364) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129453998121) (lf 76969169682444) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440993) (lf 945840589646364698) (lf 3440993) (lf 3440993)))) (node (node (node (lf 96216999387275) (lf 8855211853688846254096) (lf 1071984262045827108) (lf 96216999387275)) (node (lf 4228341811) (lf 9372026947921477763116) (lf 4228341811) (lf 4228341811)) (node (lf 102762974726248130400632852) (lf 137449758998550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 65978550091828) (lf 891790796242845710) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 12416393365) (lf 7600770212876601507868) (lf 7748542346939895201862) (lf 12416393365)) (node (lf 1564833) (lf 9298077849736501100602) (lf 1564833) (lf 1564833)) (node (lf 1794139) (lf 111061479538738) (lf 1794139) (lf 1794139)) (node (lf 69277555056730) (lf 8559982885914686996500) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1318945) (lf 7379472335485979164702) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 9298239994716249522262) (lf 15638143177) (lf 15638143177)) (node (lf 6375989279) (lf 1157560360137310318) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 111055640756246) (lf 3408145) (lf 3408145))) (node (node (lf 11879702701) (lf 9371783751342576058408) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 909815644944941070) (lf 131406606491851) (lf 131406606491851)) (node (lf 1080992018976014504) (lf 1107962482066341900) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375485) (lf 7453367395972985421850) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 13490266265) (lf 927848736225869854) (lf 9003056027753991962650) (lf 13490266265)) (node (lf 64324987412517) (lf 9371729710346070769708) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 141297176690708) (lf 7583965201) (lf 7583965201)) (node (lf 69276749652046) (lf 9224281840953506480140) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 97316511015053) (lf 6346382606463792283672) (lf 1071965570347876402) (lf 97316511015053)) (node (lf 4094124061) (lf 9298239972726016966702) (lf 4094124061) (lf 4094124061)) (node (lf 9003002017000365523092) (lf 1071945232335880218) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 8560172033800502018062) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6862900449933387776138) (lf 7600842270470639566876) (lf 9003083075740035301450) (lf 6862900449933387776138)) (node (lf 5100863557) (lf 9372080998813587701818) (lf 5100863557) (lf 5100863557)) (node (lf 138003542139083) (lf 1098986072023400516) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389566525) (lf 1098959680723894292) (lf 8389566525) (lf 8389566525))) (node (node (lf 57728185999397) (lf 8855247890182446678046) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058123378647646346) (lf 141302814277665) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1827033) (lf 666609712141336588) (lf 1827033) (lf 1827033)) (node (lf 3359023) (lf 1071964470836232214) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 135247849472036) (lf 42334217707533)) (node (lf 65425170161715) (lf 9371783753541599313964) (lf 65425170161715) (lf 65425170161715)) (node (lf 6040502355) (lf 1157560354097512468) (lf 6040502355) (lf 6040502355)) (node (lf 1144046262788145326) (lf 9002677718788222386190) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 99516071190675) (lf 6862963498122637312024) (lf 1099009158747635762) (lf 99516071190675)) (node (lf 16980091037) (lf 9298140896832749518900) (lf 16980091037) (lf 16980091037)) (node (lf 135804653068499) (lf 108860308766756) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371822262) (lf 9076707889463073259534) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 86322065875085) (lf 8043618171436002656284) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839118407) (lf 8855401037858544992332) (lf 5839118407) (lf 5839118407)) (node (lf 9224362949183415074970) (lf 1157559257941311558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711701987074490430) (lf 9076689878363098628116) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 499757) (lf 9297996769550045495326) (lf 499757) (lf 499757)) (node (lf 121509793849485) (lf 882794047046451212) (lf 121509793849485) (lf 121509793849485)) (node (lf 1876163) (lf 1071933684510277644) (lf 1876163) (lf 1876163)) (node (lf 3539273) (lf 1098993765584617494) (lf 3539273) (lf 3539273)))) (node (node (node (lf 918828891648401546) (lf 8855148803294062952464) (lf 1126008766681628708) (lf 918828891648401546)) (node (lf 12416639145) (lf 9150539918246993887276) (lf 12416639145) (lf 12416639145)) (node (lf 48933972369429) (lf 141300800765974) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 693632411296284686) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838675991) (lf 9150666008041444212760) (lf 8560235113882099269700) (lf 5838675991)) (node (lf 12819292319) (lf 9372026953419035902006) (lf 12819292319) (lf 12819292319)) (node (lf 5973286937) (lf 134149076582436) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554777) (lf 891794094777614356) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 34636696838159) (lf 9150566931048665137180) (lf 34636696838159) (lf 34636696838159)) (node (lf 128106595147973) (lf 9372081009808703979598) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980353237) (lf 1157555960211685458) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 882790193923571734) (lf 2105599) (lf 2105599))) (node (node (lf 11879702671) (lf 8855419026968287068190) (lf 11879702671) (lf 11879702671)) (node (lf 61029271330891) (lf 141296773808142) (lf 61029271330891) (lf 61029271330891)) (node (lf 61579698176040) (lf 945832893064970252) (lf 61579698176040) (lf 61579698176040)) (node (lf 3539297) (lf 1107970178647621658) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113811198713999) (lf 7822230214356251344912) (lf 1099009158747635748) (lf 113811198713999)) (node (lf 67624193450011) (lf 7600896323561772761134) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510330785989) (lf 84671052677146) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028069) (lf 1071934784022020110) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 8855148809891132719132) (lf 9224281872839343685702) (lf 1269787)) (node (lf 1548449) (lf 9371873833230728282170) (lf 1548449) (lf 1548449)) (node (lf 67626206978075) (lf 141301337702450) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 81367216193556) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270353) (lf 9150359766565317345310) (lf 270353) (lf 270353)) (node (lf 49483258363979) (lf 9150666044325327929434) (lf 49483258363979) (lf 49483258363979)) (node (lf 14967070879) (lf 1157562559563251828) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 134148203511830) (lf 3522833) (lf 3522833))) (node (node (lf 11879686313) (lf 9298077839840896450600) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 1157552657113350158) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040943819) (lf 8560172032700990390284) (lf 16040943819) (lf 16040943819)) (node (lf 3473789) (lf 9002893898167406329882) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 13423149208) (lf 878300894926897196) (lf 9076870025646728658970) (lf 13423149208)) (node (lf 93091568025198314593337364) (lf 8855247897879028072492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448465) (lf 891801246838079508) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735787) (lf 9224443970540092112908) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850316) (lf 7895909108658213191704) (lf 945866977925742642) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 7822239241346715402292) (lf 4094009373) (lf 4094009373)) (node (lf 48934106587159) (lf 1107974029354909722) (lf 48934106587159) (lf 48934106587159)) (node (lf 69277286588470) (lf 9224254820455253835790) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 8043618171440365453450) (lf 8043591149838238384156) (lf 8781695129655400267858) (lf 8043618171440365453450)) (node (lf 125907840344261) (lf 9150512912042392404040) (lf 125907840344261) (lf 125907840344261)) (node (lf 138003676356819) (lf 1157562556342026308) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606779068) (lf 7453367392674450538516) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1515689) (lf 8043600158137004769310) (lf 1515689) (lf 1515689)) (node (lf 5167996997) (lf 141304022384673) (lf 5167996997) (lf 5167996997)) (node (lf 1810649) (lf 7305577262904345001996) (lf 1810649) (lf 1810649)) (node (lf 3522871) (lf 909835981346619414) (lf 3522871) (lf 3522871)))) (node (node (node (lf 86321394720907) (lf 7600761199080276983824) (lf 945863679390810148) (lf 86321394720907)) (node (lf 16577405111) (lf 9371846803936382615596) (lf 16577405111) (lf 16577405111)) (node (lf 120410819158163) (lf 141297579147286) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584211025) (lf 78067741671438) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136283283) (lf 6862999526919656341528) (lf 1126034055449444402) (lf 117110136283283)) (node (lf 4228341791) (lf 9372080995515052818484) (lf 4228341791) (lf 4228341791)) (node (lf 999917878962176198) (lf 115454224138273) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2039929) (lf 9076743918260092289038) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 9371783744745506291740) (lf 103914386137229) (lf 103914386137229)) (node (lf 117661167575234) (lf 9150666036628746534988) (lf 117661167575234) (lf 117661167575234)) (node (lf 8389369947) (lf 1157562556476244038) (lf 8389369947) (lf 8389369947)) (node (lf 140204578824415) (lf 9002920916466635718676) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103365905588364) (lf 8043699237328807100446) (lf 103365905588364) (lf 103365905588364)) (node (lf 8117504253868195217548) (lf 909815644810723340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 133056612303042) (lf 7231817308207136849932) (lf 133056612303042) (lf 133056612303042)) (node (lf 3424599) (lf 1126030756914511894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2080514063) (lf 6420241635954756255760) (lf 1098989367538040868) (lf 2080514063)) (node (lf 12416622745) (lf 9150548925446248644652) (lf 12416622745) (lf 12416622745)) (node (lf 64327135158341) (lf 141302814277654) (lf 64327135158341) (lf 64327135158341)) (node (lf 1126035163149394130) (lf 7748326143371455447054) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 5838921751) (lf 6198817663272125448220) (lf 8781695121958818873412) (lf 5838921751)) (node (lf 516153) (lf 7896107285733515526202) (lf 516153) (lf 516153)) (node (lf 16711885015) (lf 141303753916452) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 1071938082556788756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550798350) (lf 9372026939125384740892) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107668906183) (lf 9298239993616737894484) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980353181) (lf 1126015366369067090) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 1044919782924828694) (lf 3416479) (lf 3416479))) (node (node (lf 16040452239) (lf 9150666011339979096094) (lf 16040452239) (lf 16040452239)) (node (lf 114912858300615) (lf 141296773922830) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899561) (lf 1107962482066227212) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539313) (lf 909811792090644506) (lf 3539313) (lf 3539313)))) (node (node (node (lf 927828394321764490) (lf 8043618164838932889616) (lf 1126034055449444388) (lf 927828394321764490)) (node (lf 8254873627) (lf 9371783754641110941742) (lf 8254873627) (lf 8254873627)) (node (lf 117112149942421) (lf 882794047985975322) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 882783596854001678) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50031738740763) (lf 8043537106642709839900) (lf 9076743949046417866822) (lf 50031738740763)) (node (lf 2105529) (lf 8855401027962940342330) (lf 2105529) (lf 2105529)) (node (lf 52232909840411) (lf 134151224066098) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134042) (lf 945837291111481364) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319057) (lf 6862972508620426952734) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 9372063002007264231514) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114587343) (lf 639588114377064460) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 108856349179926) (lf 3490073) (lf 3490073))) (node (node (lf 32439284441139) (lf 9298140890235679752232) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 1157559254183215118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533741) (lf 9224254819355742208012) (lf 8389533741) (lf 8389533741)) (node (lf 3383707) (lf 7748524308352129875994) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p40783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc0e28a4c959303b4563c7850fe61de2550c7630fb1289e18182f9038127a6369835112571fa4463c7db0f651a4634885b50d1520863ae87590eae2b7456b916f0eae1d7456b875915ba2084910487981521262410c7570eb62b6c41088c704a605d44f48ac709aa1d7456b8413134a00c4028804f125621e40f6921d0ede1dc43b9875f0ec21d8c3c2877b0f521f448b880ea934b0c0c17c81c8904320843ab875b15b60c0c17c8ac91596289c06280c3154224ac12689a503912b2e41087570eb62b6c3ac8add0cca2a840628a2695931d5c3ae8ad70eb245bc56e49a580621d5c3ae8ad70eb62b6c4f48ac70b9613543ac8add134a17f443c804f1591289e2d4830505fe03d2410c7570eba2b5c3ad8adb13d22b1c2e5875915ba20845658663144e2b3e19591ab0b8a3592513c7571596168c2d687570eb22b743ae8ad713d22b1c2fe8ac9078e00c41de80270eb62b6c2e588210b520c1417f85ff144e013c028887912562b3c129824d118e2a8400380b701e9487e2e2832ca417009c00349a58eb21d5c56e82a30a961d7456b841703da05dc3ad8adb0e9a0c144d24acf8eb21d5c56e82a30a961d7456b841703da05dc3ad8adb0e9a0c1433184d1134b1b4c3f187e50ebe1d843c287710f9e04cc047859301ee054c02e91ef134927a63ab875d15ae1d6456e92210eae1d7456b875b15b62b3c2e689e9002a21e400b88c7244e489490f920aa44700b4003521f8eae1d7456b84170eb62b6c26c81750eb22b7401880930ede1dc43b9875f0ec21d8c3c2877b0f521f440759171125601448b751718eb21d5c56e874d0b360c14178854b0546164c09982e702b603dc8b84acf8eae1d6c56d875d15ae1d6456e88210b5a16a42d185ff0bfa289c564922d2452488c1de83c7004e00c4027805110f224ac0bb81ed0a960a8c90e876f0ebe1e1409981350152487c24884cd159e10ec003522d8eae1d6c9138adaa457012400352298eae1d6c56d8acb09a21d6456e86630e9a1b4c3f287610ee21d7456b85fd159217fc513830305f248940e4921d8062013c43c81772439489e128825313d2005c463522583d607b44f4801510f1488e3ab875d15ae1d6456e831d244317f4564521f81ee1d5c3ad8adb0eba2b5c3ac8add0e9a16b42d485a3060a0be405484990286198449586d3024a1f942ff85fd0ec2289c5648771078e013c43c81ed243b105c049521b8fc648663f987f0a42f11bc3dc87e28f031d9c3c0521599f609ec6b552138dd63292908cd7704f63402907d18f0fc548362d1830505f2051c0508144a4171d5c3ae8ad70eb22b7418182f90bfe07145135209814a001a903cd3f07a635ca902c0290241480e1448120a4030e841bd51ff814a47f60148006a3f708740c451f98eae15fc2d851f78aa604340a251f5a3ea0a6414a890ca3eb240c150893ca3e71d4c26685610b2547c61858340a38f166c3ab91c6a3df0bc42cd816aa3db042c0838006a3d7009402b51df8b261ccc3fe87caa39f05ec2a991de95bf09343a982930dda473a560cac101ba2b7a8f4d1d50a61479e32a85bea3cb009400351df8aea16c208ec4e30925046e08e80010235472e184841b0aea477c8e585b106fe138c19646518eba109c3284bb9976e2ee418351e38cb2090a8f0c75d0ca1477e2a6854f065947766098c11060d476e05080c6a3b31e9417351d78c7a186a8e5c41b239616c28eac4490896197429a51d386fe0f0a8e8c3090655473e39991b5a36a0b9a8e6c6530d6d472e1aa83fea3930c2c00351c787fe100c2fb8632a38b17ec2df51c3804a014a8e0c6590d6946fe3b387d6a37b1d843f251bb8b261e143f987cc88db14ec2b0846ca37305ec2ae8051028911b6264842f0b2611b43e687b98fe61ee23e9c7650fa6164a8dbc59707fd46d63d187fd8ffe1ff28d9c37f0a6146c6836850520c546be27486e0a35b32c46568306a357170c19551a989a211c28d3c48d044d46962f486e2a3472ecc5d88306a3430c742474ce199c2338c183519f8cb216fa8cec2ad044d466e2ad8720a3330b7439c81e0a32f0b34143518b8612462a8cac7390d791e863ff87a0a32717d42df47378e9e1cda8c8c7510a960b9c09a87a5231f1fcc3c2518d8eaa191c17387d90fb61ea28c5c47f089946262c987c30ffe1f2a3dec7ff0f79461e3ae87590eae2d5c3088b4ea30b1d6450a8a84a307166c18282f1022605a28c0c3c906f945fe3448492a2fb0f541be517b86860d141948d1aa2f3195434351778bea45d63ae87570c6145ce10b8188a2e305a44d2516f8bfe289a8b6c30d076a0cb28b5c0bf000d45a60928100a2cf126c21b51658cce10d28b1c3570bd5458622f831aa2bf1a5421b515d850e1c028adcd6f07a634ea8acc0af1869455e1d2837aa2ab049405951538146001a8a7c75b0eb20bfc17c8689229e08928a8c2170409453e3ad875909021a1a8a6c2190409452e1cd837aa27b0f4c1be4a158eba1d6489e8a14a2930e7c1bd51478eb61d5c25c86b4a28b09e41035143804602540405141863a0ef289fcbed226a2ef289ec75d0eb218043018a96942b28542fe8a12a2770be41788286a2730f4c30d5137824a00f289ac5bb225d44ce0d59131836a3342897c023000d44b625f86b4a25718043018b78a253006c04a83c2a24f16b42d4833b06e1) (ReplayFast.packedGroup 6 0x3ec3ac8b870546152c0b985a905fe0be407a80a902621e0c3b487c30a1e1d9e37286eb24cd0ea63ac87570eba2e1c151854b02e61dbc2d685a90b460c1417f83a90fc6236407a80a90ece04c464e878b24721d943fc8a6f078d1f8e3c287570eba0bc42cd830502d2278c06a875b170a13641d484ef0eb22e1c151854b02e61f8c5b08663015a04c43c38761086e1eec23743a987520e1c91c43a987521fd63ab875d0fe3209c00347e38eae1d74178859b0f0a0c140b489e30eb22e1c3ad8b850e9a16a42d184d904a603545b88439098214cc34986e50ebe1984332848f234e2af23afc2a30a961c6490d86ce87531d5c3ae82f10b361e14182816913c603e4588814f0eb22e1c151854b0eb62e143a685a905f20a2c3728527014e02a41d48b61017e02e455e88d90cca093426c80d50e322dc43f884c10ebe1a4c3f186ce87531d643ab875d170e0a8c2a581730ede1d6c5c2874d0cc6134438c87f10fea1fe43af87610eca1de43e687bb0f16164c238924d07522b2c1bf8b51081a10244478b27002a004c50288d904a203b2537c2a30a961d342d1859b0cc2171493892288f0b1e143ab875d0ede0be418181c914de06f462152598ede0c0c17c81c52459483e2d685a306060be40169159838a2b1e1e187a5a45a29323cdc5a9060a0bfc05c80f48f0b2eac3b7c7590eae1d745c3875b170a00c43b788d902ea13641299259157a1e1456387850eae1d7490789e30ede23640ba88270b460c1417c87a5028603dc01291ed0f36001c58887ef02120afc3b48b7b0f1e159c0ae47a58f0a1d643ab875d170e1d6c5c29259157a199441387a5000e489c635479b8eb21d5c3ae8b870eb62e1492c8abd0cca0a74413874d004a47b40038b1102122dec29f86eb0e311e163ac87570eba2e1c3ad8b8524b22af4332920f13c61dbc46c825309b200c4413874d05fe0bc406a80d316e2208412186930d621b3c3f1875f0f0a49cc4af879b004a04dc00380a522b249b42e28688a4e705d42a580ab24991e6e3ab875b0eba2e143b788d904a613643a68759170e496455e8665241e278c069882105fe0bc412186930d9e1f8c3af87f10f360a7441385a3060a0be40a180a9043e1e940039227017a32745b085430e321b9413e92668f4b1d643ab875d0f4a2e1a909c0fb2425497e0e0805aa4b3497c17f82f9031e498433092590449490e0ba9242a4b31d5c3ad875d170a1dbc46c84d902ea1d3417f82f10152496292fc2ff24be498c054819304121d5c3ae920f13c61d6c5c2876f11b213640ba874d05fe0bc4330927301a6208492cc2430d264962939c187188547363ad8757239949c63ad875908fa499632b86868ef71f9c3bd520f85fe0bc4932920f048549be66c8c35042a3402907d23b0eae1d74413920f000d49b63ad87590b52168c8ac84910d21483e3ab875d104e48ec178859b060a05a493580f70d261d6c5c2876f11b2094c26c817500621d645c3874d24d202944af91590a960a8c3308133241e1b3a935c0a1000d499691d87570eba1dbc46c88270eb6499435b86530cb6456400380a124d545663ac87570eba2e1c3ad8b850b52168c17f82f90452124c8ac5265904248ec3ab875d104e49940034ac792be152c055924d158e03a23d3c7a705cd49963ab875b0eba2e142d4859b060a0bc4932869916e213040528168a4770c14011923aa4cb1d5c3ae876f11b216a42cd926b014a31b42609264a4d7166c18282f102d149a62d1830505f204140a1526785162c42932c0d916e1498e17f82f90449498617f925f85f2089a8accb6122b22af292ec5c30bd5471e3ae87570b5a471c31b525b82ea03b40498b9b8ef61f9c3b8479f82ea1f943f587610eca1dc43d3877f011e0b9c0ab80e88ecf1d643ab875d170e1d6c5c286630cca2d840628abc847b1fb411e87670f3d1e763ff879c8edf00c43ae8757104e1dbc003830505fe16a407a80a90eb21d5c3ae8b870eb62e143a685a30b360bc405080a3017202dc05a816916c22af4348895f13c6150c331829d1736493464e878b01f61d945bd87f9245314cc37287188edf0c1417f85a901ea02a43ac87570eba2e1c2cd82f1004605b44f1876f12be1e960238045245229323b7c171004a00c43ac87570eba2e1c3ad8b850e9a0be42a582a3249a1e143af87a5144e29bc3b78a0504a2079417382c3057e20848cb8b108edf1d5c3ae801700222c9c44781e7082a05cc3b78092a37746ec099525984a61b3c07687eb24af1f543bf52558056001a929c75d0eae077c31952519a5e351c1e98d62a49f02848fe524d854604d2925c0a30895492692387ca8ec71d8c3b952478ffe1e3a922c5a90b36028c25f524381da2b1c09a524184621a8a91fc75b0eae194c35a923d893610ca91dc02523dd48e6526922f944e48b63ae87590eae48b49178b86a46f140c21b52358b721a1a919cd1b073e3532918c75b0eb21d5c5c4869916e948be3008a74a45b1d743ab85fd2453180c53752278eb61d6405e80bb0d21489617f82f1048545663329158a34f0bfc17c91a7044948861b58328a43b1d743ad81a30bd945c63b38776a2df052c5fb4a4d944e29325a1c26903552b6e2968c9495af1d6c3ac85a90b461a243488657092129363ab875d16861d645a385ff14992b2e17c83030eae1d745a18759168e)) (q (ReplayFast.packedGroup 6 0x13145ba49e98eb627a2593c6530d6927a63ae85ea8d0b34bc62f84a51aa10cae3ab87590d0a2afc1959262934b1d643ab923b004a008c4f3916f19291d8618285a905fe03d446e46858eb21d5c342832b0cc21d6c5c483a90e9a08241268ad7062226943b08b2a934b104c2e584d513d11d86342832b15ae1d643ad8691063a48e2342c7590eae1a145138a748d0b1d5c3ac89a50ec20cac41483050b460be43428add828629be01292088d0b26942e081af0b8a16b42d18acb077a009c02987590eae258c5378685157e0cac3ad8b8907522b7459585cb199a30b40c080ab1412004446e4add8b821d643ab875b17120ea400a8a6f14121a142e68abf03023332565c7590eae0ea43008b46934b17144d291cc94df0be419582ff0eb21d6c59347618b8a0cac3ac875b0b52168c17f82f90d171244593432b8eb21d5c3ad8b8910520ea42d685a90b4648e43458761065616cc2da85c50b822b2c1de8371004e2cac00385cb01464914697846d9aa2317c2528b74870f195c8a7432ba43a1d643ab868b06561d8453a875b17120ea42d685a906e22cac2e58a0486571a2c3b0923901521d643ab882907521d6c3a685a90b46166c1888baf091a2d94343832b0caa194c1b58387097a2e045ba842f172a3544321846c8f3f123419543878a5e14cc1c3926a8ecb2b7435d8c428d17269491c80a90cc21d643ab875b171220a41d483050b360bc40188049009e0144449896303da105c3b28007014605a44f386990ca61e7c5b2868b09a202dc46e825324b51e7e05186990d260ea420b81ed01521d643ab875b17121d3405f80b9157e2374126829b09b21e7c367495f8ca61eee2e085be8ecb1d5c3ac9239009220a49354761a47206fc01887590eae1d9401380470ec229d44af87bb140b06d4666495fa4721d743ad85ad0b4617042f5835707791eee3ac87570eb62e2491c83a90b5a168c2e58b2b0f170d641de476187521d5c5029239015219841d4875b0eae16b42d181730a960a8c09a87870bfe1d841de8a730f760c4424691a914b51d961858661037e1da405480310eb21d5c3a685a30b360c1417c82f1000e489c051816912be29d448782a302e6152c09a878b0eca1fe438c86e5051614cc537495f85e2166c182816907521d643ab85ff12c6279c34c865312bd1a663ac87570eb62e242d4859b05fe0bc4260824316ea208434c80dd18d9257e3ac875705e2166c1828169075217fc4f3875b0d6a126c4af9183836a33124afc95f036a31e24afc0fb086d1da6012926a837f0c2c4af81bf24d61da2593c2250d211da62d185ad134a478c3d2830b164e208417f82f12306090c3298acb0eb61d5c35a85c50eb21a1c18e876907020f0a909c30b06b20ca28f1c9a523c52c9e4d28b2723c72ebc8e6c7a5230716b48acc5a3078d2ebe2e29270964f08c48e6830505fe16a407a89a50752166c2608baf188617fc3ad875714e6298c34c8b2698871d643ab9231164e2dd25d7c3a90eb21d5c45e85ff11b92e16329923f08a21a1a5bdc7d50f152dc632985be96a30d6400f4b2781b231b20dfd13b037d2b2e2d685a3159616fa585c5c50b7d209e413895b127e03fc47e4827904e26e407d8b0a9623326431e8c94959717141e34ac9861616fa0dfcac913de06fa564c5a305f21d643ab85ad0606195438085f922b106fe17c8303037e0ea43ac8757162e17fc51b4ac7863a0f1a4f7c9ef04fe09e4683495f86060be40e2895e957b03fc65249ef994a09ec63e495f92be27ba537c7590eae29d44bd8a69242628da4afc02b12bd27be907830305e226944af87a5070e0e0c1c4917503c2168c17c8305028a0ea43ac875713de258c502c5ff121d27be18291ef0b5a0c0c04f83a90eb21d5c4f785ff11262a745ab803300ce2e924f7c3a90eae294c50b897b14d2184c07d8c9892bf16b42d18ac691b30d6400e488f87521d6c3ab8b150b9a27ba413c0fd01f227723fac63d07511fc613f81aa8f0b1e14423803910e51e1601a8037121d1dbe1ac801a87530be43b785a3060a1d5c3ae83a912be05149068827241e001a1d4c3a90ede16b42d1925907862b2a3b3cc8d074a2eba1d4c7590eae1d745c382a30a961d6c5c285a9060a0bfc1d480f70ece2d843f888d901ea02843c247f189a205cc12980ad111d1e163ab875d075200b43f8476787521d743ab876716f600b43c287f50a521d743ab88270b52168c2cd830505fe0bc4050918301ea124424989e311b2171406980d510422dc412184bf0d6216fc1ac838506511fbe0e287a48ed316a42cd833d097d1d9e1d4802d0eae1d7441385a90b360c1417887670ac6159c2b08b5113c62dc40b683ed241212fa3b3c7590eae1d745c3876716221bac3b447678ece1f8e17c82f105111da61d480f706e61d643ab875d170e0a8c2a581730eb62e143a682ff05f2143c3e187690f061fbc098871901521984332822915791d9e27783a901ee0dcc3c287590eae1d745c382a30a9605cc2d4859b060a0bfc17886e50bf2143c37f87c30cb219743b4824309821e0c4108b710262036405480f511b10ea61b987850eba1d643ab859b060a0bfc178816913c60ea45bd80fb0fc6236406988210ece32942fc91e30dfd1d9e3ac87570eba2e1c17c82f10ecd223e56481308fc71d5c3ae82f10b360c140b489e30ace) (q (ReplayFast.packedGroup 6 0x28c240844c8817009c1c941eb89c203d2025c40b03d6012c01187590eae20a418285a30b360be4178926b000e028c1438169162e279c4f786990cb21c0438185f90a6107ae025802300ba1d643ab882907520c142d182f9012a001c44981eb02ee07b420b809112c61db40a191ed24d204243ff80f7162e279c5c0878f057e159c0af432b8cb21c020f5c1eb06561d643ab85a90b4612645b28469015a1d82205c30305f21fbc2d6915903d707ac1b581eb0b8627a20f5c04b00ba0cac3ac87570eb62e241d482ff05f210445b284d10816172c2e68b2b1412005400b81eb112623740bb84170122094c3b987db0efa03b405480af0b19102e20587950eb21d5c4148d2f0eee30b423680068eef1d5c3ac841116ca1d6c5c4832b1aca199c55f82ff05f21d96054822888231e54208876508161d643ab8829000d1d9669787590eae1d94616846d814649142364765865635943ac875705fe0be4054877e8823102c025805d06561d643ab875b171220a41d485a90b46172c2e68b2b14120c7400a81eb002e2d1c003889311ba10440bb825309b202443bb87730f5e1f6c3eb877d01da02a4249843b087e2dd45c0853d23e5102e025805d0eb21d5c3ad8b8907520c142d182f9004600a40a2896302e61d942e585cd1656282400a81eb002e224c46e841704a6136404887730fb61df420580ec8f670f0c193479587521d643ab875b17120d6459585cb0f651d9667d804b0eb21d5c17c82f100521d923bfc22919f6086455f4765850e325413c8b1684371d743ad835724b9012e3f2804b04360d8c10d804b06561d643ab875b17120ea42d485a305fe0be43b2822f0efe2afc2e68a0906b2005c234849911ba02bc5b247658436012c3ac87570eb62e241d483050b360bc43ca85cd1412005400b889311ba05b44f3806300ca2a745ab818b06761d923d9c32b1aca33343ac875705fe0be41138cfb042e2afa3cac04b0eb21d5c182859b05e205b462f89e70296325405091c9134a483a10dc04b065e1d643ab875b17120ea459584130b9613541a787b30fb61df48b78b970efe02a410d88dd04a603b210dc7570eb2086c55f83a90eb62e2459585cb22de1dfc5cb841309aa012c197834f0f621f9c3e7874d060a166c17880c5018205b462f8b6512c6279c0ac85450b25086e1d487590eae1d6c5c48b2b0b9645bc3bf80a9172e0cac6b28ccd08261354025832f069e1ecc3ed877d0f6a1f543d588290e9a0c142d6859b06060bc41268667043603b45b288dd0172001c0b68c5f134a279c0ab809f05ce07b4449477f8656359466687590eae0bfc17c91e28eeb2ffc5fb86c11805162e32d9146853f0ed40138054825f136420b81ed02ee172c04983510eee1ebc3db404b8eb21d5c3ad8b8910520ea418285a90b46166c17c82f10096172c2e68b2b141207ac00b801511ba224c0ba825309b2105c2c5809324b61dd43bb877301521f543d787db0f561f5c3be80eb02da279c06a8b75097e04bc56e80a906561d643ab82ff05f20a7a2c6c22f157d04be3ac87570b360bc4182816d13ce02a43a685a305f22e940a3815702b2258c173812f0b25162e01883a90eae1d643ad8b890096172c59585cd14120054449801711ba16b42d485c906e20cac20584690b164984065920d019d162e01887590eae0c0c17c831d0b1911a619587590eae0bfc17c8c35045e304c55f8217182d102e19587590eae0c142d182ff05f202a40a3829f845e258c0558abe809711a40f5840b06d6162c3ab87590096224c0bb829f0faa1dd404980310eb21d5c2d685a306060be41e3858d83922d1c01b8a74853f1d5c3ac8469081607ac3ad8b890f2a068c50482510331012e234840b06d60cac3ac87570eb62e2418285ad0606027c00a80130062282446e825109b21dfc14f8b65159629d402589630b1a0a6c9308abe853f1d5c3ac877f168e1d6c5c484d900620cac41485a90b46126424780a90146001c01f804112c629d42a4829f24851dfe3ac87570eb62e2426c8031065620a42d485a30086013c026800714ea258c14f858d16ca1264051848e8b1b02b42a292428b170cac3ac87570eb62e241d483050b5a16a42d183030b1a162c20b841111262d1c04f80150026013c02680311412237453a896304a20a7c92180ad2351102e23481eb07521d643ab874d060a16b42d4859b06062fdc1b88d2f239a1dfc3238417081610444498b57168e027c1da83fe8eff1d643ab87d90fb62e543bf88dca3c730b4117821d157d1dfe18285a905fe1dfc07a4b958efa1fa45cb8d2f0eb21d5c3ad8b890e9a16a42cd825309b21b44075869309522e520f5c3a90eb21d5c0f581ed1412005444951cd8eb21d5c2d6859b0c1a0f742018b5688d31d643ab8b2b06560c142cd82f102da279c8e688dd22de35945fb846918bd45be3ae875b22dd11a60ac8468a39b0c143ae875b0b520bfc07a877f22df068c2f947e597be1d643ab8a27036a29d23bfc7590eae166c178830502da279c41485ad17ee34bc62f814b192a0284003802d22dd11a60b887590eae1d6c5c484d50752172c209832b0e9a16a42d1859b04a603545ba84c50d261b443f287e90fd61f9c3ed87d50f9e1ecc3bf859306a203b42348311235302a424c8b64a2df351c1ff83d516ad453e3ea8774988707b420b808e972b) (ReplayFast.packedGroup 6 0x487e2fa92990c7213bc8c051d587924696282837ca32308240c44adf8a0a10da567c6a3086e1c8c27787088fff123490f479f814a1e7a3f9c2c115bd1ece18487b28ebf1d443af47e7861e47523ebc17323211f56306927a8fa30c2456747cf805a49423dbc4d30f6d1ebe3ad91a48da71d4c36946d18ea61b42099c173026504c60b98130826b05cc09a47338e9e1cca39ac74f0e691cbe3a7872e8e631d3c398408d82ee0232367c7530d9d024e0bb8092811f05dc04740ed82ea03b2074c17501d103ae0ba80ea8e331d4438c478d8f5e1e323c8c7d50f21003e3f3800e8f7f1f9c3df47b18fce1ec23e2c7f30f891f0e3ff87c28b271f5c2c947cd8fa2164a3e5c7cf0b251eae3e685928f531f2c2c942e78f560b9a3b5c7a905cd003e3b5800e8a171d442b286e70a7e142a953c309225d05760b8815c82bf05c40af409182ee02420b0c17102c149d62fc9274a35f1d6c8d747958eb21e523bfc17f0efd07ae0be81ea88170c342054c4382ee310a236c54108d9487e184921ea4970c3c92551f782f647da8d5c3092355466e3ac919aa33b09748ce518792c6461a0a1c17b02850ca61848328813f05fc04f414582f605121cac30d072905b60bc816c82d305e40b4464f8eba193a326c75d0c99192e3ae864a864f0c24193432d86120cb2225c30f089511261878448888f0c3c223432586120c9219fc30b067d0cf6185833c889b0c3c226444f861e113a1c8c30d07210e66186839881eb05f407a4393861a0e4a1cbc30d072d1c863ac87208dc71d6c371474b8eae1d2a370c75b0dc11b7e3ad86de8dbb1d6c36e416782f2059a0b5c17902d51d263ab87488e8f1d5c3a347458eae1d123a1c7570e851c7e3ac871e8ee70c243b9476d82fa1db28dcc2b323711e4e3f38792a54b1c2c38351bf8c760f2431a47ad85ce164c8df87aca5471a8c21b872309de4a62950c1b503511e8e3d182e6a53f0b9c3d787aca53b008c04a8056a537129c7ba52998bea1c143858607252f18ec319434186160d0294ac09511b10d061fc8340a527025403f5291836a06125abc20716ae10da947c50306f94a36638928b8012301a944c5a30b5a0ef45f88be9073e1f923cbc7ff0f2d4a1e1cf8d0aa50b09f4103528380162f8a93cc75b0eae1adc1189278a503002c603527f89de0df23fac7250fe949f660184a917ad49ee90d83d317e149e61038b3d086d0cae3ac875706552bce1d4875d0eb22bca93bc70d1ac92bce57986e9169d34be6998d3b1a5e34fc92e8725075149d63ac87570a5a196437f5273897e1aea938c217030549b68b5822ea4cf16b42d4832106e1498e2d685a9063e0dc292ec63d1a65496636086a0963f1c3433549f18eba27c458f85d10b9a2c7258fc75d0eb62d342e78b1ea4a314a41cc524d8eb21d5c29386fea4931a6c1035221a44235ba4f8c75d0eb627c2918c52d0dfd48a669f92291af5486e918921b1a6549163ae8759151217fc5465243836a06aa918c3db07ba349a914c4a31ac1488669984a31aad486e1ea8d48a41f08540c44a018eb61d5c1d48b7f0b9a2802904c5a30b3614d4052852ea3e71d743ac83a916f21ba458247c789de10da285c50b0e661f1c3ea880696cb1c343794b038eb21d5c5b28b3d16061b9c58051ef8e4a1bd28f1c5fd14991e966a687250f4923762d1859b0a6a1d743ac8d4911ba28243f751cd8686064c2f951a9992a351c8b7c50906f92d963ac875716ca2bf28acc269040d2c8e283843693fb1d743ad8b2316ee17444fe4b5596ea1aea545cb55151618445a65147836606aa640c1cb035930d66a3925106f930b61e481cb0c6d2d1e3ae875b0eb22d1a60bcd2f001a317a5c4cb891a7d304e2838b95894a10da5c4c00d18e12e0630881ac95ef258c3ae875715e6184457b4b758462081a5b5c4a3086d27ee53d86e9152d27e6373837c93e327e44fd85cb13e11876392861c96d335d46ae8baf1a352d965b486e916d52d5e34d86f4968f2e0c50185d116492cf637686eb00952cae13f81ac951f0e7c6404a0f9426183c50749039452240c01a886294831d5c5208a52950f06943748a8c948316b41b985a307861d745208a4f141e184450448858606017417881e106e6168c2cd82f9051a14d44428a8714ee2bc40e988dc950f0dcc2d1859b0a6a0c1402e91ef07b623744d8806d14f122161b985a30b3614d4182805d23de1d643ab888303a60f6c4428a8f151a2a1c3748abc962f1b9c51a4aef95d62b762ff8aee95970e6c1bc4abf868a0c5a54ec1b9178d28261d28bc693d328a43768a44939b28bc3748a66934b0e945e849638c2a184c1d448dd993214246b94883993209fc6b9487590ea220c0368850912701940338982910b1d743ab89cd138e18444c048298a120dea3f7cb3d167617fc52247e5949a1d743ac8b2d0fb7183c52085ff165d1f6691d875d0eb22a244e38b4f00c622140218041165a180c52747b782e602b412780ec8ce719cc33f85be8f6b18642e6869e81df03bc065479f861e0484227857d02d91e5615b871e8f1f10842a785b08b7716ec2d9879e8c8f1d54323477f8852027a3bbc75904c219ec36f414782f6051a3b9c5c324411db612c81ea8ec316542cc83c28d3313742bc841b0b6116362c9924902c111b60b9829701fa04c2234c217043a3c32208c657061e)))) (q (q (ReplayFast.packedGroup 6 0x9a40c882310d461c8c30a861127060df29c7c49b23e20f241bc849b067e0d0c8f883c9094e4d2c97e938f0c02185c34a85d31ee54e3e24d833f0686129c0d481cb031a3dcc9c6c1932701335e8388cd319ae0d329b0c2fb04854d2e9a5936106914d1e9a38378a717077c9c4c1a3031949061bd81a90356182c27781cb04d21c2c0c892410e054e1e184876925c63bea9c2c5f525814d2e1a492fd26954e0e27787030e16181a9c0c63d0bad4dfe0ec937d833a06329bdc6550f754de60d18363067a0cfc00f83f509c213029bbc23925a14dd61b591aaa6e7141421a537188a210d29b7c34306294db63048605036e1c629b5c49b25594da631e861906f606b4302872309de09a43858702a6cf0d648e8536586a60cf29b1c35706791c1630286190e161c8c381c7050b721c0a9b0c36b262e46aa9afc5c306ae0cf41e4935706f14d760e981a8a6b313e41eb837c869b18f49ac935b036206dc1d1834ca6b707443968618a6b318f40d581a90c0e182415e81cf0a8e0a641a6c39d0f5a1f3436488c7069a174a9abc39b24254d561cd9353a68210ca9a8c3d30671184e1bc86130c114d3e1b1833c8f231e44173534d873e3daa9a5c49b268a0f3a9a4c363067d4d1e1cd8772a68b0d5c19f534387364d06228832ca67f17bc2f58265267b137c36f533b87364c5c19253398612170c2df533789364cd61ac833ea66713bc1bd5331836a0622997c09500394cb61cf932b86f20f24994c33d06864942993c379264b0f24991c35906794c263509309264308c498fc193031d4c76360866ea6032d84980531b83724b7298cc39f22c14c5e2288432a62b06440c681632627095c1215311873e4c2e282837a96c30a0c5b053018caa17d438487070e821c6c18352b58432080a5b0c285060d0f661dd832c86930d241ec92fd16c24a6e8288ccb801a3dd25b0d2fd06162d840dc8ddb25362b7c9878fd30d7e1b043b490771e0619542198461208617148198f750472332a5b0d2fd035606a413481cb032208c494d86a30d421c8c35f86c120ee19545b085b32066332e219820308a208243464b618caa4b04384904309de45221ecd2fd20dd0f3e25184a71ed90d2666592fd0bea2d8456f83cf07b206c40db92a30396077c0d692b504620aec0c7819326121b0436386c926023f5472a8fcb25820d248be53018d921b1c0c78193036e06e40d89301086e0d263a984f909e24c2c1cf93110bae0d141a48cb30f594c462e58316a61740ec6558e6d0f5a0f541a38338a6131a742ea87230c761804982d2ab0c614c061849300a56b09a435186a105821b0421b84f926114a8e0c8818d04621a8c39186390c6648b620e92b487b32d8495143cf99962d8456f92fd0bea48b40d881b7260a072c0ef81ad04d24c2c72a8c7318ee4c3c36086c70d923f5432a92c11f920e7c1bc837b07b20f3c27784f10e121eb439182bb0d454c3e3508231031e064c2ec85d506861804986d2ab06794c2e0ef81b9061617d4980930b2052373c3b492d31ded4c2e13481b7037206c4185843304de10dc27c84f12616117c2318dd10ed23be2985c43709de10cc18585f5261208c4119818f03264c2c3848655208a377423087691e094c2e391862f0d3a0cf43a986c70686175c32186010f5a0c5c65553098dca1a8c3508acf0e9e1cd436486551012334c94f5301a5824c040508433261240d42318ef6a6134c2436084630d4208e476853099eee4c1e0048e78a6034b1498086c10d4208c40c78dcf032607fc2ea85ff0cd94c160c8818d04621a8c39186390c660f9495ac1fd23c148b60d581a904d2072c95a4b61a5fa128c2538b611ed9487e1cf8b8788c20c6a5b0c4a709364bf42fa830b067e47c41a183c907ca0fd41be8379085e0e7c90f81af0c02180c2e985d70d821a540c9922d031a18bc3138b61170e138c2ab867319aa16c290fc5f5035606a413481cb0322487c11887230d3e1b047b592c11eed4c0696091e51bb94ad690f819124831c8c92052978d3e1754391929699974bf46658fd10a0a2b7c1be849b09460f248f8904e99974bf481885f525fa4c0482784a3086e13c427c84ef0866332c66392a3036206e40db8dd9260a41041cf845306f20f241e592b50fa608dc11982e6a60b0c24960876920e2118c78052a3835606a413481cb25464c0e1188190a60317d497e830b260606e46ec87691e024c04219846108c641049609070a6074bf40d581a904d2072c90f81910e4608c43519301894e3dca97fc19303054bf60da92cca5f7072c0c692f98326061297bcadf25eb0df4979c49b25614bc62829181a3020cf2977c359064d4bb60ef818ca5d70cf4974c343062d4b9e1fc833ca37f06a41bc8609039646fa972c21504054b8e2318432a5c308c496fc19125bb072c0d452db846206b40e58190a5b30d0c96bc3c906794b561cd8451064d4b4e2308432a5a3085c101425f84be0c1a967c39f06f14b360c292cb83524b260c992c783960632962c02525870c2400352c18612195458552bf88be10ca95ec6450362182295dc7d3100d4ae61a1833ca56f09a456752b58bea081c35182690e461c14318870b0c761812959c23924b14ac61e491f0a55f0e7c18d52ada3e24aae1e48378a5530ce41bc834307360ca294cc025014204dc08f527b874a0de2928c39f062d) (q (ReplayFast.packedGroup 6 0xd341a186c70ba54a5e188851f25fa025c1978cbf1986072c0c68191032608c494b849b0d421a8c30a872b06f24d7c9c39064a52f4d1419f906524830d0c9c04bb1a65a40fa3a0c359274e10ec19f451f8a3e4bf494b8bb125fa147c94b865d237e1d0482151bf873e4e6a8c0c44d1bb711449574741a5fa147c3a09051252e002c73b92a71bb606e41d2924126f20dea3a0c51f25fa4a5c99690430e822ec60528fd31eea4e5c819474199a2333c349874120de2ec4228847f08fa3c0c83b86c10cde08648194bb18cba11349db84ef06a646023a0c5c3268a0d5c257833d0e8211dc23e93b3083a17bc2f581a10dbd1d069db84190649147e94b85f525fa1a4c5d8851f014a4a8c9dd92cf07921cfc1ea91bf031a064431c82570e811cfe39f8f6ca5474a5c2fa92fd1762147c05280a325824e84006873ea37f072c0ef8e6b035a09e472a473f9f964e5c815451f97624a5c32e830f25fa147c8df873f277a13bc951844ca77b197418785f50b7e0dec1be839f079240ec0058e6d03be06342ed86348e7f0c3c39f92a388a24a8c00592af256337448978e6ca5474abc81d473f8cba17d4226844b09de126c1bd92a3073e077c81d800b1cd9147e5d892970cba0c3c2fa85bf25fa0dcc3499339258246fc28f847f08e60c8c190800725621cfc07184ef0a560df401783c918ee45d4980809d2753007400d937f833e03d2958c1df254e37749d48dd88a3f4a5c32e8bb10d261134277837b0736147a5d8d297061e17d43498bb126f64dfa5d8cbb1252e4bf495880a5265a4eee7e48f6b272e40a2958d2970cba0c3c2fa85bf1762171c97e93bb0cfe4ac438380e304d2126c0d681cb25454eee32e85f5089a112c277849b06f64a8c1cf81df27733dac994c0091cd92ec694b865d061e17d42df91bf25fa4e9c23b847306460c84958833d265231dc5d853b78cba113422584af26014ed61f29364a7674c042d884b501c54ec616a81e08e7f17d432e843909b613142ca873f275f1c2437f82ab0e414eb60c592dea73f0ac439052b189de10e4958837ca6ff0d8c0d1833d067e06340c784af0c4e17cc9a3c25b0dbd31ce9cf80548a3f1974226844b064e147c639532987ca17d432e937f23f21d6437f5297812e4bf48339297207e4b3c1e491bf1bae4ca482683d51ce6077c8a15309868a494294bc5f5012e1a4c9609069252e41949af904d268e0f241ea8e7303be06340c8863903421d063a08242a52f1b0494b81cb03be06a4739930909364eb4005904ca75b47c419f83c906860de430085d2a61b484c1ac839b26194eae0068f92a7531b0494bc18d0322064c1189296a74f0d6419e83c9274b0de41cd8326a747113419284ef22954e867688f771ea64e747b441ef80aa07bc9cfc2b303814e7613c914ca37f17d40dc83a5237d4e6e1bd84ef089a4e66228831aa72f08e48a2539588fa47429c9c0a308f6113212fc5c504bd4dfe19e83f5064e0cf423b847307ca16c29bcc4ef0936038a9b5c0ab01d94d661bd839b06594c0e20d837109c6137422353018a26147c2d84c7786020bdc0bd817f24bd31ce26e84c48db31c1c39082e90e950d2634984c084bf11f419640e38cba113a04bc6d926062b7c97e825f259e0f241e9809726523f2a04bc6d904be4c0c071837b0866114427792cf07b60f4c1e492d325fa4e0c0d781b9265232e477d8e6f012e374a12fc6d92606038c56f92fd0dca0d242e492cf248206c41bd84f909e210cc229845f04be3f4c6398c771faa17d49bd830b1f960f2c3d587cd24322a84323936c84bf038c36c837b09de0d249819241037206bc96783c925a64bf4995843308a2117c9b5800b260233447818e771bb6025e014825f026e025c02953018bea4dfc8ba937904be4d646ee8bb10b6e16f498086db04421a329bcd37f18223c14713930103be06840c6425f804a028409b9299023203240668283050a05e412f536b9df6374c7b69299205609a49adc239040d4d666ed8ddd261f17d49bd46d98db24bf4071935906f20f241e9903b067a0d0c987836320814d6636c92fd1ed64d64006903aa6b31b6497e936a81c74bf436c839f01c640ec11ac00d1ed5038e9818adf0db20e7c97e9303195e32ac9bc830b074a37447e487691df23dac1ce83a3270606c40db860126b24d6c219843708ae0dd43d487ad0c36491c11a80e303a6057c07053878d8e0d329bcd2fd0db20e7c9b5c6930692410c2169378a6a708241015303a5fa0f3c981936aa69b4944814534ba4a23daa981c4a70db24bf49a646d9a6a64d2c36c8cc787a60de236cd35327262b7c97e8cc726061b640dc92408db33f2c2e183091ba61da49c3905303460dac2f8801f0db61b6407a5353a726331c1cd85c326a54e4e97e8cc7079e4c0e1ab9345067a0f249818378a71f17ac99dc41d0c9d4c0e2e1849b2675331e97e934b198e0f3c9c9938f06f24da430a81cb26061a8a9c9d2fd2696331c1e793830c024e3c1cd8433086e11441ba861b039606340c9938127230d0c193538fa09e4d560068f72998f331c993530f8c7a4da496485d6998f4e3c9a5831125fa4e0c0d881b70c024d649ad8cc7261e17149aa4cc7a6b218041ce83a3086610dc22a83750c2e186c3a781cb032208c435086c50d82331c3d6530f865e335c83886c7261d4e0e0d481ab0396) (ReplayFast.packedGroup 6 0x18f42ff870d0bfa2c5437486e714e61b9417c82f105121b943ad85ad0b46166c576942f077a2ebc2974b158dca16b42d1859b05f20bc452683bd14e62ebc144852f162929ce4b08d6c8d3b1c9434e466b8826172c37283430eb61d642d685a30b3629cc31e8601168a0ef48e8866b0a5e2df42818b7f1aad19ae22885ad0b461d643ad8b45077a2ebc3358d6d16ff1d743ab837906f60f2459e8c810c6d29ce31e860b07360e7c1948d1512c3501427dc75d0eae06a4616837c8827172c37283430b921d6c3ac85ad0b460be4178841327da34341de833f09f62d141898b6314022df459e8289162513ee3ad85ff0bfa289c52444139726172c20986e506861d6c3ab874d0b5a168c2cd94450bfe1c44389870d0bfa51046a58a73149a2ebc8e883c31a8614bc228803100a22dfc4b0850709f604cc219918f09961eaaa22c34306520e6c3059443836a32f2a20c6e70e1a352c5d78d4326e24742a1fc27b035950f62d4859b0cba50ee32c84c0a8731d643ab927fa4fe1bfaa1bc3430eb61d645a385cf0b96281aa1ac21d030d50ce0d991faa863061465e4a018b46166c21c852e93ff48fc6b049ed8d82352a447c9ed111e2cf450049ed8eba1d6c3ac89ff167a1b9c5878b130b9a27b24ffc75923e650bc2e689ff0dd227aaa17c75b0eb22df43748b06962b1d6c3ab8b7f167a2c52572c5a90b361302571cb3d0eb21d5c57286e715c550b61f9800b17e949d66b183451a650cae17c82f1065649d4143542b8d821a72926c65d2499508e1f69422a8531d743ab83eb0c61509e0c981af03095096121818ea8472fec0048c62a8430e6c18b541f8cd20622a0ec45f0861506e2c58242a8330e841bc5417835a258c1be5415967a06b24fdc75d0eb227ea549c75923e618445498a78a8270c2c2d6830323ca027aa08d2190f55503e5508788a81b114418c4a938c222a4aa05c6c11ad950269ee8cf2952b06dc2ec4a8b952a1d743ad87571515501e91b8d56952f183c54b5405967a06aa549c6e915254fee1bf852e94ef4fec53b54039a0209e464e53fb8eba1d5c9fd8a7ea8031ac491253ff86c617aa9fecd5d0e4a35829fdc60f14f54fe66b587251acd4fde2cd82f10102020c9fac02902d14fce4428c06942f1d743ab8a16a7e306cc96653ef89de09a43814a9b8d8234ea54ac9630eba1d6c3ab8a950c1e2a6a9f6cd471a4e0d1468653eb89de1bfa9f4cd3f1a3e0d146b553e78c1e2a0a50bd3e1141e285a9f2c30305fe0be41788ccd235a0d1465c53e386060bfc17c82f1178a2ef41a28bb8a7c3258c3ae8757149e184452953df836606129eec27b040d4f6e3328d6ca7b3025400d8055000e01f405a9268a7af18bc3a542e582ee1f343e587630ef6024417280eca7ab027c0fd801ea7a706840c753d183ea193a9e7c9c301f225229e6c1e103e2063a9e5c63d0c112fa65f28be90b614f2632e852b014a11329e3c7230c2d4f160e581a526d94f0e2bd84c0a78315fc1fe53bf86860cfa62ecc5f18ba0c1a9dec16303b602129ddc29927671c6490c91d8a74f129c21953a387b64e860e986c78d8e06a29c7c231031d4e1e0068f86a7072dd40c75379837206aa9b6cb7503214d7e29580a501c529be1878a6ea3ff0c3c8ff534d867a1374260534b87aa4b3a5e0cbc317820c1a993cc91191e0c1a992c6c10bb14bde32a86830e0d4ac622f86708cdb1b0433652a3a43e420a94bc1b9035107e60fc864ea313462428651b58ff24db28c0c7170a7e1eb289cc00d1f69335e1ea837899a7107419e4cc3a36a1cd239fc50525ed1c1624d91f08a3f1144277843487af11ac957434d837200ea0e8c433036f0d0c24d833e812f0d3404b92fd0a3e06dc1eb81a90e0a0de41bd83d309de40ec0e8865d23011c161cf8601227240ea1ebc1b70a3e0d3404b865d25fa0f5c1bc837b07a613bc81d92af08a2074422643d78a3e074c0db8097061e4bf41d2839f252e4ac20dbc51f069a025c97e81b7035206e41eb86c786f2180430d43d787a60f6c1eb41b78a3e0d3404b92fd03a606dc1bc861307a606e41ebce6f1ba64a9c0e8c0a50e7d06de1a6809725fa0e6c0db80a501461cfc006825f274106de1d2839b0a3e074c1a692fd0ee60f5c0db83d31cde4a9c6e941b7812e197428f837d09de113423e80e3093618f430b874f0e56147c31e839d0746073c0e881cb25fa06349c18193036e175436486c10d8e334c3d6434d869a330c04b92fd0a3e06b41348cd706f20dec1e484ef067a47c438283430936183c351934b04724d3266bc1a903720c3c1cf8601252e186c1ed92b0869b072c0c882310a3e335c28f81cb031a064c66192fd073e32bc655834d0346410294bc0a527750d361cf832f0c7a4e042ea834309aa0cf41a683c90e56185a661d3270a3e330c0d48601264a186a661c51f039606441188cc319af0de41e4861523e2126c3514cc38d26025c28f81cb031a06443a0819303a60c44197865d25fa18341d28cc30b9218f49c085d506861354360833d07920df430b84ef0e56113423e8cd6998719741eb85c306ae4d149b193a30872197422680e308e611f419d934707ae170c0ce938e87af39d49538dd8812f4bf404b83d7197f41345d8c00d1ee10f5e97e80971762147c97e8097065e32fc6618311252e4d7c832863d26d2186c1e483d7067a))) (q (ReplayFast.packedGroup 6 0x1b261a185cb04020cfc19e81b101821d6c3ac830305fe0be417882310eda500436486890faa028c050841319c235dc9688d068fab1d6c3ac8689061616fc27787570b5a166c17c82f1000e289c3ea8401005217ec4f6c2870e051f563ae875906060bfc17c82f10bea33846bb81b514da199450f47278b460be4011802902891b26a00876d0eb61d64062868724c108063648757040219643ad86b50b52166c25f875b0eae080436486590d6e1d640d884ef0e060be439393c9232d1c9e10087570eb61b2432c86b508761d640d884ef0dfe17d41a187271a4e34cc3ea89ed06f20ca494349ed86ea258c9b447d59a4e16b42d1839b07860de4018921b227d1c9e2d6859b0d921d5c3ac81b109de080432c86ff0bea0ff42e583430b921d742d1830305e20d143938d4911a60f0c89a8bf103c21f544a9c1d315111c9e3ae875906060be44a9872706ea2d3c30181c1149d1c9e3ae8b2d06521c9a4a9c5ad0b460e6c1e183bd0016331c446d2a717f51b2610085c901820d0c3ad87570b5a168c6a793e91a7e0c248e8845106520e6c1e186c90cb616fc35a843b001644d460346c99a7e35841bc833108650a865d789fe8403172c1d480c10686172410093e91af64744360869508a235dc5d784331ac108060d884ef0b960ea43ae87590eae1c0c13482010b7216f432a82a10d923534446917b0c620e6c95546c98d821a5c1a3c2071a010a8654d8d3684031d640d884ef0eae1c0c13485cb07521d6c37f85f5111a1b0434b82a11a6e1a24104820119d50a862fa888d068e0d142e586c90b5a166c1fe8759036213bc3ab870304d213541a185c90b52168c150800b035606b419481b903962fa48a193e291a70d0c19493ec85430ea42b2874d0b5a168c1cd83c311a62e4c6a48605257a1824396853f05421eb2469c00b06f206b41e981cb22862fea446c5ad0b360ff42e583a90362159426a80c10eba1d643a68b9d1a9a34ec6b7915b068e2d3c29f861b0fa60b244038732887b1da424844138eb21d5c2d1859b05f214c48cb87028363172c1d484d501820d0c3ae87590e9a16b42d485a30b360c0c17f82f905e210f430286070736103c19488d30cd606c40dc8413073e0e8c5dc837d079215b42c99171067a342c8be809317d2025444644138b920d0c1cd83290eba1d645bc93ed1a1a0c4c5af833f093610e42098d42887b17441a1843d0736180c1949431104b0e7c0d4837d09f6258c68a472787a63452335cd4f073e347a21ec37b0182353c2e583430b5a168c21e83bd23a211443358d4b175e10d46a1466b88a21d6c3ab86610d8219946a686590d6a126c33584311a8519ae3ae82ff05f210e423f8229156910f60608d4f0b960d0c2e4875d0eb61d6459d832927da343419f849b0826350c32e858b08721a1c4f68d4c88271d6c3ac8431283a11448bc8d4a81830d0c3ae875b0eb216b42d1859b0dca104c1d488250dce1c34060866b0e4e0ef459d852f087a0dec9328d4a887b1d742d685a3077a166c59d852f07521d6c3ab8451087a280435a8b370d2a0c6c68d4727a3a2254c393845106222ebc547849b08620dec6a14a8f87521d743ad875716ce1a54593843516d1254e37285a30b3614bc5d7872786f6352a335c75d0eb616b42d1859b16ee2cfc904853507864b141de40c1904a104c1d486e90dca1d743ad80c10fc62c32060c82508260ea437386e50b46166c17c82f1018203dc29a828d23e5043e3928d6c81830d0c209839b104a0ca438683a90eb61d64060856d0e4e48cc4a9839f021e19ac6a54953875227e4686410f904a180c1cf8189197903061a1839b104a0ca422088d309aa103c388874d0f5603048c7810e91a72e441cf8b9288832a3c646410f8b461b942cd834308260ea441286e70e221c4c087852f0e1a17243ad875908820e7c9f68d4b0cae1a1c500833e8883168c2cd852f07521d743ad87590eae343468c83a50cae1a1c0998a010d6a254c34a9232821f0e6c3ae8955065204cc1d683a51a190306412871109aa1d3420787d307361c3420983a90dce1b941a1875d0b52168c2cd80c1021e14bc19492330d2a13045b3410f904a0e6c20983a90dce0d0c3ae8441021e0ca49198697244a2b42220c39b104a1c3420983a90dce1ba437283430eba1d6c3ac91f3065248cc34a8aff088228043438afb06263462060c7eb100e0ea437285a30b361a4c36782df04a6093439b860d018214bc187865b238903063ae82ff05f2234c55a80c10449209620986e50eba1d642d1859b05f20bc4412852f16f22cf45bec289161d2c568c7813295db1d743ac859b07521d6c5c185a924661a542608b6e904b1d643ad875d08262e0c41283430b922bb458a85bf0cae18141cd832924661b046a5839f1a312c562dc87590eba104c3728b150fc62c3a58ac7590eba104c41285bf0dca17ec2e483430eb62e0c57685a30b360bc459e8b79241214d43028607073606bc58a833f067a28041fc862d0d0e05b4a0991850eea2784031888c962b0d0c5a38a6f23fe1d643ad875d17060ea42d68303238e027c446818b006e2b5434b8bcc95db1d643ae88250dca0d0c3ad87570b5a16a42d1859b0b16196c35a85bf0fc62c3c59e8b792412280430291d116be0c4c9f68d0b074a45f49f1913517d119ae10486530d11104e209866b0b96) (q (ReplayFast.packedGroup 6 0x34fc02b81af12c11b263ae87570c6217d469f86c912c12da615081770eba1d5c5b486310bea2dfc69f4b69a55605da4ffc75d0eae27fa4a9c2a102ee254c1e4837915ff1d743ab83a515fe2f444ffc5f513fe18ca4a9c75d0eae18dc31881cb0bea254c4d28aff90de25824a9d29717a21b2ea0a837a862b06e452542a1854205dc2d685a30b360ff418a83c309f713ec57f83a5177913ee18182f9038a13ec1e98a730fc913ee18182f9038a1d6c3ac874d178e28245cc8379037229341e583d114961b2c52443158b5a166c1fe82a1062a13ec0bb46cb8e1a1c5436086cb25761cba27dc75d06060bc427d839b16d249746998b7717da07841ed895296ef0c0c17c8b7696d30e6c18182f914e62da41ea8bfb16ef008c04a81c100ad2da63ac830305f22da430085fd038229425b4c75d0eb61d643ab8b4d169e1b043868d6f1ae6196435a849b255129ce3ae875914e52bfe3ae875924ba34cc5a08b2d0e1a258c9b4920689f713ec6998aff0d9306d465c44fb998e0de41ea8bfb2286072c89881a8854305dc15086c90b5a05dc1508d370eba1d642cd839b074a2f2c27d83fd1ada29ce31e83d3169e180c46991d689f734dc3ac87570c1a002c5ff8023012a015c0d78a73035613ec9f78d768d9334dc3ae875706f20f241e98d6d16fe18c42fa8d76862b05dc06085ad0b460ef42d485c906e20c543648b198eb21d5c41284ef035609a459e87030cd51b263ae875916310c5618182f90d92070451c42a1818217243ae87590b5a16a42d182a1062a2ebc1de83710d922c66300860316491b263ae8759163217fc58d43158eb603040bb82a1062a1d5c2d4859b225a03040bb82a1062a1d6c3ac86c90d0d2c7625184328d930c5422885c90eba1d642d685a90b361b241fe8b770c7a2da45a78b1d0c060dc418e8b2c96ef355c910843296d306d4579c3d319711b263ae87570b46166c17c82f10d920f2431b9175039617d42978289035a2bcc59e8b7f164f18048f94af39ac248a421946c98d9217d4a1c46c98b3616a425e875d0eb20be4178828906f21804301837d16de2c3c59e9228862b1d743ac87570b52166c17c82f10b72194c32a8657097a0a2418a86310c660f240e5837906fa06b43008603167a48a45b743158b46166c29785c90b5a0ff469783150c7a0f4c9a88af324510c562cd85a9097a0c52150c75d0eae16b42d485a30b360be417882a10b72194c32a8657097a14bc14481a9039618cc1fe8aff062b48845818d72854305dc3ad87590d0e0a841878baf0b7e1d643ab85ad0b3606a40d581cb04d20c541fe85fb15fe1c0c68a843f237d0c563ae87570bea258431b866b25550a863ad87590d0e11440bb80c10eba1d5c18a8961035206ac27d81cb04d213bc31b8703079234fc1bc83390cd60a8491443158eb61d64343845102ee03042d6859b07fa2bfc6ab81ab04d21b2468a839f06291b263ad87590d0e11443ab83090b7e17ec364843495ff06a4469c30305f207049f048bba81a3432316cd491a9e17ec392870d0b7e35343298d4a82ef349c0068c5681831d743ab85ad0b3618b406081770bea18c492983fe82ef18b418182f102ee16b42cd83fd11762a2c0f080c1068617243ae875b0b462bfc9f68d270c7a47445a6845111a60cc41e1843316da4a9c21d8d4295ff2a2c0e5875d0eb61d6431e8b8326d2180c0d448bb8b5a18b42cd83fd01820d0c2e485a31a6649d46a48d1506520f0c45d80971add22ee3ad87570cb21adc0058bfb228602540c5801c818318b406083430b9216b42d18d4f27d22bfc8e8845106520f0c69f875d0eae0de41e49207066218dc21981cb1ac206b453789ee8c5b0d0c06088bb0c592bfe1cd83290cd52b46683820318e208243ad8759151235dc348868908a2194c21984a71af52a26683821719c522ee1a18ad10eba1d5c2fa8633067e126c8ba83c903962a2445d87d51a852b4657f8ad106860cf41e492cf261a345257fc17706862a6a57dc1b514d52b461a1817715363522544c65d151e05dc1a18a891536025c6a44a9b8c7a4b5c8eb92c90ba92a2632e8a8f0b162a2431e8d6e951f0c2c8c94a89861619742c58177068617542df81930bea35bc96b8a13a58e475a4ffc1cb11771d643ab81ad27de0df2350c2390d411f563ac8757035a4fbc21b46c989de1c0a209c2ff05e2506c209462d9a9e0cf41e4837904030e6c909866a83630c0c17f82f905e206d4670417782ee0d0c2e58201067a0f241d481b10aca1354060875d0eb21d5c3a685ad0b360c0c17f82f905e20704316819100361b2404a84010c1a18cc2fa8d4f173e33840da8a6d142614fc1648735100e1f4c1ce83788d930be418181c1075215943ae87590e9a16b42d183c310de29b450988bb148e14fc1648175081e1f4c91288070d261cca316c1cb02ee0d0c2e5820106160cfc19e81b109de03042d685a90b360c0c17c82f1003601dc200809f0c5a16fc3ea89ff14de50ec14441778d92063c0c8801103960be418181c104020c2c0d884ef0b96135406085ad0b461f5407b89ff23da470c1e1817710df06d40dc8bb282ef0ea42b2875d0eb21d34536886f1212291c29f8177082a0a8c01a91ba93ff0be418187590eae0bfc1788703254233823eac2f9060607043ae87590eae0bfc17882870e0633844f781b51461) (ReplayFast.packedGroup 6 0x16cc1cd87c714231b943ac830305f20bc41cb802d004e0a340e289cd167a2c5a21ec16b0dca0c142d9875906060be41788a11073648bc39293fd087a0e5c0168027051a32840e28507139910f63728a11245e4ff439287590b52168c2cd830305f214cc21e8d750e1a28c42e18d1b091e117c0e08a589463359c31e8606887b16dc3ad87590b52168c2e28d1b19be0eb40c48bcd041210f43484a118eba1d6c3cf872500961c344b485c30b82346466c8185239a0c5a4b4c3a90c7a1d6c3ac89690b8a344c66681890636282e10484510d2125a61d4804b0c7a49da3cfd3cb1ace182c2e0870d1ae905ae2da85b30eb21d5c3cf86ff146218342cd830305f20bc4016802b004e32940b5828d180e07845e881c503a606e44b48a0b01fe2842518c5b50eae1d642d9879f0dfe0e5c1cd81b11462170c53b4a318eae1d642da85b30f3e1bfc1828397073606c451885c114ef4f2c6b54a319a3e35848b08d768f3f0c142da85b30eb21d5c2d1859b05f20bc43cf8a19a2ba14ca3cfca1909de0c143cf8d611af610dc2538c70943313bc18285b50eb61d5c35a849b143210dc6b04a198b660caa4fdc02b01091e7e2da85b30eb21d5c918450b894e10da182cbc70f3e0c142858b810b664934182850b05e20be414687570606012c2ff8903838228da441c1d30359142e2d98b90860b0c140a48a190b66493417c82f117320a34285837f1206220c4fd827f187e003464449fb82922e642d9924d1712220e2d9924d05e20be414683a90f3e183450c83030b160fb40f0888303a627ec94649038eba1d6418182f9161e2bac30181c11461142e2d9924d05e20be40a48b99051a0ea4165875d0eb2168c481850b014627bc0a18b0f160a24e437380fb1949240e2d9924d05e20be40a48b99051a0ea43cf860d14321d74181858b07da078444181d313f629ec55e8a908a1716d422785b3249a0bc417c828d085a0dcc2d4859b098a1a4c4f783a90eba1d64587850b16090c162cd82f1120629dc5888b03143216cc926875d0eb227845bf8529060a275c1f686e717112dfe3ae875913c20be4178828d194a1ba44d94b1192061e7c30685b3249a1d6418182f916fe2f1c6528b110b8232740e08c790e1a06d44bc4bc796fe2e662d9924d05f20bc40168529014a480a5bfc59b05e22c0a53bc59b05e229dc581c16d23fe05a253bc3a9009617fc3ab830305f228b60e0897a920716cc92687570b360be417880f702d20a3448189ef1371240e2d9924d05e20be407b828d0b3605a43cf875d0eb2240c51689e113661ba45c44a2d8c222cac5c449038b66493417882f901ee0a342cd81690f3e183450c83030b160fb40f0888303a625fc13f928c860b16cc1828ac09107301c60187250752012c31e870d17ee17045ff479f910628645bf838d0b661e7c560830305f207042db85a305f201648a98142910716cc3cf8ac1249a0be41788883051a27bc18182f90b5a017404f85a3028a002418182f9038a2eac0dc8902910716cc3cf8ac1143249342d4859b06060be4178828d038a29dc44183f307d62f6c5f68c07174a131413f927d037228b2441c883226529de3ad87570b6a1adc11885b3249a1e7c56089ef0b1628645e58b0314ed2dfe2d9879f1582286492685b50eb61d5c2d4859b05f20bc41cb80010056113c1468b7f07d6131435b89ef04622f7c5e34b7f8b360bc40b48c6319322fec0a58b7e958300b429483968f3f2864560830500ba0fb41f98a7717950c162da8a1906fe02941c185b7060a166c178816d0f3e47b408c4ac18b6649342da875b0eae2b0435b823113de2e645efc009040e311a5ccca1917962b045cc8a77178f1d6c3ab85b50d6e08c450c8b0387e6081c5f14ac18b66493417882f917320a342cd816914320e0c1bf839b0b6a16b42d485a306060bfc262844f088e028c191824313de03d40a18499078e170498181c100a62f1c5e58bb315824fa404a8b0324fa2fb25e5cc6307e62f5a5e3c5a90b361314178816906060bfc17c8bc718ba314c55f8c4e978f0bc417c828d17662b040a593e9191232842548b02976726bc4ce80d9114d2e6650c85b32852508a5bfcd730eb21d5c44189b1136e1b9c4dc4a198b6649342db82f905e21f3c14685b30b6e1f3c8ba924d16fe17145b4886f14312dfe5bf85b30b6e1f3c5c8d24d13dd2dfe5bf8a330b360bc42d985b70f9e05a48ba85ad0b460c0c0f0802b00fe0e5404a83c696ff16cc8ba913294ef00346994a3395ee29da515c96d142e282c431806317f5286617c830303820bc4146875d0eb61d643ab82ff13de089c5158a37146228cc51a8a190c1e4f6a5b4c027076a0e5256ec60115b92d3600c85e100352d260e0805285430a84596c3d312c62a769508cb8854318341b982a10b5a166c1fe863d0b9219843ae875b0eb20c0c17c8b4f169a198c5a491d7039607042e38a170646180c5964a4186060be40e28a41248a06e40e98bc693ff0c0c17c81c507b62a7443280671419254e6b7858b1aad1b2e38b87ac8d931d743ab81770542254c36489ff0c6217d4365839b16ee4a040058961036a2f7a365c7570eba18c42fa863703962da400586cb180d2da63ab875d03be18da4ffc95302ee16b42cd83c907fe2b2c5bb46c992a60a840bb85ad0b362da41cd86c907920ffc01189ff012a))))) (q (q (q (ReplayFast.packedGroup 6 0x168c1de83c90eba1d6c2e08d4713e2180c4fac9f5167e174418b49f182d6343465e81770eb61d640c482090d22114495c831882ef05ac0c085b50b661d643ab81770e0209a44f88963140a06d40d34a0595e632f24f8c2f9060607040b585ad0b360ff40c0875d0eb2168c4f88a51169e18f43008b2f077a170c50249f185f20c0c0e0816b0b5a166c1fe81810b4628c430187e5077a0c7c2e189f1140928c63ab87590b6616d40bb86ff09de0be418181c102d616b42cd83fd03021d742d18a4f0c7a17f43f283bd0b8630d20bbc16b02ee060459682f9060607040b585ad0b360ff40c085a314624f848c381b10c061c343f283bd063e0c8c4f887d094631b1c0c04a199a8e352c686875d0eb61d642d685a90b462e0c5a386c106e235342c58d43091e117c5af4a078eae1d642da85b30dfe13bc30783768bb31d743ad8b3f0cc62cc221ec025026e01620c0ccd1036a10f40c08d6f19a2281c6b98d6302d635242d1859b1686223c277852f2412162c699917d0bb20dec4468a08940f1d5c2da85b30eb21c044b4c2692485060621e8d630eba1d6c18182f90bb217146b686c112d206044f9c6030bfa070453541818bb210f46b18cd10b8a35b4360875b0eb2281c3368181144e29c24b4c43d1ac617642e28d6d0d821d6c3ac8969063e27cc6b9870d286e2ca24f9c16b1a9216d42d987590eae4ccc37f4969887a358c2ec85c51ada1b04182c75d0eb61d6418182f9168a0c1459f45d982d6352468a839f0b5a168c1de843d1ac61d743ad875919a2171c957831708a250dc34882090312061c2ff85d1167d10f62e18d150eba1d6c2f9834302d649446a443058bfe0704524416b944e05ac2d98969285227cc6b78a3b060a170c2e2940b1ac50c162d98969285205ac68a8a3b087a27cc6b785d914320c143ab85a90b3613045318697146128ee4b489f30bb22864182875b0b52166c2608a5e8b9f173c0c249f392d228640b585b328521d743ad875913e629c453585fd149228ec2e2832319a235b4a0f8a56947705ac2d98969285210f42ec875b0b6a1d5c35b82311a2a28c6219843d02d61d6c3ac845108be28ec6b649f3887a16cc4b4942902d617645188d630b8617044f94a31887a16cc4b4942902d6176450c8a310b8a35b4219875905fe0be43318667044e288a518c43d0b6625a4a14816b0b6a1d6c3ab86b7046217643ac89f31462114451dc6910412080c67e4a318b6625a4a14816b1432334451885d1030928c62d98969285205ac18c8d14943305ac2d99429226127ce68a92bf1ad917660b585b312d250a489885b312d250a40b5849b0b6a1d5c3ad86b51ade47c43ac85d90d2a48bc526837f0dfe29a40d58b3d1ae517662d9896928520c0c178849b02d647c41f681e1067e0d0c0c681930bc217646b1496992d216cc3ae875702d634cc31981cb153925a621e816b0b6a16cc3ae875b0eae27cc31989690d6a0cac24d8cfd24f235ca4b4c16b0b661d743ab89f30c660c144b4843d0b52166c25e9221226229742fe8a431432170c2e08d1522c235b250cc75b14be1d7452e8d6324c6172c51d49f3887a0c142da8a1925ba27cc2518a8c93e725a496e85ff0eba166c2d483050b6a16cc50c84bd0c062cdc1d481b50eb21d5c4f9863107e60dfc37f8b6700161b9c60349f382d633424b4c16b060a16cc3ae875712d228c44f9863294631d6417c82f114620cac67e82891ae609ec51a4a318eb216a42cd84bd244229824f9d2dd12d325a40b585b30eba1d5c50285c30b8227cc5484a198eb61d5c2d4859b225927ce2d981cb0b4616a4182848f087a05ac2da875d0eb21d5c18182ff05f20bc40da8cd119b246b4318845f16be180459a837f0dfe2d64a0a81b092d30c142db85b50b661d743ac87570b46166c17c82f114622a5c319886f004e25a41da839700b2001c0848a1892d317242d685a906e225a40da93e492d3012c3ad87590eae2ca42e689f303161adc4b48ac4952f05ac8984a3182d616cc3ae875714622a46319913094631d643ad875d170617242da85ad0b5228c40c58b4714060dc493385c516be498455d81810cce3362518c7590eb61d745c1804b0eae1adc56a89698d2e2a3221ec3050b6605ac6ab94291a561d5c3ae942d0c6105ae182816b230610f20b5c5b3087a28c44b4863d0c0a0e6c0b5886f004e0e5c2778a7682d725a431e816b07521c94546843c946305ac4b4863d07521c9421e8a31151b06d466f4a318c7a0ea43738a7692d305ac21e89690b8228c438681b519b128c60b5804b0e4a168c4b485c10b520c142e1848f087a1d743ac8a311aea346c22f8b5f0c020c6a518c16b0b6a1d5c3ad86b5093649e44b485c11a0216d40b587570eb61ad424d92790b864afc6734a1180961d743ac8a97151925a6502843d82d62844917896902d60c1450883a90c7a012c3868a310b6a1d5c3ad843d0d6a126c2e092791a0128c66a885c11ab52846182816b14621b942d985a30b362a446a8863d0c120e6c5088533005a33141ca83c925f6186a548c30502d628c437285b30b52168c2cd830305fe0be417885c30b82123c6888d5b198a1c34305839b075a28445e091fb031214cc614820914f704dc05080cc946310f4518816b14ee1b9c3054a778b6a1d5c3ad91670d6928c60b585b50eae1d6c21e86b50936) (ReplayFast.packedGroup 6 0xd64a0b81bf9a92494468a418185f20c0c0e0811500f600540b585b50eb61d5c2cd82f1051a060435a86b70b16126c19d818b02d227bc9fb8a2b146606c4a038d488303168c2cd816b0a6a0be403d81150bc20c0c1ac85c70382005427983430b5a16a40c0929d00b610040a191f1082213020c0c5a30b3614d417882f9051a0c0c0e0886f037e23740c082a11a3e269418b42a18e4a48cc4f441818f4a353a0bbc5ad0b360c0c178840103c2285a08ac16b02ee045465e417782d616b42d181770b8617041de818105f20c0c0e0875b0eb235b46688d15073e06d4525834b149106060bb82f9060607042d6816b0b46170c1de85c100f6064c1d5839f09a20cf40c0929119b106061cf82f9060607042d6816b0b46170c1de82a10b5a05ac2cd84010b46170c1de8a4d05f20c0c0e0886f0046060430885ff230a01dc02b44d1949a1d743ac85ad0b360ff43f287db13e228121d5c17705f20c0c0e085ad02d6168c2e183bd05fe0bc48d681b505420bfc17c830305e246b40da816b163106062d6816b0b46170c1de85c10b6e1d743ac82ff05f206045a0926d0bb10d2e331831a854329343ae8a4704a3183c1bc417782ee17141288cd105423452128c34b0c7a09421a5c1770b8a33341508d1284a30c0c17f81770b5a05ac2d185c5077a289c3ae859b05f20bc41d48251073e0e948d68bb9036a4a7420081e111a6283a150c1770eb61d646ed8691041201ec0c9818684a30c0c0b5875d0b5a166c1788a4710de4a7420081e10fca258c54141bb8eb61d645a285ff149106063ae875b0eb22d0459f8665155505de0b585ad0b3604546688cd9199a0a8419e83c9080216dc18182ff05f20bc4363837903960e6c1d291a300464f6208ac1b525f201ee0b5875d0eb606041d588bb0096045431e861100f617cc3638d4680f704540c088bb009618441d586c70686045403d8601030222ec31e83ab02ee05ac2da875b0eb232f46a385c30b8234346a584d1063206248fd845f0cce30946a18b530676492a03dc181022a18f40b5875d0eb601ec6a385c30be64ba4686407b830222ec02581150c2218f432083ab02ee05ac2da875b0eb21d5c3a685ad0b360d2c2798b2f150a27dc5a28401067601ec12886b51672270c34a84cd0ad205c41658cdf0da21f843f687fd253e1ccc0dd879e89e705ac2d685a3063e0ef21a5c8bb0096060408a8611075605ac3ad87590b5a166c1a58b531532100403b801c86971d743ad85f31176060408a863d02d61d642d685a306962c6c1de83230b8a1f4459092610cce2aa21a5c181022a18f45cb88bb009618fc1d58177065e1d3426a834f118e281c6b583770e5213cc3e6411591760eac0bb832f02d616d43ae875b0eb21d5c2d685a317062d3c5018251022a1a4c35a833b0be62c945a384d51a8e1b443f488c706962d041de85c513e90d2e207839f069504562d6816b0b361d643ae88bb07562d3c200875b1706012c0bb81810b4604542e285c1077a2d04919869516de2944893839f168e344a08ac16b0eba1d6418182f913ea2d044fe811500620e940e48cbd037a29b24fec7590eb61d745c1804b02d6171c91985f30d2a0cec5b7411586b2170c02585b50b661d643ab8b47067e2f149fc92a7022a1bfa4fac16b0eba1d642d685a3077a0c7c19185c3168e28ec5af48bb82ee1d743ad8a4f13ea22ec2e349f593ea0eac51885fd06f127d64fa8a31075629724fac3a90b8228c42d6816b0b46293c1de83ab02ee06043ae875b13fa4fe44fa816b0e4a1b9c919837693fb0ea42e085ad02d6168c1de875d0b36162c29789fd1a2635ac1cf86e7167527f62d1816b0b36162c29785b50eae1d6c35a83a90b5a0ef43ae89fd0dce27d668f866b13e927f63ae8b4b067627f2518ca3114a317040c0816b1a8e0eac5094a3182d632f45278d0d0eba1d6c5184a4f82ee05ac0c085c30b8a293c6a38d4b0e1a353c5288d4d0d820d6454d4a518eae1d642d985b50dfe13bc0b5875b0d6a162c24d84371a85293e52883a90b8a0eac0bb8181149e297c52e8d7694bf1c943738d750b1629dc6ad4a4f875629443868a5d075605dc0b5875d0b5a166c18182f9038206c43048a4f134a4a542004a5d8eae1d642da85b324fd29462e285c3075605ac0c085b50b661d643ab863d0bfa351c6b2870d1ad61bfc277837687570eac1e4932302ed04560b585b50b661d643ab85a30b36110c9048531022a1c0251dc7590eb61d745c18d650cce498455d43ab830205ac3ae87590b5a168c1de83ab149a28ec3078b40875716b40b585a3077a06041d583db0b52166c18182ff05f20bc41cf83a517d22ddc5dc4a3b830216b40b585a3077a28ec1e4817706060bfc17c82f1067a0d0c5288317235929462d6816b0b460ef43ae830305f207044f8c1b5148d22ee1b185f28e5b46f43e543ab83020f240bb816b0eba1d645c98cbd13e2012c307856d14060cf41a183591a1a0eac1b18d4689a305ac45d43ab8eba1d642d6816b0b460ef45a083a707561d6c5c182510b9206542e3940d0cc21d643ad875d1706012c3a68b5f0d22134410487d30b261fac367872d031206ec94f49f1879205dc991818102d616b42d183bd13e228ee30791e293e305ac65e8d0d0eba1d6c4f88a319a96171c2f98343062e180c0c48669063127c60b58d0d0b5a)) (q (ReplayFast.packedGroup 6 0x19949158a2482b348ac48741578b5a168c91c83c300620ea402585ff0bae1d5c3a687ef104a056c45988a3117a05c4151854b0266013c3c48b7b231e20d43b187f903da105c621871902ae056417386cd0f55056e004815a9043243c02788468fb7152c2a18943063a253a0adc8250fde16b42d19239078600c41d4804b0bfe1d5c0ad897b11fa013c151854b10ba1e1e0998c430ec61e220adc4d904a605d42d685a324720f0c01883a900961d3406980d5104202fc027878703da105c62187710ec646f40ad86a30d9d056e38b87150ed6056c3e6478789b2094c2d685a324720f0c018804b0c5a1d5c444884728020a8c2a58133244a1e1c349858b237a1b3c3ed8663086502fe2d685a324720f0c01883a9009617fc2eb862d06161d5c2d4890f14c60a8c2a581330f122dec3b187f918861c6443986610cc619940218a5b144a001c21d80bf092520962d685a324720ef418883c300620ea402585ff0c5a01ec3ad87590eae011c028804d12f622f443980d301aa04bc4108a63147e500419d831d0d0e294c03f8a5b00ca198c5ff47ef8b5a168c91c83c300620ea402585ff0c5a0c2c3ab874d05f203dc3f78143008e46e4026897b117a21cc00381710296053412981ed188602ec8a78a25053a0b9a3f7c5ad0b4648e41de83a90bae18b403d87ef175e209444286c10c7a35dc6b6865d151d2216412862d09e616b42d19239077a086c2eb80971ad52096316858b085a16b42d19239077a086c1d485d700f635ec6b3865d0c7a2a3c4a947ef81ee012c2eb85a30b3614c444287ef0cc6209427985ad0b4648e41de862d0eae4bc4282831d16b52216279922f0c5a16a42cd869309824ab23f7c5a301ee166c298804b0bae13cc3ab87ef0a0a20966ae87db0cb235823f7c95b11aa1f9612984d90ebd1f6e31685ad0b4648e41de821b0752175c03d8d611aa22a3c3e8c63d1aad1e7e03d875d0eb64ffa150c75d0eb20a845228a670bfa2992150c1af0eba1d6489582a08baf1d6c3ae807b0bae17ac1b1862c8e53484c91943778f3e0dda364c07b0eb61d645c2468b80f64d022ebc68b0d9201ec06086e50c5a175c3f1835915c51bce03d92128baf16b42d183bd0d161b2459e807b01821b943ac81ab0de6064c2eb87e315b91bce34586c909de1b943f1888e8d9313cc37285a30b361b2429a852f0de61ca453781148e531b24372862d09e61bcc1be83c923e228041cd807b06591b26279837b0e521b2427947a586fa1e7e1e4916723e11b26364882504d22c9a394c62d00f64d5c379c37b09e51b260d586030de51a2e34583c90d924c8c31646c98d9213cc8a48d128d9313cc2818509167a354464a937914de2f12345c4f306f20df48d483a50a062f145378d508c5b01ec3648c170bc301ec90e44f380f613cc3648d470eba1d6c65e85d98bda13ee0c9929089e701ec2d685a30b3613cc27d8d0d06b2484c19e91d10786100404a92a70f36006a27dc4fb0bb2352a27dc31109e6352427d8d470c7a0ea403d80c106161d6c3ac831908a21a1c2f086550c5917863ac875b0eba16b42d183bd168201ec22886870cae194c57645d9862213cc6a484fb1a8e18f403d80c10cc20c649c085d30cc6064c50c44fb8436343465e807b0eba1d6c2f583430bda064c3ac8185030e0c5c18c82090c02180c22886911706199c6a544f38eba1d5c27986330bea353c0c88231281113ce0e594430351134603d8659151d06060da92de82d72c2407c895880f705ac0c0807b0eae16cc3ae87590b6a13443808d4f0c66072ca1f8cf289a31d5c2d982690eba01ec220cc810c6506062d9875d0eae01ec31883c9159616cc3ab875d00f618c41e483790b661d5c3ae807b0c620f242da8633039650e40c081b103510d2e051918a830306042d9875d0eae01ec31883c902d645bc1a585c5088216dc3b485c50eb61d642d485a305fe0be4537868a86970d2c2e187570b661d7403d8631079245bc17c8303038206040b585b70eb20bfc1cf922f088232c468c89f90ed206d460d822f043a288a1a5c7570b661d7403d8631079245bc0c085c7069631e40da8960837706ec59f43ab8bfe28721a5c2f9060607042e285b30eba1d5c03d86330c6205ac2d685a90b46166c8f5802500ee01641ff813706b229bc249832685431d743ac87ee830306043ab85b30eba01ec31883c915fd06fe5118601157506063ab85b30eba4c1403d411586060bfc17c82f1074a0e7c5dc407b822a01ec2f084f30b5a16a42d1830305fe0be400a8017038206041b892670b8a06fc437805700b647ac0008143044e032a0dfc5a90b5a045403d85e103020dc40b5859b07fa0be418181c1002a13cc2da85b30eb21d5c0df929d00ae47ac0bb80011a9234cc446917d27d622120dfc5a90b5a045403d85e103020dc42e2816b0b360ff417c8303038213cc2da875b0eae06fc50b818b0d6e06fc2d6859b07fa0be418181c10eba1d6c26882a11a8e352c6a6863d0d8229aa150c3a5178a29cc5de41bf8b5a166c1fe8d491ac613ec6b6418185f20c0c0e0811500f60bfc2f0801509e60d0c0b585b70eb61d642d485a306b2171c0df818123d621bc0bb91ff0052001c050868a830305ac03d8193022a0d0c2f08359037e06049c08d46830304540b587570eb216d42d981810dfe1c0413484ef0686) (q (ReplayFast.packedGroup 6 0xbe40e285ad0b460f0c3ac875722761c0c27787670fb61fbe3ae87590fde2bbc3ae8759279e17fc4e080f9128d1fbe514890501f225c23b3c4f30ece0dea3edc5ad0b460f0c31684f300f6484c08a477589e6025c6ae43ab87561c9e2eb8bd109e626942d1859b0a6a32942d683c306060be417881c5051a0a840dc86f301fe28a2085c5d7004a008c08586cd25151bce470897301fa25b2366c62d00f61d643ab85a30b360be41788a8f0cba0442085c023004a13cc31686cd0de6042c3ed46f38d9a166c3ac87570b460be4178842d02211b362d6859b0802175c9f984f2821718b42d680230b3610048f882f1004a01ec3ad87590eae0be408586550d0e27b42d1859b0cd710e4298410d86060bc40f0818c8217008c05f8a2706060bc40f085ad0b36100431684f30b46285c085879b07b60ef45fa821b0b161dd2085c30305e207842d6859b080213cc92291870c060de205dc105017e18b403d85ad0b46166c18182f905e202ec3358727021647dc0868047008a14c4216865d151e10040f086cd23e210e419687ef142e1e6c37992888f37258c50a879a8fdf13cc3ed862c82171d643ab82f905e21c0c08582868fb7025c4a9479b8eba258c9f346f38eb2052c3ec85ff13951b3618182f103c216b42cd840109e62f6c64c83db03a6491450b466b817618b418587590eae19ac3668703000e09a42d182f9020e050c9138c7d193a454463c46cd8c5a0c2c2d1859b05f2001c0848143014614c2335c62d06161d643ab85a30b360be407b81430cd61c0c8a985308cd703dc89d41118a6227b205dca270b46166c088853505f205140a185d7194a04143ac866b0d9a02ec0ac8023008e301c0a589790c02270a05dc5d709e61d6405180bb244e35846838d770a0a338c10b8ab68d9b19ac2d1859b022214d417c81450286175c652810509e617f42ff86cd02b2028c91380bd1ac235dc282866314a91b360118047180e052c4b8466b8b46166c088853505f205140a185d7194a04143ae87590cd6008c0238c07029627844e0860312e919ae2eb84f30eba1d643358b7902b214140518d608cd7175c279875d02b2028c05d92271ac235dc282866515690446088866b0bfe180c0d781050756056405085a905fe03d4906875d0d9a01344e080d111991b3608283ab02b202842d482ff01ea18b42d685a323d61dbc1de466b8bae04141d58159014a35840508c3b241a19ac02885d70c5a13cc03d9213243e347a335c5a905fe04141d58159014203d4100920d0c5a16b42d1866b077a01343b742018bae18b403d82008cd725c406888b88757175c27985ad0b460c0c17c8025005207141e1809f134a2f446038315837205d64b88865025f01941bc4111817e175c27987590b5a168c18182f90222056401281c50786269418a8bd082231d642d485a305fe0be405080a51876358468381110d9235dc11484930432118c55941119ac21d642d4859b05fe0bc42608d7b0486129c34b8acc820b18b4185859b05e205b40b480290222041400341118b360bc40b4816d005218b4185926b022218b42cd82f102da16a417f80f506b216b42d19129025d055e04a801a825f18b43798111822204bc2cd82f102d205b401485d70eb216b42d485a305fe0ef40ac80a1014a04d407a8c3b092219ac46780ad16690446097859b05e205a40b680290bae18b418587590b5a168c08883bd1292055c3354111825e1d743ac895d0b360bc40b4816d005202fc2eb862d05fe0be410d81590226044405080a5026a256449e83ab173e35ac6b085650d261b2432287f30452248a097c12f05461b32097c59b05e205a40b680290bae04bc0ba47898b5a168c1e192a707791b362eb859b05e205a40b6802902eb05642cd82f102d20bfc17c80a1020a029409a8d6107561b2411481748757341c6b085a90b360bfc1788243098235ec11c84a7124d05d62d485a3092635dc3318665123905668e4862c825f166c178816902da00a4316830b0b520bfc097926b01e9055e00381358eb21d5c08981110e0504be2cd82f102d204bc09a85ad0b460f0c2a580f70bae0c0c17f82f90392055c38c87f916f604cc112815882b706f40c441598c5a01ec0ac921315ad056627983a519b206f49378a1a82af1d7417f82f90cc219941178157143e180c55541578bfa17fc50d41358a96048c07b85d7015204c45bd87f90e32198493091da825f152c091859b05e205a407b85d705fe0be4018813316f61fe438c86610cc61994097822723b504be2cd82f102d205b4014862d0eba16b42d182ff05f2289c02c83bd00a601d419e831d04520eac55840c3812a015205fc59b05e2012c061815702da05a409782a3017d04be2d685a324720f0c09a805d077a0c4401883a9009617fc2eb862d061613cc3ac87570e9a056c02888a302b220840ba84d9022604440528417025e310c4ad87030fb645c46b084f90b25056e3ab890f24d24a9a05fc5ad0b4648e41e1813501ee0174018804b0752175c31681230a9604cc3c48b7b0ec61fe462187190cc2198c0ad804f00ea1c1405f415b8eae16a42d1888714de124a09ac5ad0b4648e41e1862d06161da2061c5ad0b4648e41de83c300620ea402585ff0bae18b4185807b0eae16a417f80f506b202a48e8879b018603140ac82a30a9604d45bd87f90e32) (ReplayFast.packedGroup 6 0x16e43ad87570b161adc6b082310d9235dc5448202817f0c0c17f82f905e2341c05f858b1ac21b246bb810b1a0e162c6b0804128521d6c3ab830305e2080c102823113de1aec016849b032210dc0f084ef07da0e62085c21719c102fe6838041285235cc31e83a91af602fc08586950d2e04440868d60822301ec1c3410d8eb61d642198a0b0405042e05f8041285235cc31e830d00f60c0c17885bf0cae174c6b08343067a2b441f6823103c2064205fcd7b05f20bc41448041285235cc31e830d00f61d743ad8d770d822c342df89ef0cbe1f3c1e480be820b174c1a1833d25ae02fe1f691d703a6301a03ac4ef22cd01062eb804100ea31c205dc75d0eb606ea03ac075008213cc0ac80bb0d9a318c08580bf0f1204145eb410b808202ec3668c630c5a13cc18182f1074a0e7c5d58c4f0046086c0858bd703c2317c1ed863d0fb102fe020807502b202ec3668c6309e616b42cd830305e202fc0118bd7080207841ed81d3150102fe2cd82f100ea056405d81690b460be40a287668177010431684f30b5a168c2cd830305f20bc4012802907862eac0e2816d28262f5c1d2831480eb0104279807b0b5a16a42d1807507862eac05f83a5014a028462d810d065a124c36480ba821b01046058c5b24721d6c2d485a30922313c969846109362ccc08a869518d90396231843480eb01d405fc04109e6044408a80bb812e31b203ac04109e618b41858a6f0ed2316c605809718da0454364849b25c631aa020c5d70c5a0c2c279875d0eb61d643a685a90b46166c18182ff05f202ec05f922f073a0e8c03a8201093e2dcc5c1860114e2071409a89e502e201040ac811114de1da426080f50d260eac20984d301ca2d8c614923f0925010605d849f0eb61d6409a89e50c5a080403a8b7306060be405f875d1706180453881c500f650f454782f10046010408681e111222fec0318a98826b08043ac875b0176127c18182f9017e1d745c1860114e207142cd82f102d248ec09a8158893f02fc05d875d0eb60c0c17c89f2882715c416591de8403080405f43ab8eba1d6c3ac88d70bfa236a182c2cb0e6901d605f922f00ea1a6c34980bb0eb61d6417f82f1060a17f41218ad8860b02fc91780750d361a4c05d875d0eb60bfc178824315a501d624d80bf0736175c316807b00ea127c182858b0e510c166b081151ab901d62eb849b060a18b48f880bf245e15a427983a3074a0e7405d875b0eb21d342d6859b0fa61f3440387630e5e1ccc30682e105960b24200805d011e01d42fe8a9900ee224203ac75d0eb6277c03a888a860b2e7c08a8b9c8363355c2538d6e822b1d6c3ab91c082231d643ab85a30b360be4178811108860eaa086c60d017616b42cd830305e210040f08a8a820b0f6c56540c18c1e4b3a05fc0bb0bae18b403d875b0b5a168c18182f9020a0ef410d81c1017e35ac0d880c106b228f205fc0bb017e16b42d18105077a18b403d875b0eb21d5c2d4859b021a0cfc19e91d1021610ec26086590d6e045405091a722fd0456209862c821718b418585ad0b36042a086c62d0b5a168c3c5810482174a9c8f286cd0801041605d8304817f1d743ad85ad0b460c0c17c83c3039206ea05dc105017e18b427985ad0b360bfc17880bb021604543938159021a162c0bb82430d9a0eac22191f1079210043af8190821b02fc08280bb0216045439384f30c5a0c2c3ad87570f3603dc3b48097099a134432c86b5093618fc320833d06864a4c086819327024e8c316836317ed19062d482ff01ea18b42d6859b0676055c200463f9aae30c436492e31ad913362d482ff01ea02fc08280bb0216045439380310bae1d642cd82f109821dd41218b9d186e133416282490c7e1f6c32088d101a627523edc8f301a6227a320c5d70eba1d34151854b02661e0c5bd87fd05ce1ccc39885710c82274a31fc2c50ad2037406c87331162225440082a30a962c52266c115006202ec08280bf0bae1d643ed84cd0ad21f8c31f89a301aa23123f1c8e701aa226231fc5d70eba1d34151854b02661e0c8c787fd0f561ccc39782cb0c7e26823edcacd124e230c97187e48f3702fc08280bb02161f6c393475f80ee2b2c02a47278bae05643f192090236329439385d71ac213cc316879b09361d7a3cdcadf09e51d7e8ea91f08e4f175c316858b1af61a5c2eb80a513de081c683411d928a26fc07c8ae8822b02ec0858159020a045490487e302361c9a08ac0bb02160564082879b0fb602843af85ad0b460f0c279807b074a04545e1832d0652025c08e86c917991d7e05d810b0b5a168c1e18159020a1e6c3ed80a106060be40e285d710de16a417f80f50eb2168c2cd82f9120a292c4b888b904a6136406a8a4309821a4c3af86610cc61994249822914391f6e17c85a30eb21d5c2cd82f102211e6e32e817707560c0c17c81c50b5a168c1e184f300f61d6c3ac82ff05e2028c21f82870d0e0cb411481150fde31e44378c0f18fa085450d43ab8eb21d5c17c82f113d905de052852b0231042e05d81050c5a000408583ab0ece00a4a0980bf09e61e6c0bb92ab22ed05de18182f9038a16b42cd82f1080207843ed8ba517f606e40bb47db8b5a168c1e184f313fe29023cdc30305f207142d685a3078618b4279859b05e20e945d28097179a134420081e114821e6c50447678606)))) (q (q (ReplayFast.packedGroup 6 0x13c32a810b017635b402085f90eb21d5c17c82f127960e6c05f8703072e00b414340bf820a010402585f90656013c32a810b017635b431e83a91a0235d4277852d086e500c92440bb8216012c0278655008217e4926875d0eb61d642d485a306060bfc17c81c1044e043c05f86c10222334431e8a6b15722e0c43786030cd202ec5ae83b5091d0446088810f017e1b0417f804b009e195417c8227060607043ad81b5042e2882088c10f017e1b0417c83030382042c3ae875b19fa32a431e8afa817f01ec3ae875b017e32a42ec8cfa821b4be42f640bf8bc233340869321017d043e17f804b009e195417c82270606070402085f90656042c03d875d0eb635bc6818a8d19be49c410b8193143e17b431e8d66821b010402587590eae33ec103826904f22b6c381410b809645dc02083f3021a042c5f1410d8082012c2fc94290216002c675410b8082012c3ac87570bf21d7431981cb020a0cac0d682690e0614b4a1482790faa32842518c88820b012c02085f9249a1d743ac875719ee041431981cb035a09a413c87030a5a3242082c041009617e492681051a56166c2d4832b097a013c32a8d5b1aba042c6a886c10eba1d6c6ab87d10baa174c5b681930662284a082c041009617e4926804f0caa356c1958d5d0216354436081051aae1f442e98343067a4b5c1f691d703a62fd2085c75b0eba01ec2f681930082012c2fc924d009e19546ad8cf7198a02fe0da9270809f010402585f90eb21d5c17c82f10dfe1c0429682868097013c05f827b0082042c2dc804b22ea0fcca14928319d5013e08585b90eba1d5c220804b817e1d5c18182f905e204441d4804b0512013c67e85ff0629013e088804b075202fc020875706060be40d392390bfe013c0e08a5306fe0432027c0bf021e044402583a902b21c4438985ff24720be417882890eae0c0c51b86f5038a013c028850703a600c44408787127d069e4b181598222012c1d485ff03510446087810b02b2194c05f81110e1a340437386e90eb61d5c21b849b16a90446088849b036202fc59e8437021d0446020810b036227bc01681a70b72044490a863d0c0a181c1cd8395079206948eb41118eb61d7403d85ed02b21d5c35d810b0ca606c490880bf167a069c17c82f10512043c020875906060bfc0c581c1044e0444549837f230a06fc3089165170506c60d382f905e2042c0ac8289021e10b4020807b0eba1d6c3ac8303161e1844307863d14fa2bd40f083ed03621ac40c58b010bda1a120d8c75b0eae16a42cd9272834f0be4178810b02b20a24329810f017e1d6c3ac8d6d19fa1c3413d8b130eb61d5c10382310d76081424d8667086505660d38d6f02b21a5c0d880bf040e086a0acc1b10eb61d6417c82f10512056458941b1817e069c6b7810f167a1ba48af810f085a1d6c3ac8ae516e606c46314159834e043c05f86e702b1069e05f821b04f6069c0e5936c834f02fc3928a8d017e086c13d81a6821f042c05f82a10402195c32d8347021e35d21a3c2a10216080432d80bf043609ec38683468437086c67e434785f20bc4085820105120a8432d80bf0eb20c0c0e08a35036a2a343928cd084030a8405f810b0eba1d6417c82f10402194c6ad828919ee1c3413d8b0f0fa217846a842a180960ea405f875706060be417882a10bfe0a2467b831584f6240a150c2f905e2042c144865700960ea405f8757060617fc3869211120506fe3ae8759037e2ab210dc7251a0508069fe8d56837705ac4ed41599ade2d5c67e414581f624f208aca7d14fe1b9c53c410d8eae2cf43748a6882170104186807b0b7e043402085f7017e042c3868d6d19fa1d6c03d87590d12082409a80be8217043402085f7017e33f413d82f905e20a2408587590606070451a410b82160104186807b0b7d0436020830d00f616fc05f810d167a010417c82f1022a1b9c1d492390bfe0e041448af7034d045608a80bf021a2cf40a280bf021a2cf403d875d0eb61d643ab82f905e21adc118828914fa2c3c0c5863d0bda081c67d4145817e012c3928a8d034d045605f804b021a2cf43ae875905f20bc43088b7c8223461c508410d817e0434386804b0e4a0be417882890eb61d5c5b2827b13de340c35a86b70936044431e860f19f601ec3ae875b0bd60d0c2f680bf05f209ec24d875906060ce4675818b067607045438a16822302fc020830d00f647cc29485bf19ee0e14a0e84310d16339a086c0bf00f61d6c3ac8757021a1ad4088868904120454681813584f6081208ac7250752012c91c85ff00820c3403d875706060be42df8385038229a2086c07b0eb61d6408681110d0e1a242288209017e051409a827b022904d62d4859b1a06339c3fa8baf026a33ea0a2c0bf00f61d743ad811504f6340c3fa872519f648bc9b785ea826b086c25e4115817e47bc1028d02822302fc6ba921123dd04363ad87570d6e08c40869211068d04363ad807b0eb21a1c34482f900820c3417f85bf021a0e3c8b58224821b1d6c03d87590d120bfc17c822500f6010418685bf0eb61d64344868706060be48b581c107120a82085c0410bee44c2082c0410bee50a205fcb89017e1e7c6b540bf820a010405f85f71ae618f41d485b900f61d6c3ac8d07021635ec36086971aee4d4c3444105808202fc2fb8d730c7a0412085cd07017e) (q (ReplayFast.packedGroup 6 0x1c4407d82c7107a244c20b862512711c460bf8179109e105c20689b30c4626aa171c17902f605f444d80fb114d09b616f82e30a0213dc0b784d90fa61fac38841158dca1674177808d0e8e1a4c2d282f70e3e05fc0bc816f0b5e0c040be811523c2228413689b110fe2c244658b07160a1d44151825309b207b43f491710f024a7c0a8814d04ef310c09280e884db05fc0bc816f04da09dc0dd80f913b2276c42a88ab13ad22860bf816f02f605f449b895912ae210c450895504da09dc455c75104a613640f6929f0fd31fb4388c70d0d9d0456372859d05de02343a386930e92169417b871f02f205ec2e4811504fa09b413b87110fd2255c07c89d88fd306ec349817f02de05ec3a9825309b21b443f087e90fda1e74550929f1156058445e80f90ade15ac0a788431296254411d81e30c5e1acc48848bd8c1a05fc0bc88550e26078c4eb8625130522ae306817f02f21cdc07c88550e2610344eb862313891cde306817f02f6210c389840d12aa188c4a547118b4a0bdc372871f02f205ec172871112b10b9607c854b13b506ee0bc817b02fa22ac07c88a082c31d4c12984d90e5a1b4208ac60d02fe05e40b7817b02fa26c443f8b09126e232c58387510a96094c26c86d10fd21fac5508713160a188c578856f081a1f4a046c5a505ee1b9438f817f02f205bc0bd85af060205f4413874f037622f44d8887f161224dc46585710a96058439b81e703da07a40f189cd160a27ac08a81f923c217942f38627160e2b8457884d9082a01943e682e50ec60494046473782f624dc2d282f70dca1c7c584854b054605e44d88571059605f4465817f10fe1d3c0b785af0602231494f88090fda1cdc34988c7160a47842e488cd160e178c570841509ae1eb2466c5a505ee1b9438f8b0902fa232c26c870d0da5231e0b7929f0fbe05f4465817f10fe16ac17e84170e261eb42e484d90dc22c1a462c179136215c4165817d119605fc43f874f0b560bf40b7824f048e094c12589eb15862c1c55388c3160a105c46286e110de1a4c3568af90e6e2bf426492ba918b17242f4864715c21f7426b87d2918716bc18085e523c105862d282f70dca1c7c0bc817b104e06ec45e893716120a8c4d88571059605fc43f874f0b5e0c04306864f160a18440f6841702c204523c8c7cd0ec602420b0c17d119605fc43f8179136205bc18082ef03c201740b08ac3031627ac127876b81221d8c3b5416181a6091c3c88160837705e40bd86ed0dd206ea45ec17902f61b9c0a2c145136d22ee17b8301038122d664583a5175922ce05c80f49147128c971489f8146068c0c7801f0be209641504899a3a20d0c9a84891800217e42938389088e1554447c69b017d223618082f702f605fc5a4488ba47a47c2444c8891e0a1184822488988be118c77c48878ae612fa442c1d30c3522063a3930f0e9521ce2be816890df098433e86e2908f120c24380be906b0cfc20d91f0904b1384273844690430ab411247f5872e10641cc47f38a9e0f0a3f7c20908a203323f2c30d014a1f3c29485b9089d1f8e34382610d1d041e08380588fb70ed41c943ab8bf24eba071c4190cba069c32e80e3075611323ecc46108691f5625c91f08fa317dc1cc47af86ae170c2f7479f8b5e16941de879b82fe05ec02a478f82f605f445a80ad12011e2e39c86308f1305fc0be801a8eeb05fc0bc807e8ecf05fc0be80188ebf05fc0bc83ed00fd1d7610a82048eb71b5434447598e1a182a3abc77b0f4d1d3615187188e5f170436a85f08e530f2403f466b833e1a140104077883e01da12ec25d04aa063a0e3c54d0ae619aa0e1c1c305ea071a393c01f0032137421480be8e2707b420b8646898f094c26c80eb17360242261c4c70b2e130a366c063058e0582364c2530d9d1aee28384348d37138c26d833e8d3316542d084008d2f008c0ed807d05ae064234ac02b07da0e5231bd1f10c6a18dc2fa82f88ca3194466991e08d171294219464b883a192a342c259031d19d627486b480ef07cc03b809e8cbf16541e346418e061c2432a87208c7f18c4316c6390c0307d48f045e1867a47c4087c573021d1766a0887188baf140c21a41478aba051a2d8c70d0de116b60ef81908b53155405f43c5883210021e0c3c50b420f022d1c6b70d7a137c371459b8afe1d222c8c57f27ad162e1a2831889e7149c071410f89ba043a268c3b306aa02fa168c2d102d913362c085830c7112f60fb82a70175127e14481168883109c32544318afa059a1d5c4db075315e405f439d8e721ad21c7c6330c7248b40c643898a4e0e5a1c3c023012a4a7402a83478566050a19cc02b0bf20e5a198c6ad268d0cae26f86e0862b16242c785910dd20b049d9430784ca1eba181c24d0cca1b3a17cc57b05f10bfe04180810afa0b5c9fa42f985b21acc3a342f1856a1c7a150c4ed01e90a46310864e851f4784327822d8e3e17d4115d37b0e41086e27686e2840319d415885bf0bea1c7a0dfc0f106d2006a0d8c5270cba0e5c000844c834f153c2aa844c8343068411f818e808301049db415980824c02088c04116c1043e020878e821b010434c410b8082472a082c041239d02fe02085b081770104183407b851e0ba4148404f845a0bcc115404b89460ce2020c75b0eba01ec025804f0caa02ec66c81b5008204346b240418096) (ReplayFast.packedGroup 6 0xb044cf856d104d07560bc811501f205fc42a8819052e06ec04682fd02de05ec17b81d512ce07a41278291104e0b7c4eb8755082e079c15d899f0ada27642e681f924b6024c05480ab0ee226548de86d30cc208ba0fcc17902f60bdc18080310066072437941e7849e07a417381f9229e079a16fc17f02f221540b785af0602193c3118543138a020c4c1840d11260af45c5876a852306ec127817f02f203e442a81e9052e05bc2d783010e9e0b040fc929f05ce0494404914f0126161c20b873513ae183432741d582f2045407c817f10aa20640dd808d02de05ec17b85a503aa0a4416f824704a6092c4cf89d9132a230c4eb84170ada209c31286930d5a27442b48733100e1f4c172870f8cf61c82312c17902f603e440c856d104e05fc42a8417052e16ac17e816f0eee1b849a382e513b61c0c2e486611af21c643fb87f915421f4c39587128adb16ac2ce82fd05de1aac3708881268d0a4613982908a8716bc18086250c9d0a4608a80f903aa05fc0bc8855011a05bc0bd82f70b5e1694180854303c607b44c189d70522193c27b860d0c4e18944dd89c5104e190420a856d0e3e1cd417292ba8bcf1c644ed4543822a03e40bc85e7132a06ec0bf885502de075414b87a70ef60b9c8a784ab137613dc4eb82f70b4a150c39086830b22273a2f3c16f022a03e40ea82970f4e1dec9b581ba8b2302b40764543822a03e40bc817b05ee0c044ed85018bfe070437944f78b5e0c042f391e08957105414ac0ed03cf049404941d582f21d543a989d71186276208ac1bb02fe05e40b7817b05ee16940be88f510860afc08a89590e42075433d8679123e033c4a68293049602bc2698b8d03f223fc461895503da079a0fcc1e903cf1d5c07641d58b4a0bdc0bd811512b21c7c390865502f223d415f8811037616bc180895704a613640f391e112aa07e437b81d50526247c34085be83ab05ec0bf884303da136412987530cc205bc94f87a305ce1fb43cb914f0d92167417786930e9618340bd817f108607b40bc88f503aa24640d485910372252c0328c4283ab018c0ea41f982f605fc42183010b5e04544ac81bb12ae094c26c81e723c225540f687530b4a0bdc390866102f223d415f808d02de209c2b8826b253e20243f687350c7a1b4a0f3c17b12ae1d4c2d282f70e3e1c84330817911ea0afc0bf8843102205bc2d783010b924c3c369864f0fda25540f6929f052a0704483411d8b3a0bbc37b895f110104560bc817b11ea0afc0bf8843037616bc3858299022a255c12984d909561c0c08e85c909ee079c0f181ed120e24644aa862503f113de385870309b2094c3a8817b02fe210c0bc88f50b3a05bc177929f0f461fb43ef87970da21a4c3a5860d0e6e46344aa86230c4a252c48c806503a90476385825309b212ac381875102f605fc421859d02de16bc18082ef23c225540f68417253e0b9c3f6914f24ae0474368918d0d2618343a5411d8e161c0c0bd83010b5e47844aa85cb12821fec3f6817f1086105c26c82530ea205e447a808d02de17f408e84f70e32164c331866502a6053c621915501d113de26c85ab0b3a05ec2d785a505de1c542a186c9129a1a4c18e874b077a0f1c1b8802707d61f42255c75102f605fc421817911ea02342ce816f0b5e0c0417784ab0e8e209c2b884f70b9247844aa81ed0c7a330a27bc17902f623d42b8875102fe210c0b784f712aa07b420b929f0f5a1fb438a86d289ef05e40bd88f50ae21d440bf884302de16bc180864f0c1a1cd44018807101246f494f86d303c61c5448c87d30c4e10344a544ab8ea205ec0bf8843011a05e40b785af0d2612ac2e486d10fc21fb43fe929f03ce078c0f68907123225540fc86250c1a1cc441344ab8d2602343a8817b02fe210c0b785af060247846b4895503da17342ff929f11fe241c3f686cf060619848ce891e822b0a643a8870b02f205ec47a82bf02fe210c0dd808d0b560bf40b785af06020454381882704da478437086e31ad2255434986610c7a07b439888011012486494f87190496150c48f867d129909b60bf817d0f1217a400c423b9186178c01041158e1616ac2ce82fd05de04543a587470dbe17d432a8706822b0a643a8817902f623d415f817f108606ec046816f0b5e0c0434986ab1252034c1238c6f0e72193c4aa81ed04f21e8c3ce823a811b167417786e5011a1d1c08a86ab0d5209b413f817902fa169417b86e50e3e05fc0b7817b0b5e0c044d8887f161224dc4658afd15861d442a582a301ba133c2b5824705861c3463386d523c22c140f684170f5909b6372859d05de1d1c34987490b4a0bdc38f817902de05f427b85070a0209b417181450ea21c3c07d8711176626bc26787cb0f7e12aa387c17902f623a4492893501a6091c26784ab0f821e04075426d82f205ec3874115811a169417b86e50e3e05e40bd811504da1c3e07f80fd0dd623ea136c6e50b3a0bbc3a386930e9205fc0bd88a104da1c3c38880fb107a105c20689390c4624c2387c2e309b2094c2d282f70dca1c7c0a287510a0213dc0bf816f02f616bc18081610fa617243f591e10d9e1c3c3d687e901f620f40f689388fd305fc0bc884f03da26ca136c5a505ee1b9438f814505c6167417787490e8e1a4c3f4826c914305e40bd89b501f624ea0a2c17902f605123f4c17f02f6))) (q (ReplayFast.packedGroup 6 0x6620aac17902fe213c0bd88e90b5e16940188035158e26a20a7c5af0602053a0a9c17902fe213c2d78301082e10544d989a7029f178c8f0412981d205e40bd811511d215040bf884f05c605bc2d783010fa6164c3fc91710f0204a44d991e11186178c4b289a703d2093c255412981d205e40bd811511d215040bf884f05c6023417b85a503da04a43308721028a04ae2ff86f302f205fc427812b029b00c4049412b85ee0c040e4412982f205ec47482f70b4a1d344db87210cf219ec4d6898d0496164208ac0e905c605fc0bc816f02f60bdc2d2817d01f6159c41e812b104e1d3c0a68939082e045438f87210c8219842fc8129114219e433d89331236033c29d84d3015e1eac61187b90a0a11ba094c5a505ee045438f812b0c8217e42d987210cc205fc0bd80e901f620f40a68939082e05e4413874f0ace0b8c2d7825309b2054c0aa85cb125a053c0bd80e901f6053449c856702f204ac413874f02fe20f420b82e309b202340b787d3100e2e04094415582de351436984f50e59054e35f817f02f620f449c841702de16bc2d285c90bd61b4c3f587d3029f14f429d892f228224ca08ac14f02fe05ec07480fb107a053449c841703da05e409588270e9e04542b382e3011a05bc0a287030a7e35c431e8d6904da228412984d90f5a1f4c38b87eb0da5053e0bf817b01d203ec41e814d1272105c0f681790256209c3a781150ace0b8c04685ab05fa05bc17b85a50c1a1cd440288071542191c2e481510e3e051429f87d309b222840a786e282a30bdc2d285f50c81053e33088012432201c0b7817b0a7e1c643e9829d09a6246c33e8932829b05e40bd812b104e1d3c08a817f01d203ec407856705c602342d7830102fa193c8f0860d0b92049c39a81451006201c404853f237a053411d88a0829b05fc0bd883d02de094c26c86d30fa61c5c206929f1262078c3138912825704540bf817b01d203ec41e880f0ace02342d582fd02f205bc2d78301025624e432791e10a86188c30f8127122624c4041814d028a078c031840d180a1d4439c930f18021b7c5fe88a10d861b14365412b82f603a407d880f05c602342d5859d05fa0bbc095814f02a222842b6892501a631bc39c81f882a305fc0bd80fb107a244c20b87550ace0b8c0b784d902a21ea492380d10d9905460bd82f70b4a14fc49e81530e3d053e07480fb02f604542ce82ef029d04ae08a80e901f616740bd82ef0256053e3a587490d26053c45081510a7e24f40a9c6f70299054607482e309b2094c0bf817b01f620f420b81ed0eaa04542b3816f05ee169418087ad0fa61fac36786610e4207048fa414f8b3a0bbc3a5817f02f603ec41e841703da1d54407856705c60bf40b782f70b4a0c042b6822f124a24d40698247099e318431e8c5d0daa1c846339181028904ae0bf817b01f620f420b8755101e159c171816f0c5618bc4988065029a04ac450856d045e249449a80d3099e1632095c4d9025505360bd880f05ee169429f853b127a24cc096c6730e4104ae0bf817b107a105c0f6875502de1e4208ac17f02f603a407d883d101e0b8c0bc82e1059605440a682c70586209c48989250a8615b449c88a1082e131a074c17902f604544d880e9160a04ac16582c7104e150c53c412b82f6045449b81791362208c2d7830101d22c1432791e1024e05ac151854b0c1a05f446581bb160e136412981d502fe21fc046816f0256209c2b88735100e20243e9929f081a078c578862714f104ae2d783010c9e05fc43f8179136205bc2a1862314f22bc40f1856f081a1eb2094c5710609049e17b85a5045903a60be8115119606ec58384d904a607540bd893702fe21fc0bc89b102de07b420b812901d2049c095925a825305f4465817f10fe05e44d88151029a131a074c14f082e07b43d682e7025204b48a792571886052c074414f83da05540a9814f05ce453c92b82768377075408a882302fa232c0bd893702fe21fc0bc89b1011a16ac17e816f05ee169416f81bb049e091c12589eb15862a9c461856d160a209c20b857104561c8436f830702d61a4c570854b09ae104a115c17d119605ec49b8179136205bc330867d0cf62be40b5854509a617620eac115104605e44d8808d02f60bdc2d785a506021d543a7875117422c14413816b0dee08ac8f041bb822a0b9416f81bb02fa232c0bd893702fe21fc0bc89b1011a16ac17e816f05ee169418082e723b2453c92b81e724322b8414889eb0f6e2be40ea87210dc605ac2f18b05082e17fc0498a2f00620722148c11505ca0b7c0dd817f10fe02344618291082e2c12172c82302f226c40bd82cb0586209c2b68ac285bf05ec08a893702f226c417b85a505360a8c553870f02d50a460be88cb02f624dc0bf887f02f226c42d5816f05ce476492b921903ce2b8418381d515f2151426980ad0f5a053c07441e7a4ae453c26b84aa83ab198433c816b0a961c620ddc17f10fe07a40f689eb11862c1208ac08d02fe05e40b7817b0376045407c8297103221540ea85850b1e162426984cf09ae13644e789d1137627640f3822f104e0a4416f929f03d207b44b384f713ad0b7e2d58179049e092c4b389950cfa0c1a148c5ab05fa05e440487fb0e661a4c36f86610cf2179a117c5ab0b3a0bf417786a903f31b8444086de83cf05e440c817b0576) (q (ReplayFast.packedGroup 6 0x1ce438f88fb0a7e0a642ff87ab0f961bcc90c91bd0e32198437188f90b9a0c0c46f919d11c902462e4814502f605fc0bc8837082e07b43aa880d02fa22542d5859d05fa0bdc2d282ef0e8e1b842fa88f904a6172c4758093012214fc29d88fb025a23c2048c14502f605fc0bc8837082e07b43aa816f0f9a1d8c0048090812705ec0bf8179106e05f444a816f0b5e1694075877d0ef61d8c3e580930a7a14ec01888ed158e23c2095c11502f603a404780ff02fe05e407e8837004223dc20b81ed0eaa20340be8895011a16ac17e82f70b5e1694095872111f614fc14c814d104e1c0c1608d710bfa183c31e88ed11de35a40a784d3099e135c26c88f111e623ac47c831d0dbe177435283bd070216fa0a7c17902fa05ec44a85ab02de1ea43d687fd048e094c39988e711f21a4c9a3414d82f603a404780ff02f203f42d282f70e4223ec29f811502fe20dc01088f7082e07b43aa859d02de16bc177874b0e92051432c87070f9a17e43b185fd11da05341e1414582f605e4406817d112a133c26c88f3045e23e2095c11502f603a404780ff02fe05e407e8837004223dc20b81ed0eaa20340be8895011a05bc330812b11f614fc14c87190ff21f4c26984cf09b223c447988f90cfa08bc472882704960c52095c11502f603a404780ff02fe05e407e8837004223dc20b81ed0eaa20340be889502de0bdc2d2871f0caa04ac33d86830d0223e447885bf04a6136429d86f70fa6209c160826b05cd04ae2d282f70e3e04540bd80e9011e03fc0bf817901fa20dc01088f703da1d540be8895011a05bc2d7830105de2394149824b0256209c32082c10bf20b9c94f914f10121cd430888e303c2017462180310786071447680370de504ae0bd817911ca169417b871f0caa05fc41b8417101a05f444a859d02de0bbc3a586f70d2616fc339867711e2033c47c853b015e058431e8c2e822b03a404780ff02f605e407e880d02fa22542ce82f70b4a0bbc2b0856509fe13f42b188f3104e23bc08a874b0e921acc35781bb11ce17e42df87070e4219fc34088f111ca033c05781ff182904560bd80e9011e03f407f8179101a0bdc2d2811505320a4c47d88e50e4204a63408200822b023c07480ff01fa05e40bd8565104e158c477862f11c60af4306817d112a20342b088f3045e23e4129817f106e008447b841703da05bc8c685cb11d60cec0ea82f903210086074808f01fa03fc0bc817b0b5e0c0432780210aca158c413862311dd0086074808f01fe03f4094811502f205ec40685af0602193c8f0812711f60a6429f87510b9205fc0be808d02de1f4c2c987cb0ff21e043d88719025623ac1a88311028a23e44618020828b19840bc817d02f622542d585a504a6198c076887911e104ae330812902f205ec40685af0602193c8f0812711f605f444a82fd05ee053c47c82530cca23943b280ec825305e40be817b112a135c26c88eb029e23e208ac08f02f203a407f80fd02f620342d783010c9e478409388fb05321d44306817f106e05f444a808d02de161c206841511de23ac0a98627029e209c47188f90582078c1298cc2811f03a4046817f02f205bc0bd82f70b5e169418082e3022a2054474884f033204a44508253011e161c20b840d136626ac32781530c4e0a3c306882712fe051416481e30546330a047c0e905c604a445084d904a606640bc817b022a23a42a0817f109e02340b785af0602023c41385650fa6164c403812b0c9e183439a82e1039104ae07482e30252228426c816f02f205ec08a88e90a82066404788270aca07e2047c0e905c604a445084d904a606640bc817b022a23a42a0817f109e05bc2d783010256164c047864f03cd023e0cc80e905c604a445084d902f205ec08a88e90a8205bc09585930f0245c43e987eb04a605fc42788150b5e0c040f489ab045647842a185c9024e25fc369814503c6019c33184ab011e26b40aa89a6845705e408a819901d20b8c09488a109b205ec474854102de04ac0fcc59304a605fc0f3884e83d3066407482e30252228426c817902f60454474854102de04ac2c9825302fe213c0a981e78fd207263c09171052904ae0748129114205e40bd811511d2150417182f70b4a0c042b084ff09fa158c4d789ab02a626cc09581c903ce075438f85010289075639c81d483cf05e419d83eb134e172c6a241d58b56167426241c989b205e40bd88e9102a167417b85a505de1d2c3a486930d5e06ec2fc87070b7e1c8434086610cfe263436489ad0156485a0ddc59d0b5e0ff425c8d40825704540bc80e90ac626ac0a987e90ac226bc171812911421364129817f109e05ec47488150b3a0bdc2d785a505de1724095874b0e921a4c35786d10fd6079c4d3833b278217e40b5c95f0e421c1a095c5c9022a1fa40bc89b301d205ec0bf884f102a18340938713028a1f748a7812a82a716bc18086230c9d04a60cc8179022a2054074817b02a605ac09485610aca26bc1178826833305e408a8815011a05ec17b85af0b4a0c043aa874f0ea22e844d98827136e478408e872082d705e408a817b11d2205407482e30b560bf426984cf09ae26b44d789a7045e209c0a787e902aa05ac37086e310de1ab433c898d133a051414e80ab04960b143eb416b829e1fa40bc815302fe213c2e485e912ca093c04987710f26) (ReplayFast.packedGroup 6 0xbf417b85a50e42049c64986e1136a172c4d38145175a00d409689a8828b16ac0bf817b0b5e009c14f839907d60dc2096c5af0b4a00c496083c6825303a408a817902f6046c01082f70b4a322c0948721028a04b44d441458bea0e7c9608c7e825b17d4095c5af0b4a4b041de4129804205e40bd811b191603a408a85f501821ce4047817f109e105c02489b10a8205f44538b8f0b560bf40b782f70b5e169418082ef136e1c1c15185fd0cba19544d493270dbe0f0c27c89b5006213648dd4115809205e44d8854102fe213c40a80c101d2023c0bd811b004216742d785a505de325c3a5863d192604542fc86f7191626dc15185fd13520de41e183db00621e1a08ac65905ee16940b540c181d2023c010817902f6046c17b85a502a219043818c970bf204544dc8611018225fa08ac17902f6046c010808f01d2054417b85a50c8217e4024817f06020bbc14b81290a82045442e812b03c201743c38031006607144bd412b82f20bdc180898b034a28b208acc8b022a325a060cc9719160c0417781e101821dd401188b504a103061808c970c7a324c2d282f70e4216cc31d859d02f216bc1fe80c106ae17ac2dd867b181a31d40e08c7b042a06d44b540c19916030463f4129992e322c0bc89dd022b184430786c681d305e40bd811b0042328c074808f0bfe0bdc18081150dd607044b9411582f203a404785ff05ee0c040e0896c81d305e40bd811b0042328c2d282f70e3e023c0248b8f13b626dc2a086ed052e279c074827502f205fc42d81ed02de0b9c5bd8133006600d430540e982fa05e4458881d048e094c4d1856d13c9024e0e5817f02f20f24049408f804205e40bd811b02fe0bdc2d785a50602023c38f8ca301d2193c08a89db136e216c37689e70a86188c0a280931311045618085af02f2169417b808f0e3e00840bd811b194603a48f0864f0b3a0bbc3868c9b025226c440a86e7022a26e2094c59d02f20bbc37586e91032277408ac7470c3e257a074c9b313ae1bac4f0408f82f205ec08d8021011e04540748543138e18bc09540e9822a023c0bc80e91302054c4c240e9822a023c024802102f205ec08d82f70b4a05f409685f501d20514456881b13c204a4390414582f216bc18091e10c46205c09389ca81d317d439c817902f6046c5c785ab05fa05fc0b782f702fa1c2c2a582a30e0e195436f8c9b028a188c4d588a910a6272415e81e304a6199417380e913210516151854b05fa05fc0bc816f05ee05f445689b310ae277c15e81e304a61994173899701d32dec074412d822a023c010817902f6046c095d3c7192d0456047802102f205ec08d859d02fe0bdc2d785a506020544320864f0bf226cc4e38401022a261403e81a5004607144ba4115991605fc0bd807906f20e6c02a88b4811f0124010817902f6046c17b85af0b4a0c0417783c9011e04ac0a886410c9e325c2fc89d713c61854645898506ea078408a89c082570f240bf81790b5e0c04095864f23c2150c0418bd9025a216c0338988825b05fc0bc82f70b4a1c8409680671016049a096c813261d04ae1e4817f02f2215c4f086f702562614049c083012504ae2d282f702f22784390881b02fa22b4391817b0396186464b8129825219cc4cb80cf01563032047c3c9004205e40bd811b0b3a16bc2d2830105de1c2c381808f0c9e325c3a589d70cb21c1c2fc8c8b06ea0f6c4e08bd9022b0f0c048c0230ee9023e3858703079200840bc817b023616ac17e817f0e7217d438386550dbe023c5ec81df0105023e0bc817b0236008464d8049171e05fc048808f109e26cc033854312fd02460bf817910aa275c2a18892811f0a8c2a582fd02f205bc17b817d0ac6023c048840d0256150c452898709b219943d5811512f904ae151854b05fa05e40b782f702fa22b44ef84d90cca1eac4cb8115a31e03a611480a9026102460bf81791096150c42b408f85460bf40bf817902de0bdc0be82bd00ce216441682530cca213411480a908da2dec0e682e6809300840bc817b023605fc2d7830111d223d44068837009223dc32791e1024e23ec3758ca30e06150c31180e8809305e40bd88f511d2046c010859d0b5e1694177808f192e024447d86eb0bfa17fc65188ed11c21c0c3a586590e0e17e464583c300920de41e483db0eea2f62075c1cb00f902460bc817b023600840478c970c7a324c40682f70b4a1c7c390811d11fa1904308860f0bf21b1c645408f82f605e4010811b011e024447d40e991c6020c477809380ce2f62048c5a505ee1c7c2fa872102f605e4406817d112a04a433988e511e2033c0578c0c811f18ec0bc817b11ea23a408d80210b560bf438586eb0bfe328c47087030e7217d43838c9f0b6a195436f8c9b11f2199436088e5011b324c8ce85ec804316ac17e817f02f205bc0bd82f70b4a05f404680e9011e03fc07e8895106e008447b875503da105c08a812b0c1a0244413815105821c7c39a88fb100220143fe853f0532486455087a90e32191c26c86610b921b8c47c40918256183408a817b01d2023c07f817f02f203f441b802111ee105c3aa880d02de0bdc2d2814501221c4c3ee87d30a7e14ec47d88f10e3e1c8437b8672812303a404780ff01fa0514095811502f605fc0bc8837004223dc20b8755011a16ac17e816f05ee16942e480910d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c23d8141019913de0be817b018d13d619d84f509ed13fe05185b5249647c441a844f08f61a6c2ba8105017e05f406344c7898e38dc10a8e8a89ef0cec2f9841d0c4e193a1afc4af06be0cfa27ac1f50be5105620f840284a7094c20a82a31d7a3a1426cc217052d131e10b821d1c51094e1298ea3060f0034724425384a60c1c12984c689af3aa4268c00d1c9d133e18384c7801a0b8a255d2af1d05125e0c383190ba219ba24ac7d91c5111be13c820488db1ce435b443d830e064c9c78202882f4c7c0c3429d853a0c6a20ac5b71ce6105473884170ed24dcc72a4417882a39c4739921f1c4d10561298e7288274d241b1934f03460f7c0c6818f27a2054c2f9440d8346007a1cec2011cdd0e2613286e286a30d7419e43319cf2117c7394315804e16dc8a94307a55e3a82182c4af067d0c0e24784e7018d0b962a68555072d0b8e9578e4685c311445fe846b04e90b7e1f591f08597028c71142c98b6e001a163d2af1d6d0a8e91e82a2858b17841cc40e38a4e06c407183988583153405f42bda55e3ad2151d3bf06310a8624b859f09290a7610e91fb0c064ac214cc1af08790a5e18d86710c06062214ac00d1c8d0a462819148851f09ec921427784f6454213ac17d02f6033c5e9426d8cde126c11886bf0d71094e013821a84a3085c998424f8dea08c439186bc84970edc05f42478a66008211dc217045f09f4102422d87d608ae19e91f1072a043c1cc421b8b6607b2100c00d1c7d07e622f84611c6d07b621a831b09de0e6c1cb41e9859a090a0f3c35309a104b620c812c820f000408341e38bea467a0eac4e7116507362e2848d23a107262fa878a8377009c3ed41b18bf20e220d2c5f90361066632c919482df19641ce416b861e1f3a0b0c2d710e5057e015875e82bb13a4183415584ce086a0a9c4df0661054613382a0829b157c3ca4145800e006c050937e82674abc738412f801a002c71f412d8b42169c20d8329064e17142494127804a0ed414f8109072d047629c85950a6d045626a85cb0da103b607684710f721de207cc65d0b7d03ae07c891e81d3009c1cb40e7801a3212056c65b0972113a049c3f30fa1022e39286a2811309ec0d54049806624ba010c17902f6046c010814d05ee0c040e0809300620224010817902f6046c02485ab0b3a05fc0be805b105e218c436883907360afc2b3808b0a820a5c09986e50f06491c3e1815f02ba143c286814f01aa10b464b886b02a21ce42604093811200840bc817b023605fc17b85af0b4a0c045d681c50372024c1e188b510c9024e0bc817b02360084044830105ee07145d681b902fe218c436808b0dca20e414b85410092159c0be882f05fa0dcc2fc850f0f921e3409880a9015602b4430886925ee08a2045c17f05ee169438f8ca30dd621c2044c02102f205ec08d80490112022c64580e70056024a073c39b05ee16941778397072617e42fb871f1946166c3cd817f02f60bdc1808bad038a00d40dc8785120e1b9c486408b873605fc0bd8373116a016c0d7805500462f6403181a8811305e40bd811b004201240bf8089035e06e45d680e900a50226010817902f6046c02485af0b4a02240458c8b078604bc0aa8bd8811705e40bd811b00420124049808b0351024e02f8bd8811700ac0bf817901d50226010817902f6046c0248b8f02de0bdc180817d022a2eb40e289051172291451485410ace0afc14b80931916047437283390a1e2f643e487c50112022c3c6929f0f56039c098411d85ee169438f8ca30dd6292a049c379012606a208ac79b01d3008c0138bd9025e322a060c5c10daa17aa047c5c10daa17b2046c50306f50126010817902f6046c024808f01d203040468115061a047437b85a505ee1c840bf817b024e04b40d781b9175a009c029412d8b561ce417e86e1192605fc0bc82f70602070442489770b9625bc0a28bad006a4b0418b8c7e823b169417b8721192e18f408e8c92822b05e40bd811b0042023c07480c1011a322c08a8739012e327a08ac5a505ee1c8431d859d05de325c3a5863d1926170436a85eb025a04540a6c1b518e904b60bf817b05ee0c041cd925f1169045664b8c8b0b5e053c0a98bd900461dd43cf835727810236024808d052e0304074808f02f205ec08d80210b3a0bbc08a8c970e96196438385f9191604b40a685fd029e2f640a9815580464aac3ba415382f20bdc2d785a506020f0c0e28970829f0f6c1bc414d8b3a05fc0bc82f70b5e0c044ed885b12f215040e280310f0e01741ed8401139504b614b817f02f20c0417785ff034a06e44ed885b131215043c3805d03c10456024808d052e030439180e9011e05e40bd811b00422e3c2d582fd02de05f430687390bea327c38385b50cba195436f8c9b022a324c36086450c86276445785410d3e50ac15d82470ac2133c3d6411599360a5c31d817f02f205f42e485eb025204544ec88af133221642a080ab0e26503c098412985fa0bdc113411582fe05e40be811513b6216c458899b0e2602ac3ee8b7b08d904562d581790b4a17f43328663131e46844c9408d818203a4047863b02f205ec08d80210b560bf408a87390bea327c09489b70e0e17fc2da865512da1b7c64d89b50cca1b04046898c825304a407481150bea030439c817902fe213c40a808f009200840bd811b0b56) (ReplayFast.packedGroup 6 0x4c022839b157e049a099c19f0319049e2e0858481e708541174045808a028c18380010b660e540748575008a041420185b70ed2028c277801301e6167c299800d086e126c25181431ca103ce00985c10b6603a42778001072a011429b81050b6e1da405185750b8a04cc1b880f30f12145c05f41058002027418a80b500a903ce2da800d1c7a394c13e8b57040e093c7284045808a08040da853701e6483c0a040f38a6e483c71840458b6603a400985c50b8210b4022810501e6049c73f8e2b047706d490740f38b3e000427380f309da029c296810900b220841788690824f00042d9839501d215d4028841f080605fc1e481b509de12542cf81850326007c393834309d20c642308127031e14b411893dd1c75049e216853302de012c71c4105802617042e285b301d200041ca805104760412028c001024e015c02a82b300a108ee0be842d000216cc1ca80e90aea107c05f8519014d04160228001062a04141b88059284e007a022ce271cda39d4230858a802700042d980450026025411d80950b6e1da400085b30bfe179c5a6839902fa03c433d423b81d20e5402a83e3016a04145a681bf0b8d02e60068f7c813700347bb40138b6e01143b485b3013639bc7548beb1cb63a0414b8e9116d20ed427a801301d20c542ba80bf0a2e08ec756409b81360ed433f409b808a19fc04d8013816a02e414f8013064d026e02285b300020e5433f84f5062a026a27ac4850cf90c5604e841b0035026e02280010b660e5407485750cfe1a0405f810509120a7c02c80cf01360ab2022c0010b660c540228095024e17fc5a6817d073a0e641f8824b06de068c00e439d80020dfc089807e824f0004074810900a9011618a80a50b6601147548e2d1d46178414b83b51d21011618a80a5073a131c00085b3008a2da409383b5025a05fc07485750212146405f805906d206bc19384e725fe007a022c045052e3a6c27a8e2a862b16cc31586831d522fac71682971d220ed418a85e11d4518ae00085b50b66025431585ff014e2d340be85e707320fc4412824a8bcf0dfc2f346838b6619fc34080a7062b2da41da80e90aea0c52340c001111901160228e948cff0a5c23743158a2210fc18a80bf0cfb0da4193467b87e2092a315c095000203a431583868c8f00347b7464588c20c62321c39b2721190604a815726fe00720f7c095000207bc94e463b8b2a16841fe4417882e00622f3c0010bcd18be10e93308c5b00347dc462b8aa60152312c00d1db5188e8cd87068bcf02542f3857700fd182608681568bcf00042f345cf8b9e182230fc1cb228518562e086118b661ce431681c88c1f06d49e54603957e3b722ffc3b50b8d17f60068ed48bd311842c345e7812a450c03f85e385b605a22f0c0e909de03922e8c4a515bd1646230821a8b0f000410d456d801a388a27ace4309d71294971446f801a390a0a1c6d702dd01460a180510aa603a220bc0f509d60072209c5950b3e12fa029c05300ae15740a14133897e221c2bc8398808b011414b83110266104c17485c704ba08242db804f0ed211bc27a8243082d13d625c934888df39542378e6a88270974113413384124cc40994331a69e068c0c6818f02a613d2099c33102662f7418885c70b66009c209450187320e542b9854f0a650ab615681c0852f0a5c02244ab844e0abc064403f89c21374064803f00350a5e2808027004a0c442e3829705c2082499884aa8a030a5c17082c889af05ec0bf8052895716d4738856d0b0e025c2778e7b089e0ec425542978ba20a5a236c2a5044d0a5e26b820908da0a5c737446d8402082414b42e18146013a129c5b508d901160228252857b09e406f820682830034165404585c211442da82bd008a028c925844d019605042708573017e0c4428085c6808b0af418885c70b6e0cc42e885910bc2001c01380448bc316442288a7b0bc6178475e8eb51cca0d8c97845e380020b842d98413845a104a2f0c45f008f15a472f404588a2033453d85b7000e011402381b50bc23af475a93111cc9178622f82171d5e0e7c50d45d18ba2134422f83068ba33aa422f8ea28b9b2dd496f45919d0a117c745456984f2490a176c2ed05f60674a124501834602741b6801c89ff167c26244ab8b6a063c0c8819d0bbe466435b43b18b6a16cc35987090dfe0aac8cb42e385ba1ada125c3b104950af615e82e3098e10f21a3c1912626063218ac02707620e5420f8055068e015a171ce8b08d638a2163c027088612c41cb83b70ad10af673c846b1c4d094e12983150a0213fc25c80a30b6e001c013813309560b8c15e9377058d03fe1ae801a81b30b3406c40fd8b6a1642075c5cd01d6239407e899481d703fc07545cd92362a9c07d898c8b770d8419f45938552050a2c8c4af0d36112a18ac253062a14022c7c2790b134b6c10344cf84f2454218ac315099d161e8a48e708b0b00347254571873e331a2b6ce551ce239f41cf88288ad3009c1d4c3990fea0ea22b3d197050e036616781908163036405845658b6607740c882d90c71152e2ca85970931150e2d085a7093114fe39c86fe8a77067c0c74537801a3902286caa5131a035445f45018622171c28685010a6d14e61cd80550566015a29bc4c704060a5c745450d8622171c73c8e271cd608641018501846211ee0d1818e8283)) (q (ReplayFast.packedGroup 6 0x2947c943d18e3e080a1e5cf9301463b521d1c2510476003433d80130d961ba42e28fad0da614141be837b086a0f2c1e883a315be127423887b918ca31a43d546e98cf60034365876500263e447ab850506fa0dec21a83cb07a20e8c56f849d08e21ee46268c490f551b2e37480a30d951b4e369876581421ba23afce350142398a38ac3c901091b3678f80a11fdd19ee33d800d0d9a004c9848f6e8cf71d7c13c867b229a00343668f730b823dda33dc6cd001a1d7c33d80131ede1cb43a6467b8ebe1b340098715262219ea3afc00d0d9a004c3af876508d64abc7b747658ebe00343668765068a19143b5cf53014a3dc23b2c75f001a1b3400987150e62029490f8f708ebf003436680130d921d3c984875e8ec7443c052900a8e631cc47e846c5a0b202947e6467b8d8a028c33d8f048e2f1c5c05280a11e811d7e98c87138e26028439987318b823f52389c7330b823c12127c7130142093a366c23b0d9a00342b486c98e62028c36447579dba02847af46cd8476003436647558a0a0df43a9c33715bd1b360098753045e1b323a9d3090ad21d3e76c80a11eb51b363a780a10ad21b323a7cedd0b823b823a6ced101463dc239bcf010146419239ac0a501423bfa399cf0101423f42398cecf01ee0294364472d88be4dca395c00d1f511b3e0cb86ce8e3f4c842e747179dde028c8074715a0be170482d4713a01a1704805424f9e7e170479e41438b8a3f22009c24f0e1e004c0a180a3014a093c00687118d3e3b449ce8f528027004c127870f801a3da2009c143014602941278013001a36ac7688f5304f21c3c2c88f728e1f17048a68f768287093c0a18bb08de709e405a46c5a0d21704832424f802600343518251001a004c1278dad1f1217042e28f850b223df2127c00d049e1b1405280a30da61ba4376c2790eb91b16127800d02861b2a127c00d02861bb40d986c50146062410a8ee10b82093a362c5910d891bb600680130dda02942b48da88ddb004c0a186eb801a36ca374ced50b8a3b82369cf630b8a3d5a366cf630b823d7a365cfb70b8a3e4a364cedb01423d72362cfb70b823eca361c58102d11abe78880a11fc11a961d681bd0079050e352800d02863da2352c00d0286004c351d3f11b591a7e7b586838b8a3dda340c7390e1118ae0d983ad024d180e23083b786320cd4219424f875a180a0a1c1430c560edc006824f01423d4c33fc27926f1093e006867f1da2013c7b585c3001a004c00081c30b8e16cc7bb821908c606e412780e48cff17147b541438c560edc00685911ee617040a1867d875a0c6a33dc5c11e0118ae1db80130c1f00346d546098a0e09f45b245ff80321dfc00f43b7801a17fc05086090b82170c2b483b68c13003430481b50ad245cc7b14609802617142b48da91ebe16447ab45ffa7e20034009823b1b2d178610a8da48b230eb455f458581ee029a20ac00b1c790ede7ab822f1ec5093e50e84ef06460e5a009c24f002507060068f82817b00347ae40b583464e0a022c00d1f11004e022832f0016004a028c0091f2501162e081c1008a02d4028839b017a161482040bd838202d4028839b008a2afc05e413f8a5a0e6205ec5c126a902d602280bd207e170405e80b520c901160e080010b220294028888d076e0112028c0a3065e16cc00080e9072a04fc028851d00ba10522c8c591017a001405a908704763c843b485691fe102d602280b507362afa2e7c215030d164619785910b9e002c08285e1027d179e2da86d70d691786000888d076f0edc2da85b30002179c1cc83f1049611d422384e10c11173e2c885c1017a403c2b490aa808b0cbc02245918b8202f405280a11e8208ec8554585957e08d2299c6bf0e0e1ae487644f584d2139e27792a50ce113661e493c6892b06d43f840458016011218acffb04f2423a05ec0bd049f0cbc1da800b027d02f605e824f001a3dac11d8f7c817b10b419785b303820c545b483b501d204fc2ba805d0806106c20f812d064e02f414f431583820c54127832f001a3dac7cb800b027e0e6c307439d8a46100a0e0c32f001604140e0813e862b002c127832f000a04fc1da8315073a1da40068f7d1ed6133c7ab439d9df20944785431580160cbc09f83b5049e0e742e0800d06290e760068f94862b3e642e18fba85e30bc479385c31e910bc62e085c51e450b6e04a801883db00040f6424f865e002c12742c784f206aa14bc5b30c7d093e09f8105000216cc009824f0732000404a914300fe0e7416d857702d1093e2e0839b062e0fc41cd8343068a055c3c4824b01e22e1c0068edc845f117c26c41c1812a00042d983f307320e742f3413f820a02d600085b3012a4a7402a8051016a04fc00c81f70381050e22f8f76820b01147378e81020a3a8c0a183b51d220a5c000839b0b823a940518e2d042a39140528e5b17d616d42d9822f1d5a149c1cc860f1d4e0fbc12592e508ea08e422382c71d55050e0228e811cde041475180a31c5a08540528e5b000206c41178eac820b01147378013020a06d42e08ea5073617140938e9082834ba400d41278b9e0c5a082c0010b660e54074857509de3a042e28e910b2238b472285b70ed22fac0828403024e145c05f84370936129c0a18eaa824f13bc72d842d0b6a3ab4299827d08262d5c103824f1d55011600985c508de) (q (ReplayFast.packedGroup 6 0xcfa3e1c5691edd1f067da80a31dbd1efe79780a11ffd1e5e0528ee70b1e3bda3c8c79123e104163cb80a525fa004c08287b99f96163c81547b78372377a082d32d00121e5c97e80130b66000408287b72056191473547b7814a4bf400987b70b1e3f2a3dbc0a525fa16cc00086450f63163c72a4105a5fa041436287a38b1e40b23cfc1d323ad0d3e495834e8f370a5c30893c28f2f1e5c996879a8f3b06bc163479b8f2e4bf4082800920b214047394797820a004c97e904c8f2b4b649c046d3835e1b4a3c9c39b26551e461e492ce8f1b0e84995478b817e056423c84468f1317041984787824a1574484478587ee0f9c05f478189760fdc8f8477d89c2190238bd1f1106a16d41f488908e2708ec38b46e98afa01fa34ac3a1063515462a88530828b051400e45e9835e4b722c1c4bb07ea47c210dc52d072d041610d921f020a160c10d801303a242422c2c3ad03724f2a2c1c5e904350d2619f834923e114062d980010c8913d62d9800118660b1471b421b820a13d410d839f1dee02849858fc689eb13d4389821a86ef1dec320424f86ee3f7210dc1050b660004127821b205a19141d3c0091cd5086e127858501420c4427a85c90b8e086c08281b5062217242e380091d060bfc96585832145086e082842d0a0216cc000864504ea00245f0822b07920e9c10d427580123a22127c585062213d42e485c7020a004c8159091020a004c0da80091d02093c96e818c849f004c05085c904ea425c0c9821b8002093c10d45858d2a0414374842d0b091d7e3e383968dd319ec60a85b3000200241628e288d970f248eb4695820a004c78644f5820a13d41cf869501424c2c98c86ca8d2b13d408293190dd113d608284f5020a0c4434a86cf8b8e0cc619893488d2b16cc00085c1214233e400482c51d0d13d600985b309ea426422f81ed212113d600985c121290dde0508f0c820b041490f8105073e1b3c27a86cf0d2a1d7c3be8105073e002472a82ff1fa64f2c1bb93c50a064da47ec477d814204143678695073e002471382ff1e064f2c1bb93c50a064da4784475f820a1a54389c39f024d0bfe1a083f903be16b497682ff002a0cf2367c695020a0e7c9888013024e0af234ac105073e4c2c082931925fa1c4a27ac50506ed0af677d80a11f9504162d98001020a117c15e831b07361f6427783970026074427a914d04f643da2c3c45f05450af62c3810508be0a8c0098f2d01420af47fe45bb896616ea15ec2bd08651a4636084a70d41161e082845f0b0d19160af82c4820b004c08285e90c8a07448254645847604120e8c46103a2191230acf2d01423ff22f3c0091ce1160e9c0824f03a104162c781048a0316cc00083eb045a47c42d7859d0b56140430a84c08acb0e6c9e5424f88a218f49c085d5030e0c4c35f8209049e181213ac5b30002077c1f9838f0aca02142c18168849f1c2c34841f9875a06f49e5410980020fac11683950b4a16bc44683c6820b07e4082810903df3f340508efc821307bc05081b5024e0614004839b075a064c72e81091b8507be0da8127030a00241cd83ad032638bc6d0810983de0632082c3110b92171c21680130b6a000408281091f9609d47e9863d049e13bc21b849b094e0cfc8f88fd706930d0c1e485d30c2e1afc39186b4849f18f42d9839907920fb44428e548213004c2d9800101423bec608822d1e0618f408484ef0a32149421b849b094e47c441a8f07079202fc30b87230bcd042631e85b307320f241f688851c4d041608481050692093c27784370943126c19f91f106860f249c083a7a592475a1a4c42d0b9209d42d9812707361a54004875e84eb16cc00083eb045a09d48f8859d0b560d221b0c5b300021e0213ac5b300020fac11691f10b5e327c3088500820b004c0008c83190e093c2778105200618f410d845308b210dc25384a1024e0e9c18987d32702174c3f586ce820b004c2d98001024e0e6c1d683951b820fcc004810482130c4421680a102121df412785190a4a0d8417b82fd02be0894004827486c313bc21b849b067e20d41b080be8eff1ae42cdc2d90b35042605080130002093c084812707360eb46cf805500120254082424f8b6600041cb839b024f06d409341f9802616cc000824f0efe17040fc8c9b200a00241628e6483f3170400985b30002028479a8c330436002416281f88f0712cc19f477f802616cc000877f1926400400482c51cc11e06172888e8eff004c2d9800101423cc46158009058a38ca3bec5b300020b9434d8490858b1a541f682c48ef7167c2d383bd070d1de684380a31e151dde26681688e3f3c5c05190ae87471ddc769401380260e8c38740138e3e003400985c507461d943178f8880271c7c2e2800d00260e8c3bc87551f011de61d18f890eee18bc769477781423d523b8c25b0dc51c7e1d1800d1efa1dc438f87770e5a0e8c1eb87648eef0e8c98c8f83014a3d523b8c71f073e0e8c7c485c1157e3e123b2cf8301463b4a38fc3a300263e02388c0a501463ba2374cf130b823c5a365cfe70b823f8a33dcfdf01423c3a1d1c6cb074619ec006874d01521dac07b87108d3f4e7434f46d387364a72365c3a30026003436587551edd1b2e00683a300263dbc1d1867b0d3e3d4c0508ed101ca13d42818f7a89eb086423185b50b66039427a914c88e3) (ReplayFast.packedGroup 6 0x2d40da8291212217dc84b93a701824254093863d07360eb421a8de50c0e13bc20586e70792185a060c0b521360a4484885f7036a16e405a8461015204142168311053a062484c82090181037e12081db0321035e00680d7104a02d481540d7904a2024230868b08c202d406b93a72135035e05a846101520414002842d06222dc42df90990542013c10e80d7092e425206bc21d08c202a408281a10d62037c06b8a9f1182068c35380f506de17c2358c21d08c22abc358847a904b2024230888b0865202640e880910720e8a404c00d016a207444782bc81831b54404882509c6169c060864f8be207f4327488f903a02d4147824e9117037c9ee48899eb2028476b4881a0020284798487fa00e028479b4879a00a028479a481d90f220742c78f8c90f3003440e80b510e7163c84e481d903a163c6098871a5fa3da2437c1af0fe1207605a858f103a3dfa436c209087921ae740886980123dfa432ce6f10c700247b6486180123e9242ec00d1f01216e283850521ed2166006900690af0f4c8d248558a0e43da377c7250ddd01de0c6807700391e3e3c78a1c90a7002473e442b800a10aa427c3e923e12136282850a909714c4010427584ea323a421c14b02051ff62dc87fd1012126c98b47bd84f61d72256c7bd095920f628192f5246d091e17785a505ee0a2c123483984f61622416c35d077a04f48e1482788c207b207cc5f501f1209636a88090d12155c248470587da1c14591482184fe47ba40ec50704fe2c8c06d8102903738a40508e5690333d140509012836f06dc045481787da47c240ac0cf181102d697e80b4858b08e4253820304124e9c35084510589204e7b380a11dc91ff62dc86d523821bdc344477f8efe1ad23fcc6d5018217c40fe933a8fb34f442f642c58d7e1a320f7cf6501423b8a084cf1501423f9205ac0b503a2042416287d9016a07bc3fc8f690ffa40e4408c7c91cd504263ec81ef062204242c79032858b07bc000815f058a17e43ec80b507da47c424d87f9164640e23fcc58f0fb3041405a81ef062200143e58757102209ec3ec85f9101616fc3fc8655094e08e435093a71112080c33380a11fa920462c48756821317dc08447a3a78a4da2215c5f523cd07be3d1842b265a07ba407c65310111e8e05a93110f452036230888a901717e48cf48098daa1a32403cedf01423d823fec105000a17e42df86550cb240d481b845f274d1fe67eb80a11e0d1f667ec80a11e111e4678180a11fa51d8e36a86b48eaf3f1c0508ef68857074405a42758142309a05ac0b504ea0414832934f06c6068c215818d0c4e17ba215c363034606342f7801d08564f42362c00917e518661ad864e888b092c05f8519072502d605a81050c3102d605a82750e6d02d605281050d8a1d5c2228fd3020a1d5c05a8445800a0fac2fb844523e102d63ab82750d8a40cc8378005020a1fb483d827d01691d5e05287f91f8e1fe43b586c50ff21d8c3c88757014a00143ec8239256a3f5498793dd1fb11e460528fd28ec709d43fc80a51fa11d5e13a84b926921e443b14445888a16fa1fcc3f9269d1b1636282750eae40c43f087eb87da4d3a3f0c3a71ed11d5e00281050d8a1fb43fe87568d8b1fe40528fc70ff21b141cf80a5020a1dac3f087d904724ad41018fd504124abc18b865708a20d0c3f5868d067e3f6435f849b0d391f8625c87e08b371ae435a859b23e11fe62c787f88c330d8c44f42758c3209d481787350fd3163c7e7479785a61d2a30cc0a30f2e09d63f482750c320004660822c8c331fa430c827500021dac833902f001239cc1f68645067a17e41a1877da0da4e0499093dc8c6f0fe40ef86370b590cae3be815684c31a3c3438261065520167b88803801239ca3f4c275265a416230cc275069303dc05480a6845b17dc11642758c320d243f482750bee40ca13ac105000a16fc22291f107d60fb413a8f868fd31fe430cc6190ffa001408287e88ffb0014082865b097216fc19f91f106860e2ca0684468c33186499686c48fc34ba419f4619869218643f0932d1edd1f869cb907905fe002473d47dd84fa453230cc349020a001432d84b90b7e47c430c87dd1f5617d43148fb10d7a08c494247dd8c32417417f85e68c330e7c3ee43498c7a041400283490fc21ff43f686189003072c1a1938d0319186600090371ed240e400487251cd618641f681cb067a020400a818c8ffb1f843fcd32d20591f8631e8349020a00143f087e98fda1d5e3f4858f0ed61d5c3fbc23927b91fb62fc80f88fd3163c3ec47e18c7a0d2408280050fc216fc30687e90bf61fae04b86c5272e3dba3f4d32d20c11f8632e84450cae0cfc8f8834307920c5c18c8617073e11ac88d872522390d2632d84b906911f7e19d86408fbb02a407b92ad0fb712e405347d9a0d602947eb47579fb20294836410580261d5c08287d91dae3dfc05087cd1eb11f663ec8013020a1d5c11d8f7e8fb3004c08287571ed91f5e7ac80a51f411f3e10c90528f9b15a47b64757a5fa1d5c0828f688f93074c59547578f9a04142c787c90f9e1d5c2e082510fa33d8c0508ee08f9f1f34082858f0f9216cc0008311024e0e6c1cf874f0a0204241ca83c90f9e0284711879f1dbd1f3e71e879f1ec11f36082858f0f921f2e76880a11ea51f2611d81d10b1e04143b547c78972)))) (q (q (ReplayFast.packedGroup 6 0x21041b988bb00be319c0bf81790b5e16945ea814f0bea4b041df81748e531ca499980208e5305fc0bc82f705de0a1c1bc80290e51219e0dc8ba890830bdc17793330512008240ac0a310cd04a60bc817b005a22d408c405f80be198409440ab82f205ec420405f90ee19842d5817b0b4a05f44688c09102a19842d585a510ee126405588cf17aa05e402f88c11881233e43b8c4b102a0c6c43b8c4b075a233a468c0cf091e028c27b481590ee312c0bd817d08a211ac40a487790662f5443b88cf97522336011888c918f05ec010891b0a4e311413e8c6e90ef231c604943318812106294802d023120ce0be817f0ede002c62840ab82fe05ec0be8877108202ac41948c782f60bdc177817d019e476c228847f18b210d427782870041231632c86b8918719dc37148c1843a264a45fc00917c122f60bf817d06d6006a43ac0b119e9019e1ed91a480cb321460f81251775018e0bf817902f6019443a8063141a00cc48a406380c6019c4de48b58a5214b441d48b389de05fc0bc817b05ee0bbc0128117051214b445d8cef2296016a458c1b30fe105de0148176915f089c27b48a18b5605fc2d7817d114122ae10b8c3290cf05ec0be847f0191217e03686a7093d091e123806c907f0d5c8d5483b80da05e40bd82f705de212c144802d022d091e96085f9093d01b62ce824680cb05fc0bc883f00ca20ec01c884900da217a41dc17f02f205ec41d806d106d01960bc817b006e019401a88e0907f20fc01a88aa907f05fc0bd8867007220fa0a7c14f18a922b64548177109522ae0bc817b122e018c47748a98b3a0bdc2d282ef114d212e2ce82f70b4a0bbc144852f0041127e2ce82f70b4a0bbc425417782f205ec17b82ef014a05dc24f48a7851a14d401048a582fe05ec0008054914300640d1837090970a1c425489f97d6002462848958b5e16941de453f8cb214fa449c0b5000d1b462ce817f02f216bc03e807f03be0ff20a7cc61029e2f520a0c17f02fa0502242c485091202fa11ec23d0da1224613181ea911f15e426041f1831e07c40c8488b8336075c0c6488184fe09ec7e3487f89b6155c05f48718bea4cea122c025004e14d210fc24503fe087a42ac8711ffa21548774871904e44042848ffe904f141428190088f8b0c3491147ab86ea14f4287c7ab0f8a143a2afc55f0e41013602683c6904b11e43fc48139026207640e85050a0e435240ed0dd0a124342409cffb1fe2140c7f7480b90163f647e785031f99202e8d885090a0e41621d4c2e50751189e20e862727a120262a7837f0a69201e73c8f7702963f523fed34d09851b0e03e86c301011fe632b844c8fdb05bc0f1819904b6170c37147d18cae11f422543a989b60ea229fc5f50a7d1f362a684db0ae602fa346c68d0d0e0ac4112479b8f3647423e1c7f523f20e623cdc32d021e11323c5c575017d16a68e8832909b616a23bbc35b19a617aa3adc3b506511d3e3fa855d078d111601284448e2f19743c541ed8b8207b2373c71709e500fe26d803e8d630c343f646a7861a202a238c4711ead19160a18fd481c717e407140c18b82030231bc5c52729049e016812681af00b406b461588a229ea300c30b225d1546013822c892f154438044238c6e4bb40fe865088170a9c14343a3898216643cd436fa6b64152189c02b03be0fcc3bb80848623072431c84230c010b161b185f084370c3410d429d8462451210dc5f926f507b69a783630ff101de9a78363034601da09fc30d24a903d601586448183194c3ad40b1853a02c409f81ed043603d406081050e9e07bc2518b1d0522117c403842b0fa10a7605880f503da086c230921f163a3eba148c3d308664d4418983788437041400280c103c602c409f80f503da180c3a78571100d07b605a813f0162222407a921f1f3d03d605a80b1027e07b47bf83a308c203042fc80f5163a3e2a0f6c36f027e02c43e580c10bf204fc0588105000a09442df86550fa104fe09f80b110e104fe058813f018207b42fc87550f8507b609f821b0ad202c40608105000a07b48f38f76843715a405880c1020a00148cf8f7883db128c95f413f816a1f34058c00d0161049e2fc821a81af17e409f40b1816a0a440f680b12122487c12740b181ae07b405880b5243e412a058c0b101af02d414880d7057a02d4148887f0182041414e831081af02d414882bd016a0a4408280c103da185406b839f036a049c44092df263208c443c82c5040507b60f68291016a093c1b7c0c10bf2209a0f6c0c10bf2209c06085f9052202d408281ed08be21e432a80d710fe129c11c92b726b50c4614880b510fe4ddc43c4291801a0a42162c2090ff90a4606082910bf24bf405a931120950a460068291018202d40828005058a117c8f39098858b001408280c1233e4e9c05a937303da43d2148c569016a0a44150d39720a90a7632a82c48523030407ac10501af00148cf40c1903a030406b8813016a180c7d340d78182035c05a800d2139035e00680c1016a415c05a80c1103a40240508f390163118410a84330162080a060c0b50182035c7bf880908c20414000921f1f02209c2dc85f7086610d424d84a309de0c6c18c8f8b07360d0c1a283931f0a1dfc3fc86bf163e3e2206bc0d70c06202206bc0c1016a0a3c7b640c190121184345882501ae202405a902b08c2) (q (ReplayFast.packedGroup 6 0xc242d5859d02fe05ec2d280630b8a020c010806d00b6205400984430fda14d414f82df177632d469a9433183d016e036802101060c042d7803300c6170c8f085ab05fa171437185b50b660c242ce817f02f616940be801b000e006418f88bb0642016c22580af0a6a0e3414b863505f2072c0688ca7176a06f496f40d1825606b2057c5b30e72094c0c5863280db008404183010b5e00cc03185c323c2171418485ab0b3a1694036853103921fb41f584be8043020c17b85a50066018c2e2872105de008429f828a8107018c041817d006605fc17e82f70b8a089c27b817b0036006418f88bb0642064c02d80af194e33fc60a8bb5043a06f43c740af8066170c2e280af006617142e788ab030d02be18085af23c20bf40bd82f705de31d46648ccf19aa47748d1863d04320494490408382fe05f400c80130066170c0bf817d03261dbc00d8d31248234b2031c0330612217c32d85bf00be05fc0bd82f706020bbc143802101060a7c1c285f70716071409487d500c5024621f832c810700cc42f88bb05ee0bbc14380210b5e020c000843f09ae1fcc19640838b3a00cc18488a903c616bc0be817f0ede0ff400d801910be0bdc1778287004205e400380910fe600bc196825f0106071c0ae818b118902460be803302fe16742d7876f07fa006c2d28c7701220c743f3849b048e2fac5f7889917f1012625c93348073003401ac00917d500ce01a80330b5e16940a783c6806b2254019c04900be05fc0bd817d1176016c0578bb701a200cc0698035007220ba069c17f02f605f40198897006e20aa057c04902fe05ec02d80d3176d012602f8009009202bc093805f02ea2f640af80e682eb02bc0ba802b0b1e2f820bac05f009202bc0d8817517e6057c3ce4175815e163c0ba815f17c105d602f858f02ea12946744175815e01242fc875e81a705d4069403382f605f444e817f02fa22e4019883082eb05fc0bc817b02ea23b4019885082eb05fc0bc817b007200dc41b40af82ea05fc0bd88bb00b6017c0be8bbf197606cc06980d1015d05d60bf817d00364cb44504141a79a0642094c02b0ee902be057882e81a705fc0bc817b12e2238401a8848815f05ec0be8897006a22e2055c00d00bd01262d582fd05ee1694177828901a6050413a822909320124055812902f605f40958175193630cc0928933113602bc48d4175825605d43ff8c0c82eb05ec0ba8c39024a11ac499412982f6345c63f8c19043204ac092891a815701240a0817f02f602ac5db872918fd02ae02488a901a616ac2d2827509320bdc17e822902820bbc1448129015600ac44686c5179104a60bf817b181a2e9c61c886f00b502ae454814f0349012606985ab0b4a09d424c82f705fa08a40a080ab10760bbc14480210b3a05e40bd8117025205dc1228049174e2f245db86c590662f3a13ac0ab01a609d2247c1b3058d09d617e82f7115d05d602f802109de05f43f881010206034401c88c8828302ac17b82ef0512017c672814102ea22a20a0c02109de04a44598cef24022ed2055c0d305ee0bbc144802105fa22940a080a3014a110c21f822904ea123c67f8d05176a31ec60a846b04fe02ac573448f80be05e40be812b091e143461982171821123e01084ef00be05e40be812b0a1a086464d9169179109d617b82fd0282028c11482ef0512008422180a500be05e40be8ce51a2e306409582190a19050617b82ef051216ac17e85a500da123c0a080f7014208a413a8d171a3a343c60c827b08c61b1213ac0b11ab2357c13a883384f61ffe23586c584322a8a069c0d31076212c0bf817d0d8a057c450801a8f3b003469446c580be1b140048be48d8b017c05886c4828321d467240d385ee0bbc144802100be16740bc817b0b4a05040698117025205dc12281a5117e012645d805f00920024602404982fe05ec13d824717ca2fbc1d08a29009221ea123c00900bd069602f80091745034e17b82ef051222a406981a50256091c0a78bac8e531e7402d4247848e053c5e74247804205fc0bd87f1035e016c0d681cb09de017c0bf817910862e8c015807c834b22a40a78bb481a722a417b82ef0512017c069817580122f840af800d19d1034e09580d302ea31fa069c12b034a347443780d2834b04ac0bac03105ee0c040e283ad037228a2069c05f02f205f40dc820712da034c45b4141814a05040828ce518fe15a46564141800222b417b82ef0512008422188a50cae0c3c02f83010b7e17dc1c581c50eea47c4031c1e10282018c0068bea8283017c0068bba825709e413d8ca2815705fc0bd887d006a24ca02fc12b073602ac4528ba90282017c633812b073602ac12f8c590b8a0cb42288175114a2ea417b82ef014e10d427780210512049c1d28c5482eb02ac095839b00be319c0518c5901621ffc62540ab81563154095839b02fe05ec45d805b074a2ea2055c175029e2ea4095839b00be319c17e82f705de3114123881508fa02ac0d28c09187a0a2c6208225024a0854463424780be319c0ba8129048d05d60a78ba9025605061d68c4a825704ac0a08bd481570294055414190660504625412b82ea2ea40958c5502fe05e4015807d039631041dfc1b3035105d60958c55029f009c446412b80be319c0bf817b06e622ec420817500b604ac2fa84d70046053a0bac72910ce) (ReplayFast.packedGroup 6 0x7fc3cc87a1050121be13c81ac8f9f025c7fe47a98f52085410b8f348f531f3c77d44ad895a1ea216ec2dd059e1c023cbc57b0f2d219e2a7857300d9217e2a78575236514863cd852100d92146120823f00c9212e2fc8527072121260dc8d82908f37047048de5099e374a422c5e10432085c6cc4843830e0cfa420c4b907d20c7c19f483b8056044241bc3a5279520ce0e9943e8c0b18f43024831865a0ca420d817e905f0e6c98543ef8b3217dc1f7482b804602543614815868a4e023ffc30b1125113e09b91c285a314a40168ac1072616e41f483df089a113c16884db0ab201b22f1c0d30659020603f85e301011f9e00081c98b8a07220dfc369037e03c49ea4551839a0c9c2ad939f0aa2466a3f2cf771ed2086476845978b2e167c9fd46f985061c02370ce8700123e12276c215043a3e221f7c3ef0c7d099e27682670dc117866ee85e11bd91bd628186f4897f16642d384be887f1be421f47cd8bf20e423e3c3af00d9017e2fc8b690eb645b420d805e8f8711f43fc47ab87be4d92269c2a501b207c4269436183b20d822f8c2fb267a16cc19081fd0be11e7601580e28f37113c226878f896a1e2e23b806c862717dc18947478e1a1d1a3c2c3b3075e0fa4069878300d9134e12e8064828f4f240528147024d03b626980ec889700042da844b096a113407e87170a220d4c0364775883610a403f477387c60e523b3c33f111e0cf21fac013000d0bde1fa82f68cdb4cd4336833c8ebf15540364751853a063a3a3c14b136d0b662b9853483bb07741c782d903210f561ea93a08e53197418791928453090c1748228882b003420a47278b4e46da00ec1a300391c86019933902a91c5e193838306791b9e25c86d1889e112c8f888350aea153434d806c81cf0b3c07346198aea106403645ed8be218642f641878af2061a0f3c5c326924dd4909934f09b615542bc81e700d91b161ab87c686d7009c07141f38bf24b02037c12d26c9017e2fc810f063a148c1cb401d831a0c241b593750ee6017c00e8425000e01bc02181f28d034d149b183570cdb15e433646798cb611342258511096201b20a3c529076a0ebc1d9802d08fe11cc03681190afa16043f2411982420464154814686231ce42fa83108cdb0ca48e8841902fd18ce2fc8655159112ae00f801908520dc2065c4ab01950b4608c82d1023d177e31a84bd0c61172e826821721f905ee2da852902f6113a2d7c70d0cd916ae23f93c88b5312049e4417b8b6a16cc294802d02f61132031c5b500c6113a2d2d1f1106a020a2cec527089916560fe825700c9154615b80cc8a631ce42fa8632857f1d4415f93ba85eb0ba417a81e083e707cc04f44f78aea100225ec2dd0e8d0ffe23b832d08ee12f4193833b0b42167c2ca85b30b6a170c2268001072e131431d83ff0b5a077c359838e89af16d422644bd888e16d4196449f872216cc196449987d64d9423b847300da12d416f44918b86458c3d78265267a4d12166c2cd01cd0d3e155806486070c3c00283090606033208ac5cb069e0452242c6790dc511ae13d90ce888b06d40dc8dba8887177c461443f8b6648d2206c5550753108403642b380464a741598054871b06d40dc8dd286cb10648e94361854a0b3c03243218b664cfa18fc4e90603106c03642fd9f5a3dbc10b8f8085f33e2c7bc82171f810bde1f2806c85df13bc08f42e78a0a455a160c1b91b310a7e13c827b1fb10a5e10e8d9a85170a2c6f882791b990a2e13f827b1b7904c61738b7b026109d680690130a06409212cc563080e1eaa125c2690e0d0086051847f0041000e0019192848f004c2df424582320aa4144422d8336067c032422b864205f419f42278cb217d434041e788320d9419441d58af20ca420c81868393195c23e8020838f405413d8fe0838b17e407a40218042112a0d2c41b084e0722010c0210f35061e01085a882ff0084242417d804221fa0bdc021075105e601087c282ef00843e64175804211120afc02104550576010871682b300843c2414f80420d82095c0210dcd038e01080e282530084125412580421542088c0210459043e0108846821b0084393410b8042043a073c0210979034e01081e68083008402040bf8042056205dc021022102ae010810c812700840854083804247e2036c021017d019601080ba80c700848f88575106a112c07e82c080bf11ec206825903a900e60158092806f00842a68491097220d43c591f080670c242e28b708043017c006802100c600ca01ac4b926bd008602f802100c600d2010c0210052018c36840218b3a0bdc2d282ef0042229c03180ab006700cc0bd817f053e2eec02f817900122fac3b3802b196a01f40d993ac8043018c02f80e700be00340318021006605ec0bf829f177632d40d982c719d10086031805f0042233401c402180be003417e85ab004201b4019849f08fa1b7c40a865d00c62eec04180651a6a22ec03180211a72348c2d5859d098a05fc0bd86d10002113c27780d31a5a1b044858845006e0dea069c8bd006501b601085ab0b3a018c262806d01a2017c0558d391a5232144268d2281a31974223408380c6227a036c0210b56167403184c50b4a00cc18491e90a6201b42e2801319d2321465a84cf1a6901b601985af0b4a0f0c0484063806605fc0be876e80b70f4c8b740218066))) (q (ReplayFast.packedGroup 6 0x7dc12b8893067a47c426e81051efa17240338f971eae50fc7ce80af0745095e08280130fb507de08281f708e221bc7be406781c2041c08284a100ce03840838009020a163c238413d80123daa033c067020a07dc7be8f570142095c18f80ed01c2041c082863d027a186c1e483db10ee1ba41e8903c80cf03b403383e483ff21dc7c8406781da03840838105027a07dc0338f910d9621da0fbc0e10012041a09ec0e103a6041a076c0e1020e041400980091f1d038643f80e1020a0bfc82180ed01c20294082903f01c203b407b887d0d9a04f40508257020a16d42d9800103fe18f424b845708ba32bc65587a50a0613e412c91d706f249ec0e5839b1ba2063494e809503ed09661e682590fa646d20ffc219256a118c0728205263a08c421985d70ce219bc277826909361c2c29940ed81c2041407686450b1e04f2076c6610d9d038632885690476095c05086cd112a041400982f11eae3fb417f8ff50f4a140c27888970416085c0da8497254218f40d5842f01da073c30381ff057e038244bc23b04ae02840828f570d9a22540098fed06e610b43d2881309de16d42d9815b040608146df8231047209a404a818f1ff21c1c3278697045a16ec38e8158912b04142c787df0476095a178c2f102791f6e39f8f8e8d9b194443f8501020a1b342c78fee8d9b041443f850100ba03dc84286cd04761f6a43fc87f020a004c81d487f820a004c4168fed0142095c11d813c905b163c3284801899e432a3efc0a101463fc2083c651020a39b408285690476396405081068fb7041443f4779836a4d72328c105027a39fc250c0091ef9125e2508432827b041400990830a02421418f82ff211604f46f183f7837220da09ec1050026420c280908507ee3df47ed80a5210e051409e908c828b142c2818097211d04f608283f71fb60c7c009908305fe422c00280010f0202542dd814506ba01b409e91c300aa06bc2b243f7820a004c8418501210a0fdc0098105092d0fde08290290ef2421c18f865103960fdc1df8de287ef172405481050026420c280908501ee025432783c907ee0f9c8b7908f0b8e1dec3ef815c8ca3041407b86511bc619de41580950d2d19460c68193020a4f7c81445dd801239fa24bc73f2105110e0e59388863f20b417885c1063d0f963c4882c863f0cc408280132105095e08281071e1506662da85b3092d041e08288971e52004c78e81071e4a06641e58f2109720d0444a4199820a004c78e8001020e3c940888f1f112e3ca42c1825723e20cfc1e483e51e5606640b784e904b6177418f91a50dc63bac33b851b0a7d0f9608281071e4a004c78e825723e20f240008111251e3c7a12bc10500263c7400081071e4a044478f88971e52126c25987db05e2172405792371e5502be2c180af0a3601b41f281a5067902be39c85b3044e14fc1c7826903b24e0c3288443015d041e08281071e42029444e410785e210b4053810500263c7431e889b1e3e1e9427785031e56041c1e48375067a20049b44107820a226c78f85b50b660de4363927b0c2e0e6c0e58d9d0e4606440c6870904ae041a44dc10500263c7443b8501079222147154897820a226c44b889d8b1e3baa44bc105113a3c9444d85b50b66029476a8f21094e08e40458897040d227608280131e3a00040888f1f113616d42d9858f1dd6029476a8f21094e08e49ad9237112f09a444b489b820a3c2a44bcacf1e5522560048e2a912704140098f8e911f08548aa487f9cda140481e42f185e208c423d882c85e321f4082887f01424b9496882f090ff20b42e08331020a004c8a28fec90fb20b408285c100260cc481d482d820a3e544468105211221f413c8ff301423c8c43f882d035e4b84101482d820a20b46fb8105211221f413c8ff301423c8c43f81b903124102416c1050026431c28090d3211221f413c8ff304f6439404b90e3000a000494e80950b7620b40a244978b061ce424b822690fb041443e90d7014a3fcc0518f2321121bb4820487d820a004c863887d21a6223c39f8ff2911f04140508f23211221fc102487d820a004c863850110fa3a5a446c0091d2d21fe10a904090fb00247ca487b80123a5243bc33d0b6600048f8839902160e52374cf1f042a40f2327c00123e21ba404045eb8c9e17aa43ac51100d9203e3608a9524b11fb616b8168830f4cd41ac806f030e0cf23b1c5a50d79088611080ee857f05c415f42d186121fb202fc02700bd095605282d0837f169c0df422984aa08a2336c3590cd900fe000803e8b2f165c30c43f58b6e0fd2340c6530ec5167632e859c89cb170c340448589ca12121b2c54f06c9110e1328442848f001412342cd8b82203a12bc257059918662a7861882f702940bd440d89c61032424c6d50ca6170434382b1101d07de0e181f718e5211609f830d000e006c01393d482ef12fc0bb46b78d7a1adc20984bf0afa137c03648098002077c042437f8a9e15d41bf852f014a20223d0c1b510911e662bc857b0c71027e04f801a819701b40be84e101951be626e842900d913567f290a3234a42b208ac4d502290436259806c813f01b4270809f03f604322f0c6a9098911a63d4909908d240aa276c2a5018d0b0642c8f6485771c6c37c429789da3b4a149c00d1ef10a0642285e1052e373a10fc1b5058107fe14982bb043e) (q (ReplayFast.packedGroup 6 0x171482985c3209e1a4482a814f0b1e0af20a7c5b5043204d623192b504da4b8a084c06b00ce004c2e280af20a602940518fcb273a3bea057c067021202bc1ac92e6815f02bc052806b00121ec2057c06b1006053c0358109041a0284000811100ce17142e1905f03d63bf40578134829f01ac03385c5041a028408485c3029e02bc04b8f0701c241f20a7c0a10426053c09ac06b043204d4429421380d6019c2e28f051e1209ec2818b64841b0004084811100d6019c2e285c3014e02a41098807049e3f3c3998fcd0d220834178880b0f49093e0a58e730e7e39c2109c167014e0004084811100d6019c2e285c304260bc4106809703d7416c82f81eb20b1084e08e880b00f60a7c4d8420da0d6418439f8fd683d71a44830414f80d6019c2e293068213019c2e2806b0212053c83480a50307163c7ea41098212060c0a7806b03d61cd410680a30fd108360a7806b0e6a163c77341eb843212ca0c1c14f00d6019c2e1873720ca019c03585c3014a3f442e2939d20e1053e033806b0b8604240a7818303ca07ac070873283d704240a7818303ca01ac21680670b8603dc05384f107a2416a0f2c067096618f424b86670cd211442e986430c09060e03384f500d617142e185b520e218f422e8231047e060c3718437093647c426c86b4830701ac03385c30b8a41c42da85b30002081c134818327ba41fa0c1c4ef0c7a1c1c384870b0e46181430b839b06ea0e5c82f414f80d6042403385c50b6a16cc99b814f20fa08e40458207256e41fa0a7c067266e053c035810900ce170c1188239031e41cc0c984b30c7a125c33385d4829f01ac08480670b864b8c0a7907319b6337478384b30c7a125c0508213041a199c334820708b611547eb86070c0a09c421b85d50ba613f40f2840f0f59053e9d386a10cce080a084c06b029e060c83c823903d6002408441eb80d6019c2e2907701464ad4781418380ce01ac0c1804920cd060e0a780f7085a029c03584f10e7e41720a7c0670b8a01ac3c890771fa602940709066821301ac8338e770e7e140482e40b780123e82035c0b700d6004c4348109016e01ac03385c300264252084c0b700d6019c2e285c3002616cc84c8e81036a042412780f708ae06a484b81cb0c7a06343038193030619942ea4109816e019c009806b036a17148fd9098816f06d405b806b029e019c0008359266a126c0f581110a0204249ae881a83d70cf41e487110d5e110433d414f815206d40c28067266a064c5a880cf84c607aa05bc4e700d6019c2e1800106b24cd419e85790656028c0da80b71d0e3a149788e8302221eac0a78e890aca0c9a05bc06b00ce0d6419580a9036a028c19e83c9266a15e407b85c50b86140497383e709aa09640bf832710be055c0ac855d0ab60eec0e180cf02aa02dc29990b5214a1c7c31e850514c914ce299855f14ae19a4538455f8cce199452c4533944628843318a1c819f06d400f80cf032608240c141578b3e13840ab87b28657019c2e284e7036a0cac2638188865706d403385c500d614041958f0f23f64292195c0670b860d649738259036a4cd419e806b0b8a14cc85a8f17216e18f497890af087612bc195832702b2070c3c38dec8a6701ac317873f0abd139e27381b523f601ac03385c500123e22273c06b0a66139a2afc0670e823c42299c53307a2019a299c06b036a4d7400480011f0e04447c044f9a66e10ca27ac3550f050cae033835906564cd20b3c43102ce16048f844e780121d92131c2630d090f2e0048f8087470e8c8588509213d0e8e2828507215101ae03385c500d602a412885690746004c43c80a109ce06d41e5901d092e4f2c228839b25dd0f2e128806b015215a403385c50746004c43c80a10c1a0f2c1ac9335067a126c1e4844089e321dc1f480670f5605fc3c292ee89cf01ac12880670b8a170c0508569202d12ce10184a1846211760c8818f0396064c3ca91d688af077c0ee92ed1056064c9ef88468883019c1f2c43325aa0de21edc3bb064d0f461ac92f08797000480e811120190e8e40c80a501463bc21a4cf63014a3eda18fc5b50b66139c21a42f180ce4ed42c1817f0002044405180a10b8616d42d981990c22159c15282a90556033c29f872110be05bc19d8326857f0adc2af42598882192c19e40e1a66e4b8a035c23b01c2019c2e2806b04a23d2a035c1b500d6094403385c500263cd49ae84f480d7019c2e2801300d607fe11d82511e6901ae11d80670b8a038403581b504a24d747a5406b80ce03842e285c300d606cc96f823125a23d2479f88371e9501ae12881b500ce171471b8f3f1b4a01ac7a783590b761902070c23b01c107de12982650b45038603385c50b86004c2d980e11e623cd426788891dda029479786911e6e0a3c79c81078e720e3c076c1cb2541038603382ff0b8a094471b80091dc101ae04b80891ea1019e4168067085a03840838105001211c2033c31f0ca20384083800900d607dc07681ff020a11c42e480671f2e3d5c1f58f91057e3e6c12c80af8b6a1ce405784b30cea0cfa15fc09704b34a3c7ce41ff81da07dc1a48067020a0f2c39f8f9707d63e420fbc0ed03ee072c0c8806701c2041c08291f103fe095e0048f9683ff16cc31c87990d661ff2035c3c903ee0384035810683ef0384083800903ee04140ff889283ef) (ReplayFast.packedGroup 6 0x214403282e3032117260c68653011e1b542e085c903ea18842f64663831a063c0e582310c3a4bcc045465f832606340c781cb04621ed2328c53304be083430c91f08c8b12e425a84af0b8a11f427884bd00d917ae2f5833c8c6b4bf47e6461b8cb61b9a2e4c5c115910ae60e182b88b6f06349e8808e8b23050c7ea85910c6a17240a185c700264a9a2c8cdbb088a0e943ac8fd906f6182c04b84ef0e1614fc7eb41438cc21cc430d8fcb028616442db8dba8c8700347a94635801639522dbc143002616dc89782131caa4d2c7e6463186a218be289882486a301b417b83508c37186c1e3c3c71ca9186e0a185b301ea4cb47e643c780123d4a0bcc65d078e0f0c23e84730bf205e41d5441988321d7a2ffc3d32831091612281208bd712bc0ac45df8afe1d0a2eac40d067916961ae806c8a3b1ad43b886bc893f1714241916c8837484c9918359266a0cec00983df0eda21121f1c65b0cf2147422640838836020a057c3e3015d126608292a686774c8c99a83e906750f8623f92ee86770f7c19d832582fe0c9a092c32502490956016852904aa0e4a1d3c51107fe127a194c01306510e562fb8395072e0f8424c435586aa1a6c19343918cb60e9a192c47306aa112407e8324824b16943d5839109320fa409245a5886216cc196847308ee0cfc1a9884f00d9168638690a8863b196c20c80ad088e004c18e88428ae702fc068455f8abe09e413f909c8abf3f7413d90088a6711f432b84468a2f196c420877e89b7136c3c544318a2e12d4257843107be0cec3c783268a2f4d9425a84af08621e3c24c849e87231eac24c83908a0306e40da8dd682130424109425587da095227ec02b01021be419e415789ba136c0ab44f18b8a195c130855b04bd135e1ac84d926ce112419387b30b6a069a1d4c5c508fa097c1ec83a923a10a1e23b84d707b1027625784b506b20f6c0368287013a11fc448876e87b711dc1ed43d988ee0f62249c5a10b4e124c25ec353097a0c9226cc353064e12f620c936488974ebc3cb86d8821b12ec086435786ae170c2f5444980264742180c43108ee212c180832887df0d5c31b40fb81f60fba02fc5c500bd10c61d987c687df12e43cb43eb8ae615e41c842df80561dca092c3ff00d904461ac81cc80eb01d407d812507d620ec08882df09364c8c1f784279eae002472c43ef96460c4674f812980123e72088c02d022101d607d83eb02520b7c2fb8075072104a61f58128834b00247b8416b801236ca085ce8500123e0a07dc0fb0216044401383eb005a0cf41a1831702d60eb46f483ad036a0b1c6e2416b875a375a094c39b25d5042e1f585f723e20cf4257834302d61264a10839081f7042c1f7831102520fac07d833d02d7166409283eb0bee109c31a863123e212e425e40fb88960fac2fb816b1eae04947ce81a5107611241c887f9096a12bc218807b062a3e64036870d0aba156c4db893d01f62c2224cc51d10e9112e1f5851d0a2201b425791f087df0fac08593231f250c461f585f7067a0b7c25a8439081a0e42085c4d9021604a624c83eb067a044416f844b07de0cb2085c12507d617dc08583950722009c28e8511067a0b7c26e84b90622109c2ef410b85be0fac19e84b5095e04a441d85f707d605ac2188125034a1084085840d078e1fe42ad84f1062b0c5427cc27f04f63f6a278c4f126f237fa278c4f126f2361a278c07b26f236fc3a38dfa89b30fac41d84f1067a0b7c43d83ef89b2034c2bd83ee89e304941f585f710760e541c8802d09de13c47f88e9521ba052c13f810289e30fac99144e789e206aa188c06d078e15cc1c84125824a06960008110824b0fac09285f7067a0e4428b852305be1374036884b034a1302092c3eb269e049419e82df09ba10841ac84e70b3a197c18884c089cf0cf418e84e689e306e40da8dd089cf0cf42108555078d13661f593628567025415944d5a3220b3224bc6550e361a2222dd02d0b1e3f32172c2e509c601b222bcdb10012362a22ac4510b1511060048d848877004c03143d1801a36b21dcc013027d0e9e2d286b4869f00246d742c980260b22132c1550dc6099425542fb85f617fa167c013059d0cae2518b22860b00b405280e285e316dc92742cf8972018a124c45f076d08f6124823c850f0ee41934271859e0bd4143426d859e0d3a12cc0290109093e116818c84270c349054055a29601520f2c5b50b664eba0c3c5c50b8618442d382d0829f19b40c3410980260ed49094105802600048b6875b16d20b9427180af87e201b2053c76b001a4132035c00d0ed5019e23a84b1088d004e03385c300d6029c7b980a700d63da4082806b014e1dac0578012820b004c05480a700d6019c2e287e5002601ac08280a700d61a0c0334105840a09a4231931d029e19c418f870d210102be082869e8027029c035801300021d343e58f6d015e3dd4088873f1edd02be053806700d61d347b485c51eee004c7b685c303ca3dca053c06b015e0424053902d0a020e9a053c0af00d6029c3ab81091dee028c39f902e814f019c03585c5015e40d40538fc7014a40bc23184f90211029e0548109015e01ac03380f7014e08341ac9335067a15e421d83c9064e0e6c20c806d07660de4816420d86aa0c120f5c3c924f50426057806b002640aa057c013015e019c0358109209a))))) (q (q (q (ReplayFast.packedGroup 6 0x41c31a81b52542072c0f780f9001a400a07cc1cb2746184c1d2800d1cb603e46e041ef9ec23d7c9d188371c7a03e46d441998c6a10b432c830909ea07bc0cc81d506b24cd400985c5067a001c1e4837d09de0ec40c7819103e214ec1c4807905ea0b8a0f7c3090b864d1427284bb03c6124c0da83570d5a4b7a05ec1ef01b6006c04182ab003a02f431a82ab0582041c184800d036a3d847af935d106e08ec364867485830b04083c5f5020d0b0680081b50612400c9ae823b106e3bb4051866c855718d402181b5003a403c0cc901126ba075472f80130c0220dc6e241ef81b6006c04181ef0cf606d431a842d061200747f181991fca4d740ea8013106e199a0f7cfe101b6006c021867a81073f1c04188391fb1020e7a9808309e1071e2288898810718d406d801b01060c747e74199861217d439c81e303324ed431f856705560f2429f837c81070c240218fcb003a3f440418fd307a64e8c1f2927b1caa072c6dd80f981be20aa041c43f01f1010e36280828037036c0f7801b1fae3d9442c8fe9204e0f8413b9022803707bc03d8635038e10b408e801b098619ec3a384a30e6209ec2818afc8037071c06d842d061207541ac933500261d9c003859f0b4e1a6c1aa84e10036010c3d941c783de1d0c160867b038e1b1c13d935b04ee3d8a0e3c1ef066e0b0433d83db1eba071c9ad43db81b6171433d82d90cae11f431b80a30e6209ec9c1819f235e1a3219bc01d01b50b060f7874301b60b041f08375041a0cdc1ac933527520cf425a841f0f1e01b41ed84d686eb404c0e39150866f0a1c06d42c18e86036c7f08f55041e08347f382871dd250cc0048dbd1cae0d64320420f87de19120f7c0db0c6a083c04b8fd7200e3fa40f7901f270a0b020f7c3d307aa00341bc8e67074a08ec6e581ef254d083e3108fd71fd206d41078fd71fd2036c08882c1a046085c21e8fd6841f483c77941eda76a1e3c020419d8be221c206dc1ed0e6e0b040f68635066e10b40ce811d10263fec03d8315084e3d5c06f878102d2036c4d8419d86160b040f68fdb0c6a3f2419b842d036a06740f18b43033106767fa81b51eae4b7c0048231048208fc72c820325a208247fb819d1fe620dc6df80ed1055067632c85c90daa17040ce849705c507b610781ed05820cdc31a841506ea00349848f5e86eb4e2c373829104924072107c64303db0b0431a81ed0bda176a06dc0db246d07b60f682c10c6a4cb47ee839f036a320c64386e525be08c49578317259e0dec968820308a611642b18409041e176430541ed858210b431a8fcb03da202c8a441ed85820cdc31a839f061602c4957845f1faa050c5b881e31fa607b47e893a32796395489a8444866f0b0424187350c6a0dd421790270c6a140c1be8337246d10be342872286eb18d404b9309203215c421741d783ae4df2025c345157e0dd4025442fa03e068c976861c85230f4c14883b7085e0df2241c2c10c6a120c7f685910bb7209c8a445918f9e401a241c2c10c6a17b47fc8097107a3fea198c1a327120cc41b1934f0b82189c2f744678a06142a160c2c11fe2120c31a42c18582176c16084670c6a1a8437485910cf21c4e3a6843c8dd31be439946a19ea61be427844678582119c2edcf571fb6176c7e487df04763baa2edc61b0e3d164632d91be88cf4bf423344f98bb614c2233c4670e410b0631a82c11fe2120e99680bc8583120c16085910c69120e3a084831f9213e47fd44838c6a1d0424187430bda1a8498487328d430c3c7f190010e260e7c3748cd70cae398480b912f042e1a823a1c7431fb11d3610a86828e271c4c7f147479eb2157c9ad47439f8e22049ad8f528e83120c31a86211ff240641cf8591157e401a39dc51327251b6600586d88e6f3fb439ac00d1ead120e97e84828def08ec77a42c583460b12363c6c71fd51b5e810827720391b1e81293771ecd18760058e6689f713ec9764591a65a3fe2241c6351f923f5c2418fd90b220cc47e5861d1fa60e7c66b938b1ca918761e984430c3916467e787210b2218d2329c2310115164605a8657237d0d6e036835b0bd5120e3108fd6821f0c2432985c50b7e470439d86f7021e1a1a21fc5911f950ffe22484830c810f961e986c6863b4cd41ac849b067a0f241f242a5854a1c0a033c65b00ce1b5c21f40838c8a12e432d820d067e20d48f8851d017e0c741ff80828e6740241478fdc8e634024391c00d1ecd1c863218fca8e3f00347f6470b801a4022384ce59225e36fa374c39f061e19c49848dc719ae1ba237cc0b50c351ba68978e608a7f13bc29f46e7836a1352233c659097202d43684465873e4abc18b92cf06f6119423384090ac6462236cc0091eb113566ed84d481c340940708ef48d3f0d6434f46cd811a4d0c2eb43e18b8a0752143c3e108fe028c0ea933509b2135c07e84b510ce0a1c03646af87a64a3a278c00d1f950b6623e87d10f8613c416c46a182b6371a0ead33506b2075419e46458c8a194227cc4f924851a7e19f849b246d1a162519236817b02f47ff4683801a1b2233dcfdd0cf300347aa46759c7a44bc6d443a187422afa338c3a1273519b672d912f1b8117ae2f5833e8ccf395c8978dbc8c43025c31a45eda65a18d225dc6d50ca6170c9a285ed0eee068425d819d05c6043c42445eda6c6063431387ae85c7) (ReplayFast.packedGroup 6 0x186c3e288390875121611893dc88773b349cb8e6887bf002474943918bce3dba192d3f11bcd038605680e1006a3ec441c8f8081c300d40048e8301b720e475c40ad864a0bec192865d0a4e17e4216859d09e602b425784b5081205f41ef87cd01b61084070412b8a4e17e432e842d06162b24167801302561674204867301b50c961928035072239c421cd3f11b15102e11d8ed887230c9401a80091b624fc47b74355816a3a4a192c32514de006c01a83550012163c74143558b1e3e0214bc65b09720c2c36286510c36004c27a883523e216fc14b851c84e308e440740038e52004c0014241894619120f6d04121c209dc87241d9892220fc9a28649087104a603281d9049d02769da8498808706440c682310326203a01ac33106e60c2c04e865d03da12e430d80430faa00d416788350002028c0f185bf02521a6427b8067052e1d8c1de839101a208fc12084850e0609a42c9840b00b209c4168c7a1035509c618582cf03c600d41b984b9106a1f5432e85bf052e13dc021812900ce1a643b1823f07220344242870304e206340c9861b0002090420583bd0146164c02c845105a200d41b982cf0972010c00d833f06860c2c0f1861b01461be41aa938104ad0d567918df7111e41020f6c09d06620d540f68645265a0d5e04b8e9c86ab07b4322835703da1ca4215843b01fa18bc1aa41ed83da136c04b8e8c89b707b426d804100124e8c7c341ed83da13a412880971cf5010639493b5002610ec21c804089d3025c76441ed8cba0dcc0f684db0b1e006c9e4852b26be075423b84b50b66112a26dc1ed06af002499693a31f2d07b639480fd0876004c0f685c6825319748f888350da2100427b80a30a96034204ec33106e6027430d87d5014a0f2400d812922de12e419f865b06e61f5441a830b059e16fc14b86b509d21af411f86e30c8a1be474f42d180121be47be41298972196c1b987d5106a0c2c16785bf052e1ad419f84e90d7a08fc37186450c36029400d83c922de1be409442978afe18a4200409d86620a5c04e82d106ae19149968e7e86af0b447468e8f1d16136c9968e891cfe4ed4106832f06ae4cd41ac85b500260cf421c879b0c320c9a26dc6c10e4a1a7432f849b277e4c92168c373107239f47668e530472081c9f8827905a2365214bc3310012136c278800906e63e2c7c68f69265a3df432282871f120a5c2d744f186623e1226dc331265a136a272c7250c2d136e00488391f3a3dec32282511f850b46537801a80070b4400191c881b701d406d430188e60c02265c0750a2d000e0008002872312e41c8447589961b72174c2e90ed500be051802e82f30ed40bc406788ea019a25dc4df0bc110e6239878e82af169c0ab404d8aba01321d3c3b3074d05de21c817682e711242a840918026024207ec01301f904c60b9813082e305c42c64499814a12621adc65709761b44257835a8947170c25144c38a12208225ec3c922dd126629085150f35027624c83730986006c37984f109ca1d4425e9335013a136a272c00909c9144e10786c526c61244313850f853a0642261c4c3066213c673a80091ee5130e261849889cb20e476244cb8dbe4d1c9e944c3814a186c19884cb258a130c26dcfbd1b6a135e13d91468997029430d84bd0987002476187f71d8912f69968f948977029428a882489474d149b1847d096a12f4200449986621b82176c2ed08f64ec49c4441da68a4d8c25a83c50802107412f8490892700a48e443e787ce4d92175c1ab04f2006a029c095082e0bac17986c30bd2014a241d12f1bc511fe8978de488bf004c05e44598026114e28280bd817a10d2215c0130855110600981d4887f025c79b43f9899e43ca1adc4b506b506761fc934f06c60672217c0292585109e01481370185109684986011bd1103e10a815a8643379c3009090833b0f9c32e85eb0972010428988250aae10240ce832088131bfc3cb870687df15a400d43e189462b7a1ddd085254e379a1b5cdf906d6432218cc31b063210cc1dd843487b729ec28f92988777158429e84cb081e143a1bac09721350dae01291c886af3a040ea8e7e80c7085c72740038cba000a017c47f005d000e00180fd0cba000c0318355896a0d42168c65d0e75061e2fa830903c600cc1688727030d0cde2fa93388157197429385f90002004c0d8839902f20ecc22380ab23a10c961b582fb80261ac2049c0930eb50ba60588f6a85bf11046d642d38026210a083c10707550b0605091c884a707cc82941f78cb24ce40f18739006607dc39c865904a6168c0aa82fa85572da4096849884eb149c32e834a82f319741d785550a4e09d4000817884eb149c3e184f309b607be2bd83aa820b0ed416f8104838f02c410941078e960ba4169862281f71064262857281c3120421293a881b71674279865d0a4e17e405684b50896155c38380fb0dfd02f622893588107128c0e38b1c809308e4972402f89b2010200dc0bd003600bc0cc88390e1500be33d801b8c6a02f4041801b01b60c2427a8049003a041c0f7858305fe4ed403681d506b2004c2e2833d000e0f24017928f07760c9407041ef885a18d40ea83590b8a0cf436b83c906fa4a3c13a901b042e12ca0ccc8391ecd041e1f081d5059e0dd2024cfeb0d3e01247f040f9894a48da05ec0830036036c05e8199003a)) (q (ReplayFast.packedGroup 6 0x143a00ac73f0b1e000c81780510b1e0054001832f259a06bc0d984251bd2000404a879300ad01de011854f0aa6030a034c36303464cbc03b40518b1e000c39f9086809f0df40348102802b4cb439f800300a23a52001c01509724d2400a80030faa16ec0ac865b06160b3c2df861b0146000425c8817106a0d043c080df111604842fd865b0ae6057438e85590832013c28e80c30dfa0ae2090c851045a063a075c1ad06fa072c38a40dba83236aa045c0a3258500be1cf93ca802b00bc00a835f011611d4056c7890589022e00a80030b820b149c4847b0db6010a00ac0150006108c06d802b07da03d440b808b067a16cc2dc849b096a13f42888393034e10342ad8261016a43a47cb80ad2115036e0018423002a036c851932d2115036e00191ff0081034e11d8ede815b437c95990e68087076c12140418b1e006a01acf7b077e36e200ac015005f034c0218002802b00d400a830b008200bc07580db1f163e347aa80ad1f12198c0c98f690d4650d43b48ed281d71fac00140878486058c090402f808200d400a8087005e3d54045932d1f0100be0208035002a000c06d88170116126c7af84a1005d036e0208035002a021c0cc8a6f01b620e47d840db90721e346dc40879efa20e47ce40418082021a056c0a506b6000a045c0a5000603d42dc8254810f005401a8331010e3fac7f48fe30cc611740c98231036e4e02043c035002a000c043802b07da03d440b833d0b6616e425a84fd0102144404a8393088a0e6c206855b0ffe4f2c13081ec810f021c41c9026810f18d4001830b26b60c5405a912f0f1a0a2a020d1ff000500d63068015025619740018035041a0f9c24c801a806b005401a860d000647fc0958003061618d47ed80b5225e1e346de4035802a00d49e4852b26be029400180290082156408f82690b11010625a84af0082000a01ac60d0256006a00ac015010e00d42c78f811f16130c7c64087802a00d42c78f8100a7025c7c5401581ee000c01583ed01ea071440b833d0b6616e403d84b509fa0204288808727260e4c9a78015012a0e6c206855b0aba063c130822902c203ac1a68280806b000c01a8043841a0a1c1ac81d5015a0b2201ac0350006010c029858f214e42348608509240237bc07b8095097a193a029c035272e036c01a8003008603dc9cb805304fe130c0d68325039619da029c0f72152022c051800100060254327869707920de41cd805301fb0acc1164043806a000c18580430b1e429c84690c10a1248048978dee808700d400193970085036e81c84c32059010e30080430986022e0a8903880870c948164035811602d402180348117000c300808b01b6163c99690a681b7000c300865d0da206749cb91bf1bce42840fc902c815b0cf403893a88117010c823908d091e37f2021d397012e4212020c5a50bd500d62c7908c805f3d9c0458f648007000c069800303ce010c0018035005e0a5c75b402f808600d400186451d6a391c758802f1d66010475c87f71d0500be02180351c8e00bc75c8663032609c4741402f806a010c7388003005e38bc10e843d1d05010e00180d30702000c0698043006a000c14b80ac8087000c02180d38862049419f91f107d2034a04ec0ab09e5010e02184410005010e34980030086107410781d88087036c0218003041a02742da81d48087052c06d8003006a428c88980fd2232191413d8043222d052e06d8003006a03f40a58035258a198c0c9883327be379a0a5d35d258a06cc70b40fd80064d7c257865d0a561e6c1a985ab067a033c20f876e81b7000c00d80db03ce1b94349803505b209fc41c90a10086429206dc01b0d26000c01a80db01fa42a403d8279041e059c7d8911d041a144c0a586dd222a1b044da40fd800600d40f3865d0da21914020849b222e428c88992b31f55036e001860d006a09040048f8105fa10f2056c0091f5d000e01a80ad00ea000c06d8e828087320402140db80ea0f2a001c035015a01d4001817d1d6e036c723823901fa4f7475c40fd80ea00d473880fd25a23ad207ec0350b524b9471740db815a01d400d8035015a01d400180fd01b505f603a803506aa186a07ec075006a391c01a80750e520b3c9cb8eb6800702b403a803500123dbc41c80ad0012113401a80751f6219742fa872926be14ac9e480fd096a11e47d680030a8645440be824a88f34d7c25a80a50c61113641c8009015a01d400d8279006a113403a875d1db1113603a803500063ec21c0c009006a3dba12ac17b04aa14a43688ac9089a12d41c085d481c3196c2df40ad81c202b423c87e089232204441447988f2124405a8e7e8923002405a8f7c88f3084c13e82cba7e2361213ec0090d4505469f88df0815b054413e8e3f04fa054407080ad08f208ec1654479842620e421dd3f11b2909f60a8843b1eea10ec0a8827d016a3daa13ec43b02a2038405687c508f23d4c13e888288f30b847ec443b82a202b421d88391f7d10ee0a880e1015a10ec41c80b51f3910ee3e2821310660b841c5d3f11b990b8613c888282a302b40048151107239f20a8c00901c202b421d8013014602940b38491094612e432d859b0faa132c5648151071601ec223847905c2131c13d850c894702b407080090876028c24880a5094608ec71c44a3847208ec103827d1c49124605a8e9e8877) (q (ReplayFast.packedGroup 6 0x37740dc93cb058e0e6c0938fd4828f0244387809b028e3c2483684eb1ef5051e13d8833229a389c77f813f001a18243e540918e1e0244051813f003a028c13a814b04f620cc0d582130f41024600e80908283453410f81aa81231c3c0a08027076a06c40488147029609ec419914d1c4d052e83a814b1cf9051e83f88331cf102461da8027027e0fd4048832907b245b40dd84e3015d050638781411e023c1410f863d058e056477381471e1105060a080ab014a022414f914c828305742fc809d0cba149c2ce879d02f211dc1f5844b07561acc39e814082bb0c24044914d04f609e49118fd88113377483f81b9011100862e286570041038e05580e282b31c343034157876a45b4243838682ab00ac13d8b650e1a13bc302839b072e0e4c2d983f11061054605285290f85052e1ee879e828b0f74442413b837236aa096c027076a0aac5b48397025a0e72072c0e527964d74277839b067239ea098c00d1ef5048679587691bfd045671587691b0d03160d99172810f00a404340718a5e154c08b406f81424b0a02bd2c5085e3632027c279009d00560018037007e427c00a8013016207548424015806e00fc816803f0616005431a91e5006e0c9401fc03f0882005400d803f0616001c01492c503ce0d64001814f067e0cf42d985790386015c2e281e706b200dc001832f00de100432583c5080a169c09684d9083e03fc46c876f0d260e2406283a5037228e450d8a471492093408a406f9bd64e8c6c2403f807e005400d8071016200dc7be806f0162028409082ff0bb90486058908b001239fc04a806911161a5c84481310b76048432082f306864e3420b4131828a4232038c071265a00dc185848327e240a2038c015003600dc18591e500de1e3418591e505bd01be81493f11bc500fe01b800300e2421a01bc03f03ce0d6400a80370c6a000c185806f029e0cfc19e85b3002615e48f280071baa00a473881b926ba417402bd3b503ba015c0958359067e0cf42bc830b0006053c00991e5000e00a402b806d0b8a05fc09d816d064e00f41b2813080df00fc00a80370c6a000c0a5810b061647940038029266a0d64001806f067a15e402b812a829700dc00a8635007e0d6418581cd249e052c0d9815122e63ad20a8c1b3001245cc7d6414b806e00fc0f38359039a005431a830b249e02843b480031c1e384c0a7833f067a06fc10b85b30af21d9c13b84b31c2e38449da873905ee07dc0bf838f00a208fc1b0803c807f005401b8635007e052c1858151016a07448f2815527e236820aac30b249e02d48f293f108ad05460a88f910616493c1ef414ba07a052c185924f0721054611d8f1e8297074477e403f806e000c86880370006005431a90590662443c18580b523ca000c3158e0c806f00fc18e80368263046c12e846c81ff0d64001933501fe0cf2095c00306b20cfc03793a9019e4f5201fc03f006e0d640f5833c807f00dc001803f0217004c0a7403f802a00dc00d835900060c2c00391e50052375c6c6814f067e0cf42d985b50b8a15e470d8501274609dc9078e191c3a368c9da803f02fe043439c81730a361bfa07fc5790ece169c02b409f84f647ba030c1b326b900de99680368077140c900403780c2005401d801b01fe042c09880371072412201bcef9013e41042dd830b03c6196409590431cda1174259888b0b122144104821904d2411438d84970d1e1aac01b87028263042c7b5830b249e4ca2095c1e32746410a085c09f0616042c7ca812b04763c8a095d24f1119042e095810b107a049611d8f2a82170c2c0f181250296042c0128130829708ec7924131847638ac95081b508ba222c04a86130a722142095c30b0ed2493c09581e3062209ec273412b8616493c3b481251d32361c3d08836824b4e8c12b40ff80c2005400d80ff0255042e9f8823b1b3903fe07f810b208e3dac25392370249042e1858769107208ec79480971e55027e9a4847b0d5a02b2030c06100e3005400d878d00060c2c05a91e500e23634001816a80e302d42494061802a006c001903f00060c2c11d8f210ed24fc46fa403b807601c2028c51b044d00ee00a803b265a0bfc009805d0f120c2c0288029059101467f9870907ee3fd201dd32d002a4ee4996803a807b04ec066403b80361e240da8051074a0604118803b007a49ec1bd8203040e4b942a0829b00c2082c13793df17ce3a5c0ca813080a30c2c00991e5036a1b3c3c485bb065e027c2c1835100a2483c6ce405182760142038c071265a04ac009860101ff4fc407f407180e2042c996812ba08e20e4092c0972091042e185801323ca4cb407f83a5037a135c01d927b00c20d5c74f40ff9bfa025c41c8dfe813f0dac9d18d8680f300a400191f100fe05943fe4071802a006a02bc4e10b3e027a01fc30b0006053c009800706b20cfc02b8767007e06fa02bc35900060cfc19e857902ae130200ac0150b1e4bf48164051802616cc24581dd019a08841118128802b1cfc001801506b201442c792e70215014600a800300a242b4001902f029e000c1ac832f00260cf41e487791d0a49ec2124051802a01441ac8003029e0cfc19e801302ae0f24961815900f201c40c8876f0eda12249d24051800600540f38359029e0cfc19e85b50b8a15e420085a7083e03fc46c866b02aa1d9c0cd82e305ea) (ReplayFast.packedGroup 6 0x17447bd4055a25e008c04a882300aa03640444167a0c60cac83040f99e76173c84f40d381a613ec07c4163827e01c2069c0f901a6058a0aec15d1e75058e0068fb91f061ef476d415d8476427a069c13f01f200a49618157001a057435780d31f0d0586006815d9f7e0a447ce4159812a105a0abc85d001a102a0aac00d1f61054e0068f8c82a300347ce40f9804e16b411880f920da4f7481740f9827e03d4816903901f23da207ac0270b5a08c49ee813080e3077c09985ad005203d412181e907f60b5c038414b84a243f20a3c5692161051637b8fea82833f8409dc495216104d697e8026801f003c828412fa1ba0a3c843410fa1260a3c8804105a7e237a207fc1a30e5e0db42db405788f6068c9c4805704b60db43ec40f5a62a0962074cf9d27ba3df2057c60d001d0216222935c80cf042407f403f812e4152007c0af0006009c43280af0006009c01f8efb2056021481d805d196e32cc32e830f01d2412c07a904f020a3f2c9ce9053001e415406f888b0c9a18f41cf810f0002004c2df8067025e19041b887750b3205a2097c3c103860e34523410f80060e7c187912f1ba60e3489b400f84f24e5c10381ad046608dc0e7800f040a08443d34105800603a482593c914de114434a8dd281eb000c23d823123fe45147e540e980060c3c3ce85f9002602948cf8fcb05423db2042c0270006036c8ff8fcb1eda4e7482981c90fce11f4224836706d24e5c2b9905501be12dc0b483a907fa021498d8dd281c70bec3ce40db8f3a17e408280aa815f02bc01f80db002a17e407a8805002a038c77b902901621184109867d1b9d038e05685f901ea038c05a821303a2389c0968d9881c717e407a8e6d2082074c2c78fc90d96035a056c0ad2692086c0a9847a81b700fc0578015019f1eac07183590bf2053c19f833d0b6a15e406d83830e2e106c115819105ba4f32057c027015e033c77d904d243e40ea072c01904c60192067cefb209a40ec23080b12096084c33e8dd2815f009c072904b015e4e8c73740af804e40ac82680e5209600748278efb007e02bc217809707ee41546e98659019e414c2348134819f18f41ff834306ce4e042e981930d7e0b6c067810e81cb009c01f902b01d239bc1708fcb01ca4d72074c027007e007482785f9027e02bc082838d02b9039609383b5071902be0138fcb2056413401f80af254e004c0728453209503962fc82aa815f09e49bc8dd2807f00fc01380032056026e41c9056807f02bc81c803f1f8e40bc04d88110e0a0052057c58f015d038e1dc81d4815f026c01f80af078d036e185835905a6001a057c01507da00ac19e83590ffe3f2204dc03f004e40ac82b8fcb01361f24737409b9f96413477d809b2076118435d409b9f963bec82687dd20a6141c2e2809b017a412a04dc5c51f96055c1c687f08133004c36640838aea14ba01fc02701060dcc01f8efb20ae413428185d708a21184231903b20a617149ac407180e2021a041c0270106026c01380af01b602648178ef703a240a204cc8390131036e8159057106639ba057c02d061a009c432810b000d0266836904903a23c22041c0830132416477e903d08c2009c151904a8133009c057809907da47c419e849b09ba036c1ae80e3012a05d43c0807881c709ec01487ff26f2374206dd02f1dee4b4c8144099804e0264057d05720da412478483ed1019026e00a904a8107009c21780130106053c04cc8392055020e009814f20ad009e02f8099004e020c665809b001a004c002919f0bf215c47b7409b801a3de404d80971edd026e32e85f9048d026638788390261009e013805f010602c4817858f001a0ba202fcccb025e026402f8027061e44bc11a800d07a6036a04cc647025e00ac02f8091861e001a044c2a90519020e013823480bf332c5d8802700be0a4411a405f80be116c09f812e80bf1f14323405788f6096c9c481a30cd617cc04c93d0804f332c38780270082015c8ff812e80af015c013801d0c8e0f4c1ea809707ca072c0c6819103360a4c428805f001a36ac71f837907360aca02fc3f726a9015e01385fb003a017c041905920d241b483283d307aa09ec1fb837d22de4534405868300ad020e02f813104f64de4044405f803a0c242e28b7100be4164836906520d60f4c31e84e480bf017c83180832101022618480890d5e09ec82f8609229a006c3b48efc81131abc6ea405f80be1abc830405f84f64d6c3578f6e804f332c00e80270b8a1c3c044809100be127c8b6875b08a2121c1a1809b086a13bc0dd80af1072052a04dc77d20c902460f9813104f64de430740898b8a1f9c23e916d01c6171423e916d02a202246f0867f1fb102262e2847d22da054413d93790b1e36ea013c01d01221c3c07280890bf2026c01383b516d203a429183f51061026e044809b005601bc321800d02760b1a04dc09b1cea3764096c1b926b9026e31e81450f424f2c163839b024e3952044c089004e026c0a08027029609ec4198b651ce6141c0378e5481130224096802b028301bc098827b02aa2d947e8850720c904b60a5827b10660b42072c0910e1e0c2419781470bf204b40ac814104d209bc13c816101ca3c0410f815d1dcd03962fc8219256a4b8c23188a309d60c7c24e866f233e08f43db80e482c33f3c280906502bb15940934159a0e2)))) (q (q (ReplayFast.packedGroup 6 0x163c858407180e202248778e0310aa455a044c8b11c1a016c70c4077997e008e0418011027e047403b809b0b5a01ec00d82310046022442a855f104644bc43980c9250a3792044c023027e004404d801b25da064c2d6823100f6077c08e8089011a037c415800d250a1a8a046c507011a44bc13f8822811b05b419593df1c29022609f801102aa006a011c09b0b5a08c4011808720ad008e09f80111016026c2d68231003601ec08e80891102008c046409b802204fc08e807700f6026c06388550036157c4118873225e03242c78de48193135c9009090818f026c09f801100f60474063801b0a0e09fc411912f019222c43aa8e1081931abc41c8324818f01dc09f80110036031c148858f2151031e3aa91188137004404d40238046208c003409b804e1ee203bc083002201dc09f80c70136006c28380c901f203948ab8de481cb22c41e840c996461aec22880c90eaa20a41cd848f1be60cb42e288468193141c13f810302fa451c6d8409b802201dc09f80c7013616b400d8231228a051a063c07b023a008c9538007062a204c411409b8036051c13c809b0366173204dce1f1c2e215c705407780ee020e09f801480ff3f24591904880ef004403d807700464a9c7e48315027e001c40e811d104501de008807700fe037c04185ad062608c4405808d80360234043915702d102368258b951edd020e0088077004e3f2c6e98507027e455c825407f802201dc440813f00fe16b400d82310106021c1f093dd206d021e9ee902a8107059c825407f804e40ac072905080ef415c7ec813f011101560989056802300a48e4801100aa00a4037888b00ee421c8178105012a109c227839b010501de0148055111600440378077012a109c227839b00fe020e156939914f501fe41c90dc80ef32fc03884d71c06135c37540718c5a440201ac0272099004601491c900aa00a40378011000e0c3401a8031084e0e6c038909d011a0c82038c095089e109c1cd888b061a01c425282ad262e29ea038cf8d011a3e0201ac035007b40ac01dd3f11bc900d605c80192072373c01d902c80330034351401180520154003830d006a004404a842700ee165c01e4011806a13bc02a801901be00a400385bd002201bc07381df2712032412740358052006406f824502ca0154003888b0b7a031c0ef85ad049e08c404d401980520154003830d002201c40bf8019010601fc07840198052001c186817f111601bc00c8087006a007c0ed809525320664032417fa20a3e8c883846721e1039e07380f1804e00346db84d71f7d039e828910709ae381a072c60d004e41549ad8f6c802300a402a80070b7a004444580df00de0394277817f003e0194064c139086a039c2288231086e0324066849b01e2088c13286b882ff039427780550022222c06f81a108f60194118813901cd03be066854d0605039e10187ef086903960148055000e16f4008888b01be18341228165018f1d2435b823110a2026e09c9159023d01fe04a8077007b01fc0b2852e802300a402a860d02fe031c04193bd09de026c03780e5003e00440b2852f0a9a21b401e401180524ef4445801100fd007e131825d033e007c07784e3095500461218065031e04e400884ed022d039623d824304ba4dc407740838c76020a063c17f01360154014800705e216f44458019010e076c122807301ca0bcc09c8243023e063c13484d301ce09b48a880cd018e114413386890322113c01a4191886a43cc281910a81cb08b407240358052001c445808703b6072c00c85bd05e200d4118818f0a7608b409c811f04d2134c1368205019a031c2288267163a1a2c34482f8810f064409981e9010d0066014847b03464e240ed8245048601cc1318018806b00349ee803483330a9c227417f80520c34003417782fe05dc340419584a24fc4704409b8c1a009c04d417f81be075c0d0884900c905d60e0909282e700347724163804e003a0a3c153213903e642e909081a7051c80a4055a5fa015417f80af20f620e4819405580aa03e409f805501a6058c3498173003621542af817902ea3ce47868c21183a2b7c080810322de20a42eb85490ade101c26484ad02fb03749ee417582fa22c4147817482fb1bb484e4179a1ee0a3c8484173827e01540b9816282eb379495392a282e705cc79c88391e1905ce0b98191031e072c0c9817502f20efc0be92a7287e4a8a0bcc19103960efc70592a7219e2e1c36992de82eb173c8484173846205cc0ba817902fa4a9c90f828f210505f62eb8461085e37ca0bcc50327ba10bc900908282eb4b9484e4173a5ca42420b1d057001e40ac0aec4850b59034e02a80d301f341348808f2f0f7a424a069c055027e034c07c801b092a43dc886884d1f4d03e60b1813f00aa03e40ae8f331e6e3c34796872504f61bd20b5d083254e37920aec0f9027e015406987bd2122426c281850b1efd03e609f805501a63ce411d909c81a7415482b904b079e48da02ac13f02d6034c00d811d176205742d692ed0462064c316827f01f201541038f1080ab142413f805482bb05cc0ae8f3b00b63d0a0aec27f023a05742848055916203cc02a8de882e73d1c11d90b082db1d4c8b7416b81a604fc00d816b0eaa055a0aac75502a905ae00d80270b5a08c406c808882d317446d540d9801a4f747b44089a0c6) (q (ReplayFast.packedGroup 6 0x64c02c92912055016607c81df00ca4bb42fa81df012e01ec02c873903460e3a03dd2ed0326077c953807b27be37ba03dc5f50cb21ce499c838e80cb17d402186590e720e3c31c833707924b3c8144059812e42349288333259d010e04b90368067005c09f8011008600cc02c909900ca006c39682e702d5019621793192105016602c875500350166217805921164c6485b4033802e004409f80430066006c3aa82e71bca4a9c98890828067005c0268011027e010c0329097012e426c0da803321060e7c37393cb212900ce95380331bca0fdc84a4065802e0134008813f008610bc02c908b012e4c240da90b909aa42ca02cc00d0ae23df2026c0272055010e8169091214606d402190a50352072c9c490a10c7a181c0268249077501360ad86690cca10cc19a85d2808740b485190910dca1984021801b036a33c4676924304e609ac0d481cb039e4e24850863d2796181c2a387190ff64a7c0cb881527be0eea021d02d01ee06d46788ced0dca10bc842831903124fc422884610412379c53d8f0e807f162421e819504d208241ed8468802f04fc00b8040805f15a48254017809a04fc0088029002e077c2d692ed0bea04cc017865901be14c439c81fd0b2a0e3c31c80bb066e008c32485e507f60144113870102de0ef40bb82b7056a0ac402c80cb08d20e3440f402fa5da064c0ef81330bea00a4039807d03f602ec08b802f008600fc2e7843e8087412c2e78f2c805f4bb40ef802900e601f40fd8133027201940d181dc802f013409f8011005e010c03d80830136022404181b5010e005c277914922e6432a043c1b5010d026e01492a700de0e34043c4690311020e0149051015e01bc81d839f06f613bc041801781be00a40eb81a100ca02ec00b407ba096094487940438086021c217807b01130224046c1b504760e7c9f892df04620dec10384ef04d202349e58f332532381a046ce0525323cc2044c0292192431c1fb81b5047637cc9e58f1d026e0e6c061407b81be075c0d080650e3601ea019c0290b8a00cc06f81d703421b5403280bb092e0abc08f86fb02ed021e0149051015e01bc81d839f00ae020e82787a32795015e06f81d703421b542e080650446125a021c0f70dca412c6928d21036a010c86193f11c02062411d831904121854796404380524a9c0378e01081e3cb2017c13f009a00a40178043002210bc043809726324422021d04b21e608bc11d90c300de3cb2017c04d00221b9409f8029010600fc021842f010e025c8829103036a00ba021c5c108f64e2402b8042810f025c866408381ee412c6928d21036a08ec796806f21860c640c48451041229ec9f88e0080ff0a0c05d88510a7501ee43680c080f3077c2fa938900b9013697e804c80e7077c98a404d804e0044026806983be17d41c7873900bb07741a3404da716009a011c5f509f2467a00bc139023d00460088017009a008c02e80b5025d017605a903e809b0044009814f0047005c011804d0036017409d8023009a010202ec01720da00d40ae902e809b008c00b8011007200d4026814080ab15a47ae404d851e034a011c023002e043c316828f0381008e00880f7014e005e00b80150022013400b88170936008c0588315248602c403f404d802e005400880a10046005c17f80b100020fb440b833d00aa01740268073021a14641c9839b00d20a3c0da90892796422a039c0010eea10840898392809b0044058801705fe008c050805d07da0cf440b84dd00024ef41a38079098201cc21485250726013408d828905e6090c0c0405d815e410a02ad049024a423a011c0170216004200bc023002202c402e801700aa01ec8678d09210611ac86185030106006c8a286bb020604041bd837d15be15ac1618545080e0222041c0b108d602843ae8f1c80f70044058807b103a02c43aa8437094a3e4203dc011016201ec2d680b904624f740a8407b802202c405c8011016201ec0b0827b010e1d742fe407b8c6a02840ab4055802e008c00880b1207a40a481d9049004e16b41189145246e129417440178046023404180550022004c04d80f710b6047403d80bd10b643dc00b90908137004c00d80a102f2026c366909c81374bb40c980130d9a173c79c408d810601540118011011a02641d1845f10b9026614e85ac811b006c050808d02a6026442e408da5da064c2d6823127ba173c0b9401784fe004c35d845108920cb40818b23073620a47cf80d51196005c9c14083811a020c01180550022004c14786cd21210236041802300aa0a3c0068f810d5e3e1a043c0a10035020e0118055002201740419107213a34f487b808710b609e48a281030202469421b84350ad60b0c2a283cd011303742648170810f006c050823b1e71020e0118055002205540a9800d0036028411d8ee480ab020c2d6823100aa021c04180550b5a08c406c4083804600440098163004e028482b801b2096175c228882f0659008e97e802280ef44349cb8fa680e3177c9de874480470044011803983be16b401c83f30bee27ec08984cd0fd9008e058801302c6009c05480a12076415c15e855f0a0e008c9b8916c80470e340d540118106008c09f8011003601dc08e807b00e2026c897808d0111026e97681930b5a08c49ef91451bd101c603d8071225e022408e808d84fe208c41c83a28113) (ReplayFast.packedGroup 6 0xb43a7811e80733a140588e7e8067004c0008b69076a024c1cb402b802600042fc87ab02be0fa416982e50bc500a675180b11d21009e001801500ea033a011c23103e1006600280110072008c0138029005600640518033001a037c7c38dad07a606d496f823f06f205641cd80fc806700340198f86807300440028019014a00a406f8039026a077c41583d08073001400c80a5005200ac1b9801b0e1e00344588f8c803300e40028029061e44bc00c403980521c3a015c029026a00e442e40298052001407180650081008e18781df25da17d439c8023071d00a600280f500aa00a40ae802a805300ac0ef9389000a0c3c89785ad046200e407a8029001a3ec46dc8fbd074203a2014c30f225e00a2015c02b051e03d2015c01101ea00ac002830f225e00346dc8f9d075a03147e1831701fe0d147de402b800a0c3c897813f005310bc00d800d091e36e2008c005000600ac026802906ea0042014c04d005600a4008800500261ca400180a30086003a026c02b009a00440068052809b00440158029000a004c394802700870dcc01ac0a507dd00a60088005000600a402180352135010e002830f225e00a40158011009a4bb40c9804327be025c6f7404d80220014187912f005200ac02f804d012e42e484685ff1bdd013632e81c9012e42e46f790bd227a50cc277834b1e3100d604b802b80220dcc0028035014a006c0158003009a40ac84e855f116237948b781ad0792187a026c01106e6001401a80a5003600ac02681df0b5a0d1c16b8809079245bc0a9404d82a6016c9c34035802200ac0028003061e00d4815909d213611fc9ef8193009a4bb484b404d8006130c8ff8fdc806b00441b9802b000a0c3c01a804d25da01940c9801b225e12549ef8df0809b00d4008802b000a0c3c032912f06e6006c02690bb116237aa026c3730036000c02d8146806b00ac002830f20720194440912f26f2373a015c02900220dcc00280a500360004001802b04f201dc2848103029203aa015c03500220dcc00280a5003609e4051842d00562dd42d6402b84f20034015805b01e61f02015c02b1f89011618786570f7500a60088373008200140148090806b00441b98005000600d405180a5015e006c04c929a806b00441b9800500060c3c01a80450b5a08c40268065a3fe0012022c02720a2413c1fb912f1ba500d60028003008a4e2c013905120aa415c01a9052809b451400d404580220dcc002830f0cae17042df938b0bf500ae9ad8205042a3b92008c005000600440158045009a004c394807901f2001405284cf00350136008802b009a4bb40c98065008a001402680110b5a08c4015858f040e006c134852b00e64812026c005002200ac001807904a201ea022c011005600140018045014a006c2c780f8808b004401580450b5a4bb41188193009a0196948902c809b4b440324045802200ac002800300f2011485390a321521c942d086f104d21bbc277830f036a09fc31a802900e2047c897814d038629d2022c005042e0c3c147815b225e385a015c661000a000c0158039008a00e40028003027e01ac02680a3036a47ec38887f11e3501ae0018055004e414482b9055006b1c9413d85b08023004401a90a5000a417c2b4805da3fe006a01ac005000600ac01c8035008b19742fc852703620e643fa83f101f6167c0834035800a01ac05280a3000600e402e8035008a4262035c005000600e402e879d00d6442c147909880d700143ce80390006017403590bf216e42f494881931f12063c254865280d700143ce830f051e44bc9f88e2080bb009c8294011800a000c008806b00ba03e4002801100d610ac052801b000a000c2b48079804e412a02ec05d00f20044035807b800a0c3c897832480f30044035800507de0c3c2d4823b27e244bc6d0405d802201ac0028003061e412c01381df0bea4c3c02e406b81c60012008d2fd002200e42d68231205a01969ee9062807300e409f4059814600d202ac0a3014a00d62c7828f0289005e32b830f0b8a4712008d2fd000a000c013905120ae40ac82a80af082213bc04f4005800a00440e28014800b00140ba8005002e004401a85ad085608c402a85cb0405015600b8005006a16b414e805525da064c2e7868280ab163c0354035800a005c01a80550ad208ec3df40558ad21c4a002c01700220154002801303c601e202ac05525fa0132017c459005d015600b92fd00a9015e11d888880ab009c82880af01520af47b6827900aa412c282914515be037408140558026001400885f9233e0dba00bc01709f6015200bc017197d015600b813f00f6005c01a80550296005c02a813f006a019487d8059218a43bc0da839f0dce4f2c87c4055827e005c01a806500aa00443728057011201f4041804101ee021c6aa8d5321b21194890408984a2444202bc05700fa020c04480870081022686c81b509aa4c2488f4087a27a08ec277896925321892041cdf50ae2386203ed1390bfe4eaa02bc01121a206d42b4823b27e2006c79d8e0d0312015c09b8209221e11540664055802e00d4217800d00a9019600b813f00ca01ee8569093213e0f4c93d8de9254e4b3c8434065802e00d409f801100ca43bc04b90fe80cb01643958011012e448c2b890da80b306d421782ea80670f4c93d4017802e04fc008803325da))) (q (ReplayFast.packedGroup 6 0xcbc01a801f0096012439c865900a2089c3808025273e0afc2e380ef03c500962fa80250051012621e93f104120f6c024404b850a016a024cd8f1b16364c0258b6a806b08ec024402d8086015402180b10476084c011d3f11af90056023804d0016001c011802d002a3aec7608eaf07a650646c6827b06f21d740d5839b053238c200ac057006a180c02f843d27e2082400a8a7b08a2162c3458e4a809338cc9848e2e805b010c02a80430162084c01680379c76135c6be402d816200b423080368047002c0038307000e002c02680470092015c01a800700160134023804900c208ec21e93f100be082400a83db04d201fc011820680c30134003800b008e0124058800f065e018411d843d00be08241ed801f050a02ec12181f080c31e8400681a91c9a391c1cf861280bf38bc1488e3480af094476382911d690126197830d005a010c2fc80d7024e14b43fa84030b02015c00980b1233e38c472480491d7d015e021802d04260462023c00b000e14dc005804d07de011c058804f842615a49f88d80809b001c007800b08dd010e186802d24d500fe005802e801f002c007802f8a6e001a015c4770a4e02740f78300801f002c007802b14de010c003402b80560dcc017800b001e001c00d804d270a00fa026c00b0071010e05281c90f4200340318188807f097c1cd8829001a394a01cc2510b1e3992007c0070056002c017832f001a094441c800f270a394a007c3731d96003c274402f800e00ac005802f0b8a00e2017c00d005e0f4c726402f801a0de41cd832d00721234017403984a21342017c23b1c4500ae015800b000e0a54016806f047615b2015c0070ad21052013c17b061a17dc2df4015801a35fa005c00b000f009c4328015000e009c01590391cd601d481980af005e1242015c0270056005401787b10012163c7a9402b804e001c057801500ea20e483d4027804e21ac0138007005620e47564037842a02cc3ae812304d20bbc21a40338066084a01ad38908f60b540d181e103ea023c176402b800e009c41c80091f4d009e013802b000e00d47478e83000620f4742403580060b2c0848039042500ae0138035002a000c084802b210e02d4109402b838e042403a802a806b09f4013c839004e001c185858f047639a471d87690875009e01b8007004e00d441c80b500ea1f142c79020806b20e403a90eb0212387c062823b224a04447a640279066000c01380b5042600d40308e1c806b074405a82130b1e4fc41c58da7005f00b4160402790720c2c013802f0b1e018411d81211ff500be2dd81090f564cd408683b3067604aa013c30b0b1208ec9ae81b300ce048418a4007800e4bf48158e6b004e0054001902f205202c41098dcf00ea04b48194027a5fa001c013902a801f4e14007402b8ef2422a014c01f03ba04a2012c6550575001e003802b10c9003e39c85f50cb20c2419b81870b7e104c25f81e50c221c9c4434007800e00ac007803f004a3a8c01a80251d463a842b4801b0a564f243e184511d221a545378d88804b10b40128029005e006c050804e804b3a842b4801b004a025c0da8eab0dce3a440c48209042a0b342468e2c804b3a940da80251d4e4e1474892af073e2e1c0c484511c5a082453d93f11b1100960da83f7279636241cf8025008500fe003802b001e3aa401f80571d460294026801a80af000421684cf0052006c037804f847638b201fc02b001e3aa4003803f1d46013400d830f018a47946c4404d899e3aa201fc0070056003c75484cf007e006a021d2c31d21003e003802b001e013c0268043009e006c2158279035a00240e98fa2809b015c21582790162017c22c804c80bf220c878404f809e0104021c0f70085013e027801b014207fa02bc00900ad013e05883f908b22002021c0090fad003e007801d81da4e22007c00f000e00ac00e804114de02da00ec0070056003c021801d00be013c00d81b50312082410a92df001208c47c78207073e09a41bd83db09de089c21f404f8a0a013a02fc04d0ad2023400d404da746432200ec007001e15a400e404380860134861405b850604a2026cd251a421b940da81890ad2082410a801b1e5a29ec2288318808706d49ae90f1270a43cc267801da58a006a007c02b27e20d3a003c02b000e39bc18685f9001e004c8cf8eab047638b40508e45272e396a007d3f104263622003c5f90056001c021800f209a02c481d8033003a094a007c01301461ca4007401d861a17e4009919f20aa0074055904f209a1a447b64043861a17e4003801323ce0c342fc80070026467c01580430066013435880b6809b02c486590cd01624ddc7c74043800e00ac0da804301421ea40c440438ad20132003c02b10c600ac003821303e606d42b485cd04d2010c9f88dc0800f00ac1868007005a1b642678860809b370406290048057013401b80b500260c2c015863300b639b474d858f042e08ec72c815b0229016e01580b5027a004c319802b016a09440048f98809b013401b4055847638c2026c04d00aa1f143d8405580ea013401380ad042601543e2805380a6163c73081f91b0101569f88d86809b009c01b800300aa01340d24055809a015431987c50b1e050a02ad1c9005a060c2c785871f91013603a82130f8a0134029c56927e23722026c58f0109010e2fc852d024e) (q (ReplayFast.packedGroup 5 0x56006800f800a10b40078019003d003e00280a5085a003c00d856900170064005400f8022003c00280030002008400a808b02c5003e0108013000a10b4001801d001e029401380191efd009e2b4834904ee3d9a010c027004211c42168004804f008405880b500321f5a010c01900423e3c001800480430064058858f003f3e0c0018f7e803b005c06d85f90066009a00bc01f001e005c00e800300320044003902b096e12c41d48de51162017200fc25f0736003c00e802100060724052801b1052006479686ed2095005e2e2847d0a660cb401b847d0b8a0cb4299854f003a1b943e8837f014a14d42bb80171012001a00bc01d0dca005a00ec1c9001e007c00180a5003221cc00d400f8cae11f400e800f0392112412f8421070a111c26e806d096e004200fc00708fa17148e8836706d215cc3f38003003e1314015857d0af24a4a01bc385001d00ae0e485c508fa02ac015401f839211241b485c506ce097c010865b0ae602fc25b806d0ab600dc3f18687003e0a9411240378aaa156c3474035a25e0c3c002401f8d52137c00f8003098100be06f802d94de20aa012c09506ee1dec040859906e100560128013002900ae00191d1065a1d8421087f3078613fc0684029a1320f5c84140278cba02ac015859c804b17dc18780e080470034841401f8af612ea00cc019000d00460088006803b11dc1d34005800a001a00ac30f0bee196c2df801507c6169c1d78394802b11cc1918394801f0c3c32b8b0a80173dc40018f6c800f002c0078201000d003e003800b0a6e002c00a800f07de29bc3d092cc801f001c007800b002a007400f865b004a00b42fb8027048e084c011843d0052082424080cd001a048c3528d7e805b00b45378213014600a611d8028805b0094011823b01fe014c021802c803f00bc2fb800b002a001c00f80a5048e195c01c401f805e00740058015001e001c19782130f42084c2fb823b004601140c281dd0326063c01b801f0485008e11d80390086008a017c01d002a00bc5378059042500be00587a1030a064c0c6818f05aa4d840f0402d851e38ea014c58f1c49009611d858f1c56010c72c401d807e002c00a801d009a00940148a6f279211449f8831b073e362a014c00b002a007402080258e520c14009804e803b0054005800f000e0074537830508de10e49f885711b2100760208007001600542fc865d048e13cc2ce86b10a4e0c3c00e83b103010076204867300710056005802f008e01340058007002a007441c8ec0803b08ec00e843d27e2082441c83b70c2a365200ec8391c750056003800f001601340238015005a0c1c00e80b10bea) (ReplayFast.packedGroup 4 0x500120044000800703be00ba000c0190006000401e400980320024001801327120e3496e40098032002400080032056002c01d400980320004006830f002e00842168009003d003600080190006420c6f290970b0a4252005c00f000d00060058001001a000c187801500361ca400381630cfe493c7e5401b802a00c400680030036008c0128007003a038c94d8079071a20da012d04f0047170c81d401b8036110c94b401b802a006c00ec069000d006e00a865d001a000c00380e3003a01e200ac839001a000c82b400da7e200062c4827b04f2001c187800d01c6000400d400d80060c3c00b8e0a8017003400c8003085a002c00393f1002a36ba010c0031d01000600091fc803b00043384017800244ba00ac0010069004e0008035000d003e9538001800a003c000800d000640ac05180030026058c00387290b5a121482b4001800a02940098019000200541f780030d6215a48044015800a006405280030dca0072000c0050032028c05280031e1a005c00a8001003b157c92140018006029400c8fdd01463c3400880070026000439486a721224b3c0da839f079244dc0148de501fe009200bc0050006003c0118015802e029400180a9002a11a4003801101be06d40ad92df108e08fc0ac818b0059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40783 : (runProg 6 (evenMask 217) (s40783,get4 s40783 0) p40783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h83 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s40783 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3882,Z7455,(R u65 Z28 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5411,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2027,Z6162,Z2027,Z2027⟩,⟨(R u54 Z2750 54),Z7001,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z349 u67 67),Z4858,(R Z7566 u82 82),(R Z349 u67 67)⟩,⟨Z1489,Z5551,Z1489,Z1489⟩,⟨Z2172,Z6312,Z2172,Z2172⟩,⟨Z2990,(R Z7119 u89 89),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5089,Z7781,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1655 96),Z5741,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2311,(R Z6524 u89 89),Z2311,Z2311⟩,⟨Z3153,(R Z7209 u82 82),Z3153,Z3153⟩⟩,⟨⟨Z894,Z5227,Z894,Z894⟩,⟨Z1900,Z5868,Z1900,Z1900⟩,⟨(R u112 Z2436 112),Z6886,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,(R (R Z7345 u75 75) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4512,Z7485,(R u68 (R Z192 u67 67) 68)⟩,⟨Z1349,Z5440,Z1349,Z1349⟩,⟨(R u112 Z2067 112),Z6199,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2817,Z7035,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z437 65),Z4916,(R Z7706 u89 89),(R u65 Z437 65)⟩,⟨(R u32 Z1534 32),Z5597,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2202,Z6344,Z2202,Z2202⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7137,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z670,Z5123,Z7827,Z670⟩,⟨Z1752,Z5772,Z1752,Z1752⟩,⟨Z2334,Z6569,Z2334,Z2334⟩,⟨(R Z3210 u118 118),Z7250,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u83 Z1024 83),Z5254,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1931,Z5951,Z1931,Z1931⟩,⟨(R u112 Z2478 112),Z6909,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3589,(R Z7363 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z276,Z4761,(R Z7525 u82 82),Z276⟩,⟨(R u83 Z1404 83),Z5473,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2121,(R (R Z6238 u75 75) u82 82),Z2121,Z2121⟩,⟨(R u54 Z2844 54),(R (R Z7057 u75 75) u89 89),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z497,Z4984,(R Z7732 u89 89),Z497⟩,⟨(R u32 Z1576 32),Z5653,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2238 u75 75),(R Z6374 u82 82),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3054,Z7157,Z3054,Z3054⟩⟩,⟨⟨Z715,Z5152,Z715,Z715⟩,⟨(R (R Z1817 u67 67) u115 115),Z5812,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2352 48),Z6602,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3252,Z7272,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5281,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z1973 u118 118),Z6074,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2550 113),Z6937,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3724,(R Z7395 u75 75),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4800,(R Z7544 u82 82),(R u3 Z307 3)⟩,⟨(R u96 Z1452 96),Z5497,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2145,(R Z6278 u75 75),Z2145,Z2145⟩,⟨Z2946,Z7076,Z2946,Z2946⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5058,Z7756,(R (R Z535 u9 9) u139 139)⟩,⟨(R u32 Z1629 32),Z5712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2275 112),(R Z6398 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3103,(R Z7185 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z749,Z5191,Z749,Z749⟩,⟨(R u68 Z1853 68),Z5849,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2402 48),Z6652,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,(R Z7303 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R Z1198 u85 85),Z5308,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2006,(R Z6126 u89 89),Z2006,Z2006⟩,⟨Z2670,(R Z6958 u82 82),Z2670,Z2670⟩,⟨Z3858,(R Z7437 u89 89),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3886,Z7460,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,⟨(R u48 Z2035 48),(R Z6170 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7006,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z356,Z4893,(R Z7691 u89 89),Z356⟩,⟨(R (R Z1514 u85 85) u89 89),Z5562,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2180,Z6316,Z2180,Z2180⟩,⟨Z2994,(R Z7124 u89 89),Z2994,Z2994⟩⟩,⟨⟨Z651,Z5098,Z7794,Z651⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2315,Z6535,Z2315,Z2315⟩,⟨Z3157,(R Z7214 u82 82),Z3157,Z3157⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5233,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1907,Z5872,Z1907,Z1907⟩,⟨(R u48 Z2461 48),Z6892,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3455,(R (R Z7350 u75 75) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4732,(R (R Z7512 u82 82) u89 89),(R u65 Z231 65)⟩,⟨(R Z1356 u89 89),Z5455,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2074 112),Z6208,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2827,(R Z7042 u89 89),Z2827,Z2827⟩⟩,⟨⟨Z459,Z4929,(R Z7711 u89 89),Z459⟩,⟨(R u96 Z1548 96),Z5615,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2209,(R (R Z6360 u82 82) u89 89),Z2209,Z2209⟩,⟨Z3031,Z7142,Z3031,Z3031⟩⟩,⟨⟨Z678,Z5133,Z678,Z678⟩,⟨(R Z1761 u66 66),Z5786,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2339,Z6574,Z2339,Z2339⟩,⟨Z3225,Z7255,Z3225,Z3225⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5259,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1937,(R Z6038 u75 75),Z1937,Z1937⟩,⟨(R u112 Z2482 112),(R Z6917 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7370 u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z283,Z4769,(R Z7530 u82 82),Z283⟩,⟨(R u32 Z1420 32),Z5478,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2131,(R Z6253 u75 75),Z2131,Z2131⟩,⟨Z2872,(R Z7061 u75 75),Z2872,Z2872⟩⟩,⟨⟨(R Z507 u66 66),Z5003,Z7737,(R Z507 u66 66)⟩,⟨(R u32 Z1581 32),Z5679,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2243 48),(R Z6378 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3061,Z7170,Z3061,Z3061⟩⟩,⟨⟨Z724,Z5163,Z724,Z724⟩,⟨Z1830,Z5819,Z1830,Z1830⟩,⟨(R u48 Z2363 48),Z6616,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3261,Z7280,Z3261,Z3261⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5289,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1977,Z6090,Z1977,Z1977⟩,⟨Z2628,Z6942,Z2628,Z2628⟩,⟨Z3741,(R Z7401 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4806,(R Z7549 u82 82),(R u3 Z318 3)⟩,⟨Z1466,Z5502,Z1466,Z1466⟩,⟨Z2155,(R Z6283 u75 75),Z2155,Z2155⟩,⟨Z2965,Z7081,Z2965,Z2965⟩⟩,⟨⟨Z588,Z5062,Z7764,Z588⟩,⟨(R u96 Z1643 96),Z5720,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2285 112),(R Z6498 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3109,(R Z7191 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z773 u75 75),Z5208,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u68 Z1859 68),Z5855,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2407 48),Z6670,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1218 32),Z5362,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z6132,Z2014,Z2014⟩,⟨Z2674,(R Z6985 u89 89),Z2674,Z2674⟩,⟨Z3862,(R Z7442 u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4172,Z7470,(R u68 Z184 68)⟩,⟨Z1313,Z5426,Z1313,Z1313⟩,⟨(R u48 Z2044 48),(R Z6178 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2796,Z7012,Z2796,Z2796⟩⟩,⟨⟨(R Z378 u4 4),Z4901,(R Z7697 u89 89),(R Z378 u4 4)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5577,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2184,Z6324,Z2184,Z2184⟩,⟨Z2998,Z7128,Z2998,Z2998⟩⟩,⟨⟨Z656,Z5103,Z7800,Z656⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨Z2326,Z6544,Z2326,Z2326⟩,⟨(R u54 Z3166 54),(R Z7241 u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5239,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1918,Z5914,Z1918,Z1918⟩,⟨(R u48 Z2467 48),Z6897,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,(R Z7354 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z4742,(R (R Z7516 u82 82) u89 89),Z247⟩,⟨Z1360,Z5460,Z1360,Z1360⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6220,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2834 u115 115),Z7046,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4935,(R Z7717 u89 89),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1558 96),Z5634,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2218,(R Z6364 u82 82),Z2218,Z2218⟩,⟨Z3041,Z7146,Z3041,Z3041⟩⟩,⟨⟨Z694,Z5140,Z694,Z694⟩,⟨Z1770,Z5798,Z1770,Z1770⟩,⟨Z2343,Z6586,Z2343,Z2343⟩,⟨Z3233,Z7259,Z3233,Z3233⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5263,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1954,(R Z6046 u82 82),Z1954,Z1954⟩,⟨(R u112 Z2487 112),(R Z6924 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3654,(R Z7376 u75 75),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z293,Z4775,(R Z7535 u82 82),Z293⟩,⟨(R u32 Z1431 32),Z5486,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2136,(R Z6258 u75 75),Z2136,Z2136⟩,⟨(R Z2892 u118 118),(R Z7066 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u3 Z517 3),Z5045,Z7741,(R u3 Z517 3)⟩,⟨(R u96 Z1601 96),Z5698,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2254 48),(R Z6388 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,(R (R Z7174 u75 75) u82 82),Z3077,Z3077⟩⟩,⟨⟨Z738,Z5178,Z738,Z738⟩,⟨(R Z1844 u4 4),Z5834,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2377 112),Z6632,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7291,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1163 21),Z5298,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1988,Z6100,Z1988,Z1988⟩,⟨Z2648,(R Z6949 u82 82),Z2648,Z2648⟩,⟨Z3761,(R Z7405 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z330,Z4811,(R Z7554 u82 82),Z330⟩,⟨Z1478,Z5506,Z1478,Z1478⟩,⟨Z2162,(R Z6292 u75 75),Z2162,Z2162⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7087 u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u68 Z606 68),Z5066,Z7772,(R u68 Z606 68)⟩,⟨(R u96 Z1647 96),Z5727,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2300,(R Z6503 u89 89),Z2300,Z2300⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7199,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5213,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1865,Z5859,Z1865,Z1865⟩,⟨(R u48 Z2411 48),Z6698,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,(R (R Z7313 u75 75) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1232 96),Z5374,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z6140,Z2018,Z2018⟩,⟨(R Z2678 u115 115),(R Z6991 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3874,Z7446,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4236,Z7477,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1317,Z5432,Z1317,Z1317⟩,⟨(R u112 Z2058 112),Z6194,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7018,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u68 Z386 68),Z4909,(R Z7702 u89 89),(R u68 Z386 68)⟩,⟨(R u32 Z1523 32),Z5584,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2188,Z6336,Z2188,Z2188⟩,⟨Z3009,Z7133,Z3009,Z3009⟩⟩,⟨⟨Z666,Z5110,Z7814,Z666⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5757,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2330,Z6560,Z2330,Z2330⟩,⟨Z3181,(R Z7246 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5244,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1923,Z5938,Z1923,Z1923⟩,⟨(R u112 Z2474 112),(R Z6903 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3563,(R Z7359 u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z267,Z4753,(R (R Z7521 u82 82) u89 89),Z267⟩,⟨Z1376,Z5464,Z1376,Z1376⟩,⟨Z2110,Z6230,Z2110,Z2110⟩,⟨(R Z2839 u115 115),Z7051,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z489,Z4957,(R Z7728 u89 89),Z489⟩,⟨Z1570,Z5647,Z1570,Z1570⟩,⟨Z2229,(R Z6368 u82 82),Z2229,Z2229⟩,⟨(R Z3049 u115 115),Z7151,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z703,Z5144,Z703,Z703⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5805,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2347,Z6594,Z2347,Z2347⟩,⟨Z3248,Z7264,Z3248,Z3248⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5267,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1963,Z6064,Z1963,Z1963⟩,⟨(R u113 Z2515 113),(R Z6931 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R Z7382 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4781,(R Z7539 u82 82),(R Z298 u66 66)⟩,⟨(R u96 Z1445 96),Z5492,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2141,(R Z6266 u75 75),Z2141,Z2141⟩,⟨(R u113 Z2930 113),Z7072,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z522,Z5053,Z7750,Z522⟩,⟨(R u96 Z1605 96),Z5705,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2261 48),(R Z6392 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3092,(R Z7180 u75 75),Z3092,Z3092⟩⟩,⟨⟨Z742,Z5185,Z742,Z742⟩,⟨(R u68 Z1848 68),Z5845,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2387 112),Z6642,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7298 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u83 Z1181 83),Z5304,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1992,Z6110,Z1992,Z1992⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6953 u82 82),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3829,(R Z7410 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z342,Z4848,(R Z7562 u82 82),Z342⟩,⟨(R u21 Z1483 21),Z5537,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2168,(R Z6296 u82 82),Z2168,Z2168⟩,⟨Z2984,(R Z7092 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z621,Z5070,Z7776,Z621⟩,⟨(R u96 Z1651 96),Z5733,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2306,(R Z6510 u89 89),Z2306,Z2306⟩,⟨Z3139,(R Z7205 u82 82),Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5220,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5864,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2432 112),Z6710,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,(R (R Z7318 u75 75) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1242 96),Z5393,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2022,Z6154,Z2022,Z2022⟩,⟨(R u113 Z2724 113),Z6997,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3878,Z7451,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3883,Z7457,(R u65 Z30 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5413,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2028,Z6164,Z2028,Z2028⟩,⟨(R u54 Z2754 54),Z7002,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z351 u67 67),Z4868,(R Z7688 u89 89),(R Z351 u67 67)⟩,⟨Z1502,Z5555,Z1502,Z1502⟩,⟨Z2176,Z6313,Z2176,Z2176⟩,⟨Z2991,(R Z7120 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5091,Z7785,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1656 96),Z5742,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2312,(R Z6528 u89 89),Z2312,Z2312⟩,⟨Z3154,(R Z7211 u82 82),Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5230,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1901,Z5869,Z1901,Z1901⟩,⟨(R u112 Z2437 112),(R Z6887 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,(R (R Z7346 u75 75) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4536,Z7486,(R u65 Z221 65)⟩,⟨Z1352,Z5441,Z1352,Z1352⟩,⟨(R u112 Z2070 112),Z6202,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2821,(R Z7037 u75 75),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z441 65),Z4920,(R Z7708 u89 89),(R u65 Z441 65)⟩,⟨(R u32 Z1535 32),Z5601,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2203,Z6346,Z2203,Z2203⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7138,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z671,Z5125,Z7828,Z671⟩,⟨Z1755,Z5779,Z1755,Z1755⟩,⟨Z2335,Z6570,Z2335,Z2335⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z5256,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨(R u54 Z1932 54),Z6030,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u112 Z2479 112),Z6910,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R Z7366 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z277,Z4763,(R Z7527 u82 82),Z277⟩,⟨(R (R Z1409 u75 75) u89 89),Z5475,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2122,(R (R Z6240 u75 75) u82 82),Z2122,Z2122⟩,⟨(R u54 Z2852 54),(R Z7058 u75 75),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z498,Z4996,Z7733,Z498⟩,⟨(R u32 Z1578 32),Z5658,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2239 u75 75),(R Z6375 u82 82),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3055,Z7161,Z3055,Z3055⟩⟩,⟨⟨Z720,Z5156,Z720,Z720⟩,⟨Z1818,Z5813,Z1818,Z1818⟩,⟨(R u48 Z2360 48),Z6604,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3258,Z7274,Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5283,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z6076,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2551 113),Z6938,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,(R Z7396 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z308,Z4802,(R Z7545 u82 82),Z308⟩,⟨(R u96 Z1456 96),Z5498,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2146,(R Z6280 u75 75),Z2146,Z2146⟩,⟨Z2958,Z7078,Z2958,Z2958⟩⟩,⟨⟨Z568,Z5059,Z7757,Z568⟩,⟨(R u32 Z1631 32),Z5715,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2279 112),(R Z6400 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3104,(R Z7186 u75 75),Z3104,Z3104⟩⟩,⟨⟨Z764,Z5192,Z764,Z764⟩,⟨(R u68 Z1854 68),Z5850,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2403 48),Z6660,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,(R Z7304 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1209 32),Z5309,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,(R Z6128 u89 89),Z2007,Z2007⟩,⟨Z2671,(R Z6982 u89 89),Z2671,Z2671⟩,⟨Z3859,(R Z7438 u89 89),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3984,Z7462,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1309,Z5420,Z1309,Z1309⟩,⟨(R u48 Z2038 48),(R Z6172 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7008,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z357,Z4898,(R Z7693 u89 89),Z357⟩,⟨(R Z1515 u89 89),Z5563,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2181,Z6318,Z2181,Z2181⟩,⟨Z2995,(R Z7125 u89 89),Z2995,Z2995⟩⟩,⟨⟨Z652,Z5099,Z7795,Z652⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2316,Z6536,Z2316,Z2316⟩,⟨Z3158,(R Z7238 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u83 Z967 83),Z5234,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1911,Z5883,Z1911,Z1911⟩,⟨(R u48 Z2462 48),Z6893,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3456,(R (R Z7351 u75 75) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4733,(R (R Z7513 u82 82) u89 89),(R u65 Z233 65)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5456,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2076 112),Z6210,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2828,Z7043,Z2828,Z2828⟩⟩,⟨⟨Z471,Z4932,(R Z7712 u89 89),Z471⟩,⟨(R u96 Z1549 96),Z5621,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2212,(R Z6361 u82 82),Z2212,Z2212⟩,⟨Z3032,Z7143,Z3032,Z3032⟩⟩,⟨⟨Z679,Z5137,Z679,Z679⟩,⟨(R Z1762 u66 66),Z5788,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2340,Z6576,Z2340,Z2340⟩,⟨Z3228,Z7256,Z3228,Z3228⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5260,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1941 54),(R Z6040 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u112 Z2483 112),(R (R Z6918 u75 75) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7373 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z287,Z4770,(R Z7531 u82 82),Z287⟩,⟨(R u32 Z1425 32),Z5479,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2133,(R Z6254 u75 75),Z2133,Z2133⟩,⟨(R Z2887 u118 118),(R Z7062 u75 75),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z509 u66 66),Z5007,Z7738,(R Z509 u66 66)⟩,⟨(R u32 Z1582 32),Z5692,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2247 48),(R Z6379 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3066,Z7171,Z3066,Z3066⟩⟩,⟨⟨Z735,Z5167,Z735,Z735⟩,⟨Z1839,Z5828,Z1839,Z1839⟩,⟨(R u48 Z2364 48),Z6620,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3262,Z7287,Z3262,Z3262⟩⟩,⟨⟨Z1148,Z5290,Z1148,Z1148⟩,⟨Z1978,Z6092,Z1978,Z1978⟩,⟨Z2645,Z6944,Z2645,Z2645⟩,⟨Z3758,(R Z7402 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4807,(R Z7550 u82 82),(R u3 Z319 3)⟩,⟨(R u21 Z1474 21),Z5503,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2156,(R Z6284 u75 75),Z2156,Z2156⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7084 u82 82) u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z590 u4 4),Z5063,Z7765,(R Z590 u4 4)⟩,⟨(R u96 Z1644 96),Z5721,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2286 112),(R Z6500 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,Z7192,Z3115,Z3115⟩⟩,⟨⟨Z774,Z5209,Z774,Z774⟩,⟨(R u68 Z1860 68),Z5856,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2408 48),Z6672,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3343,(R (R Z7310 u75 75) u82 82),Z3343,Z3343⟩⟩,⟨⟨(R u32 Z1219 32),Z5368,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2015,Z6134,Z2015,Z2015⟩,⟨(R Z2675 u115 115),(R Z6988 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3863,(R Z7443 u89 89),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4200,Z7471,(R u68 Z185 68)⟩,⟨Z1314,Z5427,Z1314,Z1314⟩,⟨(R u48 Z2047 48),(R Z6180 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2797,Z7013,Z2797,Z2797⟩⟩,⟨⟨(R Z379 u4 4),Z4903,(R Z7698 u89 89),(R Z379 u4 4)⟩,⟨(R u32 Z1520 32),Z5579,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2185,Z6326,Z2185,Z2185⟩,⟨Z2999,Z7129,Z2999,Z2999⟩⟩,⟨⟨Z657,Z5104,Z7804,Z657⟩,⟨Z1723,Z5750,Z1723,Z1723⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨(R u54 Z3167 54),(R Z7242 u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z989,Z5240,Z989,Z989⟩,⟨Z1919,Z5922,Z1919,Z1919⟩,⟨(R u48 Z2471 48),Z6899,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3510,(R Z7355 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z261,Z4744,(R (R Z7518 u82 82) u89 89),Z261⟩,⟨Z1364,Z5461,Z1364,Z1364⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6222,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2835 u115 115),Z7047,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4936,(R Z7719 u89 89),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1559 96),Z5636,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2223,(R Z6365 u82 82),Z2223,Z2223⟩,⟨Z3044,Z7148,Z3044,Z3044⟩⟩,⟨⟨Z695,Z5141,Z695,Z695⟩,⟨(R u3 Z1772 3),Z5799,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨Z3234,Z7261,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1101 21),Z5264,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1955,(R Z6048 u82 82),Z1955,Z1955⟩,⟨(R u113 Z2507 113),(R Z6925 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3656,(R Z7377 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4776,(R Z7536 u82 82),(R Z294 u66 66)⟩,⟨(R u32 Z1432 32),Z5487,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2138,(R Z6260 u75 75),Z2138,Z2138⟩,⟨(R u113 Z2921 113),(R Z7067 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z5047,Z7742,Z518⟩,⟨(R u96 Z1602 96),Z5702,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2255 48),(R Z6389 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,(R (R Z7177 u75 75) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z739,Z5179,Z739,Z739⟩,⟨Z1845,Z5835,Z1845,Z1845⟩,⟨(R u112 Z2378 112),Z6637,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7293 u75 75) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1164 21),Z5299,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1989,Z6102,Z1989,Z1989⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6950 u82 82),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3762,(R Z7407 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z334,Z4812,(R Z7555 u82 82),Z334⟩,⟨(R u21 Z1480 21),Z5507,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2164,(R Z6293 u82 82),Z2164,Z2164⟩,⟨Z2978,(R Z7088 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u68 Z611 68),Z5067,Z7773,(R u68 Z611 68)⟩,⟨(R u96 Z1648 96),Z5728,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2303,(R Z6504 u89 89),Z2303,Z2303⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7200,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5217,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,⟨(R u112 Z2428 112),Z6700,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,(R (R Z7314 u75 75) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1235 96),Z5380,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2019,Z6142,Z2019,Z2019⟩,⟨(R Z2679 u115 115),Z6992,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3875,Z7447,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4240,Z7478,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1325,Z5434,Z1325,Z1325⟩,⟨(R u112 Z2061 112),Z6196,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7019,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u68 Z391 68),Z4910,(R Z7703 u89 89),(R u68 Z391 68)⟩,⟨(R u32 Z1531 32),Z5585,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨Z3018,Z7134,Z3018,Z3018⟩⟩,⟨⟨Z667,Z5116,Z7815,Z667⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5759,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2331,Z6564,Z2331,Z2331⟩,⟨Z3191,(R Z7247 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z5245,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,⟨(R u112 Z2475 112),(R Z6906 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,(R Z7360 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4754,(R Z7522 u82 82),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1383,Z5467,Z1383,Z1383⟩,⟨Z2113,Z6232,Z2113,Z2113⟩,⟨Z2840,Z7052,Z2840,Z2840⟩⟩,⟨⟨Z491,Z4962,(R Z7729 u89 89),Z491⟩,⟨(R u32 Z1573 32),Z5648,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2232,(R Z6370 u82 82),Z2232,Z2232⟩,⟨(R Z3050 u115 115),Z7154,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z704,Z5145,Z704,Z704⟩,⟨Z1796,Z5807,Z1796,Z1796⟩,⟨(R u48 Z2349 48),Z6596,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3249,Z7265,Z3249,Z3249⟩⟩,⟨⟨(R u54 Z1113 54),Z5272,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1968,Z6066,Z1968,Z1968⟩,⟨(R u113 Z2516 113),(R Z6932 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,(R Z7385 u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4782,(R Z7540 u82 82),(R Z299 u66 66)⟩,⟨(R u96 Z1446 96),Z5493,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2142,(R Z6268 u75 75),Z2142,Z2142⟩,⟨(R u113 Z2933 113),Z7073,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u3 Z530 3),Z5054,Z7752,(R u3 Z530 3)⟩,⟨(R u96 Z1606 96),Z5706,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2269 112),(R Z6393 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3093,(R Z7181 u75 75),Z3093,Z3093⟩⟩,⟨⟨Z743,Z5186,Z743,Z743⟩,⟨Z1850,Z5846,Z1850,Z1850⟩,⟨(R u112 Z2388 112),Z6644,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7299 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u83 Z1191 83),Z5305,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1993,Z6112,Z1993,Z1993⟩,⟨Z2667,(R Z6955 u82 82),Z2667,Z2667⟩,⟨Z3830,(R Z7434 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z346,Z4850,(R Z7563 u82 82),Z346⟩,⟨(R u21 Z1484 21),Z5538,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2169,(R Z6306 u89 89),Z2169,Z2169⟩,⟨Z2985,(R Z7093 u82 82),Z2985,Z2985⟩⟩,⟨⟨Z622,Z5071,Z7778,Z622⟩,⟨(R u96 Z1652 96),Z5734,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2307,(R Z6512 u89 89),Z2307,Z2307⟩,⟨Z3145,(R Z7206 u82 82),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5221,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5865,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R (R Z7319 u75 75) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1244 96),Z5394,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2023,Z6156,Z2023,Z2023⟩,⟨(R (R Z2731 u85 85) u118 118),Z6998,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3879,Z7452,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3884,Z7458,(R u65 Z32 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5414,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2030,Z6166,Z2030,Z2030⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7003,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z352 u67 67),Z4879,(R Z7689 u89 89),(R Z352 u67 67)⟩,⟨Z1508,Z5557,Z1508,Z1508⟩,⟨Z2177,Z6314,Z2177,Z2177⟩,⟨Z2992,(R Z7121 u89 89),Z2992,Z2992⟩⟩,⟨⟨Z645,Z5093,Z7792,Z645⟩,⟨(R u96 Z1657 96),Z5743,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2313,(R Z6530 u89 89),Z2313,Z2313⟩,⟨Z3155,(R Z7212 u82 82),Z3155,Z3155⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5231,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1905,Z5870,Z1905,Z1905⟩,⟨(R u48 Z2457 48),(R Z6890 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3452,(R (R Z7347 u75 75) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4716,Z7487,(R u65 Z225 65)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5442,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z6204,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2822,Z7038,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z450 65),Z4923,(R Z7709 u89 89),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),Z5602,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2204,Z6348,Z2204,Z2204⟩,⟨Z3028,Z7139,Z3028,Z3028⟩⟩,⟨⟨Z676,Z5127,Z7850,Z676⟩,⟨Z1759,Z5784,Z1759,Z1759⟩,⟨Z2336,Z6571,Z2336,Z2336⟩,⟨Z3222,Z7253,Z3222,Z3222⟩⟩,⟨⟨(R u21 Z1044 21),Z5257,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u54 Z1934 54),Z6032,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u112 Z2480 112),Z6914,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R Z7367 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z281,Z4765,(R Z7528 u82 82),Z281⟩,⟨(R u32 Z1414 32),Z5476,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2125,(R (R Z6250 u75 75) u89 89),Z2125,Z2125⟩,⟨(R u54 Z2853 54),(R Z7059 u75 75),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z501,Z5000,Z7734,Z501⟩,⟨(R u32 Z1579 32),Z5670,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2240 u75 75),(R Z6376 u82 82),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3056,Z7162,Z3056,Z3056⟩⟩,⟨⟨Z721,Z5160,Z721,Z721⟩,⟨Z1821,Z5814,Z1821,Z1821⟩,⟨(R u48 Z2361 48),Z6606,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3259,Z7275,Z3259,Z3259⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5287,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1975 u118 118),Z6080,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2556 113),Z6939,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3735,(R Z7397 u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z309,Z4804,(R Z7546 u82 82),Z309⟩,⟨(R u96 Z1457 96),Z5499,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2150,(R Z6281 u75 75),Z2150,Z2150⟩,⟨Z2959,Z7079,Z2959,Z2959⟩⟩,⟨⟨Z569,Z5060,Z7758,Z569⟩,⟨(R u32 Z1636 32),Z5716,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2280 112),(R Z6494 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,(R Z7187 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z765,Z5197,Z765,Z765⟩,⟨Z1856,Z5852,Z1856,Z1856⟩,⟨(R u48 Z2404 48),Z6664,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,(R Z7305 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1212 32),Z5310,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2009,Z6130,Z2009,Z2009⟩,⟨Z2672,(R Z6983 u89 89),Z2672,Z2672⟩,⟨Z3860,(R Z7440 u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4124,Z7465,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1311,Z5422,Z1311,Z1311⟩,⟨(R u48 Z2039 48),Z6174,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2787,Z7009,Z2787,Z2787⟩⟩,⟨⟨(R Z375 u4 4),Z4899,(R Z7695 u89 89),(R Z375 u4 4)⟩,⟨(R Z1516 u85 85),Z5564,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2182,Z6320,Z2182,Z2182⟩,⟨Z2996,(R Z7126 u89 89),Z2996,Z2996⟩⟩,⟨⟨Z653,Z5100,Z7796,Z653⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2318,Z6540,Z2318,Z2318⟩,⟨(R u54 Z3163 54),(R Z7239 u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5236,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1912,Z5887,Z1912,Z1912⟩,⟨(R u48 Z2465 48),Z6894,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3458,(R (R Z7352 u75 75) u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4734,(R (R Z7514 u82 82) u89 89),(R u65 Z238 65)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5458,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨Z2829,Z7044,Z2829,Z2829⟩⟩,⟨⟨Z472,Z4933,(R Z7714 u89 89),Z472⟩,⟨(R u96 Z1556 96),Z5623,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2214,(R Z6362 u82 82),Z2214,Z2214⟩,⟨Z3035,Z7144,Z3035,Z3035⟩⟩,⟨⟨Z680,Z5138,Z680,Z680⟩,⟨(R Z1763 u66 66),Z5792,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2341,Z6578,Z2341,Z2341⟩,⟨Z3229,Z7257,Z3229,Z3229⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5261,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1943 54),Z6042,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u112 Z2484 112),(R (R Z6921 u75 75) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R Z7374 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z288,Z4771,(R Z7532 u82 82),Z288⟩,⟨(R u32 Z1426 32),Z5480,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2134,(R Z6255 u75 75),Z2134,Z2134⟩,⟨(R Z2888 u118 118),(R Z7064 u75 75),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z510 u66 66),Z5025,Z7739,(R Z510 u66 66)⟩,⟨(R u96 Z1599 96),Z5696,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2248 48),(R Z6380 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3068,Z7172,Z3068,Z3068⟩⟩,⟨⟨Z736,Z5173,Z736,Z736⟩,⟨(R Z1840 u4 4),Z5832,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2375 112),Z6624,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,Z7289,Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1151 21),Z5291,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1980,Z6096,Z1980,Z1980⟩,⟨Z2646,Z6945,Z2646,Z2646⟩,⟨Z3759,(R Z7403 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z320,Z4808,(R Z7551 u82 82),Z320⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,⟨Z2158,(R Z6288 u75 75),Z2158,Z2158⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7085 u82 82),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z591 u4 4),Z5064,Z7768,(R Z591 u4 4)⟩,⟨(R u96 Z1645 96),Z5722,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2287 112),(R Z6501 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,Z7193,Z3121,Z3121⟩⟩,⟨⟨(R Z775 u75 75),Z5211,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u68 Z1863 68),Z5857,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u48 Z2409 48),Z6692,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3392,(R (R Z7311 u75 75) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1221 32),Z5371,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨(R Z2676 u115 115),(R Z6989 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3864,Z7444,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4212,Z7473,(R u68 Z186 68)⟩,⟨Z1315,Z5429,Z1315,Z1315⟩,⟨(R u48 Z2048 48),(R Z6190 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2807,Z7014,Z2807,Z2807⟩⟩,⟨⟨(R u68 Z380 68),Z4904,(R Z7699 u89 89),(R u68 Z380 68)⟩,⟨(R u32 Z1521 32),Z5581,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2186,Z6328,Z2186,Z2186⟩,⟨Z3005,Z7130,Z3005,Z3005⟩⟩,⟨⟨Z663,Z5106,Z7807,Z663⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5751,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2328,Z6556,Z2328,Z2328⟩,⟨(R u54 Z3175 54),(R Z7244 u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z1002,Z5242,Z1002,Z1002⟩,⟨Z1920,Z5926,Z1920,Z1920⟩,⟨(R u112 Z2472 112),Z6900,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3514,(R Z7356 u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z262,Z4750,(R (R Z7519 u82 82) u89 89),Z262⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6224,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2836 u115 115),Z7049,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z486,Z4953,(R Z7720 u89 89),Z486⟩,⟨(R u96 Z1560 96),Z5643,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2226,(R Z6366 u82 82),Z2226,Z2226⟩,⟨(R Z3046 u115 115),Z7149,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z697,Z5142,Z697,Z697⟩,⟨(R u3 Z1774 3),Z5800,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2345,Z6590,Z2345,Z2345⟩,⟨Z3235,Z7262,Z3235,Z3235⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5265,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1957,(R Z6058 u89 89),Z1957,Z1957⟩,⟨(R u113 Z2508 113),(R Z6926 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3658,(R Z7379 u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4779,(R Z7537 u82 82),(R Z295 u66 66)⟩,⟨(R u96 Z1440 96),Z5489,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2139,(R Z6262 u75 75),Z2139,Z2139⟩,⟨(R u113 Z2924 113),(R Z7068 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z519,Z5050,Z7747,Z519⟩,⟨(R u96 Z1603 96),Z5703,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2259 48),(R Z6390 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,(R Z7178 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z740,Z5183,Z740,Z740⟩,⟨Z1846,Z5836,Z1846,Z1846⟩,⟨(R u112 Z2385 112),Z6639,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7296 u75 75) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1173 u19 19),Z5301,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1990,(R Z6106 u75 75),Z1990,Z1990⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6951 u82 82),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3763,(R Z7408 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z335,Z4817,(R Z7556 u82 82),Z335⟩,⟨(R u21 Z1481 21),Z5508,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2165,(R Z6294 u82 82),Z2165,Z2165⟩,⟨Z2979,(R Z7089 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R Z614 u75 75),Z5068,Z7774,(R Z614 u75 75)⟩,⟨(R u96 Z1649 96),Z5730,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2304,(R Z6506 u89 89),Z2304,Z2304⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7201,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5218,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,Z5862,Z1873,Z1873⟩,⟨(R u112 Z2429 112),Z6704,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,(R (R Z7316 u75 75) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1236 96),Z5386,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2020,Z6144,Z2020,Z2020⟩,⟨(R u113 Z2718 113),Z6994,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3876,Z7449,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4248,Z7483,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1327,Z5436,Z1327,Z1327⟩,⟨(R u112 Z2064 112),Z6197,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7021,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u68 Z392 68),Z4912,(R Z7704 u89 89),(R u68 Z392 68)⟩,⟨(R u32 Z1532 32),Z5586,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2191,Z6340,Z2191,Z2191⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7135,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z668,Z5120,Z7816,Z668⟩,⟨Z1749,Z5764,Z1749,Z1749⟩,⟨Z2332,Z6566,Z2332,Z2332⟩,⟨Z3194,Z7248,Z3194,Z3194⟩⟩,⟨⟨(R u83 Z1022 83),Z5247,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u54 Z1927 54),Z5946,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u112 Z2476 112),Z6907,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3572,(R Z7361 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4757,(R Z7523 u82 82),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1385 u19 19),Z5470,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2115,(R Z6234 u75 75),Z2115,Z2115⟩,⟨(R u54 Z2841 54),(R Z7053 u75 75),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z492,Z4965,(R Z7730 u89 89),Z492⟩,⟨(R u32 Z1574 32),Z5649,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2236,(R Z6372 u82 82),Z2236,Z2236⟩,⟨(R Z3051 u115 115),Z7155,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z706,Z5146,Z706,Z706⟩,⟨(R (R Z1814 u67 67) u115 115),Z5809,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2350 48),Z6599,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3250,Z7266,Z3250,Z3250⟩⟩,⟨⟨(R u54 Z1114 54),Z5277,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1971 u118 118),Z6068,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2518 113),(R Z6935 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3716,(R Z7387 u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z300,Z4783,(R Z7542 u82 82),Z300⟩,⟨(R u96 Z1450 96),Z5495,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2143,(R Z6270 u75 75),Z2143,Z2143⟩,⟨(R u113 Z2936 113),Z7074,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z531,Z5056,Z7753,Z531⟩,⟨(R u96 Z1607 96),Z5707,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2273 112),(R Z6395 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3099,(R Z7182 u75 75),Z3099,Z3099⟩⟩,⟨⟨Z747,Z5188,Z747,Z747⟩,⟨(R u68 Z1851 68),Z5847,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2389 112),Z6648,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7300 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u83 Z1192 83),Z5306,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1996,(R Z6114 u82 82),Z1996,Z1996⟩,⟨Z2668,(R Z6956 u82 82),Z2668,Z2668⟩,⟨Z3831,(R Z7435 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4852,(R Z7564 u82 82),(R Z347 u67 67)⟩,⟨Z1485,Z5540,Z1485,Z1485⟩,⟨Z2170,(R Z6308 u89 89),Z2170,Z2170⟩,⟨Z2988,(R Z7094 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z628,Z5072,Z7779,Z628⟩,⟨(R u96 Z1653 96),Z5738,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2308,(R Z6520 u89 89),Z2308,Z2308⟩,⟨Z3146,(R Z7207 u82 82),Z3146,Z3146⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5222,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5866,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2434 112),Z6884,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,(R (R Z7343 u75 75) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1245 96),Z5408,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2024,Z6158,Z2024,Z2024⟩,⟨(R u54 Z2748 54),Z6999,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3880,Z7453,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3885,Z7459,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5415,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2032 48),Z6168,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7005,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z353,Z4888,(R Z7690 u89 89),Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z5561,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2179,Z6315,Z2179,Z2179⟩,⟨Z2993,(R Z7122 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z650,Z5097,Z7793,Z650⟩,⟨(R u96 Z1658 96),Z5744,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2314,(R Z6532 u89 89),Z2314,Z2314⟩,⟨Z3156,(R Z7213 u82 82),Z3156,Z3156⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5232,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1906,Z5871,Z1906,Z1906⟩,⟨(R u48 Z2458 48),Z6891,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3454,(R (R Z7349 u75 75) u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4720,Z7488,(R u65 Z227 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5453,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2073 112),Z6206,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2823,(R Z7039 u82 82),Z2823,Z2823⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4926,(R Z7710 u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u96 Z1547 96),Z5603,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2205,(R (R Z6358 u82 82) u89 89),Z2205,Z2205⟩,⟨Z3029,Z7141,Z3029,Z3029⟩⟩,⟨⟨Z677,Z5132,Z677,Z677⟩,⟨(R Z1760 u66 66),Z5785,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2338,Z6572,Z2338,Z2338⟩,⟨Z3223,Z7254,Z3223,Z3223⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5258,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1936 54),Z6034,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u112 Z2481 112),Z6916,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R Z7369 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z282,Z4767,(R Z7529 u82 82),Z282⟩,⟨(R u32 Z1419 32),Z5477,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2130,(R (R Z6252 u75 75) u89 89),Z2130,Z2130⟩,⟨Z2865,(R Z7060 u75 75),Z2865,Z2865⟩⟩,⟨⟨(R Z506 u66 66),Z5001,Z7735,(R Z506 u66 66)⟩,⟨(R u32 Z1580 32),Z5671,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2241 u75 75),(R Z6377 u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3060,Z7167,Z3060,Z3060⟩⟩,⟨⟨Z723,Z5161,Z723,Z723⟩,⟨Z1824,Z5816,Z1824,Z1824⟩,⟨(R u48 Z2362 48),Z6608,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3260,Z7277,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5288,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z1976 u118 118),Z6088,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2574 u82 82) u118 118),Z6940,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3739,(R (R Z7400 u82 82) u89 89),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z310,Z4805,(R Z7548 u82 82),Z310⟩,⟨(R u96 Z1458 96),Z5501,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2153,(R Z6282 u75 75),Z2153,Z2153⟩,⟨Z2962,Z7080,Z2962,Z2962⟩⟩,⟨⟨Z581,Z5061,Z7763,Z581⟩,⟨(R u32 Z1642 32),Z5718,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2281 112),(R Z6496 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3108,(R Z7188 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z772 u75 75),Z5203,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u68 Z1857 68),Z5853,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2405 48),Z6668,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3339,(R Z7306 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1215 32),Z5312,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z6131,Z2010,Z2010⟩,⟨Z2673,(R Z6984 u89 89),Z2673,Z2673⟩,⟨Z3861,(R Z7441 u89 89),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u19 19),Z4148,Z7468,(R (R (R u3 Z113 3) u4 4) u19 19)⟩,⟨Z1312,Z5423,Z1312,Z1312⟩,⟨(R u48 Z2041 48),Z6176,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2795,Z7010,Z2795,Z2795⟩⟩,⟨⟨Z377,Z4900,(R Z7696 u89 89),Z377⟩,⟨(R (R Z1517 u85 85) u89 89),Z5565,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2183,Z6322,Z2183,Z2183⟩,⟨Z2997,(R Z7127 u89 89),Z2997,Z2997⟩⟩,⟨⟨Z654,Z5101,Z7797,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2319,Z6542,Z2319,Z2319⟩,⟨Z3165,(R Z7240 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5238,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1917,Z5895,Z1917,Z1917⟩,⟨(R u48 Z2466 48),Z6895,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,(R Z7353 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4736,(R (R Z7515 u82 82) u89 89),(R Z244 u85 85)⟩,⟨(R Z1359 u82 82),Z5459,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2084,Z6218,Z2084,Z2084⟩,⟨Z2833,Z7045,Z2833,Z2833⟩⟩,⟨⟨Z475,Z4934,(R Z7715 u89 89),Z475⟩,⟨(R u96 Z1557 96),Z5632,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2217,(R Z6363 u82 82),Z2217,Z2217⟩,⟨Z3037,Z7145,Z3037,Z3037⟩⟩,⟨⟨Z690,Z5139,Z690,Z690⟩,⟨Z1765,Z5794,Z1765,Z1765⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,⟨Z3232,Z7258,Z3232,Z3232⟩⟩,⟨⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z1951,Z6044,Z1951,Z1951⟩,⟨(R u112 Z2485 112),(R Z6923 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R Z7375 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z289,Z4773,(R Z7533 u82 82),Z289⟩,⟨(R u32 Z1430 32),Z5484,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2135,(R Z6256 u75 75),Z2135,Z2135⟩,⟨(R Z2890 u118 118),(R Z7065 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z511 u66 66),Z5027,Z7740,(R Z511 u66 66)⟩,⟨(R u96 Z1600 96),Z5697,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2249 48),(R Z6386 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3075,(R Z7173 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z737,Z5177,Z737,Z737⟩,⟨(R Z1843 u4 4),Z5833,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2376 112),Z6628,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7290,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1152 21),Z5293,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1981,Z6098,Z1981,Z1981⟩,⟨Z2647,(R (R Z6948 u82 82) u89 89),Z2647,Z2647⟩,⟨Z3760,(R Z7404 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z329,Z4809,(R Z7553 u82 82),Z329⟩,⟨(R u21 Z1477 21),Z5505,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2159,(R Z6290 u75 75),Z2159,Z2159⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7086 u82 82),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u68 Z605 68),Z5065,Z7769,(R u68 Z605 68)⟩,⟨(R u96 Z1646 96),Z5723,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2295,(R Z6502 u89 89),Z2295,Z2295⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7196,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z777,Z5212,Z777,Z777⟩,⟨(R u68 Z1864 68),Z5858,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u48 Z2410 48),Z6696,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,(R (R Z7312 u75 75) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1229 96),Z5372,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,Z6138,Z2017,Z2017⟩,⟨(R Z2677 u115 115),(R Z6990 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3873,Z7445,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4224,Z7476,(R u68 Z187 68)⟩,⟨Z1316,Z5430,Z1316,Z1316⟩,⟨(R u48 Z2050 48),(R Z6192 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7015,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z382,Z4906,(R Z7701 u89 89),Z382⟩,⟨(R u32 Z1522 32),Z5582,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2187,Z6334,Z2187,Z2187⟩,⟨Z3006,Z7131,Z3006,Z3006⟩⟩,⟨⟨Z665,Z5107,Z7812,Z665⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5752,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨(R u54 Z3176 54),(R Z7245 u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z1004,Z5243,Z1004,Z1004⟩,⟨Z1922,Z5930,Z1922,Z1922⟩,⟨(R u112 Z2473 112),(R Z6901 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3536,(R Z7358 u75 75),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z263,Z4751,(R (R Z7520 u82 82) u89 89),Z263⟩,⟨Z1373,Z5463,Z1373,Z1373⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6228,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2838 u115 115),Z7050,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z488,Z4955,(R Z7727 u89 89),Z488⟩,⟨(R u96 Z1561 96),Z5645,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2227,(R Z6367 u82 82),Z2227,Z2227⟩,⟨(R Z3047 u115 115),Z7150,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z702,Z5143,Z702,Z702⟩,⟨(R u3 Z1783 3),Z5803,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2346,Z6592,Z2346,Z2346⟩,⟨Z3236,Z7263,Z3236,Z3236⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5266,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1959,Z6062,Z1959,Z1959⟩,⟨(R u113 Z2509 113),(R Z6928 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3660,(R Z7380 u75 75),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4780,(R Z7538 u82 82),(R Z296 u66 66)⟩,⟨(R u96 Z1444 96),Z5491,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2140,(R Z6264 u75 75),Z2140,Z2140⟩,⟨(R u113 Z2927 113),(R Z7071 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u3 Z521 3),Z5051,Z7748,(R u3 Z521 3)⟩,⟨(R u96 Z1604 96),Z5704,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2260 48),(R Z6391 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3081,(R Z7179 u75 75),Z3081,Z3081⟩⟩,⟨⟨Z741,Z5184,Z741,Z741⟩,⟨Z1847,Z5837,Z1847,Z1847⟩,⟨(R u112 Z2386 112),Z6640,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7297 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u83 Z1180 83),Z5303,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1991,(R Z6108 u75 75),Z1991,Z1991⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6952 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3764,(R Z7409 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z336,Z4831,(R Z7561 u82 82),Z336⟩,⟨Z1482,Z5534,Z1482,Z1482⟩,⟨Z2167,(R Z6295 u82 82),Z2167,Z2167⟩,⟨Z2983,(R Z7091 u82 82),Z2983,Z2983⟩⟩,⟨⟨Z618,Z5069,Z7775,Z618⟩,⟨(R u96 Z1650 96),Z5731,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2305,(R Z6508 u89 89),Z2305,Z2305⟩,⟨Z3133,(R (R Z7204 u82 82) u89 89),Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5219,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5863,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2431 112),Z6708,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,(R (R Z7317 u75 75) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1238 96),Z5388,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,Z6148,Z2021,Z2021⟩,⟨(R u113 Z2719 113),Z6995,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3877,Z7450,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4320,Z7484,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1330,Z5439,Z1330,Z1330⟩,⟨(R u112 Z2065 112),Z6198,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2815,Z7033,Z2815,Z2815⟩⟩,⟨⟨Z403,Z4915,(R Z7705 u89 89),Z403⟩,⟨(R u32 Z1533 32),Z5591,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2193,Z6342,Z2193,Z2193⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7136,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z669,Z5122,Z7819,Z669⟩,⟨Z1750,Z5765,Z1750,Z1750⟩,⟨Z2333,Z6568,Z2333,Z2333⟩,⟨(R Z3208 u118 118),Z7249,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z5253,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨(R u54 Z1930 54),Z5950,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u112 Z2477 112),Z6908,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3579,(R Z7362 u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z275,Z4760,(R Z7524 u82 82),Z275⟩,⟨(R u83 Z1395 83),Z5472,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2116,(R Z6236 u75 75),Z2116,Z2116⟩,⟨(R u54 Z2843 54),(R (R Z7054 u75 75) u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z495,Z4980,(R Z7731 u89 89),Z495⟩,⟨(R u32 Z1575 32),Z5652,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2237 u75 75),(R Z6373 u82 82),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3052,Z7156,Z3052,Z3052⟩⟩,⟨⟨Z714,Z5147,Z714,Z714⟩,⟨(R (R Z1815 u67 67) u115 115),Z5811,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2351 48),Z6600,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3251,Z7269,Z3251,Z3251⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5280,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6936,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3719,(R Z7394 u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4799,(R Z7543 u82 82),(R u3 Z305 3)⟩,⟨(R u96 Z1451 96),Z5496,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2144,(R Z6272 u75 75),Z2144,Z2144⟩,⟨(R Z2942 u89 89),Z7075,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u3 Z532 3),Z5057,Z7755,(R u3 Z532 3)⟩,⟨(R u32 Z1628 32),Z5711,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2274 112),(R Z6396 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,(R Z7184 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z748,Z5189,Z748,Z748⟩,⟨Z1852,Z5848,Z1852,Z1852⟩,⟨(R u112 Z2390 112),Z6650,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,(R Z7301 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u83 Z1193 83),Z5307,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2004,(R Z6116 u82 82),Z2004,Z2004⟩,⟨Z2669,(R Z6957 u82 82),Z2669,Z2669⟩,⟨Z3832,(R Z7436 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4854,(R Z7565 u82 82),(R Z348 u67 67)⟩,⟨(R u21 Z1486 21),Z5541,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2171,Z6310,Z2171,Z2171⟩,⟨Z2989,(R Z7118 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z634,Z5083,Z7780,Z634⟩,⟨(R u96 Z1654 96),Z5739,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2310,(R Z6522 u89 89),Z2310,Z2310⟩,⟨Z3152,(R Z7208 u82 82),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5224,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,Z5867,Z1899,Z1899⟩,⟨(R u112 Z2435 112),(R Z6885 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R (R Z7344 u75 75) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1255,Z5410,Z1255,Z1255⟩,⟨Z2025,Z6160,Z2025,Z2025⟩,⟨(R u54 Z2749 54),Z7000,(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3881,Z7454,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40783 ok40783)

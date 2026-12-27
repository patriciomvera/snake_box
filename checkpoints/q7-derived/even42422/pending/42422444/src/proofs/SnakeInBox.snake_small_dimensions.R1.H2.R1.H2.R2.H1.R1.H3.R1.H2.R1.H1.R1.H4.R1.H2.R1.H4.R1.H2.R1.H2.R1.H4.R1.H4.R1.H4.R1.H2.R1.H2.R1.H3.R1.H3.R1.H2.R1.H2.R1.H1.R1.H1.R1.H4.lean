import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s9558 : Store4 := (node (node (node (node (node (lf 40134926016521) (lf 138554908508340) (lf 40134926016521) (lf 40134926016521)) (node (lf 19998916654) (lf 3178821) (lf 19998916654) (lf 19998916654)) (node (lf 179226167279687) (lf 9372026940224896368670) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389369885) (lf 127550328815630) (lf 8389369885) (lf 8389369885))) (node (node (lf 679963) (lf 138555311210682) (lf 679963) (lf 679963)) (node (lf 7717953587) (lf 3359067) (lf 7717953587) (lf 7717953587)) (node (lf 1679437) (lf 9371900848231422787630) (lf 1679437) (lf 1679437)) (node (lf 1827033) (lf 135247849472026) (lf 1827033) (lf 1827033))) (node (node (lf 6107389979) (lf 3187075) (lf 6107389979) (lf 6107389979)) (node (lf 16711622837) (lf 3244399) (lf 16711622837) (lf 16711622837)) (node (lf 16174948553) (lf 10804936730) (lf 16174948553) (lf 16174948553)) (node (lf 1621357445551554600) (lf 1098986069003108402) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 30239724216359) (lf 3326245) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 3408255) (lf 17114325151) (lf 17114325151)) (node (lf 16577650887) (lf 3355656206) (lf 16577650887) (lf 16577650887)) (node (lf 1153054011328954544) (lf 1099005860212703282) (lf 1153054011328954544) (lf 1153054011328954544)))) (node (node (node (lf 109962438246537) (lf 13798732086116386258998) (lf 109962438246537) (lf 109962438246537)) (node (lf 15906250925) (lf 3211591) (lf 15906250925) (lf 15906250925)) (node (lf 57729259987013) (lf 9297978760649094119464) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376087631) (lf 1126034055449444366) (lf 6376087631) (lf 6376087631))) (node (node (lf 14228553884) (lf 8523833463) (lf 14228553884) (lf 14228553884)) (node (lf 11363716799950966136882) (lf 3440993) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15906480325) (lf 7822347328837284118582) (lf 15906480325) (lf 15906480325)) (node (lf 1777873) (lf 5503533082) (lf 1777873) (lf 1777873))) (node (node (lf 270365) (lf 3514795) (lf 270365) (lf 270365)) (node (lf 4094074925) (lf 3342709) (lf 4094074925) (lf 4094074925)) (node (lf 7718264915) (lf 17247649818) (lf 7718264915) (lf 7718264915)) (node (lf 136904835670185) (lf 1098987168514752562) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 100067236446375) (lf 3309863) (lf 100067236446375) (lf 100067236446375)) (node (lf 1515697) (lf 9371657643955939688476) (lf 1515697) (lf 1515697)) (node (lf 8120901717) (lf 5503336462) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 1098986069003223108) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1679533) (lf 136905775554793) (lf 1679533) (lf 1679533)) (node (lf 3154436111) (lf 3342663) (lf 3154436111) (lf 3154436111)) (node (lf 57729259970569) (lf 9371900844932887904296) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070927) (lf 91264968343578) (lf 14967070927) (lf 14967070927))) (node (node (lf 14362787992) (lf 9445881521099733975230) (lf 14362787992) (lf 14362787992)) (node (lf 11437512784544570728486) (lf 3195235) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 43435743043599) (lf 9372026953419035902006) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023657) (lf 135247849734170) (lf 2023657) (lf 2023657))) (node (node (lf 160531650773029) (lf 3244303) (lf 160531650773029) (lf 160531650773029)) (node (lf 12685058221) (lf 3449251) (lf 12685058221) (lf 12685058221)) (node (lf 14564368581) (lf 882780298318823432) (lf 14564368581) (lf 14564368581)) (node (lf 131957301805228) (lf 134148203823154) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 57727112224777) (lf 3244331) (lf 57727112224777) (lf 57727112224777)) (node (lf 178126521434181) (lf 9371765730346996776988) (lf 178126521434181) (lf 178126521434181)) (node (lf 16711884953) (lf 107757106135054) (lf 16711884953) (lf 16711884953)) (node (lf 8255332435) (lf 1099005860212703314) (lf 8255332435) (lf 8255332435)))) (node (node (node (lf 1216014783430656015) (lf 2056315) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879686313) (lf 3293515) (lf 11879686313) (lf 11879686313)) (node (lf 8560262142083443769480) (lf 7822239238048180518958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 14967038111) (lf 4966465562) (lf 14967038111) (lf 14967038111))) (node (node (lf 1777817) (lf 1056881) (lf 1777817) (lf 1777817)) (node (lf 3825655849) (lf 3342691) (lf 3825655849) (lf 3825655849)) (node (lf 7583965263) (lf 9372026969911710318676) (lf 7583965263) (lf 7583965263)) (node (lf 2023591) (lf 891820483057057842) (lf 2023591) (lf 2023591))) (node (node (lf 11544101029) (lf 3490079) (lf 11544101029) (lf 11544101029)) (node (lf 12819325103) (lf 3391869) (lf 12819325103) (lf 12819325103)) (node (lf 65426781003847) (lf 882780298319118344) (lf 65426781003847) (lf 65426781003847)) (node (lf 201218144714798) (lf 134148203888690) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 8560118009301034123428) (lf 3424567) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14228750533) (lf 9297915704756752678942) (lf 14228750533) (lf 14228750533)) (node (lf 6241869909) (lf 108857154650126) (lf 6241869909) (lf 6241869909)) (lf 66528305913909)))) (node (node (node (node (lf 1188989886728962057) (lf 2023543) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1417261) (lf 3195205) (lf 1417261) (lf 1417261)) (node (lf 179226167328839) (lf 9372080983420424912926) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832853197) (lf 134148203888654) (lf 14832853197) (lf 14832853197))) (node (node (lf 679987) (lf 114852675792889672658419804) (lf 679987) (lf 679987)) (node (lf 7718002739) (lf 3318163) (lf 7718002739) (lf 7718002739)) (node (lf 51132458688581) (lf 9298122879135705120814) (lf 51132458688581) (lf 51132458688581)) (node (lf 1827025) (lf 107757643005978) (lf 1827025) (lf 1827025))) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 3285391) (lf 16711622825) (lf 16711622825)) (node (lf 7718215763) (lf 17247387674) (lf 7718215763) (lf 7718215763)) (node (lf 1621361843598065704) (lf 108856617779250) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 161631296618535) (lf 3162407) (lf 161631296618535) (lf 161631296618535)) (node (lf 96718788214909369626001440) (lf 3441023) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1108007568621101254) (lf 5503139854) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 7986913395) (lf 1108013059601662002) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 109962438312073) (lf 17114800375) (lf 109962438312073) (lf 109962438312073)) (node (lf 130304812884133) (lf 3227975) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 7822347321140702724136) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054863) (lf 90163309215770) (lf 6376054863) (lf 6376054863))) (node (node (lf 12215107736) (lf 115457138711704186634616894) (lf 12215107736) (lf 12215107736)) (node (lf 16443154597) (lf 3490145) (lf 16443154597) (lf 16443154597)) (node (lf 1695823) (lf 9298086854736732602422) (lf 1695823) (lf 1695823)) (node (lf 1777825) (lf 127550328815642) (lf 1777825) (lf 1777825))) (node (node (lf 1319071) (lf 3547567) (lf 1319071) (lf 1319071)) (node (lf 8389107741) (lf 3211639) (lf 8389107741) (lf 8389107741)) (node (lf 1744981) (lf 10805198898) (lf 1744981) (lf 1744981)) (node (lf 1941613) (lf 5503533106) (lf 1941613) (lf 1941613))) (node (node (lf 1384489) (lf 3326247) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 9371702679952213475356) (lf 1515681) (lf 1515681)) (node (lf 14564384981) (lf 134148203626510) (lf 14564384981) (lf 14564384981)) (node (lf 8255365235) (lf 1044943972181033030) (lf 8255365235) (lf 8255365235)))) (node (node (node (lf 13758734493) (lf 136905775554777) (lf 13758734493) (lf 13758734493)) (node (lf 385063) (lf 3162443) (lf 385063) (lf 385063)) (node (lf 110514274869385) (lf 9371909852132142661672) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587355) (lf 1107976775717404698) (lf 17114587355) (lf 17114587355))) (node (node (lf 14362787998) (lf 1153061708849987774) (lf 14362787998) (lf 14362787998)) (node (lf 12819292327) (lf 3228003) (lf 12819292327) (lf 12819292327)) (node (lf 5302214671) (lf 9298122896727891165262) (lf 5302214671) (lf 5302214671)) (node (lf 1908935) (lf 137447141425178) (lf 1908935) (lf 1908935))) (node (node (lf 160532187643941) (lf 3293455) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564735) (lf 3187075) (lf 1564735) (lf 1564735)) (node (lf 14832804037) (lf 74772293730312) (lf 14832804037) (lf 14832804037)) (node (lf 138554371571884) (lf 135247849668658) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 92919941079177) (lf 3309867) (lf 92919941079177) (lf 92919941079177)) (node (lf 178126521466949) (lf 9298086840443081441308) (lf 178126521466949) (lf 178126521466949)) (node (lf 50033349713947) (lf 107757643005966) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332403) (lf 1108019656671526994) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 1216014783430770703) (lf 140204578660539) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686381) (lf 3490133) (lf 16174686381) (lf 16174686381)) (node (lf 181424653697099) (lf 9298086850338686091310) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114587295) (lf 5503336474) (lf 17114587295) (lf 17114587295))) (node (node (lf 3959676955) (lf 2105599) (lf 3959676955) (lf 3959676955)) (node (lf 8120639543) (lf 3178857) (lf 8120639543) (lf 8120639543)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 1630375) (lf 107757106135090) (lf 1630375) (lf 1630375))) (node (node (lf 12080971941) (lf 3178789) (lf 12080971941) (lf 12080971941)) (node (lf 12819325087) (lf 3416479) (lf 12819325087) (lf 12819325087)) (node (lf 12618104422856315822162) (lf 891787497708077064) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1974385) (lf 135247849734194) (lf 1974385) (lf 1974385))) (node (node (lf 8560118009301034123400) (lf 3522871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 9371873817837565493278) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 1044943972181000206) (lf 6241820749) (lf 6241820749)) (lf 13724918087124272185396)))) (node (node (node (node (lf 110512261243017) (lf 13798732086666477846614) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234853) (lf 3293509) (lf 7315234853) (lf 7315234853)) (node (lf 117661570236615) (lf 7822203205952626606120) (lf 117661570236615) (lf 117661570236615)) (node (lf 14832804045) (lf 135247849734158) (lf 14832804045) (lf 14832804045))) (node (node (lf 14228357272) (lf 114852675792889672121417788) (lf 14228357272) (lf 14228357272)) (node (lf 1482805) (lf 3375457) (lf 1482805) (lf 1482805)) (node (lf 59928551710789) (lf 9371909855430677545006) (lf 59928551710789) (lf 59928551710789)) (node (lf 1826977) (lf 108857154650138) (lf 1826977) (lf 1826977))) (node (node (lf 10551960982613844549646) (lf 3318163) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16711622809) (lf 3309935) (lf 16711622809) (lf 16711622809)) (node (lf 6107619411) (lf 5503197210) (lf 6107619411) (lf 6107619411)) (node (lf 16712081641) (lf 108857154650162) (lf 16712081641) (lf 16712081641))) (node (node (lf 161631833489447) (lf 3211559) (lf 161631833489447) (lf 161631833489447)) (node (lf 1564849) (lf 3506559) (lf 1564849) (lf 1564849)) (node (lf 5973401685) (lf 108856349179918) (lf 5973401685) (lf 5973401685)) (node (lf 8255348851) (lf 1108019656671526962) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 1679505) (lf 16577650871) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 3260743) (lf 15906218149) (lf 15906218149)) (node (lf 57729259986953) (lf 9298086847040151207976) (lf 57729259986953) (lf 57729259986953)) (node (lf 6375989279) (lf 90165456699418) (lf 6375989279) (lf 6375989279))) (node (node (lf 14362591384) (lf 140204578889951) (lf 14362591384) (lf 14362591384)) (node (lf 1499191) (lf 3514795) (lf 1499191) (lf 1499191)) (node (lf 44535523106831) (lf 9371873831031705026614) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445732885817342951584) (lf 129749620506650) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1319065) (lf 3293449) (lf 1319065) (lf 1319065)) (node (lf 12685107381) (lf 3252619) (lf 12685107381) (lf 12685107381)) (node (lf 64327135158341) (lf 17247649842) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554573168844) (lf 127550328750130) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 57727112241189) (lf 3162411) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 7822203199355556839452) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14564384969) (lf 135247849472014) (lf 14564384969) (lf 14564384969)) (node (lf 7986896979) (lf 1098987168514850886) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 43433863667727) (lf 136905641238745) (lf 43433863667727) (lf 43433863667727)) (node (lf 385039) (lf 3195211) (lf 385039) (lf 385039)) (node (lf 114912455598217) (lf 9372026945722454507560) (lf 114912455598217) (lf 114912455598217)) (node (lf 14967070879) (lf 107756703334426) (lf 14967070879) (lf 14967070879))) (node (node (lf 1253401) (lf 1056895) (lf 1253401) (lf 1253401)) (node (lf 16577388711) (lf 3260771) (lf 16577388711) (lf 16577388711)) (node (lf 5302181903) (lf 9371909873022863589454) (lf 5302181903) (lf 5302181903)) (node (lf 1908903) (lf 90165456814116) (lf 1908903) (lf 1908903))) (node (node (lf 160532187676709) (lf 3326223) (lf 160532187676709) (lf 160532187676709)) (node (lf 4228309023) (lf 3219847) (lf 4228309023) (lf 4228309023)) (node (lf 16443416773) (lf 1044909887320080392) (lf 16443416773) (lf 16443416773)) (node (lf 8523751503) (lf 127550328815666) (lf 8523751503) (lf 8523751503))) (node (node (lf 128104447402149) (lf 3506485) (lf 128104447402149) (lf 128104447402149)) (node (lf 13691846853) (lf 9371900838335818137628) (lf 13691846853) (lf 13691846853)) (node (lf 104576584825608357357961242) (lf 1044942872669356046) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7718199347) (lf 1126035154961088594) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 1187857) (lf 139654890217690) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 3359063) (lf 16174686377) (lf 16174686377)) (node (lf 181425459003467) (lf 9371873826633658515502) (lf 181425459003467) (lf 181425459003467)) (node (lf 106390194915959185433296928) (lf 127550328553498) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 6107160603) (lf 2105593) (lf 6107160603) (lf 6107160603)) (node (lf 12416639157) (lf 3211625) (lf 12416639157) (lf 12416639157)) (node (lf 14027432137) (lf 9372081014206750490710) (lf 14027432137) (lf 14027432137)) (node (lf 1908841) (lf 107757643006002) (lf 1908841) (lf 1908841))) (node (node (lf 12081004709) (lf 3227941) (lf 12081004709) (lf 12081004709)) (node (lf 17114325179) (lf 3359103) (lf 17114325179) (lf 17114325179)) (node (lf 12618104422856315822150) (lf 74772294025224) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 7584194665) (lf 137447141425202) (lf 7584194665) (lf 7584194665))) (node (node (lf 19998818348) (lf 3350935) (lf 19998818348) (lf 19998818348)) (node (lf 1468220762757857351) (lf 9371909846634584522782) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369941) (lf 5503533070) (lf 8389369941) (lf 8389369941)) (lf 138555110105300)))) (node (node (node (node (lf 109961364504713) (lf 13798705064518622036022) (lf 109961364504713) (lf 109961364504713)) (node (lf 130304007577765) (lf 3162439) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 9297942731852075089960) (lf 1646665) (lf 1646665)) (node (lf 1826911) (lf 1108013059601661966) (lf 1826911) (lf 1826911))) (node (node (lf 14228553880) (lf 139105067245805) (lf 14228553880) (lf 14228553880)) (node (lf 64324987412517) (lf 3408225) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432133) (lf 9372080992216517935150) (lf 14027432133) (lf 14027432133)) (node (lf 1810641) (lf 1107994367903711258) (lf 1810641) (lf 1810641))) (node (node (lf 270367) (lf 3350935) (lf 270367) (lf 270367)) (node (lf 12752224443) (lf 3195253) (lf 12752224443) (lf 12752224443)) (node (lf 7718232147) (lf 8657715226) (lf 7718232147) (lf 7718232147)) (node (lf 132506789159081) (lf 1044943972181000242) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 161631833538599) (lf 3227943) (lf 161631833538599) (lf 161631833538599)) (node (lf 1564833) (lf 3539327) (lf 1564833) (lf 1564833)) (node (lf 5973385289) (lf 4966465550) (lf 5973385289) (lf 5973385289)) (node (lf 7852679251) (lf 1126035154961088562) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1679517) (lf 66528440393833) (lf 1679517) (lf 1679517)) (node (lf 1433647) (lf 3293511) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 9371873823335123632168) (lf 57729796874309) (lf 57729796874309)) (node (lf 14967070935) (lf 91262820859930) (lf 14967070935) (lf 14967070935))) (node (node (lf 117659959279768) (lf 140204578889919) (lf 117659959279768) (lf 117659959279768)) (node (lf 65424633258023) (lf 3162467) (lf 65424633258023) (lf 65424633258023)) (node (lf 5302214727) (lf 9371900852629469298742) (lf 5302214727) (lf 5302214727)) (node (lf 2900082) (lf 134148203888666) (lf 2900082) (lf 2900082))) (node (node (lf 1351717) (lf 3211535) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 3277175) (lf 12685107373) (lf 12685107373)) (node (lf 12544308438262711230546) (lf 108862456348742) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 138554573168812) (lf 129749620441138) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 57727112241161) (lf 3195179) (lf 57727112241161) (lf 57727112241161)) (node (lf 178125984563269) (lf 9297942725255005323292) (lf 178125984563269) (lf 178125984563269)) (node (lf 16711885015) (lf 137447141163022) (lf 16711885015) (lf 16711885015)) (node (lf 7986896947) (lf 134148203888714) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1215997190170869775) (lf 9445854497302006923448) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703087) (lf 3244363) (lf 7583703087) (lf 7583703087)) (node (lf 128106595131529) (lf 9372080988917983051816) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114587351) (lf 108856349179930) (lf 17114587351) (lf 17114587351))) (node (node (lf 1253513) (lf 1056893) (lf 1253513) (lf 1253513)) (node (lf 1107989974287311014) (lf 3309923) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5436465229) (lf 9372081009808703979598) (lf 5436465229) (lf 5436465229)) (node (lf 2023623) (lf 91264968441894) (lf 2023623) (lf 2023623))) (node (node (lf 99517413531813) (lf 3359007) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325111) (lf 3375485) (lf 12819325111) (lf 12819325111)) (node (lf 1761367) (lf 74772293828616) (lf 1761367) (lf 1761367)) (node (lf 8523472943) (lf 129749620506674) (lf 8523472943) (lf 8523472943))) (node (node (lf 128104447402121) (lf 3359031) (lf 128104447402121) (lf 128104447402121)) (node (lf 14228717765) (lf 9372080982320913285148) (lf 14228717765) (lf 14228717765)) (node (lf 14899970267) (lf 1107993268392067086) (lf 14899970267) (lf 14899970267)) (lf 2007157))) (node (node (node (lf 417819) (lf 139654890217658) (lf 417819) (lf 417819)) (node (lf 3691421747) (lf 3424599) (lf 3691421747) (lf 3691421747)) (node (lf 181425459019851) (lf 9298113871936450363438) (lf 181425459019851) (lf 181425459019851)) (node (lf 1827037) (lf 134148203626522) (lf 1827037) (lf 1827037))) (node (node (lf 50031738740763) (lf 2105585) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639145) (lf 3211631) (lf 12416639145) (lf 12416639145)) (node (lf 16174948557) (lf 9372081028500401651824) (lf 16174948557) (lf 16174948557)) (node (lf 1621361844068098120) (lf 1044942872669356082) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1368103) (lf 3309861) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 3383707) (lf 17114325175) (lf 17114325175)) (node (lf 16577716439) (lf 1044909887320375304) (lf 16577716439) (lf 16577716439)) (node (lf 132507057856689) (lf 1062977062656868402) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 19998916652) (lf 3440961) (lf 19998916652) (lf 19998916652)) (node (lf 179225630408775) (lf 9298239963929923944478) (lf 179225630408775) (lf 179225630408775)) (node (lf 6241820701) (lf 127550328750094) (lf 6241820701) (lf 6241820701)) (lf 136355885252788)))))
set_option maxRecDepth 524288 in
private def p9558 : Prog := (q (q (ReplayFast.packedGroup 6 0x3ce1418271025e03fa077c01f0046049407781ef076206dc0b583a481df007c0118153074a04941a38345055e04740fd84030256062407780f3036e041c0b3810f02f20ec40dd8105047e0e440ab82a1015e07ac0ba4137820203fc077818b026e056a0b5c12f059d05a609881fa82a704941bd411b824a046a0a8c12f0511053e1fe825e816301c412040618172018405840d581aa063402241418092060420e821a813b02740e381408223063414d40978472025a06cc0cd01b202ea076c02300420e62073c0e706b20d6c084835e81cf0efc0868111077103260cc802a805b00dc016404b809605aa04cc04b013102f602580bc810f012c04340c3809606b205dc04b01d902a6098841e813f0c1c186801505f1012e025809f0681013609a80fe8097013407d804b01510136011834f0376039a025c04b009a00ac106802c815306ac0d2804b009a104a04fc021069502660a88153035901ee061809900f501960368109059e03fc16c8287052209c40bd8245054e091c02981c300ca032405d816903f2027c05482750492053c0a1c143056102f605e8364830b092c173416b81ee03d40b5818480cf024c033405b8156016a102c1e30409033e06780c683a7089c10e408f844e074a034c08f00d10f1e11381ce842308440fe43c3844e07321a1c08d00b908f611380eb043e0d0c072823c81c30384119436f844e0f0c0754201844e080203ac07500b107ae15a82c303d50aee055805d00b6020c03582ba86d7024c20041e586de07941b543c3843a0374119416f818205ba1bfc3db03c60f6216dc1ed07a508ee09882db04750dee1bd82ae84a3094407f437b880610521aac1f503ce0f8212fc10b01fd09360848354800701c40298003049a097a1b2c0d701d90d56085835486c301dc00542b78126018a112c02106c105ce011836a817f078c0b9408b817e022a10dc1810449082606e821a83d707ac1044299811a0162114c37b025e0dfa104c229041108860f782b2833b04cc14c415b833a0a7c0ad41d982120ada0b0c09503b103ae113822081cf03ac02580e7009a00ac0b0802c811702f402d40878116021c0764231846204cc09a83c284630d9409783668437064c10d8230828305040f043bf878e042c1df4185830a06b2213c133023d0d0e0e981cf027e07820b7c16f042d0b3609480f4835b0d0c0d640ed868603b2130c2cd01fd01fe130805280ab01fc02a416182c202da120c24100a51096129825e823704c408d44238242046a031c06d00c510260f181ae80a301b4028840900c510860848288840b083c102441f848603fa103c1e3040d107614282a485030a04078426b85620aa40e1411b84d6046a15dc2bb00c50b3e08482cf01fd0aae04982aa8837056408142bd82b20af220cc361081b00841b441c9839207fa200c07d0106100402c42ab881a016404182aa8827058c0164297856606bc14b824304b91016011836487f7007c1b443f9803e0e8a1fac221043e037c11e425d82620a8a03fc07f04b90a8e15180fe807f00fc00d43e7825e0fea16fc25304e50b5601082d380460e5a168c3fd057b04bc08142bb87f201f215bc3fd020107ee09283fa82e7083c0fd40e3824a05cc08e4097812e038a149c1250526046a156c021071d0a8e08d8107024203d211dc1310205066e11d819a844b08dc112422b846a08aa111c237044509661568258849b0a8c126429f85a20a7a13cc2d104f10a8616f82a085530b5415e42a785a60aea0d7c2b7035d0676154819c854b0a9c0ce423f854a0672022c047008908f611d841283c308fc0f04233847608ca10bc23d042d08c611d823083e30f740f883e703ea0fd20f8c1f103e60f6a1eec1ed03de07ac1ee42db880a047a16cc2db01fd0b3e16c80ee84fb05340784255803609f412a42538546094a103c20f040d0b0e16182ce881b01ac13242cd84e209ba160c2cd0581096e169825b00a10ad615a81ae857f0b5415f4067881a019a15cc2b9035d0ac615881ae8533046c14c82a304e6105e04a807c810304cc08f8299054609cc04a8080882b04240774289835e0a2407f42c583b2046c20382c48827064c1194225819608920cdc19b01c206c4119429b833a104c022427f82aa03da089c11301e909ee089800681c709fc071424984920a6a125c24b04f509de16f827688270a9412bc2df04ad090612d8241055f0abc0d742cb85aa0b2a208c15501f1103e08b80f487fb0a240d743fb835e0fec08d42dd82020b6e07882d988060a1a142c2db05b101e6151828480af015c03c4281835e0a0416982ae855706bc1fe807c83bb07740ec429d84920aac0ce428b85be0b72132c1af04ca018a128c01b05160b34128428f85be0a7202ec0ab00b9090e151828e80ff090c03f440b81220202204c24504c50d3608f8409010109ae20280fe848f091c135424f85aa093a1a4c40b035d0a5e166829684c3091c130434386920d340108342881b06bc132c26505aa0ac21a4c02306910916169825a823b091408e43fb87f60a5a205c2b7080e047a149c29301dd1026139840785460a62122c299035e091415b440584e20a52149c29308070b4c140440180d6018a144c2b104e30b54144407f84e201fa1ffc2cd04e10ace15981ae87fb09c41fdc2cd05650fe613783f785aa09921a4c01f0691) (q (ReplayFast.packedGroup 6 0x11e00f83ca808b07b40fa836c8087079c1e0403980420fea01ac01f078900ce0258035008a00cc0f681f500a900ce0258033006a00e4022804703ea04bc07d8049073a010c02983948073012c01c81f500a206dc1cb4039874a06dc0258039076101561c781b90741012e01981af0486012c02a803500060e6c1c7839703720af41d04055837600d40258003071d012e023804b006a000c1ce4047871600d40014043808e0e5a01fc10d02a100d60d88035006606d40d8803f008600e40d78243057a019c1cd403980a200e201fc1b3036200cc1d3803f0749010e1c980430721000e011800280a7055413f80f9020e108a028c1ed03ea0e82025c2b107ee0ada001c003075501260f381f5073d011e097809300ca0142022c3ab00060e6a01ac0350761010e0ac81ed05a100fe0f682d302b20b4201cc1ef073500d601183a0803b052c0064005815609fc002801c806703b41d440318212046a017c229026a04cc1f5402b855a0eda013c02100460e2a012c025077a00841ca402580460fe200ec155004d006616f8018802b0424015400783ea001a008c2cd0252023414c809d03a1003600e800d0402034411381fd0182026c05d81c503c2069c0d181a9042e08bc0bb81d2801b00341138211002200540e9819706dd0056008822703fa003410a82110366010a008c227039a003410880310022068c0bb836e8023089c0e681fd001a08541088031040203040618015036a00440194015833606540e9401187ea035c05b400d844e08040fe80c1001a085c012816f03420044070823301be00ba008c201044e07f4060801d001a05bc10f802501a2012c01c400d844e0734100801d01a207f40608055017608bc0e9818302ee080411381fd018200740dc81cd0426015402b80d1017608bc10f801303a6060c00680db01b200440698203039607dc10c8187031e01b40388077007e059401a804902fe011c0228303064e0cfc00a823902720442022c23504560b8c172829f04b20a740ae812d0272011417f404786560cdc18d822b030a018201fc16500a60b5c145825704ee0a3c115807b00de011c022803f02ba0184096831c80df08dc174830100de0bea03dc237065a0bc4037833080ef034406080bb01a607dc03b805305ae0a2c12b822b066a0bf41928015008901de191833d03ae0cca038c0d1018202ec0698071017201dc11582f506420cec19c80cb00c209e4024809680ef0b84171828504f20184176821b063d01c6197831903ae0ca2036c06d00e208ac17082e5050a0964029830905f2027c06a830c80e30c4c18b830f062a0bac0b2823700df04e40a0406d86220c140eb830a80ab022400e405382fa088a01fc23702fa00fa025c0e5019d010e0c78162807f0a9414282228063067c0c1836e803b089c0e781fd038a023c00e8227039e04fc100821f019a00c201ac2f305ee075c177401d811e089c0e7813f03fa080400e81830326030c10a8213006900760478227039e04fc06080eb019a037405d81df003a082c1b7401d8342007201cc0bb0022036c0174035841208f2018c1e101ca031a016c133007e109a015c0ff05b209c40a1401d845a007410b402582e2031410b401d81d2078200bc0ab00ba016c03d81fe801301dc0044011819a02f2006c1910276030a004c117081e0034004400f882e04d4130400b83c6043a003c1ef03d20fca001c01f004601541d181bd01e2000c00380f701f204f4005800f0022009402e8059006e0ebc035811903d203ca005c0f90072012a003c00b000e007c011805507460d5c1d2810d02aa0ebc0f480ae8017008c00f800706ae01541d18155075e07a4078806f01e5001e00f802300aa0e8c00383a5020a044a003c01f004601541d180f1000e045404c8363026a041c07d825101fe010c146802d058602b2003c01f004601541d1803701ea0034003400381e2007c011805507460e34015800304fe0ebc0f480a701620d5c01b802d0016001c1b1804300d600740298425002d000e0158023003e02841d280f1037a041c00181a303420464016804306c604d41284003803e008c02a83a3071a0284001803500560e940788031076207bc036814b02aa02641d78115017e0d5c164807100fd01b607c812107ce0ea201ac01f00460292001c107003e008c02a83a3037a00d401c803702320d5c09e800301f2029c0644031803e008c1c68055074600c405a839100da018c131824500a6029605280a7004e03260aa83ae8057008c00f838d01420e9407880550746055c015810702da040414682910586091c0318391015a06e40b140ad82da055c0de81a302be04641d88037019202b410383af02aa03e4025c00f004900ae0ab8023003e02841d28055074603d413f80f7075e052c05381270096057c0cc83b1017e0b1c13882cb0202081c08680ad06ae00dc01540a18046007c05040f384ca03ca087c20f04d5041601b800d04f501be03780f383760e42078c01f004602541b140ef856209c402640af82a20ea2051c1ef055d015600f8023075201541d280a1836e0ec40f781bb0722019e057806680ab008c00f810900aa0ec40f7815080ab080c0848023003e03bc1d68347068a05ac090812301e603c40f980a3014207a41d983af011e020c0468055071903c608480f1056207641388165026d) (ReplayFast.packedGroup 5 0xae0008059010600ac034807c806700cc01a8372806700cc1bb803580220002019c15903da008c1688366805b102410782b50562090c16182a901fa00e4102400d801a0082015c08b0166021a00fc0730531006e015801f0069005e00d8005004d001e097814e800b00dc00282ab005a001a004c05507a9001601b82ab000a002401d8041002e00f4019404180760014155800903ea07a41f783f1007b0424032812f083d00ee15581b1000d00260048043077900e60ea81be806f024c15d40058036009c02f80050072001c01b802d836e00ec01683c4807707d403740378036009c01c805f000a00ec01b8016807707d40f4803707dd00e6155801b004d00de09780650486101c151401787a2079c1e54005806e05540028016806f055413f805b01560722019c35507a900860b983828033018c0f24001804e000402b84188003015c000803300420f2c0dc801903e201040034019804200ec1e5400f80ce0f4a004c1f503d20fa2000c00900e2015c00083bd07ae0f2c018803c8003015c03880010292051c11d81b90031000602b8009000201c400783bd07ae05a41e5400f801e03ec118842100a200da007c00f077500de1e6803700da03ba004c00900720da401c8009044900e60388009007200cc07d823100420f2c02980478372001a01cc071052e011c004c0010012000a00cc2db0795003e098804a800300cc02b840d00e2000402b802106ba0f2c09880530072042c00c8077001e03fc16c827102960ac400683dc8003015c000840c803304c408582928003015c000807100420d741ec83cb077a04c4024800f83720f6a000c05700420d741e583d900e2000403b81b9059a0f6c08380a9081100060388085082e003c00c826d0002096a00cc135012a006420b407780420f5a038c05703760f1401083968077025409982b900760952023c0ed079501060998095008e020c20b819d04de048415f8041078501be0f483ec80db041c1b04061803e0e9201ec1b507a900ee01e803b0101009e013806080cf04d420d403580460e42003c035000d0196134827306d5018e0f981e9071100d60fa8034800b001402d401b809e006a030c3b500af007c0194003803e000a02ac1ed07c50146097804b85620d24138814502050126204824304bd001e003837e808f023c1e3812103b60b12020c1db02c1006e00d8032807300841de403583da079c1f2402d83ce0f2200dc02107f6008401680470262024401a824f003600ec01e834c806b09bc14a8035081500b60168038806b010408f402d804200d40238091003e0f54031826904ce094c20383ff005a102a01ac1b30069))) (q (ReplayFast.packedGroup 3 0x541e68009073a038c1ef4015837600341188014803306d400183d707aa0f2c1b481bb00620032008c027000a006a006c2d500c20f12005c09503b9001e003802106860002003c0010022000400f800d01f600040468075001607dc00c81af00f200ac00e8353000e0df2015c35106e200fc1ba401d84fa06d4126400d83760032005c00b001b10141bc400b837200cc005801d001a04240da8386801b00340228280803b00740ac81ed056209c408181b5005d00360a5814d001900760ac81ed021200b416e801d0041002e1c28369036a0e0408481ef0146088415383ff005601ac00581c10042076c1bd81210785) (q (ReplayFast.packedGroup 2 0x10440aa805d0156004c0144003800606d40dd800d000e011c11881af0566090c20382c1083209741e7800b0799001e0dd800d0006001c0238297035e090c0dc800f0795000e0da80028013009401380110012007c00483430012001c0da804703760ac4138800d0006039c02640098032008c0dc81b50032) (ReplayFast.packedGroup 0 0x17003600040278009004e001400d80030002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9558 : (runProg 5 (evenMask 217) (s9558,get4 s9558 0) p9558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h105 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u71 := (R u70 (R u69 (R u65 Z221 65) 69) 70)
  have u77 := (R u70 (R u69 (R u65 Z225 65) 69) 70)
  have u101 := (R u70 (R u69 (R u65 Z227 65) 69) 70)
  have good : Claims4 f s9558 := ⟨⟨⟨⟨⟨Z160,(R (R Z2997 u114 114) u121 121),Z160,Z160⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z3632,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5309,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2364 48),(R (R Z7152 u71 71) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z3156 u117 117) u121 121),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u9 Z1264 9),Z3733,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u112 Z2473 112),(R (R Z7442 u77 77) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u9 Z637 9),Z3318,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1452 96),Z3821,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2073 112),(R (R Z6306 u77 77) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7694 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z941,Z3496,Z941,Z941⟩,⟨(R u96 Z1608 96),Z3882,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u75 Z2235 75),(R (R (R Z7071 u71 71) u77 77) u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z2891 u119 119),(R Z7720 u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z3025 u51 51),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u70 Z1137 70),Z3644,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1821,Z5361,Z1821,Z1821⟩,⟨(R u48 Z2403 48),(R Z7171 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u55 Z3222 55),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1330 u10 10),Z3760,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u70 Z1969 70),Z5680,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u112 Z2481 112),(R (R (R Z7461 u77 77) u101 101) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3337,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1530 32),Z3849,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u9 Z2102 9),(R (R Z6324 u77 77) u105 105),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2674,(R Z7702 u89 89),Z2674,Z2674⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z3505,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1652 96),Z5072,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7121 u71 71) u89 89) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u49 Z2902 49),(R Z7751 u105 105),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u69 Z283 69) 70),Z3080,(R u70 (R u69 Z283 69) 70),(R u70 (R u69 Z283 69) 70)⟩,⟨(R u21 Z1160 21),Z3651,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1834,Z5402,Z1834,Z1834⟩,⟨(R u112 Z2429 112),(R (R Z7416 u77 77) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3260,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R Z1385 u11 11),Z3767,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7472 u77 77) u105 105),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3385,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1556 96),Z3861,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u74 Z2177 74),(R Z6738 u71 71),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7709 u89 89) u101 101),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z1005,Z3521,Z1005,Z1005⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5137,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2287 112),(R (R Z7129 u71 71) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u49 Z2910 49),(R Z7820 u105 105),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3105,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z3668,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1869,Z5525,Z1869,Z1869⟩,⟨(R u112 Z2434 112),(R (R (R Z7436 u77 77) u89 89) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R u48 (R u32 Z3284 32) 48),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1418 32),Z3774,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2038 48),Z5849,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7688 u89 89),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3465,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1600 96),Z3874,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2203,(R Z6829 u89 89),Z2203,Z2203⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z7715 u89 89) u105 105),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z1037,Z3575,Z1037,Z1037⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5206,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2349 48),(R (R Z7138 u71 71) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z2962⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z2999,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,Z3633,Z1095,Z1095⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5312,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2376 112),(R (R Z7155 u71 71) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3179,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u9 Z1273 9),Z3756,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z1929,Z5575,Z1929,Z1929⟩,⟨(R u112 Z2474 112),(R (R Z7446 u77 77) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z724,Z3322,Z724,Z724⟩,⟨(R u96 Z1457 96),Z3823,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u9 Z2093 9),(R (R Z6308 u77 77) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7697 u89 89) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3498,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1642 32),Z3883,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2236 u105 105),(R (R (R Z7075 u71 71) u77 77) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u49 Z2895 49),(R Z7721 u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u115 Z3030 115),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1139,Z3645,Z1139,Z1139⟩,⟨Z1822,Z5390,Z1822,Z1822⟩,⟨(R u48 Z2406 48),(R (R Z7400 u77 77) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3234,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u74 Z1353 74),Z3762,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z1977,Z5685,Z1977,Z1977⟩,⟨(R u112 Z2483 112),(R (R Z7468 u77 77) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3339,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1535 32),Z3852,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2136,(R (R Z6506 u89 89) u105 105),Z2136,Z2136⟩,⟨Z2734,(R (R (R Z7705 u89 89) u101 101) u105 105),Z2734,Z2734⟩⟩,⟨⟨Z989,Z3506,Z989,Z989⟩,⟨(R u96 Z1653 96),Z5087,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2269 112),(R (R Z7125 u71 71) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u49 Z2904 49),(R Z7770 u101 101),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3081,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z3661,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1848,Z5407,Z1848,Z1848⟩,⟨(R u112 Z2430 112),(R Z7421 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z3262 u119 119),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u75 Z1403 75),Z3769,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u55 Z1993 55),Z5826,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7473 u77 77) u105 105),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3388,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1572,Z3866,Z1572,Z1572⟩,⟨(R u74 Z2180 74),(R (R Z6741 u71 71) u105 105),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7710 u89 89) u101 101),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z1018,Z3524,Z1018,Z1018⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5170,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2313,(R (R Z7130 u71 71) u105 105),Z2313,Z2313⟩,⟨(R u49 Z2911 49),(R Z7830 u105 105),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3147,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z3713,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5564,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2437 112),(R (R (R Z7437 u77 77) u89 89) u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u9 Z630 9),(R u112 (R u96 Z3300 96) 112),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1420 32),Z3793,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2058 112),Z5852,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z7689 u89 89) u101 101),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3488,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1601 96),Z3875,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2212 u11 11),(R Z6830 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2840,(R (R Z7716 u89 89) u105 105),Z2840,Z2840⟩⟩,⟨⟨Z1040,Z3579,Z1040,Z1040⟩,⟨Z1765,Z5291,Z1765,Z1765⟩,⟨(R u48 Z2359 48),(R Z7139 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R Z2970 u50 50)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3020 u51 51),Z187,Z187⟩,⟨(R u21 Z1102 21),Z3639,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5333,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2385 112),(R (R Z7156 u71 71) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3182,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1307,Z3758,Z1307,Z1307⟩,⟨Z1930,Z5576,Z1930,Z1930⟩,⟨(R u112 Z2476 112),(R (R Z7454 u77 77) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z749 u11 11),Z3326,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1458 96),Z3824,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u9 Z2096 9),(R (R Z6321 u77 77) u105 105),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u115 Z2659 115),(R (R Z7698 u89 89) u105 105),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3500,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z3885,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2243 48),(R (R Z7119 u71 71) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u49 Z2898 49),(R Z7730 u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u69 Z277 69) 70),(R u115 Z3045 115),(R u70 (R u69 Z277 69) 70),(R u70 (R u69 Z277 69) 70)⟩,⟨(R u70 Z1140 70),Z3647,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1828,Z5395,Z1828,Z1828⟩,⟨(R u48 Z2410 48),(R (R Z7404 u77 77) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3249,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1360,Z3763,Z1360,Z1360⟩,⟨Z1984,Z5686,Z1984,Z1984⟩,⟨(R u112 Z2487 112),(R (R Z7469 u77 77) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3357,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1546 96),Z3854,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2144,(R (R Z6508 u89 89) u105 105),Z2144,Z2144⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7706 u89 89) u101 101),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z993,Z3517,Z993,Z993⟩,⟨(R u96 Z1658 96),Z5108,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2273 112),(R (R Z7126 u71 71) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u49 Z2907 49),(R Z7779 u105 105),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨Z320,Z3092,Z320,Z320⟩,⟨(R u55 (R u21 Z1164 21) 55),Z3663,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1857,Z5414,Z1857,Z1857⟩,⟨(R u112 Z2431 112),(R (R Z7434 u77 77) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z565,(R u48 (R u32 Z3274 32) 48),Z565,Z565⟩,⟨(R u75 Z1406 75),Z3771,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u55 Z1996 55),Z5827,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z7515 u89 89) u105 105),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3390,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1578 32),Z3868,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u74 Z2182 74),(R Z6742 u71 71),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u55 Z2795 55),(R (R Z7712 u89 89) u105 105),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z1019,Z3569,Z1019,Z1019⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5177,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2318,(R Z7131 u71 71),Z2318,Z2318⟩,⟨(R u49 Z2913 49),(R Z7832 u105 105),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨Z353,(R (R Z3152 u117 117) u121 121),Z353,Z353⟩,⟨(R u96 Z1245 96),Z3716,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5565,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2471 48),(R (R Z7438 u77 77) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u9 Z631 9),(R u112 (R u96 Z3309 96) 112),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1440 96),Z3794,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2067 112),Z5862,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2628,(R (R Z7690 u89 89) u105 105),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3491,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z3880,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2214 u11 11),(R (R Z6832 u89 89) u105 105),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u55 Z2841 55),(R (R Z7717 u89 89) u105 105),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z3613,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5302,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2360 48),(R (R (R Z7145 u71 71) u101 101) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R (R Z2993 u114 114) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z3023 u51 51),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1134,Z3642,Z1134,Z1134⟩,⟨Z1818,Z5338,Z1818,Z1818⟩,⟨Z2401,(R Z7161 u71 71),Z2401,Z2401⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3189,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1316,Z3759,Z1316,Z1316⟩,⟨(R u70 Z1963 70),Z5586,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u112 Z2478 112),(R Z7459 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3328,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z3843,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u9 Z2099 9),(R (R Z6323 u77 77) u105 105),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2673,(R Z7699 u89 89),Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3501,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z3886,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z7120 u71 71) u89 89) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u49 Z2901 49),(R Z7732 u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u69 Z282 69) 70),Z3054,(R u70 (R u69 Z282 69) 70),(R u70 (R u69 Z282 69) 70)⟩,⟨Z1148,Z3649,Z1148,Z1148⟩,⟨Z1830,Z5396,Z1830,Z1830⟩,⟨(R u112 Z2428 112),(R (R Z7412 u77 77) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3250,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1375,Z3765,Z1375,Z1375⟩,⟨(R u55 Z1989 55),Z5692,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z7471 u77 77) u105 105),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨Z883,Z3384,Z883,Z883⟩,⟨(R u96 Z1547 96),Z3855,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2159 u10 10),(R Z6574 u105 105),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7707 u89 89) u101 101),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z999,Z3519,Z999,Z999⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5113,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2274 112),(R (R Z7127 u71 71) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u49 Z2908 49),(R (R Z7800 u101 101) u105 105),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3103,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z3665,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1860,Z5417,Z1860,Z1860⟩,⟨(R u112 Z2433 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R u48 (R u32 Z3280 32) 48),(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R Z1408 u89 89),Z3773,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2032 48),Z5837,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z7581 u89 89) u105 105),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z920,Z3460,Z920,Z920⟩,⟨(R u96 Z1599 96),Z3873,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2189,(R (R Z6786 u77 77) u105 105),Z2189,Z2189⟩,⟨(R u55 Z2807 55),(R (R Z7713 u89 89) u105 105),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z1025,Z3572,Z1025,Z1025⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5192,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R (R Z2343 u77 77) u101 101) u105 105),(R Z7135 u71 71),(R (R (R Z2343 u77 77) u101 101) u105 105),(R (R (R Z2343 u77 77) u101 101) u105 105)⟩,Z2946⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z3153 u117 117) u121 121),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u9 Z1257 9),Z3719,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5570,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2472 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z634,(R u112 (R u96 Z3310 96) 112),Z634,Z634⟩,⟨(R u96 Z1444 96),Z3820,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2070 112),Z5871,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7691 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z936,Z3495,Z936,Z936⟩,⟨(R u96 Z1605 96),Z3881,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u75 Z2234 75),(R Z6833 u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z2879,(R Z7718 u89 89),Z2879,Z2879⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z3616,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5308,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2361 48),(R (R Z7146 u71 71) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R (R Z2996 u114 114) u121 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9558 ok9558)

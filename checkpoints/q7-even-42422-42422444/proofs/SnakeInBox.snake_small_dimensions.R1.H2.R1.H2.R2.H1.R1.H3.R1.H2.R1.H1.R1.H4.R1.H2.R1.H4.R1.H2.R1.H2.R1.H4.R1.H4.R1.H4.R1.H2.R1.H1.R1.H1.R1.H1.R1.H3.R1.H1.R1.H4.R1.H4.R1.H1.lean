import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s38362 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3539273) (lf 9076491721079005593622) (lf 1138823)) (node (lf 1062952877965025444) (lf 8043699236229295472668) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114947084) (lf 1080963974449463350) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 1157562554328760358) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842263877932630150) (lf 5829873768000938803216) (lf 9224416956638909235226) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 8043618172535514284062) (lf 65424767508519) (lf 65424767508519)) (node (lf 133605361361107) (lf 8855401038958056620110) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279994892218925104) (lf 107756703088652) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 49481915809819) (lf 6420169582758764707864) (lf 9002920942854914785348) (lf 49481915809819)) (node (lf 12685058221) (lf 8855401018067335692328) (lf 12685058221) (lf 12685058221)) (node (lf 9076770979996205891734) (lf 141301337702412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440393817) (lf 1062964968028782604) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3557138469) (lf 9372026936926361485336) (lf 3557138469) (lf 3557138469)) (node (lf 47284235075655) (lf 7600959373956556062766) (lf 47284235075655) (lf 47284235075655)) (node (lf 8389369933) (lf 1098966829831716886) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 1107967979624251412) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1630343) (lf 3473761) (lf 8560172038198548529174) (lf 1630343)) (node (lf 104465350049934) (lf 963856090486456348) (lf 104465350049934) (lf 104465350049934)) (node (lf 44535523106831) (lf 8855392020763685584954) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835915977) (lf 1157554859894734918) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161207443) (lf 8043492064049366286352) (lf 8560172045895129923620) (lf 14161207443)) (node (lf 12282290327) (lf 8043735266125826129950) (lf 12282290327) (lf 12282290327)) (node (lf 64327135158293) (lf 9372026969911710318676) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056435) (lf 1062931982679457804) (lf 2056435) (lf 2056435))) (node (node (lf 8043618172539877081226) (lf 7822131139562495524888) (lf 9076743949046417866822) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 9371729710346070769708) (lf 12819325103) (lf 12819325103)) (node (lf 14564384921) (lf 1157515273717448718) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 1098956382188765198) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 127005875314855) (lf 711654511353249820) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 7896161322331974303790) (lf 57729796874311) (lf 57729796874311)) (node (lf 6376054815) (lf 909815645750247450) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 909817289648668692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 109962438312070) (lf 3539321) (lf 7231862351899992031258) (lf 109962438312070)) (node (lf 16174686381) (lf 8043537107742221467678) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 9371864833728054919240) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727060930637) (lf 1157562557281550418) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47282624118807) (lf 7822203192758487072784) (lf 9076743930354720194596) (lf 47282624118807)) (node (lf 12416639129) (lf 7600842277067709333544) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 9372063014101892137072) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 945846087204503564) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 9371873825534146887724) (lf 1564861) (lf 1564861)) (node (lf 67626072694859) (lf 88520752545812) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052310303654106) (lf 6125057700878335901710) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 101716168335525) (lf 8855211860285916020764) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638077641) (lf 9372062977818008420398) (lf 15638077641) (lf 15638077641)) (node (lf 761945) (lf 1157516374705487908) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 891820483057057812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43432789811215) (lf 878304192522305566) (lf 7305793443383040573466) (lf 43432789811215)) (node (lf 133053390700690) (lf 6862999530218191224862) (lf 133053390700690) (lf 133053390700690)) (node (lf 14027448521) (lf 8043708269816829296716) (lf 14027448521) (lf 14027448521)) (node (lf 131957301805228) (lf 675618010907656204) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7896026205551422750854) (lf 9371864802941729341456) (lf 8560181054193896308774) (lf 7896026205551422750854)) (node (lf 138001394393243) (lf 7600959370658021179432) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748119) (lf 88520752545804) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775440055) (lf 909834881834975244) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7010483411371519295630) (lf 9371864807339775852568) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1614019) (lf 810743598760230958) (lf 1614019) (lf 1614019)) (node (lf 138003407855819) (lf 141302814277652) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 7748524301755060109326) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 475180) (lf 7896026204447548293148) (lf 475180) (lf 475180)) (node (lf 129206509461643) (lf 9371846809433940754486) (lf 129206509461643) (lf 129206509461643)) (node (lf 1777873) (lf 1157560355171254308) (lf 1777873) (lf 1777873)) (node (lf 3522871) (lf 1062960569982205972) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 7305649325995941199894) (lf 1597579)) (node (lf 385063) (lf 7822347314543632957468) (lf 385063) (lf 385063)) (node (lf 121509793849541) (lf 8043681238323460374586) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 1157536168062566468) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 6862891436130552741904) (lf 9224480007033692536858) (lf 1187857)) (node (lf 11437260579666835849238) (lf 9371783745845017919518) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8929206034056162730178) (lf 8855419053356566134862) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011597586640) (lf 127550328307724) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 120407060603019) (lf 7895909108658213191704) (lf 8707809066472044118084) (lf 120407060603019)) (node (lf 1564735) (lf 9371927866530652176424) (lf 1564735) (lf 1564735)) (node (lf 5973401685) (lf 134151224066060) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077785) (lf 1108013059601661964) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11544101029) (lf 6420178592157042720796) (lf 11544101029) (lf 11544101029)) (node (lf 5772001351) (lf 900815591307804718) (lf 5772001351) (lf 5772001351)) (node (lf 14832853197) (lf 738675003700289562) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 882790193923571732) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 9224254824853300346902) (lf 11208417415)) (node (lf 7583703087) (lf 981870488995971100) (lf 7583703087) (lf 7583703087)) (node (lf 5302214671) (lf 963872583160873018) (lf 5302214671) (lf 5302214671)) (node (lf 132506789159081) (lf 945866983227408458) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1946361877) (lf 7379454313390888255504) (lf 7453376408669798318116) (lf 1946361877)) (node (lf 135801968320663) (lf 8855419026968287068190) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 9371927891819419615318) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 747682203089190924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51129237069845) (lf 711652312329994264) (lf 9076861042636729712710) (lf 51129237069845)) (node (lf 12819292319) (lf 7527109346167288709164) (lf 12819292319) (lf 12819292319)) (node (lf 16711885001) (lf 1157532865903755278) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 6124994650483552600078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 819750800968704134) (lf 6862945485923151052828) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 9371900848231422787630) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070935) (lf 1157540563290570778) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 1098968476816801812) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624369291) (lf 3441021) (lf 8560027925209495666714) (lf 13624369291)) (node (lf 12550856885) (lf 6862963501421172195358) (lf 12550856885) (lf 12550856885)) (node (lf 1712209) (lf 9371873840927309676616) (lf 1712209) (lf 1712209)) (node (lf 68177238007884) (lf 1126027460996972648) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 100615985504407) (lf 9371729694952907980816) (lf 9224416962136467374116) (lf 100615985504407)) (node (lf 16711622837) (lf 9150368779262130241576) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 88521021857818) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 1107975676205760524) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 7379517368183718068248) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 963864886579478572) (lf 2105535) (lf 2105535)) (node (lf 104576584825608357357895706) (lf 141297579147284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1130536563082215610) (lf 7748371179367729233934) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 128104984289447) (lf 7527055294175667142684) (lf 128104984289447) (lf 128104984289447)) (node (lf 49483258363979) (lf 9371864822732938641460) (lf 49483258363979) (lf 49483258363979)) (node (lf 729121) (lf 891802894830452772) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 1062957271447273492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42884040736783) (lf 981897981551394894) (lf 9224254827052323602458) (lf 42884040736783)) (node (lf 64325524299797) (lf 7379517371482252951582) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948557) (lf 9371900864724097204300) (lf 16174948557) (lf 16174948557)) (node (lf 8523472943) (lf 882783596853706764) (lf 8523472943) (lf 8523472943))) (node (node (lf 10330573028833030774806) (lf 9371873810140984098832) (lf 8707809049979369701414) (lf 10330573028833030774806)) (node (lf 16845856923) (lf 9371846801737359360040) (lf 16845856923) (lf 16845856923)) (node (lf 135804653068499) (lf 90162369667084) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310323415) (lf 1107993268392067084) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8191210140627843072142) (lf 7896161310237346398232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 7896026214343152943150) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675210) (lf 137449758998548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243728991) (lf 9224263827654508593166) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3020201997) (lf 9371765730346996776988) (lf 3020201997) (lf 3020201997)) (node (lf 8634004080183119200394) (lf 8855364996966898057270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1712289) (lf 882796795087323174) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 1044950569250865172) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 303117) (lf 3490133) (lf 8707601875600417259542) (lf 303117)) (node (lf 4228243471) (lf 927827293467426844) (lf 4228243471) (lf 4228243471)) (node (lf 130306960629957) (lf 8855355991966666555450) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500509225) (lf 1157552660737228868) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 8855139796094808195088) (lf 7748380198661611896868) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 8043699237328807100446) (lf 12416639143) (lf 12416639143)) (node (lf 8929206034056095482002) (lf 1080977168588996686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 137447140917260) (lf 16577896691) (lf 16577896691))) (node (node (lf 120407194820747) (lf 9371648634557661675544) (lf 9224480030123436720196) (lf 120407194820747)) (node (lf 8523341883) (lf 9372062974519473537064) (lf 8523341883) (lf 8523341883)) (node (lf 8120901717) (lf 137449758998540) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 675618010907705358) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 7379409283991684235292) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 9371864819434403758126) (lf 127007083520135) (lf 127007083520135)) (node (lf 14832738461) (lf 747686059164614682) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 1044919782924828692) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13490266247) (lf 3482023) (lf 8560199059796312801302) (lf 13490266247)) (node (lf 7583703081) (lf 9372062967922403770396) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 981886981670387770) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080992019110232232) (lf 1157559258209747018) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3557007381) (lf 6862963493724590800912) (lf 9002902910864219226148) (lf 3557007381)) (node (lf 8120639543) (lf 1080950780309930014) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 9372062999808240975958) (lf 134704738771141) (lf 134704738771141)) (node (lf 68177774944308) (lf 1044919782924828684) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 85837127663781805736280084) (lf 8855193843688383250456) (lf 9003074072938827055186) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 9371783753541599313964) (lf 17114325151) (lf 17114325151)) (node (lf 51133398278219) (lf 945844441963970574) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277555056730) (lf 7748308128972945932302) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1035927981531652230) (lf 7895963154052764991516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399367) (lf 9371909855430677545006) (lf 14027399367) (lf 14027399367)) (node (lf 14967038159) (lf 1098966830100152346) (lf 14967038159) (lf 14967038159)) (node (lf 3424537) (lf 891803990382395412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5167521805) (lf 3359103) (lf 9224110711864247484442) (lf 5167521805)) (node (lf 16308986037) (lf 9371720695450234617886) (lf 16308986037) (lf 16308986037)) (node (lf 5436465169) (lf 9371909869724328706120) (lf 5436465169) (lf 5436465169)) (node (lf 132507057873101) (lf 1157560360003092588) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985488007) (lf 7896044212248988041232) (lf 9224480012531250675748) (lf 100615985488007)) (node (lf 1531963) (lf 7822239234749645635624) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 141303082745889) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277219209270) (lf 909818389160312844) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 86441664234464075638292494) (lf 8855256894083166552088) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105533) (lf 9150666019036560490540) (lf 2105533) (lf 2105533)) (node (lf 138003542139083) (lf 141298384551956) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 9224110705267177717774) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 128104984289445) (lf 8043564128240474112028) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416455883) (lf 9371927873127721943092) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 945846090358997028) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 909835981346619412) (lf 3457321) (lf 3457321)))) (node (node (node (lf 96217938927759) (lf 136352529088632) (lf 8707755000186771390490) (lf 96217938927759)) (node (lf 12416622757) (lf 8855256897381701435422) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 9150666036628746534988) (lf 16174948497) (lf 16174948497)) (node (lf 8456355886) (lf 1044913185854963724) (lf 8456355886) (lf 8456355886))) (node (node (lf 972878685320454294) (lf 963849493416689680) (lf 7748524331441874059332) (lf 972878685320454294)) (node (lf 8389107771) (lf 8855364989270316662824) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164759) (lf 141298384551948) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968363734) (lf 1044943972181000204) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270361) (lf 9371900836136794882072) (lf 270361) (lf 270361)) (node (lf 46184589230149) (lf 7379535394676855488558) (lf 46184589230149) (lf 46184589230149)) (node (lf 9224362949183415074970) (lf 1157516373765963798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800671) (lf 693636807732150292) (lf 8523800671) (lf 8523800671))) (node (node (lf 90673421238059478307602444) (lf 8043618171436002656284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162635) (lf 7896161326730020814902) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892547) (lf 1157536166049300518) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 1099008059235991572) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 565285) (lf 3539291) (lf 9076545764274534137878) (lf 565285)) (node (lf 104465417232550) (lf 8855392004271011168284) (lf 104465417232550) (lf 104465417232550)) (node (lf 1062970472298815684) (lf 8855364999165921312826) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 65977744687144) (lf 1157562556342026308) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 14026940559) (lf 6862900443329807499280) (lf 9224119724561060380708) (lf 14026940559)) (node (lf 135802102669479) (lf 8043708244528061857822) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045651) (lf 9150548947436481200212) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846348531) (lf 891795194289242124) (lf 16846348531) (lf 16846348531))) (node (node (lf 8043492070650799079562) (lf 6862900447727854010392) (lf 9002920943954426413126) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 7600842279266732589100) (lf 4228243487) (lf 4228243487)) (node (lf 8120901657) (lf 1157507577135939598) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 891790796242714638) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3624255527) (lf 7895918118056491204636) (lf 3624255527) (lf 3624255527)) (node (lf 8486466154191170060422) (lf 8855364992568851546158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523604059) (lf 1157532866709061658) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 1125984577425457172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490266265) (lf 3424633) (lf 8560235088593331830806) (lf 13490266265)) (node (lf 11879702673) (lf 6862945487022662680606) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 1116994970491748410) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906726091) (lf 1157552661676752978) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 774698309066784784) (lf 9076707901557701165092) (lf 30238650343447)) (node (lf 8120639529) (lf 6715398561528040243240) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269854716114) (lf 1117012562677792858) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136355885498580) (lf 747687700647411724) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 120957017759898) (lf 8855211858086892765208) (lf 120957017759898) (lf 120957017759898)) (node (lf 466993) (lf 9150503889449974857772) (lf 466993) (lf 466993)) (node (lf 52232909905947) (lf 1157559254183215118) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791643) (lf 7305604285601620901902) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10920724719606218145828) (lf 6862963500321660567580) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399365) (lf 9150666020136072118318) (lf 14027399365) (lf 14027399365)) (node (lf 14966972575) (lf 1125988427864424474) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 1062940778772611092) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5167620109) (lf 3506559) (lf 7748380193164053757978) (lf 5167620109)) (node (lf 102266796671122) (lf 8043564129339985739806) (lf 102266796671122) (lf 102266796671122)) (node (lf 7583965257) (lf 9372026963314640552008) (lf 7583965257) (lf 7583965257)) (node (lf 131957302051020) (lf 1157562559563251828) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 7895918115861830975622) (lf 8855337954478412857360) (lf 8560172046994641551398) (lf 7895918115861830975622)) (node (lf 8254873627) (lf 9371765736944066543656) (lf 8254873627) (lf 8254873627)) (node (lf 65426780905495) (lf 88520215609356) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672231) (lf 1098969576328445964) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 87421577519247) (lf 8855274908481676066840) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 9372062976718496792620) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 141300532297748) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366077) (lf 7305793436785970806798) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959808045) (lf 6862999529118679597084) (lf 3959808045) (lf 3959808045)) (node (lf 120410282221707) (lf 8043618185729653817398) (lf 120410282221707) (lf 120410282221707)) (node (lf 1810649) (lf 1157554857613033508) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 1098987168514752532) (lf 3506477) (lf 3506477)))) (node (node (node (lf 113811198697611) (lf 6715299469142098378768) (lf 8707809043382299934746) (lf 113811198697611)) (node (lf 16443154597) (lf 7527109338470707314718) (lf 16443154597) (lf 16443154597)) (node (lf 6040485971) (lf 9372062994310682837068) (lf 6040485971) (lf 6040485971)) (node (lf 7584194609) (lf 82464848642060) (lf 7584194609) (lf 7584194609))) (node (node (lf 50031738724379) (lf 9372026932528314974224) (lf 9076689904751377694788) (lf 50031738724379)) (node (lf 8389107741) (lf 7896161319033439420456) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 141300532297740) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957162926262) (lf 1126008766681628684) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319065) (lf 8855419023669752184856) (lf 1319065) (lf 1319065)) (node (lf 116561655931074) (lf 8855274920576303972398) (lf 116561655931074) (lf 116561655931074)) (node (lf 8389369947) (lf 1044923634303172630) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889919) (lf 891795194289242132) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1062952877965025444) (lf 9371783744745506291740) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551710733) (lf 8855401025763917086774) (lf 59928551710733) (lf 59928551710733)) (node (lf 133056612319426) (lf 1157554857747251238) (lf 133056612319426) (lf 133056612319426)) (node (lf 3408201) (lf 7305604289999667413014) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 1204359) (lf 3391821) (lf 9224065673668950442006) (lf 1204359)) (node (lf 1433647) (lf 8855355975473992138780) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9372026953419035902006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 891820483057057825) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581174410) (lf 6198808649475800924176) (lf 9076861018447473901594) (lf 7600842271574581174410)) (node (lf 65424767508503) (lf 8855274911780210950174) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410819158163) (lf 9150548944137946316878) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507057856721) (lf 108856348934156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102815008792731) (lf 6715317487938654404632) (lf 9076707919149887209540) (lf 102815008792731)) (node (lf 12685058205) (lf 963862687556223016) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061472918) (lf 127554154201100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393785) (lf 1098993765584617484) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 28590255439909) (lf 1143997876692549656) (lf 28590255439909) (lf 28590255439909)) (node (lf 47284235075655) (lf 7896107279136445759534) (lf 47284235075655) (lf 47284235075655)) (node (lf 6241755165) (lf 1157560354231730198) (lf 6241755165) (lf 6241755165)) (node (lf 1153061709118423230) (lf 1125982378402168852) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 8707745990788493377558) (lf 10134610055)) (node (lf 1450033) (lf 9371909845535072895004) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 9371900854828492554298) (lf 5302214727) (lf 5302214727)) (node (lf 136904835915945) (lf 1157559257941311558) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1269907) (lf 8855148803294062952464) (lf 9002893903664964468772) (lf 1269907)) (node (lf 16577388711) (lf 8855392005370522796062) (lf 16577388711) (lf 16577388711)) (node (lf 64327135043605) (lf 1144030862041382996) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990867) (lf 1098960780235292684) (lf 1990867) (lf 1990867))) (node (node (lf 1286173) (lf 7895918115857467949080) (lf 9224317901636362715206) (lf 1286173)) (node (lf 12819325087) (lf 7527091331768779194412) (lf 12819325087) (lf 12819325087)) (node (lf 14564368585) (lf 747686058359308302) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 1107963581577723918) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 127004935774343) (lf 9371657643955939688476) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101460473106039095364) (lf 8855392014166615818286) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523604047) (lf 1157536165243994138) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 945846087204503572) (lf 3408145) (lf 3408145)))) (node (node (node (lf 109962438312080) (lf 3375485) (lf 7305649328194964455450) (lf 109962438312080)) (node (lf 11879653521) (lf 8855193846986918133790) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 8855365006862502707272) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727060930605) (lf 1157554862176436328) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421443301523) (lf 8043564121643404345360) (lf 9224317882944665042980) (lf 87421443301523)) (node (lf 16711622839) (lf 7822203205952626606120) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254355) (lf 1144046255204171888) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827109511255) (lf 1044925280483049484) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044242358287) (lf 8855220865286147522584) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 7896161321232462676012) (lf 1564857) (lf 1564857)) (node (lf 50033349713947) (lf 82472029306900) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052310303654074) (lf 7231862345302922264590) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 11342766245) (lf 774704906136551452) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 1144009971320455214) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 761937) (lf 882795691481792545) (lf 761937) (lf 761937)) (node (lf 3408159) (lf 909834881834975252) (lf 3408159) (lf 3408159)))) (node (node (node (lf 43433863553039) (lf 878297596391964716) (lf 7453367395972985421850) (lf 43433863553039)) (node (lf 1482805) (lf 7896017198347805163550) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 8855365009061525962828) (lf 16174948559) (lf 16174948559)) (node (lf 8523751503) (lf 693632409685573644) (lf 8523751503) (lf 8523751503))) (node (node (lf 1253401) (lf 7822347307946563190800) (lf 7748542329347709157414) (lf 1253401)) (node (lf 12819325083) (lf 7896107275837910876200) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415303) (lf 141297310679052) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775308983) (lf 945863679390810124) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191075032088930599054) (lf 7896134288639582126104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 9371756733043346669614) (lf 1630403) (lf 1630403)) (node (lf 120410684874907) (lf 141303082745876) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 8560181040999756775438) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 475182) (lf 8043600157037493141532) (lf 475182) (lf 475182)) (node (lf 129207314768011) (lf 9371864823832450269238) (lf 129207314768011) (lf 129207314768011)) (node (lf 2105561) (lf 1125990077601628196) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 1098989367538040852) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 7453223278585886048278) (lf 1597587)) (node (lf 516143) (lf 7896134290838605381660) (lf 516143) (lf 516143)) (node (lf 130305886871749) (lf 8855337977568157040698) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642313) (lf 945863679390810145) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854093) (lf 7600761199080276983824) (lf 7231871364596804927524) (lf 26939175854093)) (node (lf 11437512784544570728486) (lf 8043681222930297585694) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8043744303020015894674) (lf 981897976786665550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597390000) (lf 129749619998732) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 9076743947946906239044) (lf 120409073885339)) (node (lf 4228341815) (lf 9150666016837537234984) (lf 4228341815) (lf 4228341815)) (node (lf 8120901719) (lf 141303619682316) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 1126027458379579404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12080971941) (lf 6641539521041959993372) (lf 12080971941) (lf 12080971941)) (node (lf 118211393167559) (lf 9371846805035894243374) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853149) (lf 738678859909857306) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 891797393312530452) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 7453376400973216923670) (lf 13355901063)) (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 5302181903) (lf 9371909862027747311674) (lf 5302181903) (lf 5302181903)) (node (lf 136904835670185) (lf 1157540566511796298) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 7600815242275805528080) (lf 7748524313849688014884) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 9150566932148176764958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 9150666042126304673878) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528305913909) (lf 882790193923571724) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537051025421) (lf 9371657641756916432920) (lf 9224480031222948347974) (lf 33537051025421)) (node (lf 17114325175) (lf 7600896322462261133356) (lf 17114325175) (lf 17114325175)) (node (lf 14564270233) (lf 1157533965415399438) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 7231799294908138962958) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1035927981531660455) (lf 7379454319987958022172) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 8855401021365870575662) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070927) (lf 1157552657918656538) (lf 14967070927) (lf 14967070927)) (node (lf 3522833) (lf 1107975676205760532) (lf 3522833) (lf 3522833)))) (node (node (node (lf 111061010333835) (lf 3473789) (lf 8707601877799440515098) (lf 111061010333835)) (node (lf 12282405011) (lf 7527046288075924013086) (lf 12282405011) (lf 12282405011)) (node (lf 5436465229) (lf 954873080487510088) (lf 5436465229) (lf 5436465229)) (node (lf 68177238007852) (lf 1157562558757945448) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 118208171548823) (lf 819734305340571664) (lf 9076861023945032040484) (lf 118208171548823)) (node (lf 12416524441) (lf 783718702461075496) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 141300398063649) (lf 65427317907539) (lf 65427317907539)) (node (lf 69277286588502) (lf 1125990074983677964) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 52228882915343) (lf 7600878297068635340824) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 8855419034664868462636) (lf 1548473) (lf 1548473)) (node (lf 121510733439179) (lf 90162369667092) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372076526007534436538) (lf 8560027918612425900046) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12416524455) (lf 7600842270470639566876) (lf 12416524455) (lf 12416524455)) (node (lf 5235114059) (lf 8855364995867386429492) (lf 5235114059) (lf 5235114059)) (node (lf 1056849) (lf 1157533966891794468) (lf 1056849) (lf 1056849)) (node (lf 3522847) (lf 1098986069003108372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 87420906365067) (lf 1080983770423492698) (lf 7453376403172240179226) (lf 87420906365067)) (node (lf 64324987297813) (lf 7600878300367170224158) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 8855401037858544992332) (lf 14027432081) (lf 14027432081)) (node (lf 8456634446) (lf 891790796242665484) (lf 8456634446) (lf 8456634446))) (node (node (lf 10330573028833030774804) (lf 8855391997673941401616) (lf 9076743931454231822374) (lf 10330573028833030774804)) (node (lf 1126004373065261210) (lf 9371864816135868874792) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631447) (lf 90170758299660) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310323383) (lf 1126007667169984524) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1318945) (lf 8855392002071987912728) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 8855256906177794457646) (lf 46734412161093) (lf 46734412161093)) (node (lf 8191345281055680184474) (lf 141304022384660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243728959) (lf 9076707889463073259534) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 7315234853) (lf 7379535384781250838556) (lf 7315234853) (lf 7315234853)) (node (lf 8634058123378647646346) (lf 9150512902146787754038) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9445732885817342951584) (lf 1157532867514368038) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 1062964968028782612) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 565261) (lf 3539285) (lf 9224110709665224228886) (lf 565261)) (node (lf 97318524477583) (lf 9371873816738053865500) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 918836586887086138) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 65978214719560) (lf 1157554859760517188) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 10035389090458612408334) (lf 9371648630159615164432) (lf 8560036937906308562980) (lf 10035389090458612408334)) (node (lf 12416639127) (lf 8855355976573503766558) (lf 12416639127) (lf 12416639127)) (node (lf 1744981) (lf 9372026966613175435342) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 738672804676943884) (lf 16846332147) (lf 16846332147))) (node (node (lf 120409073901723) (lf 6198817661073102192664) (lf 7748542346939895201862) (lf 120409073901723)) (node (lf 4228309039) (lf 1144006672785571880) (lf 4228309039) (lf 4228309039)) (node (lf 5973385241) (lf 141304022384652) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 738668406630416398) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29689901285415) (lf 7526983236581629083676) (lf 29689901285415) (lf 29689901285415)) (node (lf 8486466157489772093634) (lf 7822347324439237607470) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826911) (lf 1157516374034399258) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 1062934181702746132) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11342651537) (lf 3506545) (lf 8707773012386257649686) (lf 11342651537)) (node (lf 7583703057) (lf 1144000075715805212) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 9371927876426256826426) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117020816129196200) (lf 1107996569813041226) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5704491029) (lf 7527046280379342618640) (lf 9076689887159191650340) (lf 5704491029)) (node (lf 3825639449) (lf 9372026940224896368670) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 1144031961553010774) (lf 134705007206597) (lf 134705007206597)) (node (lf 65978550091828) (lf 1062934181702746124) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 85837127663781805736280076) (lf 756688308603781144) (lf 9076861049233799479378) (lf 85837127663781805736280076)) (node (lf 516153) (lf 7600977387255553949740) (lf 516153) (lf 516153)) (node (lf 67626206978131) (lf 1157540562485264398) (lf 67626206978131) (lf 67626206978131)) (node (lf 69277555056698) (lf 9076473702282449567758) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1384489) (lf 8043537106642709839900) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 8855419035764380090414) (lf 14564270279) (lf 14564270279)) (node (lf 17114587351) (lf 1157559254988521498) (lf 17114587351) (lf 17114587351)) (node (lf 3473689) (lf 909818389160312852) (lf 3473689) (lf 3473689)))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 7231871359099246788634) (lf 24740957921293)) (node (lf 12550856851) (lf 6862972508620426952734) (lf 12550856851) (lf 12550856851)) (node (lf 5436448841) (lf 981894678251782216) (lf 5436448841) (lf 5436448841)) (node (lf 132507057873069) (lf 1126029660020228204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782210711) (lf 8043618164838932889616) (lf 7305793449980110340134) (lf 118209782210711)) (node (lf 8254890043) (lf 7896026211044618059816) (lf 8254890043) (lf 8254890043)) (node (lf 65426781003799) (lf 134151224172660) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 945847186716147724) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86441664369572614550798358) (lf 819738703387082776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 1080958476891324460) (lf 1515697) (lf 1515697)) (node (lf 121510733373595) (lf 107762944606228) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 7231871352502177021966) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416524453) (lf 8855220867485170778140) (lf 12416524453) (lf 12416524453)) (node (lf 129206509478091) (lf 1080962874937835572) (lf 129206509478091) (lf 129206509478091)) (node (lf 1827025) (lf 1157540563961659428) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 945864778902454292) (lf 3506473) (lf 3506473)))) (node (node (node (lf 113811198713999) (lf 139651063988348) (lf 9002902905366661087258) (lf 113811198713999)) (node (lf 16443187381) (lf 819742001921966110) (lf 16443187381) (lf 16443187381)) (node (lf 1728595) (lf 1080976069077368908) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1062927584632881164) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 981863891926204432) (lf 8560181070686570725444) (lf 1269787)) (node (lf 8389107765) (lf 9150512894450206359592) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 107762944606220) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363702) (lf 1062958370958917644) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270353) (lf 8855401009271242670104) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 7600896323561772761134) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956382669815962) (lf 1157533965952270358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800639) (lf 738672804676943892) (lf 8523800639) (lf 8523800639))) (node (node (lf 130304007577765) (lf 8855274910680699322396) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 8855392018564662329398) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990891) (lf 945847192018108454) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 6051225692985136201750) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1171591) (lf 3375457) (lf 7305793441184017317910) (lf 1171591)) (node (lf 96768768655502) (lf 9371900838335818137628) (lf 96768768655502) (lf 96768768655502)) (node (lf 1695823) (lf 927843786141843514) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 1157536168196784198) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 936845490254913678) (lf 7526983229984559317008) (lf 7305793448880598712356) (lf 936845490254913678)) (node (lf 12819292327) (lf 8855364983772758523934) (lf 12819292327) (lf 12819292327)) (node (lf 51132995624981) (lf 963886876812034132) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 909809593067159564) (lf 16577880275) (lf 16577880275))) (node (node (lf 8043618172539944263826) (lf 7379409281792660979736) (lf 9076707920249398837318) (lf 8043618172539944263826)) (node (lf 8523341871) (lf 8043564137036567134252) (lf 8523341871) (lf 8523341871)) (node (lf 14564384981) (lf 725164211931660302) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456473) (lf 909805195020632078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100617059377319) (lf 8043492070646436053020) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 9150512897748741242926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376087583) (lf 891797393312587802) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 747687700647411732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92369178460294) (lf 3449251) (lf 8707809041183276679190) (lf 92369178460294)) (node (lf 16174686383) (lf 7379454321087469649950) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 9372062984415078187066) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846250187) (lf 1157554860700041298) (lf 16846250187) (lf 16846250187))) (node (node (lf 47830836387863) (lf 9371720687753653223440) (lf 9224281854147646013476) (lf 47830836387863)) (node (lf 8120639513) (lf 6862972514117985091624) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070630109380) (lf 9372063002007264231514) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136355885498548) (lf 882795691481792524) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 990895282853224602) (lf 6715398552731947221016) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056825) (lf 9371864818334892130348) (lf 1056825) (lf 1056825)) (node (lf 67626341195851) (lf 1157560353694859278) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578791611) (lf 7453178238191565750286) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 10920940896786848227366) (lf 7527046286976412385308) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107668906181) (lf 1080959576402952238) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114587295) (lf 1157562553523453978) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 1098969576328445972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 8560036932408750424090) (lf 42334217805837)) (node (lf 133053390700724) (lf 8855220868584682405918) (lf 133053390700724) (lf 133053390700724)) (node (lf 5436416017) (lf 1117002667073142856) (lf 5436416017) (lf 5436416017)) (node (lf 131957302050988) (lf 1126035157578367094) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 7896026205551489900690) (lf 9371846788543219826704) (lf 8707745999584586399782) (lf 7896026205551489900690)) (node (lf 11585104751533025091610) (lf 8043618178033072422952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 103367511432038939215052822) (lf 141296773742604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672215) (lf 1107976775717404684) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122606218076303) (lf 7896107267041817853976) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105521) (lf 1144008871808827436) (lf 2105521) (lf 2105521)) (node (lf 122610245066907) (lf 141300800765972) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658419804) (lf 7453367389375915655182) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3892690988) (lf 8043591149838238384156) (lf 3892690988) (lf 3892690988)) (node (lf 129206375243915) (lf 8855274924974350483510) (lf 129206375243915) (lf 129206375243915)) (node (lf 1810641) (lf 1098968476816801825) (lf 1810641) (lf 1810641)) (node (lf 3391797) (lf 1107994367903711252) (lf 3391797) (lf 3391797)))) (node (node (node (lf 113810124955783) (lf 7600743184681767469072) (lf 9076743924857162055706) (lf 113810124955783)) (node (lf 1098981675520925860) (lf 7600896314765679738910) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6040502355) (lf 1144026463994871884) (lf 6040502355) (lf 6040502355)) (node (lf 7584161873) (lf 84664140333068) (lf 7584161873) (lf 7584161873))) (node (node (lf 50031738740763) (lf 9372062961325334003728) (lf 9224263857341322543172) (lf 50031738740763)) (node (lf 12685107381) (lf 8855392010868080934952) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 111061479538700) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 1044946171204288524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319057) (lf 981868289972715544) (lf 1319057) (lf 1319057)) (node (lf 116561924366530) (lf 9150422825756193669166) (lf 116561924366530) (lf 116561924366530)) (node (lf 6241869853) (lf 1157552657650221078) (lf 6241869853) (lf 6241869853)) (node (lf 140204578693311) (lf 909809593067159572) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 129754184655012) (lf 8043681221830785957916) (lf 129754184655012) (lf 129754184655012)) (node (lf 44535388872717) (lf 8855419040162426601526) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 1157559255793827878) (lf 16577798375) (lf 16577798375)) (node (lf 3424585) (lf 7748326147769501958166) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1597575) (lf 3457357) (lf 6125057705276382412822) (lf 1597575)) (node (lf 401455) (lf 918820094212669468) (lf 401455) (lf 401455)) (node (lf 114912724082885) (lf 9372062982216054931510) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 891820487016497220) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174406) (lf 6346382602065745772560) (lf 9076897047244492931098) (lf 7600842271574581174406)) (node (lf 65425170161703) (lf 9150422816960100646942) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605361377491) (lf 963883578277150798) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856689) (lf 111055640625164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120407060603027) (lf 6862891440528599253016) (lf 9224281871739832057924) (lf 120407060603027)) (node (lf 12684992669) (lf 9371909852132142661672) (lf 12684992669) (lf 12684992669)) (node (lf 9076798001593970114710) (lf 141302814277644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 1108000964973576204) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517413531813) (lf 6198817663272125448220) (lf 99517413531813) (lf 99517413531813)) (node (lf 5235081287) (lf 8855337970971087274030) (lf 5235081287) (lf 5235081287)) (node (lf 8389369885) (lf 1125988427595989014) (lf 8389369885) (lf 8389369885)) (node (lf 1153061708849987774) (lf 738675003700232212) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 9002893895968383074326) (lf 11208351879)) (node (lf 3288719401) (lf 8855419025868775440412) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 8043744288718243676218) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803273) (lf 1157560357452955718) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161240211) (lf 711647914283483152) (lf 9076680879959936892964) (lf 14161240211)) (node (lf 16577388695) (lf 8043744273325080887326) (lf 16577388695) (lf 16577388695)) (node (lf 102762974726248130400632852) (lf 8855419057754612645974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1125982378402168844) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 8043492068447412797464) (lf 8707908146763358076998) (lf 15944730714125)) (node (lf 17114325179) (lf 819749698503360556) (lf 17114325179) (lf 17114325179)) (node (lf 16711885013) (lf 1157516373229092878) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 5682272792713718054926) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100617059360903) (lf 6420223628153316507676) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593321030) (lf 9150539919346505515054) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 6375989279) (lf 945840589646340122) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 1044925280483049492) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10403045515) (lf 3391869) (lf 7453223280784909303834) (lf 10403045515)) (node (lf 16174686377) (lf 756691607138664478) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378695822) (lf 9150512912042392404040) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129722466349) (lf 1157559260223012968) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615582834835) (lf 8855220860888101011472) (lf 9003056033251550101540) (lf 100615582834835)) (node (lf 12416622761) (lf 7895990182247599030312) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587159) (lf 1144050653250683000) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511223) (lf 1062939679260966924) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870935) (lf 9371729699350954491928) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 8855401020266358947884) (lf 1564849) (lf 1564849)) (node (lf 67626072694811) (lf 141297310679060) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052310303523002) (lf 7305649321597894688782) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 128104447402149) (lf 9371720694350722990108) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 729169) (lf 882795695575695396) (lf 729169) (lf 729169)) (node (lf 3440927) (lf 945863679390810132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 43433863667727) (lf 1144021519950659638) (lf 7748515301152875118618) (lf 43433863667727)) (node (lf 64325255864341) (lf 8043591150937750011934) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027448465) (lf 927853681746493516) (lf 14027448465) (lf 14027448465)) (node (lf 8523751471) (lf 738668406630367244) (lf 8523751471) (lf 8523751471))) (node (node (lf 10330428900450345598996) (lf 8043708236831480463376) (lf 9224281855247157641254) (lf 10330428900450345598996)) (node (lf 16845889723) (lf 8855337967672552390696) (lf 16845889723) (lf 16845889723)) (node (lf 119311441649815) (lf 88521021014028) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 1044942872669356044) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140627843104918) (lf 8855364980474223640600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 7600878309163263246382) (lf 1663171) (lf 1663171)) (node (lf 138003407855771) (lf 141303619682324) (lf 138003407855771) (lf 138003407855771)) (node (lf 2089087) (lf 8707754993589701623822) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 8855256896282189807644) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 7822347328837284118582) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1777825) (lf 1157562554194542628) (lf 1777825) (lf 1777825)) (node (lf 3506491) (lf 1107996566926999572) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 106662426919046) (lf 3424597) (lf 7748371183765775745046) (lf 106662426919046)) (node (lf 385039) (lf 8043708243428550230044) (lf 385039) (lf 385039)) (node (lf 130306960629963) (lf 9371846811632964010042) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528037642281) (lf 945863682545041476) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361898509) (lf 7822122127965194256400) (lf 7305658340891777351716) (lf 44531361898509)) (node (lf 11437512784544570728470) (lf 8855337962174994251806) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8929188018558074372242) (lf 9371927887421373104206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011328954544) (lf 134148203380748) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 120407194820755) (lf 8855139800492854706200) (lf 9224317900536851087428) (lf 120407194820755)) (node (lf 4228341807) (lf 1080956277868068904) (lf 4228341807) (lf 4228341807)) (node (lf 5973401625) (lf 135250735710220) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943320) (lf 1108015258624950284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12081004709) (lf 6715326497336932417564) (lf 12081004709) (lf 12081004709)) (node (lf 127007486189767) (lf 8855355985369596788782) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832804045) (lf 738675009941438490) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 909811792090447892) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 8707754997987748134934) (lf 13356032135)) (node (lf 7583703085) (lf 1080949680798302236) (lf 7583703085) (lf 7583703085)) (node (lf 6375989263) (lf 8855419042361449857082) (lf 6375989263) (lf 6375989263)) (node (lf 1117024664621465800) (lf 1157552661139882058) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 46731190542357) (lf 7895963147455695224848) (lf 8560181053094384680996) (lf 46731190542357)) (node (lf 3825655849) (lf 981871588507598878) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785989) (lf 1080981566635507798) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 891797393312530444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237069837) (lf 6715371531134182948888) (lf 9076843030437243453514) (lf 51129237069837)) (node (lf 12819226783) (lf 8043618180232095678508) (lf 12819226783) (lf 12819226783)) (node (lf 16711884953) (lf 909815644944941070) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 7305586271203111387150) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1035923583082487942) (lf 7600815248872875294748) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 9150548926545760272430) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587355) (lf 1062938033081122842) (lf 17114587355) (lf 17114587355)) (node (lf 3375385) (lf 1125990074983677972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1946296333) (lf 3506557) (lf 9002749782979330211866) (lf 1946296333)) (node (lf 16308953269) (lf 8043555122140730982430) (lf 16308953269) (lf 16308953269)) (node (lf 5436465225) (lf 8043744296414825070664) (lf 5436465225) (lf 5436465225)) (node (lf 61579966644268) (lf 1157559260491448428) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 118207768879239) (lf 9371765723749927010320) (lf 9224434976534976888868) (lf 118207768879239)) (node (lf 16711622825) (lf 9371729708147047514152) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 141300800765985) (lf 52232641470487) (lf 52232641470487)) (node (lf 69277286588470) (lf 882796790993436684) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 52231030431771) (lf 7822239225953552613400) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 981879285088993324) (lf 1548465) (lf 1548465)) (node (lf 138003542139091) (lf 90170758299668) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 8707601871202370748430) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15637749927) (lf 7822203199355556839452) (lf 15637749927) (lf 15637749927)) (node (lf 6040420427) (lf 9371909858729212428340) (lf 6040420427) (lf 6040420427)) (node (lf 106390194915959185433296928) (lf 1157536165915082788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408169) (lf 1107993268392067092) (lf 3408169) (lf 3408169)))) (node (node (node (lf 96216999387275) (lf 131954482577520) (lf 7748524308352129875994) (lf 96216999387275)) (node (lf 11363716799950966136868) (lf 7822239229252087496734) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 8855419052257054507084) (lf 16174948553) (lf 16174948553)) (node (lf 8456634414) (lf 909805195020582924) (lf 8456634414) (lf 8456634414))) (node (node (lf 12416393367) (lf 954842294161932304) (lf 9224317884044176670758) (lf 12416393367)) (node (lf 4094124077) (lf 7822347321140702724136) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 141298250317836) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 909835981346619404) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 9150539907251877609496) (lf 270367) (lf 270367)) (node (lf 5704851525) (lf 9150404811357684154414) (lf 5704851525) (lf 5704851525)) (node (lf 9224371956933029675162) (lf 725164212468531222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833439) (lf 9002956941965119864846) (lf 8523833439) (lf 8523833439))) (node (node (lf 7315365933) (lf 7527109337371195686940) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478159274122) (lf 927841587118587958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925351) (lf 1157533967026012198) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 1108000964973576212) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 303125) (lf 3359063) (lf 7305658333195195957270) (lf 303125)) (node (lf 105015105872015) (lf 7896161312436369653788) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769924) (lf 7896134307331279798330) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 65978214719528) (lf 1157559257807093828) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 10035389090458612408332) (lf 6198817656675055681552) (lf 8707610890496253411364) (lf 10035389090458612408332)) (node (lf 16577405111) (lf 918821193724297246) (lf 16577405111) (lf 16577405111)) (node (lf 48933972369477) (lf 9372062995410194464846) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 747680004065902604) (lf 16443662547) (lf 16443662547))) (node (node (lf 120409073868939) (lf 6420178589958019465240) (lf 8560199086184591867974) (lf 120409073868939)) (node (lf 4228309023) (lf 6862972516317008347180) (lf 4228309023) (lf 4228309023)) (node (lf 8120901705) (lf 88520215658510) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 747675606019375118) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3087335463) (lf 7600770212876601507868) (lf 3087335463) (lf 3087335463)) (node (lf 7896134315035445444742) (lf 7896134300734210031662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376087639) (lf 882790193923629082) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 1098962979258581012) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13490135185) (lf 3539313) (lf 9076707893861119770646) (lf 13490135185)) (node (lf 11879702701) (lf 6420223629252828135454) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 1080966173472718906) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117024664621220008) (lf 1157560357721391178) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 46732801187861) (lf 7600833256674315042832) (lf 9224263839749136498724) (lf 46732801187861)) (node (lf 8120639541) (lf 1144001175227432990) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 1080983765658763354) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68177573347380) (lf 1098962979258581004) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 85837127663781805736230924) (lf 9371702677753190219800) (lf 9224480052113669275756) (lf 85837127663781805736230924)) (node (lf 516145) (lf 8043699245025388494892) (lf 516145) (lf 516145)) (node (lf 52232909905995) (lf 1157552657113350158) (lf 52232909905995) (lf 52232909905995)) (node (lf 68177976049722) (lf 6051225688587089690638) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 57727112241189) (lf 756690507627036700) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 981880384600621102) (lf 15638012103) (lf 15638012103)) (node (lf 14967038111) (lf 1107974029354909722) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 945847186716147732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 7305658335394219212826) (lf 42333143965709)) (node (lf 16308986039) (lf 7600842271570151194654) (lf 16308986039) (lf 16308986039)) (node (lf 7583965261) (lf 9371927884122838220872) (lf 7583965261) (lf 7583965261)) (node (lf 130307900154029) (lf 1157562559026380908) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 837748703850086416) (lf 7453367402570055188518) (lf 118209782145159)) (node (lf 4228341787) (lf 8855256902879259574312) (lf 4228341787) (lf 4228341787)) (node (lf 52232641372183) (lf 141303753916449) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775538391) (lf 1044926379994693644) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 86441664369572614550798350) (lf 9371765728147973521432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 9372026947921477763116) (lf 1515681) (lf 1515681)) (node (lf 138003542139035) (lf 141300398063636) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019261) (lf 7305658328797149446158) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15637749925) (lf 783712105391308828) (lf 15637749925) (lf 15637749925)) (node (lf 113813212455051) (lf 9372026952319524274228) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105567) (lf 1044925280483049505) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 1044943972181000212) (lf 3522857) (lf 3522857)))) (node (node (node (lf 96217938911371) (lf 5829855753602429288464) (lf 9076689881661633511450) (lf 96217938911371)) (node (lf 12685058213) (lf 9371765731446508404766) (lf 12685058213) (lf 12685058213)) (node (lf 49483795300435) (lf 9372026965513663807564) (lf 49483795300435) (lf 49483795300435)) (node (lf 7584194665) (lf 1098956382188716044) (lf 7584194665) (lf 7584194665))) (node (node (lf 32437673631771) (lf 9371927853336512643088) (lf 8707755023276515573828) (lf 32437673631771)) (node (lf 4094009373) (lf 927833890537193512) (lf 4094009373) (lf 4094009373)) (node (lf 122609976533143) (lf 141300398063628) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957968232630) (lf 1098987168514752524) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1319071) (lf 963853891463200792) (lf 1319071) (lf 1319071)) (node (lf 954875284611965122) (lf 7896044228741662457902) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241869909) (lf 909815645481811990) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 747680004065902612) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 130304812884133) (lf 9150422815860589019164) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 954863184882860086) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925315) (lf 1157540564095877158) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1237127) (lf 3408225) (lf 7453367393773962166294) (lf 1237127)) (node (lf 104465417232526) (lf 8043744272225569259548) (lf 104465417232526) (lf 104465417232526)) (node (lf 44535523139655) (lf 9371873833230728282170) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789404873) (lf 1157540566243360838) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403111059) (lf 7600770206279531741200) (lf 7453367401470543560740) (lf 10403111059)) (node (lf 12819292311) (lf 9371873817837565493278) (lf 12819292311) (lf 12819292311)) (node (lf 64327135158341) (lf 9371909876321398472788) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023667) (lf 945838390622994444) (lf 2023667) (lf 2023667))) (node (node (lf 8043618172539944263818) (lf 7526983234382605828120) (lf 9224281872839343685702) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 8855220876281263800364) (lf 8523341855) (lf 8523341855)) (node (lf 14564384969) (lf 1157509776159227918) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456441) (lf 945833992576466958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 96218610196615) (lf 8855148809891132719132) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 927837189072076846) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 891801247240732698) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 882795691481792532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109961364504710) (lf 3473785) (lf 9002956946363166375958) (lf 109961364504710)) (node (lf 11879686313) (lf 7600815249972386922526) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728646) (lf 8855355999663247949896) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 137454793089226) (lf 1157559258746617938) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 47832447000599) (lf 7527055287578597376016) (lf 8560235096289913225252) (lf 47832447000599)) (node (lf 12416639157) (lf 7379481348182792060968) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364932) (lf 1144034160576266330) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706416484532) (lf 891802890870751244) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 990895282853224602) (lf 7600842268271616311320) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056817) (lf 8855364991469339918380) (lf 1056817) (lf 1056817)) (node (lf 52232909840411) (lf 1125988427059118094) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578660539) (lf 7748326143371455447054) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10920940896786848227364) (lf 7895981168451274506268) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14564270277) (lf 9372026949020989390894) (lf 14564270277) (lf 14564270277)) (node (lf 778333) (lf 747687700647411745) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 1107976775717404692) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1171471) (lf 878288799225069596) (lf 9076545766473557393434) (lf 1171471)) (node (lf 133053122248850) (lf 783713204902936606) (lf 133053122248850) (lf 133053122248850)) (node (lf 7583965201) (lf 9372062992111659581512) (lf 7583965201) (lf 7583965201)) (node (lf 1080994218401956012) (lf 1157562559697469558) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7896026202252887867526) (lf 7600977371862391160848) (lf 9076680881059448520742) (lf 7896026202252887867526)) (node (lf 12685107355) (lf 837761897989619752) (lf 12685107355) (lf 12685107355)) (node (lf 119311441748167) (lf 10804690956) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 1125991174495322124) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122606218043535) (lf 8855337958876459368472) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105505) (lf 7600869301964008489006) (lf 2105505) (lf 2105505)) (node (lf 138003676356811) (lf 115459526115348) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658419772) (lf 8560172033800502018062) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3892690988) (lf 6863008536317934354460) (lf 3892690988) (lf 3892690988)) (node (lf 129207314800843) (lf 837769594571014198) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105565) (lf 1098968477689872420) (lf 2105565) (lf 2105565)) (node (lf 3359031) (lf 1126008766681628692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 6420178585566483398790) (lf 7822104113566684741648) (lf 8707908122574102265882) (lf 6420178585566483398790)) (node (lf 1499191) (lf 7822257243650597011486) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 7896161339924160348238) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584161841) (lf 90162369560588) (lf 7584161841) (lf 7584161841))) (node (node (lf 31887850700827) (lf 1143993478646038544) (lf 7748542345840383574084) (lf 31887850700827)) (node (lf 12685107373) (lf 954855488301465640) (lf 12685107373) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 141300800765964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 1107996566926999564) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 9371927857734559154200) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 837765196524503086) (lf 1630279) (lf 1630279)) (node (lf 8389369941) (lf 1062938032812687382) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118619870) (lf 945838390622994452) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 129754989985965) (lf 8855337961075482624028) (lf 129754989985965) (lf 129754989985965)) (node (lf 59928551661581) (lf 981884782647132214) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 1157560355305472038) (lf 15638257863) (lf 15638257863)) (node (lf 3457353) (lf 8559982887014198624278) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1204363) (lf 3490125) (lf 7231862349700968775702) (lf 1204363)) (node (lf 3154436111) (lf 9371864809538799108124) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323595) (lf 1144014369366966326) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108013067185733798) (lf 1157533969039278148) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7600842271574514024582) (lf 6420169578360718196752) (lf 9224470999834437779482) (lf 7600842271574514024582)) (node (lf 65424633159703) (lf 837756400431480862) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953375891) (lf 9371909873022863589454) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057660081) (lf 115454224007180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102814874558603) (lf 7600761203478323494936) (lf 8560235113882099269700) (lf 102814874558603)) (node (lf 851282596235411612) (lf 981877086065737768) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1777753) (lf 141303082745868) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 1099005860212703244) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 98967590600869) (lf 6346391615862070296604) (lf 98967590600869) (lf 98967590600869)) (node (lf 5771952199) (lf 9150485876150976970798) (lf 5771952199) (lf 5771952199)) (node (lf 14832853205) (lf 1157562553255018518) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 747682203089190932) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 9076680872263355498518) (lf 13355835527)) (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 6375989323) (lf 8855401027962940342330) (lf 6375989323) (lf 6375989323)) (node (lf 136905372803241) (lf 1157562556476244038) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1728659) (lf 6420223621556246741008) (lf 9224254832549881741348) (lf 1728659)) (node (lf 135802505322663) (lf 9371909846634584522782) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 981902374833176662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 738675003700232204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537051025429) (lf 8855148807692109463576) (lf 9003074066341757288518) (lf 33537051025429)) (node (lf 12819292335) (lf 9371765739143089799212) (lf 12819292335) (lf 12819292335)) (node (lf 14564368537) (lf 882794047180668942) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 6051207674188580175886) (lf 2056315) (lf 2056315))) (node (node (lf 127005875364007) (lf 6715371533333206204444) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593321028) (lf 954858786836348974) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8523603999) (lf 945844442769276954) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 1062939679260966932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624270987) (lf 3416479) (lf 7748371185964799000602) (lf 13624270987)) (node (lf 16174686353) (lf 6420241643651337650206) (lf 16174686353) (lf 16174686353)) (node (lf 999912930287337614) (lf 927851482723237960) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68726792233005) (lf 1157560359734657128) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879251) (lf 783705508321542160) (lf 9076843009546522525732) (lf 118207768879251)) (node (lf 12416622745) (lf 8855220874082240544808) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 10805583884) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440148023) (lf 1098968476816801804) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915351) (lf 7896017195049270280216) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 9150548925446248644652) (lf 1564833) (lf 1564833)) (node (lf 67626072629275) (lf 88521021014036) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052309766652090) (lf 7453223274187839537166) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11879653543) (lf 6715398554930970476572) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 8043618184630142189620) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056857) (lf 891802890870751265) (lf 1056857) (lf 1056857)) (node (lf 3473695) (lf 1044942872669356052) (lf 3473695) (lf 3473695)))) (node (node (node (lf 42884040622095) (lf 981891933633462330) (lf 8560172040397571784730) (lf 42884040622095)) (node (lf 33538661720085) (lf 6863008537417445982238) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 9371873843126332932172) (lf 14027432137) (lf 14027432137)) (node (lf 7583948847) (lf 747675606019325964) (lf 7583948847) (lf 7583948847))) (node (node (lf 84628054252200188107210772) (lf 927820696397660176) (lf 8560235097389424853030) (lf 84628054252200188107210772)) (node (lf 138001528610971) (lf 900812292772921384) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631495) (lf 141297579147276) (lf 122609976631495) (lf 122609976631495)) (node (lf 135805995245751) (lf 1062957271447273484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140627843104910) (lf 9371873814539030609944) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 138003407790235) (lf 141303753916436) (lf 138003407790235) (lf 138003407790235)) (node (lf 8523833463) (lf 9076689875064563744782) (lf 8523833463) (lf 8523833463))) (node (node (lf 7315267629) (lf 819740902410338332) (lf 7315267629) (lf 7315267629)) (node (lf 8043708269824413548682) (lf 7896134305132256542774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105553) (lf 882796790993436705) (lf 2105553) (lf 2105553)) (node (lf 3522875) (lf 1126010965704917012) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 172045) (lf 3473749) (lf 8560027923010472411158) (lf 172045)) (node (lf 3154436111) (lf 8855364982673246896156) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323589) (lf 8043699252721969889338) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129453998121) (lf 1157540566109143108) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389081661512728588) (lf 8043483056850111528976) (lf 7453232293481722200100) (lf 10035389081661512728588)) (node (lf 93696104730989123407757334) (lf 7600977379558972555294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206032956583854226) (lf 9150666037728258162766) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445818463007429755056) (lf 135247849226252) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102815008776331) (lf 9150287705672744402968) (lf 9003074065242245660740) (lf 102815008776331)) (node (lf 4228341791) (lf 9372026945722454507560) (lf 4228341791) (lf 4228341791)) (node (lf 5973385289) (lf 141303753916428) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943288) (lf 1126035154961088524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1368103) (lf 6862900449926877265948) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 918829989817319470) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832803997) (lf 1157515274522755098) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 945840589646282772) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13490069639) (lf 3457393) (lf 9076689879462610255894) (lf 13490069639)) (node (lf 3288670225) (lf 9372026939125384740892) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 9150566947541339553850) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621465768) (lf 1157554860163170378) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 46732801155093) (lf 6420241635954756255760) (lf 8707755005684329529380) (lf 46732801155093)) (node (lf 3825655833) (lf 9371927861033094037534) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 9372026971011221946454) (lf 134704470319301) (lf 134704470319301)) (node (lf 68177774944340) (lf 909811792090447884) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 33537050976269) (lf 7895963151853741735960) (lf 9076843034835289964626) (lf 33537050976269)) (node (lf 17114325167) (lf 837764097012875308) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 1157536164438687758) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 7453160223793056235534) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1035927981128999046) (lf 7822176177757792567324) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512069) (lf 963865986091106350) (lf 13490512069) (lf 13490512069)) (node (lf 14967070879) (lf 1157554856941944858) (lf 14967070879) (lf 14967070879)) (node (lf 3408153) (lf 882796790993436692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 3020038157) (lf 3539325) (lf 9076536759274302636058) (lf 3020038157)) (node (lf 12550840467) (lf 774706005648179230) (lf 12550840467) (lf 12550840467)) (node (lf 7583965263) (lf 963880279742267464) (lf 7583965263) (lf 7583965263)) (node (lf 68177036410924) (lf 1108015261510713452) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 118209782161559) (lf 7527109330774125920272) (lf 9076897052742051069988) (lf 118209782161559)) (node (lf 16711622809) (lf 7379517376979811090472) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 141302814277665) (lf 65426781003847) (lf 65426781003847)) (node (lf 65978684325942) (lf 891803990382395404) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 86440483642843358226989070) (lf 7896026202248525037592) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548449) (lf 9371927868729675431980) (lf 1548449) (lf 1548449)) (node (lf 121510733439131) (lf 91270269943828) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 9076536752677232869390) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11879653541) (lf 7895990175650529263644) (lf 11879653541) (lf 11879653541)) (node (lf 6040436811) (lf 8855419039062914973748) (lf 6040436811) (lf 6040436811)) (node (lf 1827037) (lf 945846087204503585) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 1126007667169984532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113809185431691) (lf 1144046259834699888) (lf 8560181047596826542106) (lf 113809185431691)) (node (lf 93091568025198314593222676) (lf 8043600158137004769310) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 981896877275037772) (lf 14027399313) (lf 14027399313)) (node (lf 7516831790) (lf 945833992576417804) (lf 7516831790) (lf 7516831790))) (node (node (lf 14563877015) (lf 9371900831738748370960) (lf 7453376426261984362564) (lf 14563877015)) (node (lf 4094124061) (lf 7896134297435675148328) (lf 4094124061) (lf 4094124061)) (node (lf 118211661586583) (lf 91270269943820) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 945864778902454284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270365) (lf 954846692208443416) (lf 270365) (lf 270365)) (node (lf 5704884293) (lf 9371765740242601426990) (lf 5704884293) (lf 5704884293)) (node (lf 9224371956933029609626) (lf 1157509776696098838) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523833407) (lf 9224317870850037137422) (lf 8523833407) (lf 8523833407))) (node (node (lf 7315234829) (lf 7896044218846057807900) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 9371873831031705026614) (lf 1679437) (lf 1679437)) (node (lf 1990887) (lf 909818394999078950) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 1126015363751493652) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 565269) (lf 3424599) (lf 7748380190965030502422) (lf 565269)) (node (lf 855780697969049742) (lf 8043735265026314502172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062970472298815690) (lf 8043708259921224646714) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 61579698176040) (lf 1157560357318737988) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 11879456911) (lf 6346391609265000529936) (lf 9076545771971115532324) (lf 11879456911)) (node (lf 101717107859607) (lf 7822347315643144585246) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 1144027563506499662) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007283) (lf 882787994900283404) (lf 2007283) (lf 2007283))) (node (node (lf 6862900449933387776138) (lf 6641539518842936737816) (lf 8707773038774536716358) (lf 6862900449933387776138)) (node (lf 8523341879) (lf 7527055302971760164908) (lf 8523341879) (lf 8523341879)) (node (lf 5973286937) (lf 725162012908371982) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554793) (lf 882783596853755918) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3624206375) (lf 7822131141761518780444) (lf 3624206375) (lf 3624206375)) (node (lf 8486430125394151096454) (lf 8043708253324154880046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376087631) (lf 882790198017556506) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 1107970178647539732) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490266257) (lf 3408249) (lf 9224281846451064619030) (lf 13490266257)) (node (lf 11879702697) (lf 6715371534432717832222) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 1157562556744679498) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 8043555114444149587984) (lf 7748542328248197529636) (lf 1237015)) (node (lf 3825541145) (lf 8855211866882985787432) (lf 3825541145) (lf 3825541145)) (node (lf 990910679573217476) (lf 9372026973210245202010) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641074869) (lf 1107970178647539724) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 103364831715482) (lf 7895981166252251250712) (lf 103364831715482) (lf 103364831715482)) (node (lf 499761) (lf 8855355984270085161004) (lf 499761) (lf 499761)) (node (lf 67626341195859) (lf 1157554856136638478) (lf 67626341195859) (lf 67626341195859)) (node (lf 69277487677498) (lf 6125012664882062114830) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 57727649128487) (lf 9371702679952213475356) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 9371927869829187059758) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587343) (lf 1157560354500165658) (lf 17114587343) (lf 17114587343)) (node (lf 3522841) (lf 1044926379994693652) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 7453232287984164061210) (lf 42334217707533)) (node (lf 16308986003) (lf 7822203200455068467230) (lf 16308986003) (lf 16308986003)) (node (lf 5436448785) (lf 1080973870054113352) (lf 5436448785) (lf 5436448785)) (node (lf 132507057627309) (lf 1157560360539963508) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6715326495144419672198) (lf 9371783738148436525072) (lf 7748515307749944885286) (lf 6715326495144419672198)) (node (lf 8254906427) (lf 819747499480105000) (lf 8254906427) (lf 8254906427)) (node (lf 65427317907479) (lf 78067540279308) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775538359) (lf 1062940778772611084) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 86441664369572614550765582) (lf 8043618169236979400728) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 1116987273910353964) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 108862456250388) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727329366109) (lf 7748380186566983991310) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8560118009301034123428) (lf 9371729701549977747484) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129207314784459) (lf 1144013269855338548) (lf 129207314784459) (lf 129207314784459)) (node (lf 1826977) (lf 1157552658589745188) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 1062958370958917652) (lf 3391789) (lf 3391789)))) (node (node (node (lf 113810124955787) (lf 6420151563962208682000) (lf 9224263834251578359834) (lf 113810124955787)) (node (lf 16443220149) (lf 7379535385880762466334) (lf 16443220149) (lf 16443220149)) (node (lf 5772050515) (lf 1117004866096398412) (lf 5772050515) (lf 5772050515)) (node (lf 7584194641) (lf 1125977980355592204) (lf 7584194641) (lf 7584194641))) (node (node (lf 50029859676187) (lf 1080943083728535568) (lf 9002902928456405270596) (lf 50029859676187)) (node (lf 8389107757) (lf 9371873823335123632168) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068439) (lf 108862456250380) (lf 135804653068439) (lf 135804653068439)) (node (lf 9150697582724241866934) (lf 1107994367903711244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319069) (lf 9371909843336049639448) (lf 1319069) (lf 1319069)) (node (lf 112163609419970) (lf 8043618181331607306286) (lf 112163609419970) (lf 112163609419970)) (node (lf 6241869901) (lf 1157540563022135318) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889951) (lf 882787994900283412) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 103365905588388) (lf 837755300919853084) (lf 103365905588388) (lf 103365905588388)) (node (lf 59929625469003) (lf 9371900852629469298742) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990851) (lf 1157552658723962918) (lf 1990851) (lf 1990851)) (node (lf 3375433) (lf 7231817313704694988822) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1368199) (lf 3440993) (lf 7748515298953851863062) (lf 1368199)) (node (lf 855780697969049742) (lf 8855401011470265925660) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465227) (lf 8043735281518988918842) (lf 5436465227) (lf 5436465227)) (node (lf 132506789404841) (lf 1157552660871446598) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1237139) (lf 7895918111459421437968) (lf 7748515306650433257508) (lf 1237139)) (node (lf 16577454263) (lf 7896161313535881281566) (lf 16577454263) (lf 16577454263)) (node (lf 46734814781461) (lf 1080980467123880020) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1044917583901540364) (lf 16846315731) (lf 16846315731))) (node (node (lf 8043618171440365453450) (lf 7600770210677578252312) (lf 8707809067571555745862) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 783720901484331052) (lf 12819325111) (lf 12819325111)) (node (lf 16711885015) (lf 738678859104550926) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 1044913185855012878) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005338443943) (lf 9150296715071022415900) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 9371873826633658515502) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604055) (lf 1157533966220705818) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 891802890870751252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438246534) (lf 3506553) (lf 6125057707475405668378) (lf 109962438246534)) (node (lf 11879686289) (lf 7895963155152276619294) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 918844283468480584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 1157560358258262098) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 7600842263873569800208) (lf 8707809048879858073636) (lf 47832447049751)) (node (lf 12416639145) (lf 7527055300772736909352) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716100) (lf 1117024657305698416) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136355885252788) (lf 909817289648668684) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 120958896832669) (lf 7822203197156533583896) (lf 120958896832669) (lf 120958896832669)) (node (lf 96718788214909369626001440) (lf 927836089560449068) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626341195803) (lf 1157562552718147598) (lf 67626341195803) (lf 67626341195803)) (node (lf 138004481663163) (lf 9076491716680959082510) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 97318121824421) (lf 8043555121041219354652) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012101) (lf 1116988373421981742) (lf 15638012101) (lf 15638012101)) (node (lf 778329) (lf 747687706754334756) (lf 778329) (lf 778329)) (node (lf 3522845) (lf 1125991174495322132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 25840603766799) (lf 981891931620196380) (lf 9224119719063502241818) (lf 25840603766799)) (node (lf 133053390684306) (lf 9371729702649489375262) (lf 133053390684306) (lf 133053390684306)) (node (lf 14027448525) (lf 1144024264971616328) (lf 14027448525) (lf 14027448525)) (node (lf 130307833036972) (lf 78066667864076) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7896026205551489900678) (lf 8043699229632225706000) (lf 7748524314949199642662) (lf 7896026205551489900678)) (node (lf 16845873339) (lf 9371783751342576058408) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415315) (lf 17247141900) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440087) (lf 891820483057057804) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 122608365592719) (lf 900803496679899160) (lf 122608365592719) (lf 122608365592719)) (node (lf 9445588753034933305504) (lf 7822230230848925761582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003676356763) (lf 141301337702420) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 7453376396575170412558) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 376876) (lf 7822239228152575868956) (lf 376876) (lf 376876)) (node (lf 120410416439435) (lf 900819989354315830) (lf 120410416439435) (lf 120410416439435)) (node (lf 1810593) (lf 1157559255659610148) (lf 1810593) (lf 1810593)) (node (lf 3424567) (lf 945866977925742612) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7600770206283894702214) (lf 7895891089861657165840) (lf 9003056027753991962650) (lf 7600770206283894702214)) (node (lf 31339772698647) (lf 7896044219945569435678) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211795902611) (lf 8855392031758801862734) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695729) (lf 91262015406092) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 49481915793435) (lf 5829873772398985314328) (lf 8560199085085080240196) (lf 49481915793435)) (node (lf 12685107357) (lf 9371900844932887904296) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571222) (lf 115459526115340) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 1044950569250865164) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3020234789) (lf 1080947481775046680) (lf 3020234789) (lf 3020234789)) (node (lf 47834058006599) (lf 9371783754641110941742) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820701) (lf 1157554856673509398) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118619838) (lf 1098960780235292692) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 129754989961380) (lf 9371846795140289593372) (lf 129754989961380) (lf 129754989961380)) (node (lf 100344827939109294114947140) (lf 9371927874227233570870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 1125991177113255974) (lf 15638257831) (lf 15638257831)) (node (lf 3490121) (lf 9002704744784033169430) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p38362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301c2f185dd0d4a1a9c8c7525b85f2161438a8763106e49664238844a4af48c43ca865b03ca1a8c053826124ab0b440f0524f86e60f0a91fd23f0f221e546018793180a183456c92310d46029c927825ca4a7017410e524f8f2a474c32d523f8f221e546018793180a182c5f09231247e196c32c924f06e648de3c88c070f2630145fb86a7246d493e3c8879518061e4c602860d15b20d5c1a8924f24a3061413d47b78f3e1eda927c7910f2630146038bc50d5238f42f185dd096a38545fb849f1ac948fe3c8879518061e4c602860b17c2183456c8609246221942f385e30cb648fc1e1869724931e4c1ad83570bf21aec3029247830a075a91fc795246219643c88c030f2630143058be106e61a5c35c523980620032918c7930be618dc91c923f0d7218e43c88c050f2a300c2f385dd0baa0d6c1a881f72462198420a9205095e2f842b4860b17fe49167258e2d0a8238e291cc5ed0f221e4c2f986f30c6e18e46028c0710ca178c2ee83510692491492386a50d4e2fdc25c80a704c20bac92592491c8e48e4022800d0046009c3688d7b09b2387a924c791180e1e4c60292470d4e2fdc92286390f2a300c2f3860d0c162b649248be0a49b359c37f8d60a49718e42f687950f26179c317862d249306149028660a48f45a491b52458be61e443c98c05180e2f1435d86a9246d490e07c92418e5a36ea91fc35706a20d2413d825d04b648f605182eaa4631e443c98c05180e1e542f385dd06b60d440fb865b0cc217b42f986390c5a10541b986b917ee1a9c918523b9a0e07a46ec52398f221e5460185e70baa0d6c1a4821d08862dbc3338beea46f35940078d0aa46b178c1ae8357003a03c2919c5dd06ba0d4409f52319a161e441ad83511bbe07dc0f48b26a45f1a8417480a304c148b61048df8a457108c71351698d2e45a2914c0450241489e1748116a44b0d6c1a4802d004e085a911c4ef07354886052921f808a003290ec1e503bd486e3c885b70bd548662c581090279043e191810f02cd485e313872485db485c17882ed1385485e4dc82f713ed48563c6850b0b2a17321cdc3630735484e1a485d502cd48460bb813aa41f17343ba8851103548361818177020a04ea245c48b0ad5482e03180611229482634985f8823b08d40fe411b823a001c08d51f586c211842d5920323ea17ac1e8852306f533d66798cf506bd481e2ea85d706bd48161b9858d08291a3e3ca868ea407161c2c4837aa403247c02f893ca3ff1fac19f51fd8cea19ba8fdc25f0d461a5c25c51f9817e252a8fac46123ea17aa245c48b091a1a7c2b751f786c20de28fac3ab087d1be631e85f88deb1bd42f786f8a3e71a6437851f18f3e209a8f7c799107147b62e687b9108e20728f5cad906362ae28f4c1770b2204f28f3c8471015208e3ce88230b99201e17b85810c8e07c420187d9104a201a428c85310a147961e8856aa3c7430c2a190baa3c3211c3ed51df8c6e197a8eec2e50536476e3508260a3b318ac39251d78c6e19728eacced19d60d7a8e9c23d060206140fb51d18c76104a6f1cde31bca0d7a8e7c6990bf147362ff85f8a3970c0411e835ea39318dc2fc51c78f3a1fc26a8cd4f1aa20d7a8e2c02d0019470e30285f8a3830c84175416182ea0c8c0b051bf86c217e28dec4d1070d133626684c50b991f8e42987e2a377029c7d1439386c60e4a8dcc78b0b0a0cfc09a87eb236f211c3dc51b5867e20bc41887eea3671e2c3c7864aa3630d841d68392a35f1a742fc481590a620528d6c20703bd46ae3ca8791192e199464851a9a2aa2e3a086c5dd0baa0d741a4810d0ada02840b251a78f2a1e445e18bbd0c822e428d2c5dd0baa029c051856ca3470d6c1a48218a3431bfc6d9519f840e078a8cec41b079d466e00e803ea33310941e751978f2a1e4c8cac62d073a0e128c9c6930d7146461b3839d073e385c00d848306f1455e2678388a28f1e448ab91470d421d028c7c4b917ed45ee24e8478a28f451c2ee85d522f615ac1b29157231b1a842fc517f8f2a45fa8a3d1570f2217bc8a3518b824a03fa5f4c6690cca2fa28c4c4c108f5461e00e800ca30b1ab423c5183875a18b28c0c20903bd45fe2058658a2fb083c0cc517ba2ae45e63c8869f228f451c3a15177836a065a8bac4231c4945ce8b886588907120c006517187de0f328b7c60d1c5945b63648bc0a2d71b1c64a51698f2609e435d516788460f3a8aac79522b245528b1c02700192c2e3ca87930f222c4458586651591455e3c885f30c6e18ec8a3874522ae17742ea856b0a5e063c1a4835b043217d42f985ed22c608241e7818f0f2a1e441ab8349083610a42118d371c42009c8b0839b1ca213bc6bf82ab050e2dac3318b6ea2c7455c297818f06920d6c10c83cd0412458a8b2c0a70019458e8ac81dea2c31e4c3c884ed0de1457e13e915d814e09828adc5e70baa028401584ef073603842218077001945663ca86450c8e2eea8abc5dd0baa15ac2f98e2f0412077c0f281eb1b9a029c130818904fa06cc0c95155963e190458e51538f2a1e445d98bb722a3198c1e7514f850e065a8a6c09f2297008c0065149803600328a3c2d1227145163c98b5d17361aa45ce514383de0fe459a51418de20a9427e513f8bea17cc2778490a27b19143238cb4a277108c1c451398412078a89bc2490d75) (ReplayFast.packedGroup 6 0x1f5e3eb88470f454a7e0b880eb012a4a763d8883b0f4920463ce88108fc31e7c3f047dd90a61f7294dc35d06ae178c078529982de03dc2cd91eda3da04ca94bc7950f22179c2ee835d06b60d4420a83d9008e01241ea8cb7013604f49098c9311f228bc559806101ee347294ac83f252720943da529184521a02947d28925160e7c946c2091bed4a2e1048deca51308246f55287808e3012942ce1f084638b2941c2a90de54a0617c813488971e543c884550896324a91fc6a9247d49fe31680310c5d31e63ca87930d7217cc32d4ae98f2a1e44574860b18f12ba63ca879115d2316293ec7950f2618b42f6865aa4f717340aa9279a4e6206a93bc5cd24eb1ec441d881e8f371e6c3d3527390a61f02938c0eb24e204d28f0c27d0da1377e0e1818a89f31e4c3c884f90de131067108e3b099e39425c8c7950f222e446208cc298f318445874c759c2e0fcc71a4ae98c1a2ba2634c7930f2233143638cb2988319145ad4bc98f2a0d6c1a881f70cc12e463ca87910c82191c5aa4b3b9c62150472c4aeb877e0dda503c7950f2617fc0e6862e842308445c887950f2231d463d835106b6080459d8643247525863cf87aa91c349543a147cd8f26178c2ee86bb0d7e1a5425b421182fa1e4c3c88c7918f61e5463a85dd06ba0d44108860b0c1a3104575803711c231a40b987cd030a2f24179813f140e0ad401c89610a3202ac075826f23c21eba3e6c7910f2631e43ca8c750422182c620860d15d600dc4708b9118f617741ae83510f9931a63c8879318f21e5463a82110c1631043068aeb006e23845c88c7b0bba0d741a886a9179206143e6cb3b241a1f32108d27304211f3609f8a0684231f346ef87910f2631e463d87950bc6177431a82110d4e31a41df84be8423377c3ca87930f2231e457582b90c6a492c0be82108f9b377c925879102fa1e4c63c87950d4a49cc5758635057208463c88c7b06a217741ae813f140e0be42c2816f24ea23843ca879118ea11741188c7b0f0e0d6c1a481bd0f9a1f3c3cb8799108a1e943f6876301260cfc02e8211043e469a93ac7950f2231d4118879318f21e1c01a81bd12c21f4428c879b107a1c52939c1d51bbd492e3ca87930bfe07143174ddf9a0a003c6b04b918f2a0d6c1a886611722319e8b481f697231e54330835b06a2377c0fb87910f2631e463d86a718d249cc3ca86610c7e31d43c3835b069205f40c28aeb0cb20ae4118860d0c6e492c6678e4b0ea206f43e787990fda20b419f86810416113c22e8b9118ce2384039821c9bbf49cc3ca86610f221e4c63c8c751bbe061457586590c1a17b43178e44a4e71e443c98c7918f62f2493986a91bbe062c0e1879106b60d2410c8dfb04122e426efcd0b0022377a939c7950f261aec2f98658a4e31ee442387aea4df1e6c417526d86ae0d44932c6a504f5483632180531a0d463e38a83a7107a1ff641887fca2c7458c2814c05804a0032593cb27074d2f860be827a978b1e543c981850c692c9e1b484be919b1e7c3ea41098212463c91b410982121e443ca8c030f2630144668be10c16463c603835706a22c9c3218e431c9a1aa45e2827b10cb07540c441098f221e546018793180a23345f0860b0a2a116460388650f0e178c2ee835d06ae0d4435292650c5a17bc35d926d164e08b432182f70d0220ac41687970f32211441c87630e2a16142bc82bb13d22ffc4aa813b241a03c40849186a4db49943c98795119a18b42f786bb0c6a463c1ad835124c149ae2f1835d06ae03c491a809f001949a604f9186a4cb1e443ca8c030f2630144668be10c16301c8c78e430c862c9c91bc35b06a207f2918c7950f261ae42f7862c97c702740064ad986e612fa466c7910f2a300c3c98c052462183456c8037119a48dc5f187910f2a300c6038641231e341c02a9268a46f1e443ca8c030f263014918860d15b200dc466918f0bce177420c837324ca48dc593805324d348cc4f452678092003291bc7910f2a300c3c98c050c1a2b648c7835b06a2080491b81850d7d49963c88c070f2630145fb86a7231e1e54601835b06a2341c68586430d7e2c9c930c1850401495e051800ca463463c3c887951806301c2f385dd24c219045f1926524ae48c420c52658f221e4c9328c04a4c7061431752578f221e4c6028bf70a22301c35387870e2a20f43cd87d10f2a300c930864117c6190c593918f0bce17741ad835124ae106410083bf02fa39140de86bf030a2b62930d18f0f221e4c60287951806301c3c38e43077e495c930882d0f3220e4932926317ee1a9c2888714a4c71e443c98c05231e499472183bf0f2a300c92b9261105a1e643e78e1324c614644aa803915b200640de526585720aec56c803912a9498e8c78e43077e1e443ca8c0324ae4984416879910721e4c60287870bc6177438a86a5097d49868c787910f2a300c3c385e70bba1a0422a841917c5495e118823315b200dc4665231a31e1e443ca8c03180e0dcc5f18641077e390a8c7d2310f221e4c60287950bc6177432c9257231e144428a8bf717c20dcc25b525f8a8e38aa92ec23308ba1a0291fc2f30ec5463e92b87910bba0d741a8918f247e04fc4f4523fa47e18fc3c88793180a1e546018c070f0e161417c876324b6211419c82b905761e5c56c895510561a0401c845917c1463e3c88793180a)) (q (ReplayFast.packedGroup 6 0x32841ffc0ad1a9109b63c887950692175404580b706ba05945598351028e03d461b83ff1942112c4c080ad04da1c9c175444b811602dc94d43ff8f221e541a485d5011602dc1ae8165156603d461b808f0bc60d5c1fdc08d04df03c44c0408d8f221e541a485d5011602dc1ae8165156621bc2f180bb017232bc084847d09fe1bbc046426d8f221e5466182f90b0a05bc3c98cc10f0e1a9c288875f108a212442687970f321e743d7881d101a1ef42e684a725020fec10883d11926114422688f918b200dc01a8b0f13020ae4075415186a20d6c0fb8795042219845c8923a811f0d441a4863b05d5023637385f881171e443ca8cc305f216143c98cc10f0e0d5c1a8808b0f2e2114046808f0c7e48fc3b1926517a9023e04687950f220d6c1ab8351069208045aa8151011e07ac8ea408f82a21e443ca835106b60234100808e82a31e443ca808d01161e5c4228cc305f216143c98cc10f0e48fc3b1926d17a9044602d8d06811b022c3cb884510061e443ca8cc305f21614437879319821e1c2f385e30bba17541ae835b011a044431f87630ec21a9435387271942054410886590c7212fc25c8369075e10f4649844b07fe100c1e38055196e23e42b7809b005e48820a8c7950f22330c3c98cc105f2022c3cb88450b0a1e1c088863f0ec61a9c65086a5011a178c2ee8ad882230234045879710161e443ca8cc30b0a1e4c66085e70bba0d6c1a8811108320da41b98ca10d4e144425380ad130200e40a7c1fd03110446108835b06a2053c0888d06829f1e543c8835b06a2016c0a7411183fa2e42046c08b0f2e211440587910f2a330c17c858510de1e4c66087870bce177462c8515011a328435387630c7e0de420c821106d62e4470a84a70d7e061408840c38c7e179c2ee835b06a201240fe841717220842046c17d01161e5c3ed87910f2a330c17c87931982023408880c317aa1aa415a826c829f07f45aa41118f2a1e4443787931982179c1ae835b15d218d46bd8d05003a049401f8dab013601145f140c381161e5c42287910f2a06140e18b55022245a43ca879110de178c2ee84bf09720ddc05380c3229104463c887950bce0d741ad809b11f2014c67892a119b5030e3c8879519860be42c287870bce17742ea83510692011402384170c7e196c3b086370ade0bac951408d8f221e543c98cc1011a1a9406181d50f261e442f185dd1a8a12e4926810f89e20a9437a40c38f2a1e4c57486351ac102363c887951986022c3cb879319820be43ed817d011a2f540618bc5030a2ba46b040c38f221e5466182f901161e5c42285850f0e1d8c0b787b92502023e0f78b54811b1aa415a826e81171e443ca816f0f2633043d7808b1302146415d80e88117178c1ae835701e220dc3c887930f2a33043c3808f195e142c04588f902a200cc01a8b0f0c6a0ae46828d610e260494046408b8f221e4c3ca8cc1011e32bc0458bd50f9a043c15c80c3161d043e3c8879501162f540478caf0fd605bc3c8879519860be43c387cd067e2074061923501121e443ca886f007e49ac3c887930f2a33042858cc30b0a05bc3c385e70baa043c55985a1063217345de845708a20844649929700f20f541d7843e821f1e543c885d506ba0324084830b062630dc5de8075021d030e1ae92350f221e4c3ca8cc10a1620743d18cc30b0a05bc43787870072316422d85cd242a024c2d08cb700ba2acc061921302220032047c7910f2a1fac66182f902de1e4c66087870196033c559810905620c5419f87910f2a022c5ea87c302de1e4c66085e706ba0d6c04787cd11f200cc04d81510c6a01746b08d05024a053a3e6c7950f2208bc1158b0f23a62d52047c7950f2200d401c88f9045e2c3a045c7eb0f861ebc3c8879519860be40b7879319821e1c2f3835d06b60ad49598981011616fc2858515195e316494d80cb019e2acc0848315067e055c02e809b11f21e543c8822f00722c3a045c7910f2a1e4c66087af2566260415a8cc30d52098c41b87a302de21bc3c385e306ba0d5c38887150f9a02d491a80f119421fe4006808b02a223e466f808f0129337e3ca879108ae116c1088c5906e64a5a047c7950f220d6c1a88349045e08ac1138b0f16aa2ef401c8c5903ee116c6ef808f00ba085a0a8c033006a2ba2045c35d06ae1e443ca879319821ebc95989810bc61f3407882b519861aa43c388370e221fac3e182f902de179c1ad8125011a32bc06580cf1566042418a814f067e01740458cde811b20743e187910f2a330c2c2816f0f2633043c385e706ba0d6c363810901922acc2d085cd02a201740468cdf813623e23fcc7910f261e543fc8cc08f9b1e443c9879519820ad466186a90f0e20dc38887150f5e4acc4c0826319be1f346b247f9818e031465786c702111f363c986bf0bc61b0440e87f90f221e54661858502de33043c385d50f9a0da42578d5f256a0dcc62c8ae9006623e422d85cd0746132c1be84fb195d4ad63c8879510de08441bb8055006a23e2959c2b502de146405580e6a48303dc92052b19b561bfc6db524da49a3592957c7930f22180c151869d0de51f4641887d0a4e305c493852ad8f2612bc955c6950d711ec641d87b0a5530034953c5d506ba0d2404f80a302c94a963f6833ea54730dc3968cb6a5431e543c8835b0692017410b82071779) (q (ReplayFast.packedGroup 6 0x22c3c38035007223f4589823308ba183471c8e1f17c6391c387869110721ae441d83730f4a31ec02a809497c71e442f185d50d822f5626784fb19652f2622c860b0a2a463a5e2cd611c22127c71c44838906301a5acc6910bf617e25aac5e70baa110a56fc1eb1bad29462c29281108a1d8a137c4ef01b1048e3ca8123042108b61b1826f24ae08b2518c1c3031127fe1b183af06ed120e3c88c69090632ca4fcc1710576146407392950e2922ee2c282f90ec604c4422c84d0f7b20943de480b8f2a1e4c2fe862e8f2f0ebc0204483817a360a116c3510692120c17583630116179c2ee91470d2608b43cb83fb0bf218ec31b841687f71e542f686050bfa196c1fd47978d26451c1b192370c6e17e430285fd1bee182404591470d2648dc31b879313f217741a8835d027a0d8c3c8835b06ae0d24302924919e2354409288ba87f737dc33a8df8845b1c9c352822d22d2202a116c08b042211542ee835106ba04f43ca87930f221e1c3308b9115be341c5188a33138a0fec2c0875b045a224c422879710561a04306860b136e00dc4ff49f999ce45a45284837906e28ac4fc80fb134529460088d8e906f20dc54480f7186523ee33a8daa8fd734146d581251ac1120e3f585dd04de0d8c3c987910baa1a5c46d87430c761ae4241856a91b7469400647eb8bba0d441ae813d04de0d8c3c887eb22d2236c47d8c3313f203dc9548a8891f70d448b485dd06ba04f413783630f2223ec51592a9106d23ee1a8835b03ee1e441ab834901f228cc4e2872d1a2607a46f148db86a20d6c0fb879119ce36ec6c781e916b62d3c3968b308fd71e4434987448f970dcc20c426f86b60d44633826e8f3f03ec6dd46bf8f2217742ea856f0ad618dc34f874287b71e7c3e5426f87b6011c02e85dd06a20d74137813d0d4a0d8c3ca87930f22179c2ea834916aa17b42f986b9178a18fc3308637082a48142b782eb255a0e5c1cc806f00ee01e43ce87eb11b61afc67e8ce71a0207642a18c3291b71e445ad8a51169e490459846bf82de022c11487930f221e1c2f1835d06ae00f407880cf0212236c22e805301262d6c5ac87a905f2471c35f48db81161e4c3c8878711f623f446d82b10c16145492d4bc5808e0d8c2f385dd082e08442258b9100de38bc683839707ea0ebc7094b55808e17741a8835d027a1e442f387db082e08442258b9115be01bc03689d701161e443338a128fb71e5432d43db8bba0d441ae826f027a1e542f3835b0692026c3ed804b08960f541ed821d178a196c5aa4bc58bba0d441ae813d01161e445e28a330c8627125e2c35d0bce0d6c04d808b0f222f1432188fd1786325c029806319b52f1604587911682199c5904b5586b60d2410e85e706ba026c3c88d071a6e083446489d700a62c82225c795042219845c8844a95bf36bc68381251ac51fae04587930f221e1c5188a33112627144fc89a305da05cc22e82330c860c3c56c89b715be21143cb87eb10560cfc34082bb0c16244401c89fe95bf1e4451987870bba17543b1875d0af21c9c2b78a2a95b3183415c88f9a36a1a0245dca310c1a26da437c08b0f261e4461d860d15bd20de07c80f5155d202e1ad8351179208023fcc1c303591f6e1a8835b18cd1e763c8879d13ad1f3616c81e08f3b1e445e18bb724862dfa3ccc0f91b751b9e16c8b7e84df179c2ee835d06b60d440618045013604fc1378211089645a45e4444b8f220d6c1a88d0703fa0ffe1fd889300b622ea1fdc05500ae2712137c3510bba01242f3835b008a1e5420b826f240a0fec633865a87f70d8c2f385d50bda110c1cb426f8bba179c20a826d86c60ebc1bc408b8f2a1e442ee835d06a2022c09f8a2e824719845c88d0681171e443ca81231942112c4c08cc30b0a0be404587931982146415d80a907fd02366d183f919cd022e046808b016e1e543c885e30bba17541ae8357069203cc0b28ab301ea03dc61b8cb70ade1cfc1fd4123811a022c05b87910f2a330c17c85850f2633043c385e30bba17541ae835706921a9c288812301e6059455980f7196e15bc2b5872708e61d7c4248799101a1294056826e82471e443c987951982330c04580b705f216142f1835d06ae09bc288816f057602b4136408d811a1e543c88123196e158c024808b0dce02dc3ca879110de178c2ea835d06ae0d24006801b004205a427e8ab3195e02ec13746e78ace4692285c5e30baa13fc27e8601072d048e297808d0092048c28580a3023d142e297808d009203cc04580b702461e543c8886f0bc617541ae83570692028c08c816901e2142c4c080ab17aa09241288109017a32bc3ce86e68f7307dc32d479d8f261e442f185d50bda1bcc8b146e78baa022c05b834906ba02340248123023205a43ca879110de0fb403d800c8d7f0ac4189833e8a17022c05b87950f22178c1ae835701e2142c4c0408d811602dc3ca87910baa0d741a481651566023465b80f70896260405c81090a1602ac5ea86bf1b7618ec12487468d7f1e443ca8cc30e5a092461b450b8f221e4c3ca8cc10576146466182f90b0a0ffe0b7826d82621ee43cb87af01d5023604580b70f221e542f1835d06ae09bc13687910f2a0d242ea808b016e0d740b28ab30bc6177405d80b9195e042404683ff194211f42b684ff0c761b9c3a1408d8f221e54136808f011a) (ReplayFast.packedGroup 6 0xddc31681d5082e17b43dc47d581121e4443991490f820efc064879110e6178c2ee87d506f11f06044805d0f221e4c662887301160d742ee83510f821fac6518511105e182c3068c5f162600c401b803918d2003447e898302e6117404982bb0f4e20c43d980eb015a28cc051813a905f35843c887eb1946032472287c1011221cc2508e39105b029c8a447eb8f8202243c88873229203242f185dd0fab029c25c47c1811201743c88793198a022c1ae85dd06a2011409e8a3302de1f54305860d18be2c4c01b8c69007223f44c1845d0576146404987a710621ecc07580ad01561f046518bd706e6061422547d58f221774044835106ba011409e87eb14651ed63ca87930bfa460a26bc1f7016b1054330408989ae02d41da80b50112135c06487910f26331404585e30bba0d6c1ab835104f61ed45eb860d1626075c1d780390faa12fc4c180af194502d604487910f2633140458c5f0c1602d43dac0c91c8a375c3c8835706a2324a05ac79309ae1e5405a42b99a7234d437f8d3a81870ae40de40898f220d742f3835b0112330205ac5fd0c59022626b80c90f221e4c662808b06ba178c2ee8351027e28cc04483af076a12fc3da8ca31c8a359468580b50c1a014c5eb8b13030a2d6a044c79106a217741ae813f1466022c22e808909ae0df44168793198a21cc3c385e306ae317c01e803f0c16145407881d50fd60e9404e87ff001a2094061883324b91ed63c88793198a03242f185dd097e328c3da84a11072383c70886ff1c2e2006351860122c11ed66b28d55249a12743008d5f0d3645823d5c7ab0fea200226bc79101161e4c66284d70c1a2c4c41781c30f6920be04587910f26331426b860b18be18345898039130618241ad835703ae1f043eac0c90f221e4c66292af24991f06064879106ba17741ab8351027e09ec51980ab17ad135e3c88793198a316426b8c5918d2319c1df8cdf0f22340447e81731a8a20943d48093012a1f0441a87f50faa20bc418883d0f2633143c38d49162600e40ea89830a3230dc38a47c181161e443c385e70bba1a04429863f0f82381a6a4c1bb031e1ed26a2c79118b2319c6348793198a1f4c3da818f039a2c4c15c81ba9a030d742f3835b0135337e3c8808b06ba179c1ad845d1983026c47e4c939ac209ec1358bd698d3022c3c8823104662c4c01b88fc98b33164633cd351c3e214e3c885e70baa10ac429483981921e442f185dd06d2128c41c4c598f261e5431a81cd0f6b179c2ea835b06921ed261bc0c90f221e4c66285e30bba0d5c1a8827b097e2f5c3558ca297c7158c27d4bc99c9a37641358d6290a7111464b4839897e328a416c5d50692007c01085e706b61ed6222821f0f22325c429808a8e1b20cc241c8250f51038e119845d012103263c880e3090623f404582330f0e1e443c98cc50d4a038c91a89830576032430485190e2a20e441d845d0f4a05c41ae85e70baa0d6c1a48021003e007400d809302d2111410f8ab5192e01945e1448386ba179c1ad801b0135038e06486090d4a1e443c98cc50f2a1e1c1ae85e30bba17541ab83510692281c07183b5027e28cc0b78bc913060aec28c8715107220fc41d88250f4a20b43da80e9016e1c3401b862f0bf6140c15584828e1b05bc304808b0f221e1c1ad835111fa00ec119845d24ba0754386809497931e441a885dd06ba04fc519816f0192038c1df86090f2633141ad8035007223f458982b91792014c6338b5a9793022c22e82330f0e179c2ee835b06a202543d488250fa620cc0de925d02fa18fc100841902452f161048bc281c70d4406487950f2618d40ea879106ba17741ad813f1466038c4c1803311fa07dc3c88b5b24fa014c68381eb19d9038e06487950f2618d40ea862d0bde1aec918879118be1a94662887301161e1c1ae85e70bc617741ad80e3057600f45e4809b06d212dc053800d008e474c20a815116b51c36029863f04022d6a266c6910de103261a885dd06ba04fc3c88793198a032491a89830576000c0008a330d4a022c3c3835d0baa0d24010801d003605a455a84cd18be182c5e48d611af634d41b480ad0176050c3868ca3196636ac23e8118899b179c2f184cd0785214e3338bc28fef01148a447c187fa106463d40c98192179c2f187c1045a0f0a3e0c79101921e4c662808b18be182c387cd61002e3842386c7910bc6177425b8bc5194503263c88a3302de1a943c98cc501161e1c1ae85e306ae0da4956870f18be116430585151ac238e45e483a706660ce415882b905761fdc3ff87fb180e2c4c4c18853104a20ec01980f10f8220fc3d288fd016e033c064870d012a32cc55a81250996054a387c791146613363c88793198a133426bc2b905762c4c01c8982899b0ebc95686a50f221e4c662808b0f0e178c2ea870f13061464266860d162600dc47e823308ba30dc38886c109f632cc26b8c7b06e6328c0568d5f17c6356226bc16f0b06015404a87ab0f4e1fd441888270f66173426b80e8986f022c22e82330f221e4c662851902de20e441f883b104a1e943da809501d601540568c7b06e6328a266c7910f26331438789830a320ebc956816f0d4a022c3c385e30baa358471c8715015a20e441f8ca3107620941b9881f0f6a31ec07484550b0602dc26684fd19651c3e1d792ad02de1a943c88793198a)))) (q (q (ReplayFast.packedGroup 6 0x45863ca8b3d0cca2c628a1c429022134a629785ed0f2a0d6c1a8917303f9238608888cf0bde17b43c888e10e8231be2978b9188520f3a470c35b00ba0d2410e835105d623842148b8f841a2dca470c3c50bba17542b7835d00ba484c3c8820d08522a6c5cf8b9d172e1e7e395879e822317b43ca879106ba17742ea8351069204444678b8f008a011c03b813d19fa368c6328df1228e0bac2b78e37172220dc16c865b1c5e07bc4704c658bce1754630c60508792e465c7804703ca011408888cf1b461f3471b4b8f8222233c2f785ed0f2a1e441ae85e70bba0d6c1a883491a5e01241ea83df0136336c09e8d1d0cb21d040fe8d371a7e0bac22581ef165f0b64470d2050e522cba467c41b0be217b43ca85e70bba17541e28b55008a01bc03b8079087a18141c688e10cb6105c4678377228e37ac6788df907f60fd40f78b3691c317b43ca835b06a207f446fc1510cb1233e1e285dd06a20d7409e882f0bce105c3ca85d506920bac2b788e111be2e3c5c888cf13da30449068c1297230f1490a8547238d2e3e3ca923091bf23842f383c50bba105c0ec88df171e1cac8a148e1878a17742ea856f11c248548e38547240923861e285dd0baa15bc2f38417246e450a46fc3c5242a0b648e3415187de0f2a088c5ef0bda1e543c8811102a2011c67e88e10cb638bc0f788de91c317bc2f6879103ca237e4708047008a368c2ee835106ba04f43c885d506b60d24175856f1c6e237c10c807522c1237e6d18e3705b217742ea856f11be1d9c71a86031be20824595cb770e522df246fc79101161e743338c1c82a304442f785ed0f2a1e441ae85e70bba0d6c1a88349043a34bc024809b19b604f40a8865b1a6e07bc46f8b2b0e820f642258b33166d2cae68e879106a20d2469f82eb05b22c5459886691655237e3ca879107fe45543348665167905461a88cdb0bda1e541ad81fd0cb2102c0098d28822317bc2f6879122da458c02288df228e1d0c3a082d10a5e0f342ee835106ba04f42f687950cb60d6c1a4811104320f3c302842319f20fe471041118bda1e5432d83c503c2054408883cf22aa198c683805b13a504463ca86690cca46ac5078647022105462f687950cb6179c2ee8417172205445188df891bf17741a8835d008a04f42f687950cb6179c1e284170baa0d24175856f18de08446308c650f3219a4036807511bd31962f687950cb6179c1e285dd082e08446328d8e98c308443ca8c6d0cc63182637c3c50bba17542b787950f22471c90a82d90a8e305c61686631865237e1e285dd06a20d7409e882f0bce105c2ea834905d615bc91a9143246e237c394872f1825237e3ca8c6d140231bc90688dea46f2ca43978b34a2870f142ee85d50ade179c20b8d131b7639548a181ef165203ec5255235878a17742ea856f06a20d7409e8795238e077c90a82d90a8e48c661689f1186248344695215811a36ba902cb2d0e562d328e3cd1307f239528b1d16d06b60d2410e85ed0f2a196c69b83c50bce17748b1841719b608240f783f9162d45b60f283c50bde17b43ca87910bce17741ad835103fa19641f7841522da23840f288dd0bba01141a8834905d60d7409e87950bda0d6c0fe865907de46d61e285dd0baa15bc1e683cb0f331e648c7c6690cce022a3ccc7950f3a198c5bc89d30e5e1e628b6c3c50f261e441ad8349009608746b28d3f079a0f2c2a084231a6634ac95685fd0c0a18046928d3b057208243b38bc091bb080c0ef48bd917a2374032889aa2c7179c2ee85ed0f2a196c20b85d519b634bc6928d370c0a0fe42218d2b084635528b0c8370c06383e3b38e349187375c45080651185375e030806314b1363e68985ed0f2a179c2ee865b082e39541fc8d5495371e543c88a9d1536199452a4c658e5231926b2c5ef0bda1e443a181150e8135862a383cc9abf31bc636864316693556108879518c62cce3318b330c8631926a8cb81189219946214d4982de02b415b80ea9a8b1e3c118860f0d01342e11f809a99bf16b43c24cc18b6613ea5b6cb6d22da2eb2649c1930cda18343664c7b88ce16242f54c6988de026a09fc177027d319e11f81fc98bf0d7c13881f698b300740704c378d3a029c2484bd785f21d825adc5bb06621e143c186990bf64722439c0cf0582048a429c5cf0ba6105a41ec51d0b6211842f54839804601f23f5c5cd24f2055a09ac17300aa160c09a47c182de0bd402981348f530aec28c87a78b9a49d407341238a4203c2064c01b012e073c01f40898bba179c3e08123082a0224023801b0f2221cc006923314661f04064879110e6178c2ee84bf19461e9c056926b13051e9e3c880c90bc61f042ee84bf194635946aa849d014e357a091c79106b60d4463d87a703fa2d6c091805b246628ca3d3c08b0f2231ec22a8793198a1e541ad8351069218fc33081f70cb217b431c87a711fa1ea401b81d50386317c10c860b251a2f0a3d4c7c10f221e4c662808b0f2a2c4c317860d0fd51e9e044805d0f221e4c662808b0f0e0d742ee835102e608cc04987a90f4e209441888330f664974305860d18be2c4c01c91d313062f5c15d851901d602ac09f8a328fd738b470883f51a091f561048df08f8302243c888730f2a1e4c2f385dd06b60d443e087d5008e1faa417c5e70bba0d6c1a881fd082e112a3f5c3bf0c6a) (ReplayFast.packedGroup 6 0x2ddc55d8b71234a48e24acc13b021a1804924835106920bac707827d24da17541ae82a502ca1bbc15c87950bc60d5c104924f1ae219946138a83017603c44ac526d85b2364c932c2090331493e30487930f22179c2f1808b1876493c33a860b245a3034926c40b078530768c787950f2230643328c1ca4930d241a882eb1c02485491b8e0f8c0217bc3c987910bc6175437a926504c104361ad8349043204ec304835105d60ae43c88607021a34fc9248d1c821b04442f885ed086e009c1f68087021a003209dc35106920bac3c885e30baa04ec2ff86050c06392c6d58e471c3e1d9c16c86e70542140c6bd84d918551b9e3c88793187617bc2f185d502120984363809f0a0630aa09dc13b0bf6392c6d5928d163504ee1ad8349043249341a882eb057249b437385fd1c1e04ec20d920d163636da09dc35106920bac2f885ef0f220d742f185dd0baa45b41048d930ece0b6492783d1186615146fa80a70922098428180d3027620da373c7911b564a3472387670dcd49b67008e5d1c9648542fe923724d717bc2f185d504c22da4932c09f014e13f2707c1110be217bc2f6835706920fb48d28e0ea49f022c04485ed0f2a19641088641245949361a8834905d61e441ad8d3f043a34d468e85ff0bf6492616c8d251a7608243b38b7ea487133c23d5241822217c493451b5804646d291bc27d03310fee088800c85730fec15c91a71a5d237e051914885730fec2f385d5057217ec3018601087a469c46f523596f21cac5dd52318f222e7c5ce92198e520f3a579caf115e6182c5704b118f261e445748b10a42b082470048df86b60d2410c87951a6a3494695820908462e6433a88df1a6d0ae61fd91a7057148363b38670a36b04442f8800c96d31e4c3c88b6897031e543c98b9b1732182c5c051a7814635925b6cc870cca32025b4cb6d234e1b143618b68a34f1e443c98b6d02121b1c5d8517380460564043516d841237f28a1c111010e044c8a142b98bde17b43ca87930f22179c2f1835b069234fc5aa8d3b043a1d9c045916d0412463c6928c950bfe181469a82b90cea182c35c8d371892493c32c516d811617c42f785ed0f2a1e4c3c88bc1173e108c69585fd1a6a0ae433a860d1a6e2b34924865a9953395c71f92ad1c2d329e653872b1951458e16881e2a28704442f885ef06ae0d24707c26122960aaa6b2c1110be2452246fc5ed0f2a237a5eec10917b21ca45ee4c8b8e5e1cb40444c658a5e0f3a1fdc3fb11f52cae60d8c8d0e56322a47dc5dd0baa15bc1a8834905d623ec71b8da305b231947168d651656112a6b2c35b069208640cf86031c1e21ba632c35b069217fc2fd82191aca38d247dc5ed0f2a2c5463285dd0baa15bc1a8834905d61e541ad88fb0bfa1814300821908961d9c7288e471b6e19d416c914291f731942ee85d50ade23ec0f151618846388247dc35106920bac1ad82d91b5e367c211866f11f617fc2fd82191b6e35963b3844a98cb17b43ca8c65162a3952632c1e31b7617742ea856f0f2a1e4c1ae835b069231942fe86050c02392c10c8e5d0cea2ecc0458bb901f61b0c3628a5b17562dac069816498cb1e4c3c885e70bc617541ad8349087a48ac33786751c9617fc2fd82191cba2e6c5cf8b970d861b1407d8b9516ca2954069850296370b640f14b15a43a196a1fdc20306a20d2417585ed0f2a2c541fd865907de47a48da4b158bba17542b78e371b460b64104918f1be2319460d43fb8bba17542b7835106920bac3ca85e716362c546b28209231e306c21e8c6507f6364c8a1c5471859363e2f8837698371e4460b8c1d0e52306a6b2c79503b20b641048daf1b2617fc3028c6511f6367c2118b3c96370d441ad81e503f22c540f087950f260b6410491691b5e364c6d985ff0c061d3495888fb197d2c5610181110be234fc1048e01004a3194467c00d254e021a09ec3f31b31044609e87910bde17b43a182d1022220be10681e2827b0d6c088805d0692087441785ed0f2a179c2ee813d009233f45aa820d119e196c20b8e2f234e07bc52348cf82221e7e106921c88971e440448bb70e5a2dfa09ec1110baa179c02e879f0bda1e5432d8b1b162a1114302835b069208741ea83df06a20bac1ae809b0bba04f422588cf11c2001c2f78261165f09f48be4b158bba0d441ae813d00ba0d6c2f3809b06920bac10e8795162a0f641068d650f3a291c45f89cb16e6458c0298d12962b17741a8835d027a01741ad85e701360d24909821d0f2a112c1068a47118a2e645ce88bf241a272a462c663118a018452d4a47963a198c58c479f822201742f6879506b60d443cf8b5507aa291a3cfcb1506a20d24175835d02220174909835b043a177409e8b2f0f3a359454d8b9d172e1e7c5b94d658f3a1e543cc8b8f8cc62eca597c20d02212c6e088805d00952c562f687950bba17541ad83510ade0f64523c65903f9238667881ef1bf1233e1ae805d2426233c1038b171636291c58a915501f636ba467ce01165e364a417c11100ba1e441ad8349078a233c10e88e11aca20bc5c79143041a363c5cf8b9d0e522e5a694c79122c22d025c7c5ed0f2a0d6c1a881fd0cb20fbc8a183ca905f044402e835b06ba179c470809b1aca0d241e2821d119e17b43ca835124320454694865b105e450c8b08d8f171e458e0ec872b1739)) (q (ReplayFast.packedGroup 6 0x17b43a191a504c1450e0868ac50baa179c02e84450bc6180c27d835b0692087415c918f1ac92326464806114bd387656480c50075383e2158e1e97cf2f9c6434ac78f262b1a579c7950f262bca6ccc1b3032935666ac8dfc9aef387c72384cf1c712b2608885f1230d2b162f185d5158a2b225c3c42b1bd92b260868ac9041a01741a4835b043e17542f384450f261e4437a827d054a35940cc8b869acf17542f3810d00ba111408885f10bda1e441f68cab173e2e745cb91450e5239625edc3510692451c1754b8797b637b2564c10d00ba17bc2f687910bce17541ad83491ace38946fe8217088a10ac564882d0e852b260868207173a1e445cf8e5d0e56467a563cac7170e2b243058abc9acf178c2ea84fb021a01741ad8349042e08345b4827d1ace45f46ac4d718f2a2e643218b9c9acf17542f3810d00ba11146b2c7950f222e545d58663176135666f684cf1be935461ad835103ed32ae214842b1c352ba63b3810915d237dc1438d7a994f329c92f8da8994f15142a08da296131e4c3c8808b197618345844c998bba17542b780a50ad12f765ee8c8b02122f743958bfc99271d9c41b4c839ace00546f04c518f2a022c65a872b18593136297847a98531d3439a4c2588360e22605c7950f2235425fcc79118a231343948c4e96f71e445bd8c8b18561ca461447378ece1cda5f1c547079d2dee3c88ca718492db62a2847a958f1e543c98ac68dcf008c3734abb87f635dc71243fb9ae22dea1c0cc951736199464742b98f2a1e445b68b94821b1e442f785ed021a1d0c3c985e30baa0e04301860105d2451c69282b91aca094c04f84fd0de90e063c885ef0bda04343a0852f0e861e4c2f185dd0baa2aec2ff860505d22f8c60584fb07f6094c12792a7013e1aec25c8d9919260e0470e8d731c4635642698c98870318142f185d509f617742b585ff0be217b43ca85e71ae20e0420d83d10cb20dec1e18c8317f219d48ab8e3a99071e4c3c8808b1962182c6284381804a04443c98087033e0e045fc866317cf2f9c3628c8297f31e543c98cab0d8a2fe264cc4a10dfe32626ccc5e30bba12e41ae835701e2175427d8e251c7e359c6c18e570942134454f8bf1017225a26bbce1d09a635ca6b8c4cf09b235da699c4b70d71324e70f92431c71303615080e09817029c1fdc5f1004a0fea5f1c7910bde17b43a0852f1a7634ac5f18d2f0ac2490c6994be38f2217bc2f68b118e8214bc8b34abb8f2217bc2f6810d0e821d0c08885f10bba17541ad834915760864588802705d22f8c2b58437119d2f8e05385f1004e0fea588c5ed0f2217bc3a187410a5e0ba48a38dfd1bda459c6f88561248637d255dc7910bde17b408687431a4a20b61749146857304442f8882c821b04340518abb0bfe181430182b9054206846b28b1096f738fc2688d82962317542f185031a7e34d469d8d2b1a321d9c26c838085732aec08680a3022217c460282b895d31e4c3c8808b15d22c443078c5c85732aec3018605021a0ae408885f10bda1e442f385e30baa0d6c1a48d3f043a34ec2228d2b0ece0fb42b18d3309f6133c5b4918f190d2aee08682b906b60d2410c8abb0bfa18045f18d3f1a6a349469d8b7b04121d9c13e8c9297c7180405181110be217b421b802722860fb25bdc6010bfa1e4c3c88d351a4a34ec104876716d2022c5e0838f0c162e2a55dc10d05722aec8d38b7a97b735c42688df4970f18343078b86958f2ee4563861117092dee08885f10bda179c2ea8d25088a08241f68563246e1e4c3c885e30baa1bd4562d24109f92aee1ad83490432043405182b9022217c41ab8abb0556452c08885f10bda1e442f385e30baa34fc6928d3b088a34ac104876707da158c69984fb099e2ec255dc35b0692086408680a305721e543c885e30baa2aec562850316f62da47128d8317b638fc2688bb11756198c1c44bdb8be217bc2b1849096f745b4945918f041235c45bcc4d907112b1605191b4957704442f885ed0bce178c2ea8d251a7611141048b6917c60fb24acc1c303ed1b9e04e815901c10e063c98791011632c43068b04827702748a5410d85720d441a482eb027604343028603158a2aec16c83810ece21bc0d086e68703180c16c8d3b0702078a363c54509a211ea1c0c6030c0a1e541c081a110de199461a8729185a46946b243818d8e0e044ac4abb8c1217b43ca87930f22179c2f1835b06a236dc6cf8767011619d46d786590cb6102c1e18d9903ee0e7c8b491a118b91b1e30485ed0f2a1e4c3c885e70bc638943b3808b187619d43058abb1c410e0660e918f0c1204442f687950bce178c2ee85d507021d9c3328c350e5230b42b6919107a211cc6058659078639441b4874d19510e0630485ed0f261e442f385e3011630ec33a860b181a0f0c8bf8e510d8e0e02562c10d02760d441a482eb057234fc01286051c4e180c72e87950f26178c2ea8b7916f6069c15081a10a06361c26c8bad158a18345d54b7b804a18143018e5d022217c42f785ed06ba178c1ab926b04c2067c8d2809f07da03c4039803a96f3181430181110be200348c78e271cba029c8ab8e4096e319940f14abb981a493432c49598f2a04243328bda821b04ec1a8834905d604442f887950f261e441ad8219021a4924707827d24da25645be8b7b16f22dfc394860d0c16) (q (ReplayFast.packedGroup 6 0x1fc640d85cc867f1fc419f47ef8fde0cfa0a9c16d02a505560b68154812705cc049415782da055a6a2c4591a89337e3c88cde9a1705ec6854c6982f631a261bc367186d048e0bc8122823b0bf408e40e382e6038a8a1c78f24b94506015922289f300bc27c513f86c2480a70ed18f23550dde1b08376813705ec04d413982ee04e209bc177026d0fa61b283e882d305d40b4416582ea0592346c7950d191a2e3ca868a8d131e54344437b86c20dea246c367091912261b3848886eb0d841ba439986c60e621cac36307290e5e1b18396891f0d9c247449186ce12421f2c36507c90fb61b283ec81e305e407843e786ca0f9a1f5c36507d5383e31c917e8e4b1e4c39247858f221e12391c7930e451c863c987209b57028489f416382ea058a0b3c17502cd1e0e3c887828f031e443c0477f8f221dfa3bec7910ef92bae1b08aea90e705e44394d73860a47a23f6c1bb067e1fb43e7c83b0f9d1fce19f85cd23e21fca6b3c1eb03bd35462a183ce8fd31fa419f4c49867e1fd43f94c45804e0e6a60dd0092086111e04e81592451110602291728443111c2e984408437086c1a28220821f043c8c78b6898331a542fc4c1587e6381a606ce35099e38aa5f5c42b07112f9e2688388815f00bc3c987910bc617540574bdb8856455a5d6c69f0bf1043e08787930f222f9a5cac02918192e1e3c98791011632543058c4896bb32ac2118d2e96ab1e446428c150e56321a595c02901c12b1660d8c8b15891ee604587950f712bce3a68e44958b1e4459547b998321cac64841a3873e0dc2088c02f232d02be34e91410de500be01787b9022217c405380af03460032057c7b9014e04442f880af021b008400640af8f72043402e81110be217b42f385d5088a02bc6558b8707da45b45ed914b04fa35ca057c10d041a17542f3805d088a0d241ad821f0f72029c01781110be217b4562916d15e602bc91c8b8095e717bc2f6879115d30ba43a14ac5821a08342ea85e700ba11141a4835b043e2e743c88b9f0bda1e541a88ac505d62dcc574872b0cb62c646b88e5495d31ee405385ef06a20d2456282eb04be00bc0c28d50958b1ee42f785ed0f221d048bc8ac516a923ee54e805f11d1043e3c98791021e45ac084410f8d861b245f5402f805e1ee40538af2805f00bc1ad8349021a017410b87b90bda043c2fe8601041a37dc7239179246e2ba2087c02f0f72043402e81110be217bc2f687910bce175422288fb22da02bc2b28740815f17542f3810d00ba11143c8835b0692085c1068cab173e2e7408785fb015e27e2087c10f1bed27e671a92311cb902be2ea85e7021a0174222879317361ee42f7878706ae0d243609143175a38741558c45172a02dc12480cf0d76359c8a28b5d127a11f44fc80af172523ee086820d0baa179c02e84450f72029c1ad8349042e17bc1a888fb158a0bac130827d188a35ce086820d03322e1a622c791173e2e745b9872b0332380247dc10d0f7217bc2f68791195623ec3a0917916ab14bc1e78df091f7043410688fa805f0d6c1a4810d00ba085c3dc81110be2029c017820d16a900be3dc835b0692043402e8217022217c42f685e70baa00bc222820d23222b02017c60906b60d24086805d042e08340174b5596aa2b1a621c6751c412bce08885f11593007c0064a9b8dfe1b3a1aec79515e60d74308860d18850d763ca8793191e183c622410f821a32ac3dc85ed22f2392c90c8e2c805f17542f3810d00ba11141ae92130f72029c3c987910c0e00bc5638e0f1b562a6c0a1810f1af500be2ea85e7021a0174222835d242604442f88ac9001a00bc6b98ac114aa36ac0a18d7a9ae70d74086805d24261e543c8842b118a367c6b9814314bd2ba62fe87b916d20e3c2778ac715d2392a8c8ccab22db158c1f65143975a2d926b2c6a717512eb63c98791173e1b145cd4bab8d7612fa5aac39100192b163dc85ef0bda1e442b0874091b700646f547b9821a01741ad83490f721814300821f16aa130410688db03662b145b481951bf92b163dc86010c0a0d5c1a492410555236e08687b90c0a08345aa805d06920d6c10f86010bfa04442f885ed17562eb46b28e47158210a471a83ed158a236a6b2c7b90bfa1814300810d00ba0d241ad821f16aa08345d5916d175b1e4c3c88df71bfa2b048a18bac91b72eac08687b90c0a083402e834906b6087c30085fd022217c42f68d6522da391c5638391158210a471a88db07d92b063ca879315822e6c3068b98a2db04343dc8605041a2d54260805d06920d6c10f8b2f16d1450e3ca87930d86198c5dc4e1d8f261e445cf86c3173535963c987911bee37f47008767175b022c5e0860d15992eae08687b90c0a08345aa84c100ba0d241ad821f0c0217f41c68ac71bee391c91b8b689707022c64a860d15ed2d563dc86010bc617545aa924109fd2d560868605041a01741a4835b043e3594086805d0c0a0d241ad821f0f2208345d88793175a1e545d586010bfa17bc2f68b55071a2e0c3058df71c8e1d9c7258741158b159c8a347b9821a01741ae85e70bc617541ad8349158a180c27d821d22862aec10680290f7210ac7128b690342026c70e47b9821a2b143019143041a17fc6bb835b0692017410e85d50bce11142f687950f260d445cc8b9b0cea18346208ac103861ee28a5c7910bde) (ReplayFast.packedGroup 6 0x7240d647e3894211da1d1c5ff005a36fa142c3bf23ed0a0e016930285034c9c1d182831b7a1c9c104933d267245e41e683cb03be078c29781e703da0b443a3878f0cc61b44142828105b61f8c98587e9002e352a99cc4d30982082499f8021079a0f2c0f1852f0a86106c21482d1073617f4997532785060e8c6de932d07e6370c6e284c1099e130c26984cb21360fc480390a1005617f46dfc3b50731030614380c09b7b3d54141c3a30e4e4ce46de8dbf21160fcc97d8427083e4c9c1e690050a62134c23b8495093a207441191ef109a4d0433a86630da21b2c1418714a683193432481ed0ebd4ce61d181eb03be4ce498e52ff899e4bfa99cc3f30fcb00547d743a387463d543f29339265a4cfe10483cb08464c3c60d53398fca082426784d32672306e1e583cd03c610a4297854305a2306c7a2533d8cea19b41e681e30eca4cee29782d10e894ce62678dc91b8e132c261836907de0fc457590aca66f124c136533585761fca999c3a9072d1f963f2820922f2078c168932d07960f3420d84290a5e1d1c33a86630da20a1c98b932f266317f41d683968e8f19b43b287458e8e17cc3a2532fa092403c2238f4aa65b08240ef864525fa19ba3f2c7270fc94c16364866c8fcb134c260820903be078c0f381ed260a17f41d6930307264c5c20d87e4a60b132c261932d0f1e19d433b86451baa4c141e6532d8cda1b240cc532b875a4ca61cb841b261b46d41e54f5583d646021d1c3a31eaa4c34010913b21193d560f5802103be4ca4106913b00363d52994c4cf09a6083480a80231ea94b5610681de87474b541d1908d099e108c8dc9324a647117c1bb43a3a5aa4ca41be83690746424c2fe9322874714d46df8dbd0cea4c6c99587fd07e2079c0f683cb079a107c29883a28a6b14d421383cea6571c14309850f08ed4ca61be8dbf1b7a0da426084c309a6132c802930321260fc499353038bfa4c0a1f8c6750ffa4c6c0f381ed07e14c9e1e583cd083610a429785431e82482c81f43f187ee0fc298dc20b0ee619b23fec67503c2077c325864d061a08142c082f107e30fc41d1c7f3103e1c1c3fe83a30c254b5696a931aa643077c2678ecf07f24c7298dc1eb03be4c6c98e83f922763b3a98dc4cf22fd4b5696a85ed26364c82992c42307054b5696a9320a6470eb49798396a64307ac0ef92c7263b0f2c333864ca5ab133c98e85ef25c24b54767931f87de27fa96ac1eb25a94c76267917f2637130498cc3af07314c5e013802b1e4d4c16298930503314c5600b8f9aa62700648695311840e4c3e1438198a61b133c269908d00564012985cdc51b861fa23f2c3cf0a861f92984c7c9067d4c1e35091be8fcb01a40cc83cf062a0a1c29a82db02a61f243f25305850a0a043f94f59a0c23d6480d844723221102981c3ad07314c0623b836d070d4b8e94c92e2a5ff4bec1c490d2a5fb0f1c23d52fb87e60f2a979c41b25e54be68fb83770a3616342f552f78c6218b416692f58a3e1c82979c3cb07de4ad41ba52f1a2fe4232977c54320a54bb61ce92eb892647da974c0171f094b9e16892e584fa0982971d2b523ed4b860f783f925ab4b5496fc52f07994b7682492db802a3e4296cc39f070d4b5e13c818ca5ab07841688748a5a7150c968c3cd08f24b3e1f7849306f54b361e592cb88364b261d78396a58f0fbc962d2b506f54afe0f292bf258706cc0c452c184fa06cc0d752bf87de19141bb839d0c2d47a61f7837b06ee124c1ce91e8a57b1bfc35952bb884a0f2a95cd29906ed4ade0f28a30a56b124c23b52b385be097a954d0f320de0fcc953c54307990b8617082e706bd4a8e0df81aca5430ca40b4529b884a2de294cc39d070d4a5e26784d320114a56367827d035e06cc30c8615073a1914948d1d9072d4a0624e84a11f393ea6851849f1f5149f684d9279802e3e7a8f0c76523c149d613e81b0a4db09f4917526ba2f2497e1e784c108360e6a114c229254949761f98fc6a4b70044778524f840606c2926c6930e91408609d9020a4930fbc2498374a483005c7d2523f8d4248e604f82a104c148de8079223854248ba90bc1b3040606b2909c361241119fe33f81e70c99482e22084472407080c8b1520184f2472a8f8c1e5031947a637f86af0c82184a8ecc41b0795472e35082e90146097a09dc045027546e61e5839d236b0fbc1bb51ab875e008401e51a787f20f2a8d0c6a1232f027c13051918a5e46728bfc0151f6145e62a1847aa2e710941c4516da4de207a8adc36722b51e66297879895b308c456c4c5f8602317a462c66911891ea60b887a894a305bc528516b8f16496a8a5c57b253145160b791b896b71e445ad48bb82de22ea6a4d20b24012f5e024916c908f144c6a4483b8f162f5a418c78d247d209e3c79290904b1e4c90b4821858a472a3fac79323b11c563c687148e271e34389413382de04ca098c16f02611dd63c487748e231e34388475d8f161d7204ac173012902460b980908d031e3c34040eb82e203aa073c17101cd03960b880e481d305c4074475f8f161d7a3b1c78b0ec51d6e3c5875a8ec31e2c3b047e78fea1f9a3dfc7f50f7d1ffe41287fe8f9320943e448059062201240bc83b102d203641d880c8ff720ec3fd47df90761f7a401c8471005173641385cc903f20842e6481d903e173240dc81d0b99))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c1f8841b0ee219aa0e4c8530c0a4b340e481df10a6181432292cb0cdd07264298605040606c413e81c91a430f2c675c41b0cd233a61cd847f89821b420e4c6c10996214c3028203035a06c423f81b306d20df434f917f0c7e0fe40e486090cea4c2c30a839d0a2a1bfc1cb841b079e19ac2978771091e12bc6ed41c98d3e3b0c1d6930326624bcc23e86050d3e123c14184a9095e0e2c9a28ec3039248da429c4cb22fe214c1e583cd0a5e33a40f182d10e8e198c053869f0506130497286d099d308246e7485390a645fc94a4853a2fe37240f182d110a60f2c99e841b2662424c0cc827d050e468480748539b92077c0f784cb22fe18fc1f786450cde19b420d842708520f1c3c48d21014e4cc48bf8ec322fe18fc2658ced19d233ac1b4837d078a0fc428387051ba218541d488529a43086c68f8d211b1e0eb41d583a90d12371c5d94dd1a69e12b49a64d8f9b1e0e5a6e4d17f041237246e7d31d03de3ae26e4c3f91d71132e8bf8281099642ac21192fb2372427a265d17f05024c6484886050996427c1f992fb08360e5c6e4839d242e42f2265d17f05024c64848860506fa373c6e8836909964cac85e8675267a19bc20d8427072e0fc41ce87050c25132e1b4917f05024c64848860506fa373c6e88203035a06c40d9827d26a6130436786d10cd21dc41e5932b099642f29a9d303073242f41ce930aa69717f46e45319a2fe0a0410481df03de3b028bfc28103d6077c104820d2632000c9a5802126c2007c8bf534ba6964d4c01280291ec24d9c7985353a6963d5c86f802308462de480b534b805a009c7ab5319a6ae4d4c9af869f03d6077c98e83f307f20784168934b0bda3b7c2119319079d4d2e9a581eb03be4c741f983f904123b329afc0a703d6077c98e83f304124d7c3f25353a6a64d929b3c42316f14d960f581df263a0fe49aa9363802a3a0a9b0c423079e14bc1419327898244ea23fc3af264e11fc1cc535f8c0a43148c8c4c123220e6a9aec0151fa54d6e86f842316f2027c80b535783d6077c98e83f307f20a049ab8ee2a6b30d8c006535783d6077c98e83f905024d4c7779355884646e29a9c1eb03be4c7c98e53518406078a9a7c69f091e123426e8dc6a69b371c2f584e705054d2e0f581df04060784168869f035a06cc0c1826326854d263a487430656337a9a3c1cd00814d161618720a687029c12f5341802e3e8a94dc025005a00a47a490ab2536403299fc42523714ce600c8fc5802a3f12997c27d0d994c9e1d7839708360f2c1f78374a37346e41c252f3891e0dd4297917090a733ac0d98041007e0ddc8fb85270132163442985eaa5c313041c35191a3220a0a962c4ad06f54a5e1668720a4830e741bb4dc78a9a15642f54495875a0dda220c4af06f50e8e053849085071a7c24842818502007c1418441252e0f3423b849d092a14c497d84230836005c1d182811b8e17fc7cf8dc9876a0e5a6e3d2fb083e109c21187272482371c6e490ad103619d492c9340a4834bec20d8605072e0e7490b9240a3c30e741cb4283a52e0a0c1d1828123c200940168f432576426a8f0c28307460a0494b83cb0836108c84d8605072e0e7490b91e0a52f0e8c141929587e60fe475d4c1b805a18141be83f3218a14d494a84cb8e0a0fc2220c28307460a0426084cf09a6132c962909b252e4bec60d841b0852080c7a283cd0882150c82152c58c0a00b48ec839a8997132c26184cf09820a0c1d1828107e637146e1909b0c0a00b41cc83f123c30ed485042838502007c96282831bbb108c1e54283a58a4b8414083a31bba0a0c2ff8ebd03de4782970d2c505020e8c6ee8283099e134c75e81ef263a306a962d2c707f20a041d18ddd0506133c75e52378c5a482e231868a9bbb0a0400f920b0bde17b41d18ddd246e0f2c970925d88463af2905c3a306d237749059237050247840f78ec307964cf4334820324ea1b4291bc3a306d23774963920b899e130c26984cb252e42b46e38dc907e2306c10683cb079a3d1420d852f0a86482c8214ddd9bba07bc91b8281005a18141d183cb08360e5c1ce8ec3242f19d499e92170c2d37766ee9237050200b430291e0a46f377496350c583be078410182d1036209f436887650cd24c9c1e74ddd850200b430284c10736106c1e58281005a18142608399073a0e6c20d84d30746377432283cf0cd6150c3618613246e41226eec02d0c0a13041cc839d0736106c269802d0c0a077c0f083cf04060834168852f0a8606b499781b32615376e8628ddb1bba0fc2141c5ff005a0eb4141839709824bca8f0c3cd03be0784297820305a206c48f08744a4b71d9436843a3850207ac0ef81e105a24c7492d83f324ba4b1416884c1099e134c1d1923f203549760f581df263a0fcc92d81e105a24974962d2c5002a44ec7e052c58406181401681b104fa4ce292ec1eb03be4c741f98203236614d426084cf0986497470187fd21e54976302802d073206b41ce81b32616005492e525b83d6077c98e83ef15d607ac0ef931d07de4b140f581df03c20b4498e83ef003e496c2f685ef06f6124c23c93198a5e1d2292dc1eb03c2077c10182d126320fbc0d681b3099e0ddc1ce930b24b54c661018605005a06c413e931909824ce6368847b0eca4c9e2978744a61719d430b4dbd803e17fc0e681ac9a97) (ReplayFast.packedGroup 6 0x78c16892fd079a14bc3a3866324da1b421fbc1e701fa072410483f70836108c86985fd19d60e6c13e84c122f248bc82943f787ee455c86943f78c7e0fc62fe937083cf079c20f83f107e60fdc99e81df03de3bfa261c24b030d0fde97d842307e64c740f783f71ddd0fc620f80fd03ce07248838e0d1c1619d41f88e0b1c1a080c26190f108462de40e1901f0a6b0a840d443f18cde4cf420d8423084e0fc487887050c0a478430944c3840618140d881ad04fa06cc6758d8f0795107e07e81e709860fcc20f933d002e3fa2261d10721ae082499e83f91dc5107e1f98209263a07bc76943f78c0a33ac101927483cf03f41fb841f098607bc3fe81e707960f3421185431d59079e60d83f30a6a108c1e392a91c0638140f34c1b83da4a523fec4c30c0a1ff4429841b073613048bc8c1b267a419c00b8f9098370fcc8338d951b2e306a3fec605040606b40d881b304fa33ac1e5864507e60f3c33585430f12419c6ca8d8e898714d40ef81e123664c7416883f30986335c21183c72552380c3fe847a99af4a541e78b790a8648fc7fb44c383be4c741f98605218a13041cd839908360e741e792370a86419a20fc3f701fa072420f92b701e64dd40ef81e10986080c98e82d10bda17bc2f883f319ae108c1e38f591b4b134c23d4cd7879e14bc3a587650cd619d48798f5d16f24082261d37503be07848628203263a0b4426784d307e63d6220fc3f701fa072495b860506c64dd40ef90c504064c7426084d3035a0fcc1cc81b3073a4c2c8108f5c87ef03f420f84c30412078c16881df03ca07240c4818d0366064c13e8cd7079a4cf42a183f723b5335e10481df0c8a4c1499644c399ae108c94d85350a8645e41e684c307e6379c6f483f121b1335e97d92ef079d107e07e841f04124caa20fc41f19ae4bec97f90d2883f4dd40e4837d06c635ec20f81e503de06240d9900924ad35ee69083ca99af108c6e44531802e3dd220fc53503be46cc98e83f3078e379c86c81e788f6130c1f841b99af635e41af40fd839203f40dc935303cd07b6267913a83cf077c1018209263a45fc1f7837b06ee124c1d6935b264211da0dcc0fd03920d8400681b903ce07940f78189036607140f68d9b1da507b69698d9b1d51079e1b0800d0372077c1018209263a45fc1f783f906ee0e741d68ed326424b4c992905483734dd402281b903ca07bc0c481b3038a366c73341b983be080c104931d22fe0fe473340fd8392335c0dc81e503ce07b40c681890366028c2988e6f0cea4afc30a933d263619241e583cd0f1a1c1c38281d90af2109c20f87f302da05bc07e8da49cdf06cc0e190e71b3708240ca453186c24b4c29a8e6f07960f34211841f0a620fdc33a930b0c2a4c6c1ce878d0e0e1c141bc87f30926376c6cd43f7813e09e47fe8f911b9e41fa0dcccd7039205f439381e103be0824102931d07de0fe41fb8377073a028c7378eff0cea4c2c8f486130c961c1c178875f10921f3c0dc4e6f87de0ddc1ce837b09264b4c23b847909a60f1c91b809f1ff9335e9ba81c906c2003466b81e503de06340c481b3201239bc9698eff0cea185413c86ff1e0539be73782790cea185437f8eb4a01303cc0228e6f0cea185490086ff1ce9335e0e48361001a4dd40ef931d07f2335c9be92d31dfe47a4350900904f23c0a9bece6f0d4240248f482791d69335e0ef820919ad4dee3af9379a4b247fa9bbc4d308ed48de33a86130d8619aa737ce71008a3ac23fec4c30ff9335e0ef931d07f246cc9ba8369008a48dc7378e711cce335c1be860526ed48de1fc8045246e39ba9bbc5350ffa130c8625375885208349b9c85303bd4dc60ea83b5099606241cb824124154dbe0318092a6db07bc0f0536b8982124c246536986f6124c35a53658aca029414152c383ca4b0a8f8d1f103c148861b39220a6c30c0411a835ea6bf066413e82872342407a9abc0171f69369e6d48da706bd4d4e0f28864a69f1bfc358534d9b324c62995cd9903924c6690e8188a5671a8413a92b2a62f149c07852f384821a2a972c26303154b8e0ea818aa59b133c97152cb808a495a8bfc5ff22fd4a6e82980171f0d4a5697d83cf0a8641823acc7590af21fca935c1e503c1030626980c0a4bb133c1c3523787de0dec2498477099e39aa90bc5fd076a132c064868b2373118c1cb517f838a06b2804c18d04be079492a4ddb879611dc20d84c10729375613c825c9ba3150c9354dcf89a61f8a6e4d0d31b8b005c7d84dc388d6342a690c3f907e63b32265c1d5076a18c2140c39d09820e620e4c1c9000645fc14084cb26c2370c0ef8853085234847a280250046423498790089a43348498793169b8708241068d211e8a00948464d21805a009c7a044cba5364244104819903c609f414382d1234240320e4c1c922fe132c0ef81ef24ba214e1e586450cdd132e0e4917f09960f2c98e84230aeb07bc75e44cb8996029c1fc81c9099645fc9b08ebc839334840e488530c0a45fc0ef81e303ce07b41688dc3267a0f2c1e6841b084e107c297839707361d1c1ce84c10f1e198c36886cb04fa0c2c15881af039a42846ea8371189215d428885cc9b87077c0f783f31d7534864298605040606c413e8d2110a6181410181ad036607248bf83f31b8a370c6c781cd2141363e1f9837d0cea4c2c30a839d0a2a)) (q (ReplayFast.packedGroup 6 0x2d7601b839696832e945d386a916bd2c8671f87671c811e660188b210f3210dc3ca85f30cb20f541e886a10d3a196c0f2836324ae17741a8834924220bac0ef820d069217540b387911a7e34ec6498d1c8f3b083469c47998bba0da42f186970d4612d435087950be61964590835106922d04024804707b248441758799158a390472c8d3f093a08345c947998f2a463c3cc8b8f0f392d0635185d50bc61a74018802f073613fc04f935896430da43ca85f3158319642f385dd0829291e6e680151ab5233e72587671c8d1c3e2118384806300c43ca802f0f2618b438783bf119d284e21484231a5523a610682091a49233e3c98795005e18bc0ea84d690071e543c88b2080731e4c3ca802f03aa18ba018c70f005e1e541ad8351007200c432d81e503ee0d74467403180721c3c67e85e70baa10f401788030caa00c410682091bd634bc6f881d903d2009460e8dcd036209240c640318e1e00e431b8e371c5a179c2ea843d0f2a00c46058b811772182c04584599c1a2eea018c70f0bce175421e8de9007233f4401865511d218dc71b8361006200dc22c8081008a2c6c6d148e9805e1e543c88ac7031237c46e6820903d2291a401c70f007200bc3ca866103ca200c56388cfa30237c2401c35106b61e5433081f70366070c6cd8df088b338dc70d8e2d1a5e2d741068ac10062320215cc3ef0cc100e66f483610e1e179c2ea843d007210a48c784231a56006c467870f0bba17541a88349008a367c58a922b0ade0bac2a382d916ed00e62f385e30baa1c3c21e8de906c200bc3ca835b06a2116401c86370cb607dc2fc869f0d3213ec15c82091ab20d760e18ac6822b38743ca83510692199439487b9022a322201cc4590412179c2ea870f087a38741ae8c0b005e1e4c3c88039158e4a347009219170500e610682050416179c2ea870f087a387401b80391682486447444039006100a474c7930f221e1c2ee835101163254474896702e6117404982bb09060cfc17c813f14252d06104879106b60d446478e010cca070c68981f71bca07a45a044598bce1754387843d06ba302c3ca87930f221e1c5cf8b99173a2e6c22c8ac10cf619f401b8039117e24f40b982bb0a32458c5b982f106220cfc2419293012a003c0754c81973a1e445cf835106921cac3948b73172e04561758c99022a003222cc5e70baa1c3c21e845886bb1c3c2f385d5087a0e74707842306ba2e0422cd231162a392a1aece0f084637a41b485e70baa1c3c21e802f1c3a0d74946820d1a6a00940d684590116320470844598c7e1e4c3c884590cca209c64a88330a2a1ffc1d34e119c96022c3b392af1c8d0d762f385d50e1e10f470e8e0f08460e746f4835d170e19946409219191f1e541ad8351041238040e18d1303ee37940f48b3c99031e4c3ca8c8f06c200bc2f185d50c6e196c90985f90d3e1a648e984fb1796320435486c31cad383e1ce8de906c2179c2ea870f087a00bc3ca87931c3e383c5c08b87251619946478e110c6e484c2fc8e230d321bfc7124e119c4e1d9c9578e249c1f1e548c78bb90c16022c5dd8b151c4e383639581e2962b1e5431b8b149773463c3ca87930f222ee43318bc09bd3179c2ea870f087a178c1e18c0b1bd2381a705c6372411381e7168e1b073e38226f4c5e30bce0f0c2ea870f087a302c6f48e070846382c7068e109c17178c2f383c30baa1c3c21e8c0b06ba382c5c04e078bc6179c1e185d50e1e10f46058e071c1b0fd46824de98bc6179c1e185d50e1e10f46058de91c0a18dc2f3870f0f2a177420a86589c0b389c70c839f1c9537a62f385d50e1e10f43ca85dd1c0a37a47069231082a08445c6c663171938362f185e707861754387843d1c3e0d746058e0b9c164a3a6f4c5e30bce0f0c2ea870f087a302c211839f24624a346f48e0b8386135a702cddd1c0d135e3ca85e70bba0d6c1a884d6964337ac523ca47164134161ad835706a20d246828cf9073e33d26f5d18f0f2a1e4459e8665168137a60178ac7251d1c3e702870f0bc6179c70783c30c7200bc3ca865b03ca37ac6058de9158f007c0d6435d958e463c1ae4deb86a20d6c0fb81e51bd5302e3ca87911816463c5c28663171537ae0e18deb231e077a702c639005e1e543c9835b06a2196c31781d503ed1c3e1a887950c72196c1ad81f71c1e1c3c0f2841b038637ae6f58e03a516077a6f5c3851bd34a3c0ef4de780064522387cde70e1e178c2f383c304122b1a6f3c02f1bce06b46f5801319e1379e2f385d5003611126cbc63907d1365616187229b1f05cc40f881d0f361ec4049833901d533ae000809b0486010266bc5870add306e023800c952b0c140fe4a05952a03d45024b79805a06c2429c21b043a00b411b81ae8ffb148c28d83928e8f19d432643f7814212320f3c69f0aca029424740fd8392079c1fb80fc883f0e7431843f7838a45fc101931881fb07240f3937507ee03f497d8423083e1c16104934c883f18fc7ab921721bd03f61fb80fd21ae08240f182d126bd0fde0e481e707ee0fcc97d8017079a108c297841f03c60b443a38673099607249a68fb0899717f4265441f87ee4bec211801703ce08247d8841b26950fde0e480fd07ee077c4298423083e4d34869441f87ee077c429841b0392079c07e85fd073613048bc841f269a414a20fc1df10a6) (q (ReplayFast.packedGroup 6 0xf3a087c10f03bd042639380310f2a179c2ee85d5069204243b38115004e00ac01684431a0205a447484270cc623145dd8d3b0e5220042b48bb2884f1c9c2ee85d513f22e7440087290ad22e5a08ac45902121c9c01883630bce175421384430d7e463c08a46bf806204242f385d508b2109c22186bf1a021d9c39387950bba1ed43318bbb0e522ecc2b481131002231469d47b58062179c2ea8459084e110c393836319011afe3b387270bba175435f870d0cc62b144fc88010ad11c363ca92348d7f463c33287b888b30424393879506a20d2417586bf08b2322c3948c350cca2df222ccc510cca11645bb442780620ae61b192ca821f079415c41098e4e1e6401883510692109c175810f02121c0e013922082132004393834906a20bac051802f0bce1754221914102d21c0c1248b79021234043858d251a760a1c68c47038baa0d240b4802f06ae097413e82ab005a06b41cb839b09821c0c01b870b8f221c2c4648b9e8e171e448c788fa8e071b4469d410f8e4e0d241a8842705d600c40878249004217742ea8569014600c41b1921f01120814018863f005e1e442f385e30bba1754221838107361c0c27f82a311d22edc5b18b9f082a08b43548211078e38c2381c3810112022c3c887870542033c06988e9128a297c5db8b63173e05c428c85a50af220c422786cba4b2206a087c5dd0e4e17542b4834906a2109c17580a3011608143cc803106c600bc3c987910bce178c5bc86f304ba043c27f813b088623a43808bb7173e1054381821110162b341e3916e821f1e64393834906a2109c17580a30f2600bc3c886f300622de41b1810f004e487a087c5dd0e4e17542b487910bce110c474810f176e38d42a08e3e884f1e6401787930f22109c379826122ba028c04f870c884f00c41b1802f0bce178c2ea86cb084e00b4150870b09fe0e6c22192cb0e1b177439385d50ad2178c27f8b7b0f22329c61982d91b6e36a42698d6e8e17109c0178031005a06b4102879926861c0e3ca85e70bba10548e986608897450c38680e2884f1b2c3938031005e179c2ee85d506ae0d24155802b084e0824225856f0ad245049108442884f00c40178df1084e37c439387910bba17542b48df5089615044748c33088e0b646c946cb8e4e00c42ee85d510020a8c2b4844b231e082438544598cca2d7a213d14108361152140d2c70795081601883630f3200bc2fc86370f6a1e4c3c885dd0baa0d6c1ab83510692109c5bc86f3040a38b47238e4b1bee4a343b38109050e06e48ad85691c7215045db4205806200bc2138b790f261e443cc86f306c617e431b8795040a38d472e8dfd04122e2c22a866308b10816018802f084e2de41b187990bf218dc3da835b06ae08141408b8b0ece396470091691bca075c0da8b0b0d8a2ae2140c427005e1e640188b7906c617e431b918f04122562102c793005e1e443cc86f300622de41b185f90c6e1bfc5dc82050e02009c5238381177200bc5bc828116d248341c593291c6d0a06017870303221b2c1408618948f18dc4acce010e1711546f847038ece48521c0cbb90f2a1e4c3c883808e032ee43c985e70baa110c4748b9a884f00c41b18799005e17e431b87930f22109c40086f10546130413e870124ca37c2380c70124ca3802380c67d24ca37d233ec54108f5109e13e803106c61e6401785f90c6e1ed43c985dd0baa08142138e451c5a391c72586bb255a1d9c124856908aa463c225442784fa081401883630f3200bc2fc8637084e39648b48de50a7700546b5442780621e641b1802f0bf218dc13e8205084e0da43c985dd0baa14ec72b8ca90d764ab42a08455049215a4628918f0cc6112a29dc767006211548c78b8a884f38c48b48a46840b00c41b18799005e17e431b87b5040a109c71a820b1c6d109e01883630f3200bc2fc86370f2a109c72e86ff17720f2c36683ef0cc207940ef86652482184a213c7950416335422a918f1772109c0f1870b0e120b5c29d872b0cf7198c5dd453b8f0e022c044867d0cf61d3c3a887f288ab1e541e583cf07de322c935866084171bfc3b386cc840b00bc3c38ccf1c5a391c7258767011602243a787510d9a1b4438187010982081420d84290736009c69a420587960f3c90684550a76082c10287f28f3300c4017879506b60d442f9865b0f3200b44ac81ac8f332cec3cc928917021e542f9865900621e4c3c885dd0baa102c3da869d0d421a8c2b48b831bfa37dc6f88e011bea1bfc3b3854119752e0e1048b3a97031a5c59d918f0f321e542f9865907de385420583cb1c612cee3cc87950be6196401887930f22178c2ee8b8101122f043508b3b10021a445c180310f2217742ea840b0f6a15a45db924517171e4c3c88bc11716022a59dc7930f222e045e0808b0f3200c459d8e170f6a2e2c7234b3b8d422e043cc87950be619640188b8f08161ed459d4b8b8c160ebc5c54b3b8f2217742ea86970d4615a45db8ba5167638f25d2c7930f222f0404486a90dfe2d8c725825108952e3e3c98791178202242f185dd0d2e1a8c5c1ce15096a35925c0c6a10f321e542f9865907de00c434e86971702386472e8e5908161ed471b8e4b0dfe2ee41e54b818d3a1a8c59087990f2a17cc32c85dd0baa1d9c70b840b1c6a15a42a0915296e72ddc5afc72b17691e6601880210f31) (ReplayFast.packedGroup 6 0xd5c1a48367014a1214083810302162aa418e815306ee02dc63a86c50d862fec65282ab238a140a242c3ef084e0f6c3a6807501161ca43958727073a1e543c98c5106ee31d43618c27090a115435c8c2106d6385215ac83f0e4e00c401785dd0baa1b0438882b1056a15dc2b483670df115de3ca8c5117f6142e1248bce87b7109c03a808b0e4e0e7401787950f261e443c385dd0baa32fc43685150f3a15a465a8c8b0b32329c61a80f30c92192c1f784530aee0ddc1ed89f9145a040c558850b0d3a1bc24fcc16f05ea016c8f6450b8f0e179c2f185d502da0c743f8927302aa054c02e80b7088613f42858e1d244a45621edc7950bba1c9c2ea8569196a15dc65380f3011616643c98cbf0f0e178c63a876b0d8a1b0c6008cad09fe02dc06780d312fe2ac40b8815307b617323cec7930f2a01d465f886d073a109c017879d13f217e434a864907de0ddc63a86ff148f38c41f98e1493f317cc3ca807510da00bc2fc872712b300c431e47b9803648823cec79510da1ee2213c0750e4e00c401787951c5e109c436879d196a150471d89590df239424acc76701151e763c9879500ea109c65f808b0e4e00c42ee85d50ad21e7472886ff0d863934656869508aa1ae23cec5dd0baa15a41ce8031005e1e4c3c888010d363884378839f08aa47dc7094427806238bc03a808b0e521cac213407580ea0e74305879d0cea2562438c39d00620e7c438495980621c9c2f385d50c7a25648b0843d24322e1a4acc031005e0d8c47d83cf0a8217e43518e3a919300bc464838091f700bc20d88c917711e76305879d00e921c61bb8e128f3b1e4c4388791198a00c433a879d0f721d9c72847b98e4e00c401786f98d361be23cec72700621e4c2ee85d51c7615a42a08cb880eb00c433a8e2e80631ee403a8795006238dc31b879d0cb500c63dc80750062080c3ca835b06921e744ac82d105b2368c05181df19fa07a432d8dcd0be6098410c819b03111f1e6fd91471cb1043e0aa80930f361f1a05ac1b5032901d6087802f00ea0e740189225073223ec05a85e70f721754221807300f20d8c00680c7007923ee087803100ea0e7491280b50bce1ee42ea844300e6178c1ab80f1007923269128396821f00c4101810f11f62c54713410f8846043a03ac8c900e925161df862c80eb1ee403a8e2d128a02d420d807513f102d60189225016a00bc96440b58f7200c410187950bce177405a49f98f72043c7164945821e1ee494248c980620d6c1a48a070431135e0cd821888b3009490f4075919201d222ac5dd0baa11f42b4407593f201d2087c03104061e5408783ca80eb2b7403a8e5d0bba1ee423985d50ad21154018820306b60d2426b8e590dfe087422c81e30c32150c16881b31b76291c223827d1b0e134c54d44d780ea2b7422a803106b60d2410c821d004a1ee42ee84730baa15a4101802f0f2a178c22c81e303be150c16881e51b7619844a2844707de386427f83cb09ae0e649154add80ea27e47208add1cb24ab4583ce19002e35aa56ec07513f2397422a803104061e5437f81df0c32184c0f281b30cc20fbc1e58a470cc64cba4fcc03104062c5222ac7b908aa01d44fc8e36958b09f4131825c93f318dc4fc44558f7201d471b83610c6e08b6017918c80eb115403a822d05a225669a88030845b1ee44ac88fb1c6a1bfc3b3822c92b31ee4018820311f638c490e84d690df1bfc71844d78f2a19841b98c78845b08b42ee87b90e4e175456285690d9a1a8c8af422d8f7221ba03ac4550e4e1ee40188b0700ea326455c822d03362f7426b87b915ba25645854add8f721e4c645872918722566362886f91f638d226bc7b90e4e115403a8c9915722b1447d89590dfe38d2116cadd10dd01d62f185e70c120f0c5838031244a0d8c39387b90bba17541ad83510692003410e804500ea135c175856f2422070c56e822c960f468c018486f90de322c5844add8f2a1e4c5838c8b0e5230d461c860d15b92c1e6288b0b0c1a2c1c3958ada96171e4c65c872b185d08b61168ac50f22046c41b92b11b652b163c987911976322c61d4ac18bc61754053809f09fd2ae61a883492479291e017835b0692087410c8025035d27e63dc8795158111563dc8a470f72115447d8e3088ab1154956895888ab00bc22a803106c648941cc87270f72178c2ee85d506b60d441a4856909fe2b144fc8ab905d52b163dc803106b60d246538ab9827608724fcc791181231543958c5288ab11544fc87b9148f1e4c3c888fb1c6a1bfc3b38c5c93f31ee439385e30bba175447d8e31255a15a427d8bf9181a386a22ac45512b31ee4018820311f63824718921d128b1e543308c7907de124c1b848fb8062080c3ca81df03c6079464591710cc111563dc88fb1c6a45d422a48fb8062080c3c987910dfe316c7068c5c919300c495791a2901700bc3c98791098247cc6bb47b98c721ee23fcc14300d11f6e1cf83848f731f6c3cec1e511ba00c2084c41b086e1e749064031821218e401847b5841e06523ccc79316811afe24e8474840b00841cc4109821218dc018c79900620d8c01785f8821304241028e190d7e00646f246bf806200bc35f802d0ff11afe018810906c61e6401785f90c6e08143ca85e70bba380410480b583be079405a44598f2a0f3c1e6918f021d109e0f18115a31e)))) (q (q (ReplayFast.packedGroup 6 0x124c0f591691b9637846e983db899e11da0a9c5e70baa10f40ef811580620d6c1a881fd1bd5041e70d81071c6a00c471780750cea022c30986c3070d041e70d80750d3a00bc3c9879125c21bc2081c0311c5e00bc71b863d0ece1d342fc8e350d2238c203ac0750206179c2ea843d0062041c30485dd084e0e0410180310f2a1e4c08a91610cea32fc99e864703bd045635f8380820f0f6c03ac39d00ea041c0a98e3723b204520a9c0311caa0fbc1bb8152820f1c040838103073a00bc2f385d51192110c013867511f647f430a8203036606b410483cb07f233c2380c5e70baa0e7408188c90886009c47d81070cea00bc8fe8615040608240d981ad1be10dae34f87930f221ae435d847d04921d12083c39d006200bc7178107005a0e5c20d836b0d7f080c308c79103c64cec1e7450b8f22078c99d847a86d700c47178107005a0e74017839708360e640d8827d098200c43c98791255e1a847288c650e8a092435d8a9b1c99041e08180311bf2451c1b1835b06920864380804511bd040e03a80310f22040c297836b020e39546fc882d0e89041e285836b020e040c03a839d0d7e38dc01780210c224a4235fc52f0f221d1435f870710020ba48a38d930a8637d2383c707228e37f48b486ff0f8d1c1e01785e70bc6175438381150042110c1cc922109fd1c1e1b1802f0bce175401583970276110a35fc82d1be118461f789ff02a5142e305836b0c120d6c1ab81d70c221e541a8803103f2192455b445380620d6c1a8824903fa06321b5c50b073a182c0838363005a00bc1cc836b072e040c28a80750d7e00f41a8835b006207e404585990f2a1e1c2f385dd082e192404d8b53163a24e459b806f0af20c6c0b88453001a208c56088590df31b043ba46bf8a160e74083802d005e0e5c2f385d5007a01cc221467f8d3213fa285c39d020e0d8c016802f07320e5c2858b79255e2b0403c800c8c9348ec0f581ef19d9142e1ce8107005a00bc4398398890317741a88045242101e62f385d500f2110a1b5c02f056a070c43981ae820f040c297802f0f261e441b583db0e8a1a643799137020d0ad600f82b4820f041c240850a8aef029c247450b87b61e441b58699005e1e4c37884c11c6244ec711448187b6040c1ce84811c36121428583cb06ee3052285c3c7231e4cf2242c5e70062177420b44818bce1754081843d0c22182c30480310bba1204213c417084d1206018879506b60d4422a8481078e324457886a90c8e2f2c9308b3c89031e542118c6288ab0fbc6ee43db8c1201d41ce80310bce1774702841706ed0dae305808b00ea0e74304836b1c0a39748fb86ff0d86124c72c92ad08ee39021b5c03106d61bfc1ed8e211c46386c8b481c887b70dac1d0860b0e0e040c29787910e8a0b4428a839d0c120f6c43881e106ee07bc6824427873a0ddc70343db81161664018878707de37747178ccd0c9219fc32687730af20bdc3f9436b8bce175421e860b0116040c2cc851500ea1e543c38cd51c6a38948ba83a1192215e43378823063621643ba42b583860102083c0310bce1774710841710e1040e01881031c5e0e7408383cf08360452083c0311c4245c443841038c1601d41ce835b06ae0d441a481070c92192c1f7837702a607bc08183f319e90456017813c820718241ce83ef06ee1e5465a802f1c0e38241b58c9f00420e64260847d020638aa083c39d020e0fbc3238377022a38241fe8cfc822b04540ef41539c6e0fcc70c4107879a041a09ec021072d041e03a8e370c160e7401885e70bba041c20991f7092604f471892ad08f238aa09ec493005e1e4c3c886ff0d5238d434c86f30de2130409e84751c5504f63ca879108fa142c3a2410780ea38dc305839d0c1200bc3ca879318da0ddc7038e0900420e6426081031c561a7c400847d0d7221bc71a41038f2611d435f8493232638c203ac39d00621e543c985e70bba175439380750116109c1ed87290e9a040c083813d082631b42b48153079a4aac71841538f2a179c2ee8031082617546368569011600bc3c98791090211543788c6b0d860f3471a413da3ee054c09e849306d24ab415a84c108ea0f3471542b5811600bc3ca87930f22329436184cd08f232a20a9c7270bba17542b492ad027b0f34718410780621e543c985e70bba105c6384103884e0f6c3a68075073a1e543c983ef0c8e040c5a8837700620d6c1a881f922d2291a081c3db00ea022c39487270bba17541a88349020603cc2b782eb18a1040e1ce807507de0f6c1bb808b0206168c083808b24323822083c4270c120e7403a83ef07b60ddc04581030ed231d43a687930bc617741f98e071c6220043488d328207109c1ce83ef07b60ddc09e81530a2a114c3a987871036040c8db810682a7332c1f98ccc827b04f46d141078bba1c9c2ea839d00ea109c04583db0e521d4c3aa81070ad21d34304802f0f26054c1f98e071c621a5435c802108aa0e620a9c5dd0baa15a4045802f0f2a1e4c3c88e091c2a0fe434a86b9026611543788a1f0d8631d2083c3ef0f2a28941bb813307fa0fe47044103884e0f6c3a985150f0e114c3f8927310460fbc3a6807501161ca4393839d0f2a178c2ee85d5056a041c2b48c5106ee040c63a8aa90ed61b0c0a98ca5016e13fa083c3db084e0fbc03a808b0e520e743ca85e30baa) (q (ReplayFast.packedGroup 6 0xd6c1a8834903fa0bac3aa81ef10c603ec5944863930e293407c8a48901711f42b548018f2a463c5c64769815e00e400b89ff1c311b3e03a80af020600c42f385dd06b60d4402281fd082e026c8e38d131a7e1b0e0f78a4b116601841e54611816e17541a4816502d2011401c8363020e495a285c03906c6041c006436b8062179c2ee8075082e0842140c13301c606763cd87ba80eb00c40578e550072041c081802f033a38ec1408075014e4642140c0311bf20a048a34075806202bc72a819d1c761a7c017810700ea06c4901915c80eb02bc0188e55033a38ec05387910a1614bc3a2828305a20dac03a81e08a17040c05780311caa00e40ce8e3b005e041c1e7841b231e0e6c0ef836b00eb393403a864885031e442b282e90e8906760818031015e39540ce8dd90c22142c8c782810ed1184601c8031015e39540838103005e13041cd841b0d8648b430846c3820602bc0188e550d86394401c8107005e1b3a0cec0310d8639440578e550072041c081802f22d239340ce80750d9f1304269839b1afe106c150924f0c21067601880af1caa1e446fc914705d21d14297819c80eb00c43618e51020e00bc9258e4300ea1bfc30c92c10d9d1b0e0188039100238ec0578e550d3200bc3c887930de21304957922d0a15084636182108eab1e543aa8b35169a19045a5475583ca1e5489e887087930fcc1b8411182220f22057c0af0062179c2ee841713fe00e2057c0af020600c43ca85e70bba104c43782110e52207463940af820602bc1e6419d820600e4083802f079e044620d9189073502be081886f00724c7c1e6810280730444431818f015e00e49464111815e044401c8e4b10c6063c08185e70baa0d6c1a4843d04324a14918403980720d441ad803103f2040c01787950f26179c2ee819d0eaa18b41df841310de192458b82110cca2cda3aac19d06a20d6c01881f9015e4a1443180af0062390c0c78103251a45541e5419d90c6063c8d141118222202c4319147008a063c05781070bce17541ad8349087a0864040819d0eaa25620cec02f0f2a1e4c31780370c59044643181030bce175421f88db1426063c1ad8349042e00c43ca88e902222e740ce8e209427284c08148db8bce175421f80af02064a1455b480b90c6451c01c8045015e041c3c888db001a48842fa85f71c72202c626874091b7218c051914690c7179c2ea843d015e236c4318df6956f00c4721835b069234d410e820d1581218e56e8ab7006202bc72181030f2a0d6c1a8886303f22cfc59e864107952b760579284956f02bc0f28a310ea9236e50387930f2a00bc31781d50f2a00bc3c9862d1b820efc46d48ad947e2bbc03088ac820f008400f835b0692086400f810703ca256655b8103015e256401787950f26179c2ea843d15824a348ca928a95831e540ce8b9c956f040c2118e0292b300c47218e2122c204420cec3cb0c822e62083c0310bce17544ac801b156e00b4057843f15820624925819d1a6a390c65581068ea700c43a94ab7956e2b064ac802f0f2a1e4c01080af24fe1d5255bc0210312006c1ad8349042e040c01880af03aa34d47218e1f251a455495d49f9806239440f78d0e92b3006c41f4103820625640578a071c59256601885e70bba2564704841713fd256600c8dcd0206218e01787d586ba28c4101921c8207468c3ea8df1005e1e543c98103015e2ada081c0311c5e256433d88631be20d8c01389f91c5a19d404581032596451a4fcc02f1be21e543c989f892b337c401787950f26256455bce2d13f336643174959883600c48fe8e2e90c727e471b8df11a5e081c1ad8349042e00c4717802f0bce17541a88959088619ec3a68e3122d21a5c6e681f90bf207ac431495993f22562523c79501162eec3948bb293f334bc6f89147165e48ba49ccc3101ea28a246fc4ef09211f1e3e38c70919303dc52548718f2a357a437c35b06ae0d441a4886f07f233d41f9886f8062384c1fa8d0690db0a8406b483f8bce17541ad834908860874401482d833a086240ec66307951f1e3c98c770c862ce23ced1ef10391dce01681ae8ed30064709475580622b7c72147539ca207ac6f0467b81121e5433d8b9c8e0f050410180868e03391c33a864a8d87022c32080888d7f022c044867515e5185607987910bba17541a883490e4e151416c856d05d630cc5b88c508c2701242b183ea899b29fc53380bd1231109e3948a8882a719143218c12822b00c41ad835103fa34a4083c20d1ae102be0a980af020e00c42f385dd0baa10f420b8115084e0fe467c411586b60d4401881fd084635543ca8114884f00c43ca8c4318e6318c3a6918f267a48aa0a9c10702a6109c2f3810702a6388c05787950baa10f408ac67508463244323811523f9109e6ee8e22815f054c03a80311c9a00bc3c98791084e130405786a3014e1bc472886ff091a124c30c86b30366098c0c58bc8815f00c40578c40884f00c41c38e2082a7041c01881531c42109c95686130c2a00c401787930f2213042668c408c2b00c49568e3b0f264ae41b9847b0d7215043498e548c27054c21392ad23ee124c0188e3b015e310423b44278062054c70980171ac5054e03a860900621e542f385e30bba054c21392ad08260f0c30986450c8e315a309c795187a190c61f4427815e054c34b87930d72) (ReplayFast.packedGroup 6 0x2b640c9411584fa00c403c802f255e0a847288767022a0094674808b006235fc7288cd10f261e443c385e30baa388428184d916aa32c45d8844f03362b645824115806217541ad83491a6e08740b48d010e15041e5be8b7f0e522dda057c031011e02bc8b48e4d00720d9401785f907c2106c03c8107022a492c9578e431ca2082c906827d040608340d88de71a6d0456018922d0ce2383403c4107806200bc3c9879101121d9c72886f3255e09f46fc922d033102be018808f00f20d6c1a881f9015e02243b38e51255e468c9168107163d02be01c8365005e17e4018835106b607e41ee80af020f00c432440af80f207843c88c8b0e562d3a047c03906ca00bc2fc8079015e322c047874d0e52022c321803904220f4c083803106b60d440a791690229053e03c803106b60d4435f924b022b07e46f581dc820f01e4018802f0f2a1e4c1ad83510692086440181f922d21afc6fd862f04123662047c079015e322c01c835b06920454047821906ae0f4c8d481e503b9023e08a807901121d9c0578c8b0a5e00e401787950bc617541ad8349029e023c9578253148e30d4656821d1572140c27f8047004a10dc1cb848f020e0f9a047c11500f202bc645852f005e1e4c3c8808f2506094a047c07900720d943ca835b0692291c61a821d0276023a0a7c11500f202bc645852f007200bc3ca87930f220d6c1a484c10de2094c5238c35043a023c012814f05421b9a0a7c4c10f2a30d455c8491005e1e443c986f1029e0e6c55d425380f202243b38675119e492c3a981dc829f00bc3c8879309821bc403c80390f2a0d6c1a48a47186a087455c843709222aea08ac07901121d9c0578c8b0a5e00e401787950bc6175410182090cca08348c78e1d186a2ae408a92af1a7610dc0128e2503620a842818cad09220fea08ac039005e1e4c3c88dfd11d21bc421b84c1071237b2057c07900720d9401787950f261e441ad83490bf204540a786f3255e09f410c80af22d2094c1ab83dd176a199465a43579c3a19ea129c0790e9a49946fd40af86b60d240a792af04321e4c01787910de609f401c83650bf200c41a881f9015e200c0f592651b81053e03c803906ca00bc2fc81150ece320c03c81150ece00e41b2879506b60d248b48e570e9a053c65a91a507c60f7470e867b02a70864602821c829f00e41ad83490cea199433188cf249608645ce83dd1769045601c80310f220d6c1a8834901160224108864307a60f5c6468b4f231e07e45db91690432492c35f4107873a124c1f7837306e2385a081c70d011502be01c83d307ba1d5203cc02f0f2a1e4c5838079128a392a046c6172586193203cc35b06ae0d441a4853b1bc600c4583807906ee0e7404686170366053a046c0310cea395203cc0311caa0fbc68981ef0e8d01d621b83ec8073179c2ee8031082e02bc2428039020621bc01c8363005e041c129800d011a011435085f906b60d4401881fd090201d4242821100f2040c3ca8115228236ac03b873f02a6339c0f7850a822b01e401c86a109f20d6c1a8803103fa01d4242821102061e5428581ef0229142e40e8b36822b040c03a810701fa343a03cc115090a01e208ac11500ea040c1fc8ce280f301d410885d50692094c285864702ca00c43ca87930bba0d6c1a881fd242201e43e34647822a01d408180310bce17742ea835b06a20d24022841719c607f40b48d011a320fe43614253813e094a322c4a108f1094e08a810300ea041c05380a304a619fc07e8d8286d7169c18e920e822b01d41b5811500621e4c1ad83510c8e190432281fd16ad191e03a836b022a00c43ca879306b60d4465f864703fa2d4233fc02f0f261e448f9436b8d8a040c36783ca84a700bc3c987910bc617742ea867f06d615ac27f874504a61bca1b5c00706d519fe2f185d50d3e19fa367c5e70bba00c42098039022a0ebc47d46c5822a1e543c98c7100ea084440e81028c23266405c890888a7263405d8902878f280454880f5181d02be05787691ad5045691981150a1618441e38c991572046c43843c7816e0454285836b01460d6c1a8803103fa179c2ee841700ea00e40838103005e1e4c3c885e30baa15ac3a2875504a61a8437984ff11b60e6c2a1841b12b10dae01c8363020e459208ac36b0c2248cc3678079008a02361ad8351006207f403a85e70baa0d24221821d011a336c0f7883e811b01d40818429022901e61ad8351006207f42f385dd082e01d43c880790e8a14bc0468a1302a71e541e3845302a63042229c795140a190c54980f514050f1e59489bb01ea292a046c075020602341e64079a28e0d6c1a8803103fa179c2ee8417020601d401c8363005e0d2435085f90e7e1d54400821900f24abc1e38db7011a339c36281c903de114c59143c786b60d4401881fd0bce177420b83c7142623221e3c35b06a200c40fe85e70bba105c03a81030f2a23843238645078e3242470c79516662a4c07b8a02900320041ad8351006207f403a85e70bba105c3aa835b06a200c40fe85e70bba105c083802f1426232432488e108a606c2509c0310bce177420b8039020621be4ff886e919323244dd48018062179c2ee841700ea040c04688010795256604683ca91b7040c03a810701fa38fa367c6cf10e302bc68980310206471c2ee85d50ade36ec2f3841700ea))) (q (ReplayFast.packedGroup 6 0x127495e43798b1247dc233837895e709e434b86bc95bf0d940528bd70ac617cc2484add84be0af41304ad98c761d0229dc31f031a14ec0c543e188be1a7c0ee869f05060f842474ac1895247da55dc49f08f12ae6172829f22b92ade11685ab07d52a4e2fd91be949b17f41d686309493028c9134a4784f2062a509c39d036618ca503c17b02ea2816013843700fd09be0ba8179014209ba501c7170d7527e63a6864e92b31ec4952494585f21d7a481c5e50bae180c302850291f705ec0bc81b30085202e16282bd035d02162c385a91015020e0418001010923a60228159088e0274470c1170b1604fa09ec3b5027911be01d804108de342a46dcf1302863e1244fc89f017221fa0ffcdef050e35d20fdc1fb069a07fa467c2bd03152326020803b0a3a11bc03c487186c60d94231843c90df0aec28c80e90a0b4a7404945018a0a1744280486d8a3a13ea41fc05f0632055a388c2bb0e2120f605386a3107e09840b0c1610646059c275883c907f1a8c05383290a22059c41ec5af092120b62a28478904306c40d7825d04c20c8411b82c504ee00e240ec5230a360e62401c5cf0bb6110a0fac1f503e600e2400c32b0b661bb43c247f5808e10dc1f447c78d5646e434647998476120435583fa8f2b1aac3468471007d1e4e2ff86308f23180c8e7478789a211da3b4c23f03111d560e1801f0bfe45fc3a9c18b146206bc19382bd005d0ad600f82b5058e062a15ac03b18d20ad2386c1c50592062a385c5ad0e7a1e021bcc5a900f2147428d83788e030e5c1cd85dd8b521772373c6cb0ebd1b3e2a084788d8b164409f46c38b1e04fa0e9c1d303151afe28d85028d631d3439943fb805a0fea355c46d0d1919fe0e1867b83120c040c54679838a062233bc02d0735193637986fb0a3e1c92324c5b70f05191e2db87848c2f0b2c06b4615803e072c0d445eb8c0a2de22f3c541079d178e2b082828bbb147408445d58b1210522e4c2ff0216484229dc2bf0a15144619480d30b6a05a2285c23d05fa00e227cc1c50bfe18ca24cc17b02f2007c24c44b582ea05e44364499838600ea242c6a30919088624084630d1a10f411082470b7201f2240c46304761a321fdc605072d0f8e2f6865f0cb611a434643e18a360f5e2d88078870715841f543818d42097a1b8c3230b5e044c0b2435f84f2096a1adc6a104b90d5e023863b07d50d4637193448693147c39142e18b82171c2e4872b06224dea158c0a109e21a6c2464253859a1fd2128c58524b246dc3b082d9026508b62058d9684231a5c13b825a83f314b407840df81be17e430e868c81bf194c34540db81b6000c06f41dd8b121634247402f805e4d820c9c02f25f1054e0178dc6822b00bc1704109805e31ea081c02f1079023e0178c5e811700bc8fa4089805e208203cc02f0bd500e6017835e8063133c1c1402f807200bc31d8365045900be04786970206022403c8031011e17cc01c83510692022c16882eb04aa1a7402481090e9a39440178737241a14bc20d83ec805f00c40178203245a08340d880251a6d042601c834906a2022c1758049011e1a741688079020600c42f9802f0f2a1e4c7268e570d7e18b439b839d0a5e0fb420d8109070a388a045c079020602240458031022a393432186bf03be08245038dfa822b01e408180890326322c018808f00720d941ad83490e9a0b646d7869d022a012472881f902a601e4081808900621d340ee8473011e17cc01c802f0f2a1e4c3c885e30bba2f0435386ff241a2ea4721841b096a18b41b983e883f3040c04480790e9a00c4047869d1ca20774239802f0f22178c2ea8203245a083469b80250362093415084ff1afe134c8c28bcc8327040c044808b00f200c43c8835b06a20d240c98e4d0c861afc59881f9249608646fd820b84122dfa0c9c7930f22040c61d808903ba11cc2f185dd0d4e12e46114103811e1a7403c808f0ece040c34b8e56820700c403c87671ca20774239803906ca1e541ad83490e9a18546db8049014608441688193041609445a9875303b2040c006882d031109460188e51005e1e543c9835b06a207940fc92630e01082e05180311ca201e43a685e30bba47ec1b8419380f2084416982d103ba11cc3b386151b6e028c0188e510e9a1dbc3b6802f0f2a1e4c1ad83510cca19dc33c820b0c5e06cc128825904fa064c6fe924b033607e43a98b1e84a3023c0188e5100f21d3466a878706b60d44131824d0d6a1ac428884990fe60ac40fe89f916490846047803100f21d9c728874d0f2a0d6c1a4821104a230d4332825304322df2108c1dd00f21d9c01c84730c2a36dc02480311ca21d3410883570f260d6c1a483710cca094c10c8b610f321aac5df43718f2a1e4c65f8bd30d56327a1abc795005e1e4c31686a500623944239808f0be601e401c85e30bba12d41b983eb0a5e30a2108c03100f21d9c728808f0f2a082c3808c3503ca1d4c128818c83bb023c35181dc841719d446741dd83ba023c34e8b2083bb022403c8031011e077471d874d0d2e38f20eec6a3011d053e49c8aac815f03dc4fb408f811e02bc08ac0790062029c0518e3b0c2a36ba057c031011e00e41b280af245a08349438d36815f02bc018808f00f233443c8878706b60d240f182d105ae0b4c130827d022a08646fc838102060d5c3958b9f089e) (q (ReplayFast.packedGroup 6 0xc5441b89dd171a29644f98b7b08ba21ba061c0c30bd20d6418581790186255c1468c2f0a320aec3ab817713e205ec4698175150205ac119845d0f52038c093812b253d1ea60bc895702f6234c0ba8a81029b05240a2886e81c7053422e82330fe60cfc094812d09064a4c071814301cd0536119814c8dcf08cc28c82bb05f21b9c0a6c14d0296051c19f848325262de2373c2f90b0a1174119851905761fcc2e68149028a258407181250f510a363ab80c302f2255c0bb89f102f6234c0ba8a8116be17941aa816b0f660a3415b82af05662b6c5ec8bc716c22964616883708ba169c373872104a624e43608c090b0a145c1b546e782f2255c0bb89f102ea2a040b586a50d6e307c49c857f0a261b9a3abc0c30bd20d643c7830b8d1630b2146c0c30fa21ecc146817912ae05dc4f8817b11a605d45408b5f0bca0d540b5834f06b20cfc8ff92a50b8e49643e78c090eae2b6c1858725127218243128585107606f4616817d0c860804596475781861f443d9828d16be1d5a3e8c175150205dc18e8315106e29645ec47b382ee030c4f8817515020be449c475782f2255c0bb89f102f6234c0ba8a810bca05ac19f91ff24b2171c604830b04a5171e94984830a2e1fa2185c6a5127216143af428d82f6234c117823315b62d8461640c396be05ec0ba816b02ee249414680f505de228406185bf0b8e1704289850d0a2e14645508aa515162aac1858711106e1c4c38a8c49045e08cc520884115511c562f28175056e0acc5208a650d6e094a389c5e506aa05d442d884f0eea1b0439086a513f51c462eb83470db61e12185c17502ee0c2c1888a6f061b296441b40c382ea0a3407a817b11420bbc492835502d605dc1a7830d148208bc15b8713106e2e34554878f08ba1c441858a6f14b22aac3068757253e025405587a514ca47bc3e7871501861a945f04757856e08bc0ba8177069e0d64029812510c603ac10087b302fa1f440614711856e08bc19f871109061d5a389c925056e05ec0ba80f5114208bc177816b0bd20d643c483110e220cfc0928483012a1174513430d82ea0a3407a817b114224945af816b02ee1c4c1868333055e0aec5378aab16c22aa422e8a59106e1dc436086e3154a167c3ba885916c6208a3b8c17502ee03d452c883702f6228422e82ef0bca05ac9a28b63155a1d143528e5b0ebe21343b8882294b3175c1a389598dba1e12186c28d01ea05d44ac830d06162964537819b14530d641a3821892b30a3407a817b02ea22842f4835912b208cc513c68b1551256614680f50e2605ec0ba88a105de24945af85e502d63124952833f109e1ec424187e91516256455582530d4a2d8c4fdc75f1559256614680f502ea24940bd88a102d61c4c17792a50f620cfc24187e9151621045548c49109e0a3417780f516be05d40bb834f06b22d8c556883b0ebe1aa43218a6524c2218a420c5e906b218a434747e988b61e060758757824a0252389c1750f1e1e345548b6115550a360bb828d14511c46117895901d50a360ba817713360c3c0bd888f124a17a4178828d144e0aec28c87810e2218245c587450a320aec3c585d702d60d1c62488410e251c4615d85190f021d143c5817702f6223c2eb816b0bd20d641a3868f144a08cc624833f1082120c94987110e271fa43894711909e05dc1ac85e90d1e28943a28b5f02ea177c30589fb0e221d743b086ff0d4e16047278a17078e1a641b991d10e911c460bb83590bd21a3c512884102f6223c22e851905761e2c0ba899b02d61c442e6814b028e038c00780e68e2314642eb83470eae1c443f4c6c10f091e060bb817516be175c2f48359068e394c3f48781106e2e3c304868f170d2e3e0ba81771336169c3c5817b111e05ac5c68a250466117462487f310821d5c38a4b8d8bd20d6434547e98f1605dc0bd888f02d617a436087e90c121c4c4208c49171708ac11989bf25e628923f4cb5f1ca605dc2f4835917151bb634e80a704c21bb461b428d82ee2d7c2f48359051a1d1472987e917171a3c7248b878cea28925c1c6b7142d1fa65af817702ea266c0bd81790fd22e0c315803a970705ec0bc803c8fd3006c00e8d3d02863612146c5d7068e1e14178878b02ea05dc4cd830f02f6223c492816b0bd20d6436086dd13c602e4157868b144a08cc3f487dd05192d7e2eb83470e4e1e0c5af4b81846611743f94b7f82f605d444c823315052dee0ba8177150a03dc4fa40af82ea05dc057490582ea05dc0bc890501ee24625bcc0e3024a039a5b4ca2701ea2aaa5b1c0f50b0a2ab2492c17502ee05e449280f512151e763c682bb0a321e743894b618bd20d64313868e96bf05d40bb883716a62d444f88c3105f22a042d3831d02f6234c3c485e906b21a2c616866504661174083817912ae05ec4698175150205ac1ac83470432087402e8b5517b2066c56d82b716af024c3cd87ee96ab02e4157930902ad2d4e0ba81770e5e1cac0a74b5182ea05dc39480af815e2a1a5a6cda1169733941fc8dac9683133c3f14b3f8b12493259ec58b24212cee9408fa89673028c16e825e8fef17c43fb4b378b5213f259ac20d0cdd034e06985b502c92cce16486b70e492ca625884b300f12c8e20583ea96430e64230839a963f0fac22f83ec962b18dc9264b0b87f20f32584c4630d1908161d78204960f) (ReplayFast.packedGroup 6 0x1cac47943ff87fe1cb439488d687ff235439788fc85b7175c1a387828373104c3c240c387fe030c0ba8177023636b40bd834f0bd2177c1ac8ce503fa07bc0dc8417169a22ca0dcc17502ee046c06183ff06b20d3c0fe8dad19ca07bc0bd88b1116e109c393888505de15ec0dc859b061e0f142a488190fce0b6a213c17b1b721cb445c43ff818605d40bb811b037236b42138b4b1b420ffc0238ce51a3607bc29c43ff87de0d1c1f583e70c7636e43248dad02f605dc1a7835919ca07f402a81ef07fe26fc39489c2884f05d40bb811b018636b421381ef19c9109e2f485df084e14f420b419d833a025229ec17502ee046c061853d1a36077c306c04702f605d4101807d004a08246c8453d837214e602f81de884f030c0ba817702360d3c1ac8ce503fa01344dd43358e2e18b2146cd8b002a351a100c541079906e60dc8427066a0a34100817502ee046c0618dad0bae0d1c3c286990e9218ec29c853d0c8205d41a785e90bbe0d6420b81fd1495165e21483ca8a7b05d41a7835903fa293a29cc2ef02f605d41ac83470c8607640f78aad114a29742bd92530501109e0ba8335051a08040bb811b018636b42eb85e90bbe0d1c3c284130c762a1c320841714f1104e34c8748866b1d14146c0c302ea05dc08d85d7068e36e414682f38f060b86170872d0e562aba170c42715010a360ba81770236030c6dc85d7068e2ab4543872f0f062ad2093c20302f605d420d81268403030c0ba8177023617a41ac82011b721a2c5418aa90e5a2ac2100c74504021d943354201818605d40bb811b0e8a17a41ac868b083605ec0ba88a30402296c093c083024d08063b282030cd906e60ba81770bd20d640dc868b133906e60ba81771336263c08d80c31b5a175c2f485df068e268439686411b72264c3a287850d321d2431d8416824f018c68d40c382ea05dc061812701f603e45c6899d10ba05e447f85d7068e08042f681b9051a1e143748b590dd6036c4cc898d017a35f433a8d78851b06e4352820102ee030c09380fb02f605d407c8881171a2674119878f02f223fc5af816b106e1d141888e53134219d42bc82f10ebe392442785ff189237fc15b82af032d06e610085ef0bda06e40bb80c3024e03ec0bd817501f222045c6899d08ba08cc3c7817911fe2d7c2f28355051a26843a488370af20bc472983110cea0b8472485190bf61c844cf4201837205dc061812701f605ec0ba80f911022e344ce845d04661e3c42e817911fe2d7c2f283550bd2177c10089a10af20bc414688370e8a0c4472986410cc6264c4ca82e10a26143428b8519132e26644c8899f06e61c8436a841307a617e2170c17502f205dc47f85e502d61fc43f98851055e0aec3ba898d133e1b049a2428d82ee030c09380fb02ea03e42ef89a105e215e40dc817b11022e344ce845d0f1e2d7c2eb816b0bd20d1c3c28783051a1a643a4881b0c7649643b08641082e264a146c17702ea05e447f850d0a322664388899e840306e40bb80c3024e03ec0bd817501f222045c6899d08ba08cc3c7817911fe2d7c0b586a5134215e4178875f109a208c289850d0a32265c4cc899f0d6e1c444c5883705660b820dcc0c3024e03ec0bb817501f221742eb83470b2a166429e85390b2e266441b82011329049e0bd81750bd20d640938899037211743458a82837317a41ac868b018624140dc8b7b0a3205ac0ba8177024e263c2bd82f3051a20dc2cc860c851b030c48281b916f6146415d82f302ea05dc093898f0af605ec44c816b0bd20d6414685cd0d160cd2306c5cd057605ec44c833596fe0c2e3db89610f010a360618175024e165429e85390b2e29fc53d817510c2175c1a382018f0a1e0c37486e5040218ec2fc42018bae17a421e84ed1c5106e61798175024e030c0bb828d040206e42ca859914fe1c4441b42f382ea049c3c58a86840305d40938177131e030c48285e506aa144c286851714fa29fc53b8711106e08045bf830b066a1c8c59986e314c2299c05782f301560acc18b9144866b08045bf817515060a340bd889906b20d1c304862b14720adc04a87a50f9e06ec0c786650432294a185c17502f622640bb898f0bd2177c02a87cb14f108062f4835904010a360ba817b113217a41ac845d08b62a0c53b82018c4a1a3a0dcc0c302ea05dc093898f0af605ec44c890502d617a41ac88230b9a21343e989610f6e06e4541868f16c2189451c8a77045e0adc3f441b9818605d40bb8127131e15ec0bd8899120a2d7c2f283550bd2177c339823303721a943928721015e18242fd883b0c82190c53c8863051a29f41008a6105661fa43e58a7684030d3c2f485df06b2080420c818506e618c2146c175069e0d643568a61040205f40c28a39056e06f20dcc17502ee263c4a28a86824f05dc06180f7171a27cc0ba812716e220da093c177018603dc2f48359024e1a2c4f94127824e030c07b85d702ee0d1c3c286c103722dec146857913ed0a3606189050a320aec0bd817701ee222422e82330f1e049c2cd816b069e0d643ce87f30c1a26a405782ed05e649844ec41b98bae0d1c3c2817b02ee03dc444845d04661e3c2cd890506aa05d40b5834f06b205e452c871113ba036c4f780b9055e35f4286867503721c5c6c08759015d049e0bd8177018603dc444890502ea0cd418e8149028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30b432b8c0f08ae015406f879b100a0244200805d00c2183206fc17b11a6030c0a7812b185a195c607854902f2255c43385e50bd2177c1ac87bb026a02b460f84bf09720ddc35180de825716143c5854902f6234c0bc895702ea2a0408380c30c7e17941aa816b02ee1b9c22e82810e4a1f443049143106620d49378483189204ac1578adb03b2094c52c8c09106e145c2d3881e8c1b0f142218c168a930be4618453d8ec6115c36545378466117447c453388ba45b48a142d3820e11fc0618b150d4a18fc0ba817705b620dc0ba8177131e0c742cd817b111217941aa8179015e2d442bc875b1086212c428926f0eea1b04391860922860b4c4f9447f81862c5435281070c7e17941aa817b02ea05dc0bc80f901f6220416d88370e5e166418889a105e21d74421884b10a249bc3ba86c10e4618248a182d31339109e0ba8177144a03d455443ff85160b5a095c2b7012a04ac62442d78bca0d54391817b02f20b4e313828d8c4a010a145c5e906b21c5c3464281820e0a04617414f820e05d40bb814e850305d40bb8b6883b3041c0ba817717b2299c07b89dc820f041c3508155818604c631b8748824f180c2fc410f82f605d454c88e500be2e5a083c13102ea05dc08d8db90bae0d1c3c183ff021e049c0aa8281020e1cbc0ec42818bae0d540bd8175069e17a41ac8347041a082468d8d91010618340128da1087a01f42a080071b4e082e34d84ed092105560ba8177023636d43b3815503b3041c3968bc282ab05d40bb811b1b6a1d9c1aa817b069e0d641a3820d0412346c6c880830c1a009429b8da1036201f42a0827d000e369c351847f0921049e0ba8177023605546da8767176e049c10683cf1a3618346d0415582ea05dc08d8db102ea05dc08d869d02aa2edc557820904160a8c6c8415582aa08345b9415582ea05dc08d876d0ede33240b5817902aa041c54089571862089c104875116aa36441518bd882ab05d40bb811b0186109c3958bb503b219941049205196a36443298154826305d40bb811b1b720d641a382db07fe043c9a882810e5e08743b3805d026236d2140c2d305ae05d40bb811b1b6217941aa8179050236d4390828b0e5a1d3c170897d197614641018cc902d60d641a3821d241a01742d2845124f50a2e0ba8177023636d406185e50bae0d540bd834f06b20d1c0bc8cbd1306331437f82bb05161a8c6d385411b4208740238a0517aa3672145c359068e0864664816b031e14cc8ae819b162608bc3f64281818605d40bb811b0d3a0a0465e8a290546457429942818d3a05d41ac83470e5a0b8410582a30431082e0bc897d02ea05dc08d826117fe027c05c8d6c82ab1a7415182610267002c2fc41318d8205d40bb811b1b720d641a381790eca0ffc087813105ae1cac4bd8aad0b4e05543e287df0432063c1518bfd055e0a2a098c17502ee046c6d880c30bca177c1ac834702f22a044f8895718620c742d385850ea205543e191b7026204cc056805300aa307c5968c0f043212e432a869d0a79043e34b820b07fe05d40bb811b1b720a3408782030501043e0ba81770236175c2f4810f00ba375c1068bb7172e1d9c22286011b69043e352810f084f05ec0ba81770236346c0418537084e2eda29bc5d70bd208243068c611b21109e0ba817702361cac3b38db50c0619046c8428182ea05dc08d8db907fe1a94105828d021e0b4c16b8549084e190c02e85370b7a169c5158cb70502014c0ef464386b20d1c10e442782ea05dc08d8db9084e2aba29bc5370a9317a41ac83470d1a17fc10c453782ea05dc08d8cc902d60d641a381790a6e25f465b823316aa2ffc0d382188a6f05d40bb811b1b72109e1ac83470ece08643018db4821f05d45408c330b4e0c742138c2d04661174087817515020d641a3805d00be08745bb442782ee27c4061863f0a6e2cb432b8c31181e161417c8055084d14de0bb89f1018618fc17a805318621614213c763108a04ca146c20b01860ffc0ba8177023614dc433828d0bf219443298427165914de10583ff02ea05dc08d8db905a605d40bb811b0a921cac2f48359068e1d9c29b8db50d1a1c5c37982a31b220864320c2091769152606186a502ea05dc08d8cc90c7e0d3c1ac817912fa28ac65e858511761d8c055884d17a21ef413c813300a607dc5a74537851a175c2f4872b0a6e17e41b2836310d610f433188688a6f05d40bb811b018618e46d083cf0cc632d2146c0c302ea05dc08d8c33185a219c2fc863922a23682105c17502ee046c6dc8359068e0a346c8853704161ca410c820916f9082e6c88359068e0864105453782ea05dc08d8db90e5a1cbc1468d9106b20d1c10c8bc4851b05d40bb811b1b7205e4146872f0e5a351c4c180a9146514ce66485e50bae0d540b5834f0bd20d641a381791b4e14cc2a085371b420d9431c85f90c0617fc3028db50e461a346ce84fb099e32bc65889770466117428c9334851b1a5c061817502ee046c1aa834f06b20d1c2a486391b4215046d3828d268515260ba8177023617942eb8355069e0d641a3853d1b4e15046d083650bf2180c3028db51b3a13ec3b384cf185514f61b380a722ba17e424882a1120514e63b386d0884f05dc672805700a627b21ffc17502ee046c6dc817b07fe109a146c2790519109e0ba8177023636e40bd88d311ea) (ReplayFast.packedGroup 6 0x17941aa817b02ee03d4169872501c604d4482888901ca051c22e845b13e618944f5414782f605dc44489a9045e051c04940e582f605dc44489a9045e0adc0ba898f06aa179439286090c7e05ac1a781430292052c4f9878f228614dc41988352526233407281bd02fa099c13d89d8829705ec0bc828c828f05ec0bb8889135208bc1aa85e50e4a18240bc848310661a0414689f2826b0d542f2809105a61c94304810702f605d40bb817901f6261409a828d133904d60ba817902ee041c04880fb11fe05ec440822f056e030c31f845d228620cc41a8483119a025400881bc81c7041c04880f506aa179416987250c12030c31f80e304a6051c0bd8177120a22244f9813513d5051e1aa85e501220b4c3928609020e030c31f817b02ea05dc0bc80fb110223fc4ce8991026b08cc22e91430a2e20cc24187ff012a004c1d340f582ea05dc5bd80fb133d038e04885e506aa05dc07189f505a62092071c091020e17941aa817502ee03ec4cf847f1049024608385e506aa05ec0bb809113e2223c07a822f046626cc21380e305022094313828b0e45038e061809101ea041c0bb89f102f6223c1198427029e08ac4df86571402160422b8653045e26cc11389d106720cf40ba899b02f2242c42f863f06aa05ac1a3851901c603a405b80b90176051c4f18a1d1046066c42682ab1062276c12686ef0bf1038e04880f5029e05dc0bd888f045626fc061810713e208cc21386571402160419b863f0f5e49640718760825b050c0a5927701d104ae3d880e882531b642fc40f581ea05dc04889f1020e05d44cd830f02f6223c09485bd01c604ac41b812d01261e8409a88510df104d60718177012227c40a782f10f1605d44cd830f02f2242c061863f0bca0d540b587a30906496419f875d05761a943908280825b04ac3a2817502ee041c09480e30122053c2be8a170b020f1c4cd817b111e030c2f285d70bd2177c02e814300c236145068445088600ac137840b096d04ae0bb80910bae0d1c0958a0d0c8e1e0c34c8154825705dc048814f025205d42de89f105e21e2c07a899b061e05e4485817b111e05ac0308b5513c6296414082bb16ad04a60a7812901c71c9c2eb834702ea05dc083814f0122038c4f8412982ee02444f882f10f1603d40ba899b061e05e44858107018618fc2f2835502d61d84421884d109e214462482af05760acc4f1828113b6296441b85a70eea208c360851317061c8207ac177012227c40ba899b061e05e4485817b111e041c061863f02d60d642e585c308ae117422883c7084e283432b814f05da03d43b0884f18920adc15d89b30502189c58440f5820e175c0ba8177068e1c9c071c72b01bf1e0c41b4091820e037c07180f505aa024207ac175020e037c07a878b1559038e0bd8175020e037c07a88a10186175c0bb8347045608cc43184270ca604ac0bd8175020e037c07a88a10466109c06181770456218c32b8a9100aa053c3a282e11a2102460ba810701be03d4177892502d605dc04885bf0b82143428985190a2e2a94550828115161c4438a883718922d4c389409182ea041c06f80f5124a030c31f817701220abc15d8a6f0502296441b814f16c62d4c41d884d10862144071859f154a1b8c16b8771084d038e0bd8175020e037c07a88a102d6208c22e8775084e1b0416b409182f605d408380df01ea2284177892502d647fc19f92930b8e038c048812d0fe604a4075412d820e037c07a8175151601740ba810701be03d406185d702ee17a41a3842d1532110c222863907162a942cf8837025706e43c1409182d6037c17791ff01c63124427817b02ea041c07a88a1018618fc2eb8347012216f40a787610e4e0bca071c17b02ea041c06f80f511420bbc061863f02ee115c22e83c7084e195c0a7886300a60942048c7ef0fe61e6c096809081bf05e44ab8135050214643c6812b0a9205ec46981751502041c0b580df185a08cc22e814d01c50ffe34c91c881bf05e44ab81350502146409580df018617a41ac83ff0c1b182434644018b0a1d8a1ffc63f22d630c209ac12b01be15240bd88d302f2041c061863f0bca0d540b587d1026a334c39286090a6e30b4412828c826b041c3e8812b01be15240bd88d302f2255c0ba8a81018618fc0b58177162a0b6c41b878907fe30b411980e3189217044278763186104ae06f854902f6234c0bc895702ea2a0408380c30c7e05ac0bb833b055e0aec15981d905022f1c52c88370b4e04ac35b814f183e161428980ad0ec62944426805300aa208c59683c708ba195c616412b82f2255c15d8281056e2b6c19c85e506aa2094616812b029d037e618840105021a9c60f86a9178e05e44ab82bb026a05ec46980df165a014c11586a50a92041c061863f0bca0d541a785df04f612fc0be837303e230242e387d888031a940bd88d301be2cb4115812b185a1e2c2a4817912ae041c2f2835502d61c943e888250c4a2b6c60482b70b8e0cfa09ac6a502f6234c06f8b2d045604ac61685e506aa303c09a82810e4a209431288fb15b504d60bd88d308ae037c596805304561a942f28355069e177c35486a7178e307c13d84bf02fa0da440340df8d4a05ec46985e506aa0d3c0a780df045e08cc56d8c2d104a0a043549251178d037e0a7858502f6234c0ba8a81018618fc2eb85e90256)) (q (ReplayFast.packedGroup 6 0x82405a43e1814e09721e3c2d922710cfe2c3858d07d50cde19f83371ed90cfe24e833e874f0e241d1c41b189a0fb21c1c39f24b90de62b082d707c20fb21b5c0211b7d0d7e25e85d909750d462ee83ec867f128c78e41458032051219cc0151e310cde24e849f1e4104ae014812a81cb144c07243358f1e14ca199c16d06d50ad60e182b486230d841bc430f85f22942083c45f020d0c3615f88ce8617102c55b43058f1622ea179c5fb06690bc631c8b2285df1a8c1d142ed87762b02170c0a111bd0b6e34d8ab885af18ec1c142d5813e12d2169c1ef03bd0aee1b38bd6856700843cb428d8b0a20ea07ac02901e9038e04f80e2815f0c9405740d38652034a145c3050d890a062928b3284df00ac1374267808e281a129c6050ced09462db8870827b17f409e422789321d520fcc51f06a107660538484837b0b3c0fc41b9864a1c2a0aac6a322b9053e3519342829b1a5c13c835f05a247c20a5c00d007a02740a4c2cb01e1051e232809a828b005c789413186c6470a096c40b13fd04ae150812b101603ea095c2a1013e03ec13082fb04f5041e230837681f7027c12e40f98ae6173c2b840f789b20e1a07ac603055206c2071c69d054a097206fc19101d20a3c3ee87ac818717b4202837708c20fa2057c73d0b5a1e0a055c5d7068e03d2048c5d702ea05dc1a380c3020e024441b87830f0a18dc20940918156041c04880af01f205d40bc817701f623fc15d851902f622043c680c30c7e05ac3978599062226842bc82f10ec2213442788231892115c22e822b1326267432b8862815f024408380e301ee05d40bb80c301be2c5416d88370b3215ec35280ab120a0aec28c878d0c7e17a41ac812b015e18348b5412b82ea05ec44c816b15062dfc09840e5815a03ac25391e70f5d038e0ba8177020e030c06f8b1505b620dc048898f0b3605ec44486a50156241415d85190f1a18fc0b580e301ca27cc0958337045626e432b89ed0a7a02ba095c17702d624140bd888902ea263c2cd80e513e60c740968b51028d0396119845d0259038e083814b0121037e05581070122241415d85190f1a05ec0b5817701ca166c07b888901be27cc119845d029604b206fc1770122041c07280f70b3602ac48285190f1a030c2eb817502d60d1c0a5812b1352038c2e6882312c221340a689b9029227b40a280df015d05360a581770c7e0d541a780af106249444ec414982f605dc444822b00ae02520a2c14b0c7e05dc32b82ed0ec202ba071c091020e039407b8177025626a40bd888908b627ac31480e28257030c083809102ee02ac48282bb0a321e342eb8175068e02bc09580df8e4e1ca406f412b81ee05dc0bd888902d624142cd814b0292115c4f680af0cae0bb4117863f028e1d840a2812b1091052e2bc80ae829308bc096c12d0b9a2584049414782f605dc444863f02d6170c22b89ed0cae0bb40578c49109e1d82072c1070122030c0bd817502ee22644c780e5106e05345a8845708ba29e4541865710c61d140298d1081cb05d40728a3902f622640558091020e030c2eb8347028e115c22e8a7915061e143c186510825051e482817502f622641178177131e15ec15d85190f1a18fc0b5830b109e173429f814a81eb17ec3c240e582ea21840bd8899020e030c0bb85e906b203945bf822b10c6195c53c8457029a052434640e5812205d40bb898f0af605ec44c80ab020e241415d85190f1a030c31f816b01ca20dc2cc80f514ee051c5a8814d08ae11742288a79150629ec32b848110c602bc52982f50ec20c6c9bc414d820e02440ba8177106e2d442cc898f0af602ac48285190f1a030c31f816b104621340a5c83b015d051e0ba817b113205ac3048629029503d622d80f481cb02440ba8177131e15ec430817b113202ac0838905057614643c680c30c7e05ac07281470c1205240a5c533150505262eb83470c3e1e141ff8782828f05d40bb898f02f622642f48359028e1a34541414782d604c622e80f586161732072c1750122030c2eb83470b2a29fc3c287830dca04c2071c5e906b21a32055c091020e030c31f85e506aa05ec0ba816b02ee05e407180f70af603e444c8919150a02ac07a82530e4a209453b860901ca2a0c5bf85170f1e450c41985c710460abc2cc830d03b103d60558091020e038c07b817501f22a142f4835901ea2dfc09ac6270d1903d635280e3020e024407c80f702ea2a1405782f90af6030c31f8763109649bc421885102ee2c5416d883716a21664055817b113217941aa80f506661dd436087230c12189c0728681150503d635280e3020e024407c80f702ea02bc17c857b018618fc3b1884f02ee2c5416d88370f1202ac0b58c4901ea0c5c0ec40f58f1205d40b58359068e312418d84d714a502ae048810701c603dc0ba80f9150a05e448c857b018618fc0bb8a3901ea1a9458a82db106e02bc5a882f90ec621243d8884714fa1adc53080ab1ad103d6083809101c603e40bc817501ee05ec44c822f150a2184061863f0bca0d540bb87210e4a17ec07280f5012a014c02a886314f219542fc80af0da61b5c36a869905c2133406d8d8481eb05d40bd889906aa179439280e50c1205e448c822f0bbe1e9424187b10ff620cc423868114fa2a0c3128a770a2e2c9a072c45d08b62a0c3128a7681c7024408380c30c7e) (q (ReplayFast.packedGroup 6 0x1a4438b86b8824f1a4409340ff802e03fc04687d3104a0db6268836d08ed03fe38080ff08f20db61b691bc88f303fc3c3870081ff005c04f888f1a86151416c847922f6124c34780ff03c21cd4579880703d607a41874701802e02340098e8287bb134489d435f884635421a8c54522390236239808c866f134c46742578032201a046c8b7011a180430280170026006473f870510823eaa046c8b70fae005c1ee80a3001602342fc869d0d2e095c350835f0e020d4420d8337041a1fe219bcf23066e4dda1afc36906be03e4435408d8026006404686391d09023604680031f4e0d743828fb887bb023400b80a300163e4c7c686390bf21a5c1ee47d78006374405188b7001622842fc8697002e0f763eb83dc9143005c051808d1f2618dc4508f9890d73f8c7f3849d11651f5e4358f9483e31f5c0f848d38b661df22a9c6390aa5233e1438538919b1a5c2fc48b7802e22dc302816300321c1440348bb8bde2c543a183e311730d1466f48b780060064403870506ba058a459c54505b2307a20fc1b3083d22c6339866e914b079432e485f90be2c52433c3b3072916661fa8ed6818f219c1b581d5018e16621b7c543254e0dbc23c48a38c0a0d722a9c42f086a01e4206855307d52286001854124be19f2444c54321c921be3c2874090c3028c7fa408d80320232423c5b30f0519262a283d385b21cda1a8c003000e0f4a133c39706a20e6a080c6490de1023600b8101011a180430288071f5621047cd4253813e3e02080c01710c2023430286010e0a3ef40b19377092612740804163813e3dd2088c0a31f2d04065798fba811b058c080808d2629040600b808d04a6211c07988610222201c4378fad11b60b642a2810084a721840468111108e10dc003826704a618ec001839b09822db47d648478fa202364308163011a04421f8c63b07d9023600b8847011a18fc00183f11f6d023600380030cea023420d8437166a3c52046c39707360e74260808d111211ea298c5db0ba6119c2b683e68223044442381630222228404f85309143000c00b88a106ba02dc43383f300063edc33a92fb0836478404648a1908e22621aec49906b9226600b8fb290e3027c438488f813e3e0a444c52f07de0f9a0b1c70502c50d46133843706a21fd2442c017104921c605190028b37027c7bd43dd8d3a3e5a0b1c017100e005c0b187d087a7166c1cd416390c2044400b886f01e602dc005800306d23eb42a2882d16da2cec260836f0d2e0e6c2fc8435086e0f741e9816311b62a42437c00b10d121ae24e93768223005c3e8801710c2000c7d083f30221219e0ea83b510ce1662422c003038a2112434c63b2319219e0de863286bb19fc1ae81c3146206bc0c58235064e202c01c4753a2fe07143a94863901600ba430c017014e185c4308605108f070c42348618e0a3ed242fc74110bb0c943c24847800621160c5824b035d0d2635e86b905920d22420c209261d20ee31d8bac906f070c5234831813e028c7fc4825813e028c7b8481984d64af2403c09f1ee5201604f80a31fe51e36053878c826f0bfc09b47fb83de3b2221dc43b086601e23f8c4f308760e6a3f7c5b500fd052e0a5803e8e03000c00387008fdb004c72f47e9841e47f23f3c47301f91f66214866e8fa7028c7c547d181463e12088c54302211c063fa843704ce1c02324c6f706561922271c4e307311c0638083ec84a71fd421b83fb06a2094a3e5c09f20451f0e0538fea8f7b029c7ef4781814e1e023b6c0a70ed91eee00b87568f6f00547b842c385861c923d9c0151eed1a9e04f86a68ec3029c3b047af898245ca3d4c20f14a91e8e1ce92488f2f00643cb47a1802e004c742479d80321c423cbc0171f411e3604f90388f03027c8064771801e46ea3b7c00f1f451db604f8f7c8ecb027c81d4763802a3a1a3b0c09f01463fea3afc0a7013e3a723aec5b902c91d6605386e68ea300443a847578e563aea3aac0151d111cae008872a8ea30054740460d80321832347c49f093a1a3a09cc49d0f0d041608281388e57003c7ce47298e52004c0078fc88e533b9c38ac0171d151c4e3898013001e3f3a389ceeb002e3a42388c013002e39f2385c49f093a3fc237cc4a10f0d1ba60dd88cd10691b9e0518f8e8dab029c36a46e5a0821b8e00a8f888daf006498a46d59f8a427a369c56707d91b4600a8fc88d5b3e9400b90a08d5307ac3e646a781463fda1d1c3a317cd1a3e04f8f7e8cef4d74855466b802a3f4232ac0151fbd191e00c8fc28c87128c8984149829200fa320c5cf0bb610f2313c5cb0075187e15186f68c2f005c8dd432d865a0592306c0171ee517362689178828b05147a180151e2d172e078852b007d171e01c92070bca13f22e1c5ab19ad1706405827a8b370fb41f485a90b1215b22ccc003076a01022cac2c90e4915ee3a686b48af306d478f4573864e05522b8c0171e35152627984428a7f1784281453d863e00e229bc01f268d14ce18f83210bd514661f98ddc87af0fb458f83d6852f00a414b8617035d135e2e785d1097d13362ed85e1097d12f600f81ae8977007c0e581ae896b3cec2118f388903120453180b9128d12167b386ff1ec50b0616080f0890302fc05e891688ff12342488587097d11961978782885b10fc2d585b105dd109e05382a304b9104e15080fa87ff) (ReplayFast.packedGroup 6 0xb54297817b14524674041426f84de043c16a85e906b20d1c216821714aa09bc2978a59079a015c67b4a598a5e466252acd15001e33624c3c001007922fe2058376916b27bc457c27d0309076e0bd817903b5225e260801d01b11cfe1d691f683ff1cfc904418582f605e40c2803a80b705d40bc88be80af05ec0ba81ff00ae22d402d889700ca22ba45ac17b02ea05dc44380651101015e0ba817700ae018402a898683ff22d402a81fe916b05ec0bb88b500b6222a461c20d241906ae0e285ff0355043e4618499021d231621e8219010522fe15280d6830b06cc0cb410f821e079496a817b02ea175c2f4843d06b20d1c10c80830309194e0078cf683ff05d40bb89cb00be26520edc01d0079043e1b185d7069e177c1ac834703b6043c02281fd0ca61a8c0ff85f90c6e0bac2b7809083ff0084087817b02ea0d641a38219010605e40ff46538042076c087804502f605d41ac83470432020c1a781fd06c6175c2ef81790ad6024417586a10c6e17e40ffc38d0079043e0f2810f0309076e0f2810f00420d641a3821902f605d403e8185a302348a087c35906c60d3c08786010d3a06142fc863703f9061608786010bae17a402e8443030a13b4010839a830b175c10681e50bbe15a404882d103b5043e2eb85e900ba110c1b18359021e07fc34692f30bfa194c2fc85e50bae05d40bb834f0bbe0d1c35186a109fe15a41cd80910002000c08c82ea821f175c2f4805d08860d641a3821902ea05e4015826f013e035c13e8185117e23140878a5505d245f46f78df30a8237fa52ac20d033237bc6f985431b2123162eb85df0ad60ba42b448bf8bae177c04883810ad10616461817b02f2061401d41ff868e175c3c2820d0bd20174221835904320d540bd817502ee05e415581ff127a22fc4e58a5516ca02e46ba8a5900aa33821c8c17502f20e3c1c8809f01b1230e1a7835903ed07fe1aa8347055605ec0ba8429118a38cc0ff8b6e821f05ec0ba88c3021d15b61b285d70bbe17e443486a30ad929461b28a5094b7005c0098cdc94b3165c68b4a538d3a0972528c01b1835292e19282ea85971a5c6ea41238596048a520c58d097128e60e08271031528ae2d884fe944f073c3b4804292af1a8c053832312ad045e1718045022d28964fb80f0943b16b41774a1785de15dc28d85b10a05283630182a31405281e281847e940b011c0434a03835e08dc0d84a018f0a337c2d982ee93f70b1c1f049f78a42149c24649f58a4e0b022cac51f0b2926ce01489b28c4b189435549f3864e0c841a1834104f61a5c13049f192f605940b3802301b927be00e80d693db0b7c1c0435193d641ac1a8911293d7278c891854720d9278e2a1854120ed0e961b2926686ff0dfc1d249dd8bda19624edc46b0829276611f81f693a30c7c155491988e224624e1c1cf031114ee34b82790a7526fe11e8a948d870c0c361453d857a14f2410c6970be2002c00288209377084c95149b9855200a40d749b388260a842f781ae935317f42fc499f933e26a42a18545220926a6886854721f9267e83490650a82418a4cdc99b20a2411c2a090449337478c2a38545216d266630186050a0123ce14d81a89113222487690590a8e438a444c8890a8a150482b48899112417a2bbc6a30aed0cfe19f88f287a316241e8856e932f09c414a83e0830f09e40c34991854a1bea14bc2a518b103ee148809f00520a5c4be80fa931f1014266498d813e2e524c5d04b0e9a41324c2c767209d25f614982c701ad25ee051809f02c9045e051811712af0ca4130475d80fa1d7404043e18d460f824a3c02503512516238868c92731a7413040fb8bde03ea42dc69d0d421dfa3f0c7e110b524962c792108a6b00a429a4919848e026a29dc53b04bd245e34a80030bba1232485c695091d241634986bd0d7214a416487229207194c0c448fb8d2a12bc24648f98bde17b41f5848f09221634479c51b07ad23962c3851b0b5201e246fd1d30c6117762ee91f691b711b432c48d7963e486c1f645dd86f6177424748d58b5601e203dc07b024114c623085308aa701242a940e58afe039219ac17306690cce3c4833290770d9441d486986ca21a2063c5fd018d21162ff884486f318ec1bc42b586a60ad2188c31106f50c3e3c5830e904b180c41247f1804e1fc2395c0130e55109e34d8426861718e418546d380921b4a1b5c5fd06d50b5601482d4919f0d940138c1a914700b445148b7802e39fa458c46d25e5221631d9208897b17fc0e684bc8d1f00143474267808e10dc013826690d70d949434861886e3112380c0131d9505363488a0281ff22c40a6408d811a03fc442441f813e21821b7c09f01463ff207fc01701fd095e04f902a81ff0dbc00b8701001603fc12b863b0f220234435825284af005c04681630e0a095a1b7c08d06de166a12bc017011a095a1b6c09f1ef105361c2841f0329023600b808d029a0db43e946d38c761b4a459c0a320e905361b6801701fe053431d808d06de3f420a6c36d01fe02340058019116622dc24f849d1f3e3f649048a470342053245bc00b01fe22cc3c8808d002e4ddc7ed48b3916602346e248b3802e006404687051f3d22862fd91ce90d7133c9804825854e08540d8473588d21cd23ebc1b30c611d4e3198735848a1a2a347c5ff0ea50d76301835c88f3)))) (q (q (ReplayFast.packedGroup 6 0x54e0118152822b008c08a410980460422081c0230205023e011808e8117008c04541fd8046486a044c023011101e601180788073008c01c41f1875210141bb41db8046009c023839511ca0fb20c2c2410d5503060608707261d031625e8537018a27d20bdd22f0d420ba413e925b0e9505e6152893882ef06240c5837723ee195c31886350bf6149435b82c90e4105d60f98245031105ae215820d166a077c06bc67311490356023830a8167027c14b4091804602841d784ef072a0e642f7809123ee0b840ee845f09522352058c603235d02ae31b8790815317f48d84091871a0dda02dc61113c1016631d85e30ac2001c1f64057a5da11d2028c42317c5013620586390cb1008e011804d00a2003c0088d4c80a3016c026c0d702f605e41df81d50085008e06b809102f605e402b805100b2003c8d584991a9e008c0548d15009a02e48be40a9814e035c52880d4809b355c2eb817b02ea17a41ac834702f2345410f84450856352443d4023801e12646a7817901ae05ec8d580230bca175c27e804d030a006c8be8d14809b02440bd817502ee05e405f8611009a227a02cc0d702f605e402c91ab19ed016666e8d0300a2015c0be80910bd20d6424c805901761a34677817b02ee0d641a38179043208244a188771202077c22e82330cea0bd40f8809480b3015c24c8cef0152008c1be835906aa0d1c1a7805700a201642e38d03012217940bb85e902f209f405c83e104f21c9434680ab121a243c3058386815717a41ac805709320244677868d00460df41aa8347069e014402c85c704fa0f8413c8d090bca1c940aa827f062a02e46818cc702f605ac0bc80b3015611f4057896f10fa25b44b8896b05f2161438485a7170102ae05980570122008c1be835906aa0d1c1a7805100b2171c13e83e104f2342413180b91a06331c02885e906b205e434686b30d6a0e1c28a860b05f20e848a5897880b3126402c80910bca175c0ba81770bbe0d1c0bc80ab04fa184405c80b3016225a42408279050212e437a82ef03b60552055c49919de02a60c2801b22fa336202cccef06fa024401185e50bae0d540bb834702f20aac686850309b20a1c4f080a9129d014602b80d702f605e40288059001e46ac24c803d003633646778cf70bae05d42f48359068e111410f842b0f51016666e80d702f605e48d5803d0036355c68a842b0bae17a4222817b02ea05dc4ca804d1139014606b80ab00a201641b98cdd00b2331c26080d706d202440bd817502d605dc0bc91ab19ee134426a84c919fe12bc68480a703fa344412a88811326268422b8581042d095606b836902f605d40b581790152247443a892908ae160c10bc74d0806206a0fec17901ae05ec8d58cf70bae05d40bb85e90bc633ec21e8423132a02a448f41db8e7a1e0a02cc4c101ae02440bd8179235633dc26881d919fd014606b800f00a20dcc26080d7012205ec0bc81d91aba46ac2688d5680a305ec0ba817700b22204028899280b305ec0ba8059009a226a055c39d01ae05ec0bc80ab001e46ac1c38d5681570e7406b817b02f246ac1c38cf680af02ac008805681570d541a78359068e02ac8ea40d781ae004c0078d52821f18e432f40d794b633ca048c0230122338206ac5d702f605d42f48359068e05e48d588c48123008c0078d408047008c0fe805b86aa0d3c1ac834723aa015e00a8cdc80470354048809f00ae0b540ba81790046035c12a824900b603640fe85e50bae0d540bd85df06b2076c01d81d7076a0efc31584fb175615da055c00f1a99015e02b81fd06aa05ec1ac8179003a076c01d83bf05aa075a02bc1fd00ae347c00c8d2680af05e40ba80ab013e007406c8359068e0b5410b85df0bd2105408785d700ae10fc1c581da83fb02ac087818d013e0354048817502f2007412480d6815702ac00080d501220d1c1a7817502ee027c08c82eb0c7600ac2f481fd07da175c22240ab81aa02441a3834f04de0124175863b01560f9420d817502f2027c06c81db073a0e2c1c286531aad02ae06a8091068e0d3c137804905d605d40bc809f01ae095406c805b06ca17942eb85e90156076c1c884fb07860dcc2bb439182f617a42ef8179072246ac8e4841887bf2b2c57a8065148902ae31d83650bf202ac56c426f813e0d9400641fd82f605d41ac8347008e20e416a821881ab05ec0ba8359068e0b5413780d5008e086441c40d5803a03540fe826f0ac2027c3518563068e0d3c17588af04c1035621681fd05aa09bc2b0809f0d46158c1a3834f05d609840a78359042e0d946918d911bfe0b642b680d524d205ec0bc83d907be00ec67791d300ad15b60bd817516ea29fc02f88d0885b05d404f8179112d07f60bc8175013e225c0bc8175013e07f413e89ee83fb027c0ba817903fa0a944f741fd885a09bc1a7835903fa18e404f85e50bae05d40bc801d01b20e9427d856d0722076a216c359068e0b5410b826f06ca10b46918cef116a0f7c93448b586ca015c1ec926880af05ec0ba817700ae22f445a8b1700a6272245ac05f00c62a3a137c09f05aa175c0ba81770bbe05e4137856b0ad229249178001008a09f406c84c10a5e10b423d8df2885b14bc8be847b1a6109be04f82d502ea05e41378def085a008c45a442d82ea0b541378def013e05e4696801d165e035a137c17504de) (ReplayFast.packedGroup 6 0x2b493842f78f161d6c424884b109e20343cd84a508b624244de89b1139e05c417b82b718920c6c511445b815a256c49b887f00a6116c04a49f5993627d464e8b4315f22e844b48a150f160bdc15b831b26f20a320cec2c90c6e1a4c47c8b15064a0bec01c86850bf21b6439185d110bd00d66278b4912ea484401a8a21033a23c245dc57f0afa28820dcc637037222ea530c6370d2629842d68a6384921d0a530c2491629230e21588c2919323242ad807891af0ef48fb8527007915be05382a502f213c4057c0af0add109e21382a30c06235a2b7c3e10d460bbc0ec86f50df617ec14042a78b52140c2ec856e85330a9c14c803894bb09cc13b80388ddb1594174922f0e8a0cac3768a0093e316bc4f84a5b8c7615841f247079cca07bc7a6453d881622fc291837a885f13b421a842f0c0201e429e85250732000c38343f987f21d1a52cc69b09212956021885b858e4c5a3f2c20d10b51b5e36b87e521150eee29283ba946f00b430281ac82ef07541df817692ab158c024861307ce17cc21a842f091e1244365851b0b1e01e239fc5fd075a18b4292873e88af0eb422b416b8c72102c0b5418586ee477c0c286588e5f1cbc338432d80fe0cb4040442d800e10b2495c955017e24aa501cf7914063e02515ca2b1efe409424f903c945728ac7be84a3203d28ae250849d1eed28a605d80bd14d9277e4ef8a150d92286a501c4cf1ef927d60b9816f111914ee3bb853b0e452516123894493c308949b7459f8b3a167c57b49c9848a1a32167c52d059e1c8a4d4c9790085264e8f5831706262b324bcd19b037923be33488ee92df0914123804281cf02b4073496d8b3e2bba4b5c31d0ee924e623882470d1524b605080290d460a8448ec8d704b9245e2e985e109f910ce219802707520e52489c40500f1243e34986bc921714941408d9504b91bd60aa80af0de923e634986370e8123961f088d791a2055215dc0490aae174c2e782bb07ce18e420c48d5895e242a06ac0d5008e09bc218822c908f1bdc3798325108d234650181b110160dca13fc04704fd2326248848f118b139c115c4ad00f10676115819c917b0a8c91748b594021d02457d1f705e611a413748a588620fa222bc399072e115c3b9489f873228ac1cb489d88d2064a17fc2ff027d226e8de839d25d61e1a44bc46b13fd06962f781af031606b40d28188904b180c0128825140600e2431c0251049216e21591fc8987029c011419f83a206220cdc2ab037e00e208ec11d0336067c0c4419b823a0cbc42d8a3903361e0c423877f0ba2187c33c92d70e49066e0cd832f10c60474261419b865e28e442d811d033609d401c84c3846e06220cdc25b04be066c261487d801e3f0208ec32f147208d401c81f5023a00bc42d825b033619ea431c2df007228e410c483984e200ba0a8c42502a20dea062c1cd018901d6023807490431804276881d892212342c3c39b164216ac2c3881d00f1207e34d84ed08fd14ae29585270bc217643f5d1f70829039e15780bd01cd1ea60fa83e2842f0c8410b431185f60c423d3c5ab08be01e23d2c5290e411dce2d881928e5b0dac14289ff027a146c2c685b108ae01e2240c3ad0bfa13b434d83990726000c39f848109210c2e18591cc867b0d8c4d4431f863e06340c582bf042d03162ff8ac7003e0d841df828515d6031401f846b159201b419e470b842606a2384ca250a4e0b044fd47078d36123c246854b09be01e22dcc563080a102402484a900f21b142dac5b50b722b7a362c12102320bfc36246198dfe1862126c249049a4d22193c041262e47da0d2c1a5034e0c9a374c6050ee51b2e08c85c7023d1ad62b0848e867f0bbc19f85768d1f0a842f54653848a0afc01c419d8f82014c0ce4135848a04d2147c2ad03220a3a321c1710afe02b43d3460f9a8a183c374462b85ca1d2c19582608c530c542d281568a2f0abc28b80e88a0b0d041a6821c867b08e404d433b8b56110a011c023059503ae6c7833b067a141407546118f4a1e6c3d8881f067603a2200c2f9080117a62d1844d104517960b785850d960a322efc2450c521aaa1ddc3bb23ed177638f80788933126475381ef2095175e2d287ea8b8f0c8c0b445c38b86171c49780bf1259171e05c80bb15a5170e51f8913017a28da114c78f045115d62e18575215d170e0f581e91de5169e18b87748b0708347ab437385f60c8401c4327864e0dca045c22d05e2022c45f4581895201e22b6c5ed25ed154e39681e0869f12bc1a7453d8a52118623080788a770d4c34645378432021a28ad0152032133c80b450b9f4e07bc73e44d5802a3e62264c4d509921c2c32144d5a212443c2508fc889933f243858fea893307a40f58eb2890316ac2c384a9052e01e4045932288eb16bc2da82ee88bb19d433641cb838e072c01c445788be10fe1db8376887712342e18490885b1a54257837888070d9c34f91c887af0ed4010803e87430a5c12a8b5d00fd0e4631d826686f30de4246438d85f600e2011c0230a750e2e011882086f3008c2ee43738046218a19fc023067d0d6601188d686ab008c1eb434f8046245a1a3c02311f10c46011853c8617008c34742d58046154a14bc023087509fe011837884df008c59441f5804607d212ac0231191087e0118310842f008c285402f804600ba0c9c0230325)) (q (ReplayFast.packedGroup 6 0xadc072405f8106119c05e82f5061e017c056845b092d119e04180530936119c253c4b5024a39b48b38e6a8937126c4b191f9123d126e28380ad18f9017e17a830f015a2654445805f1395125e4c48061110d119e17a80ad061d116e17a830f00ca018c0568880806b1a4c35c8637000a00d43a186d91c15114e2848134806b001470586930d7218dc32c86df00690f0e28785e4871b0014705403585d200d20dcc57d0eb504d63c5857d071900d600286930d7218dc0ec91af06621b6447c400580121a4c35c863706ca0d8c1b08367006a06e409a8005078511462ec85e108290f0e31b87490e8616b42b585db0b1219641e0c2410d1904d609a846711b500160dc8693121e1ae40048035000a18dc8e983c10cb209043ca43c18592474c1b3800506c20d94180833111f20c940fa89d9007d0cc62c4856b0ba610520dcc693121e1ae41648009060206e4120803905ca0cc21c6c81b24b21d6a198c69308f2002c31b934904c1039e28480e6837318dc32c869308f20d841b285f1037218c41e0841504a3173c2c4885e837300248e9890e82530ab40c8831305110226197802e806b1a4c35c890f059200241808637006a1964044836106ca10541748b3e811318dc34986b9121e0b240048301006a2ba431b865908ce17842f882c90252022431887230dba48ba0cec2ad0322183a094c2c90ef2237c39140358c6e1a4c120811500721d243a1877b0ef2155401a85e10d061c8a01ac5dd0d19002634986b90c6e477c32d8469006a0d941b38009017616ec19881290e922cfc03c871919bd04a600491df006a0d941b380bb066218dc32d86930d7211a41b1800506c2243c16482fb00721a141228247026a00fa05dc6370d261d0c47c85890b5e044c2b540098d261ae48ef86370cb611a401a836306ce02ec002800b121e04a400482490e921d0c2d6832b12b104a631b869301c2298c19586dd14c21e1205dc51f010e23e436d8cc0810f16242d480788013243c34986b90592477c31b865b006a002409480ba80130024234836506c21752004c005001223e458a825105f60c94043807f047200e2094c36706c6140428f8b370db623e205dd1df0c6e196c23486930d7202ec09484790e3e217c2c480788253067434986b923be18dc32d8469006a0d8c1b08135000a04a20ced1df0c6e196c23489c8826b14a41e14129923200fa05dc0350be2477c31b865b08d21a4c35c890f059202ec342805b0b5a1d0c1728a5c817717440dc86fb0e45016e47c8b150ef60e3201ac6370cb61a4c35c80350c36382a01ad1df025223e42c4852f121e18dc349874305f602ec32d84690d720b2431f86a50e4e382c0ce87230f4e01e4360868d026a180437086df0b26157c2d7855d044608ec123808315e6093c2e4858318b200d402d80bd05ea0c3c0b88497093602b417b878b0eb6210c424884d10a21ec44118451110225ac449445188a203a415b89ac861f0c3c2298a9700be2e4a229c06100c6295a187c8e311de230217acd4910f621d40328876817b3cbc8b38f2c80b7129c24b849b00a602b405e897712ea258c43f878900b502f64958789017a02fc199887908a2252a05ec8751252247c02dc4510bc9014e02d8453017e02f447f403588d201e42c982c90e461b04393831b094e00d402d84d1098a3e7c00c82f4806b0b2439186c108d21c9c2bf845b0b8a14242878513006a24dc43f8053061d116e03c859308b60da417a44a793ea28a449080bf1299116e1e1804286373de48b38f7a85ef2844519866913a90bd617a88bb0afe15f44d080bf13cd0bd625388091026204442887bf109a1d6c17a82f706361f0451985a713cd0c6e47e85a711950bde59280bf149d0bd65a488f10f8228820cec6930d7214a429681290c6e1d0c32d890f05ca25bc52e4129a3be18dc32d84690d261ae448781290b1216b403c871f0e320672094d1df0c6e196c23482c90d262c5417d832500721a140dc812910bd02ee31b8693017617e20dcc5d10a75067645c868c817718dc32d86930d72186c05d87490e861b640dc40bb921e0bec16886930d7218dc32d861b05ea13048ef8469059218fc393819d0b121cf42e481d90492093c17482e50072091411d82470b0627c406d879b01060bdc05d882f1e6102ee26085c3017602fc05e8723122a049c18d42f7898227c40ec852f0d261ae448782c90c7e1c9c22d8453017601e439185930aba180417b85071256253443c894b12a61e2422885090bc9141e0568a288177141c29480ba8f3716242d591e48b0714b40de8c590b5e01e222dc1d913e2020c06d8f311efa083449d8b67015a271a05dc0bb017e02f448f891b11fe116c49440bb88a6160c2d080bb125625244a589530f1211342f2458394d629a4539845b8b3a11343c585e485eb477c31b865b08d21a4c35c890f059218fc0ce852f0b120bd43d3815300f216b42d785a90aba1d0c2e48e0b0c361c8c093868d026a180437082230476091c0418727049e316407889f505ee116c0568a23139e19a4505445b9282253c497831b8322160a17bcfd322ce3f7a17ac90f0d261ae431b865b033a17e434986b90e32147c294852d0e3e141c8ef85890c6e196c234863f0d4a1c9c0dc87430b921a3411182450476091c4fa88bb05ee2d244ba8b0311e2288415b805305ea) (q (ReplayFast.packedGroup 6 0x26c03c8039050a10540af801b1409018e48786930d720b24004805b0c6e00d423c80050bf2093431086590e3e037c07080e500b218fc0318171988e2fb45ce88e7033a3242031c0350d261ae400286370bf2188432c871f08f2037c07080e500b218240b88c5711ee32b464f8bbb0a1e1134117806306fe1eac04941718d2618dc35c803508f200142fc86210cb21c7c06f80e101ca0164304863f046204d441987ff089e199c5d38baf171214241bf416d8e9216b43a14135889e1a02072c6231c15038622f87a703fa23e202cc6930d7200d438f84790c1218dc32c8005121e002418082c90c7e1a9439380590bf20cf4310824d01be03943a188f900b6017c04385a9089211ac28180b701c2032c1918039044604d40b68afd16262b9c56b89b512661e2428782af15ea168c321416d837210044d741359092212c3d8926f0d022b94498851715a90396304863f0e4e2d6c04485b3198201e428181e7089211ac05b8d7301c303842de80e5105649643ad8af50b4a2912072c0e50b4a22ac8a18af081cb290c4138a3481c303844d68ae111562bc45768af50b0a143c19a40e181ca038411940e582da2b0a070c157037204d4421850f24e628ec55e883f1151016601a80050d261ae431b80590c4217e202cc6930d7200d438f84790c6e1964002890f049a037c072840700b201e42ae88f907da2d6c000800701c206f2072c693121e18dc35c82c90cb2002431f86a50e4e02ec114844908d60394044815702e22bbc51f8ae315f22c0c2d2825082e305c42ce85a1147905c60b8845315ea08ce5868667159505c65618aed02db199c57d415782da05cc44a40e5845211240ab803501761a4c48786370d720b2423c824d0cb2002431f86a50e4e1d0c02d805f13260a3c2cf817104661e2c07286c9134e2b3c1e18ad081cb039457f428f95de2c143318b0084a3143c09a4229806a08a431b865908f2037c20a423396261b2456b4229850a00d20abc0350c6e196423c80df0d26217c2e982850829037e31b869304a102ee01a86370cb200143498b5b0e8623e405d83f706e1016e190802e80b300d431885fd0f261a4c35c871f08f218dc32c8005121e0024164863f0d4a1c9c0268407081a016436980791ae6157447c805b07da2d6c04481f3047e0004003804701b209342e1815701be3c9c00c8f2a81bf0bd4456850d1406037c056820f1585055e7948515115900d6004890f0d262bcc35c8035120a0b3c18091d313b2010a085c95f015a312a06fc9ad1356220c4d789b1136a16742268173026902fe44880ad11d5019614680ad193d017e0858d72806b18dc32c8005121e002418086930d720b24093871900be00d401c87790e8623e41738589248e01942b5810900f20ac423580bd837a010a032c90f0d261ae41648009000a18dc09386590e32017c01a9247060200e43bc874305ce35cc47c85890f4e0c8c1b9831106121b0431f86a50e4e164c2d480bd02e208a411980bf056e142417b816f0afe037c0ab8ab51786330c032878f089e175a0abc7890eea215c42c88170f92208c26d8421089e055c55840df97da325c5ce87750fc20a3a05fc5090372210c42892730fba20543ba830f01be05b405f8157026a136c1478421173d037e3c589a31566037c54e430f8f162fbc4f480df180508ce18082c900720c2435281bd016e08cc0dc884310a249cc3ba8c87154e2ec4032815684672ebc659866919090676119819c84530c04164803906120adc18782ad06361dd450d8ba91946328417c828f0fbe05bc114431b90aa215c92c87df051e27341468ba6861f2fdc5b3866917c90ade05b81bc82e303a4072877510aa216492c87c903722c0c56b8a4507be2bd405f862881cb2c145898af7161e26dc284878b01bf113c2f240bd921e1a4c35c800906020b2431b86590e32017c01a80390ef223e43a182e70b52164c0028127248e35cc2c487a706460dcc18883090d8218fc3528727017a037c07480e70eea2c1449a8b1315ee2c3c286817101c9039e42a885724b21ec40dc8b0305ee24cc0738ad681d32bfc561866915d9037e3608727061e0adc18d833301d21eb4428877514ea037c52f43338a1a144c54f431b856e0c6c199896b10ae1ec4074850d0a2631f2199c2b7190e2e7c5f7850d01bd0c6e15b831b066601940ab87c50f621f7c074828f0a1a144c5f8433393ae2f0c5d48bbd0f16144c2278642863725ac33488570f6203a4286851317410c3e1878901120e19a4488430f88b60c3c49f866912e10c3e0b7857f061e0ccc18d850912ee19a44a0445b92ce24f433289648667113c4c0866912850c6e09a833313050c3e22d8922817b243c34986b900120c0416486370cb21c6402f803500721de447c874305ce16a42c985d306e635cc2c487a706460c4431f86a50e4e014c0b791d3082a170c1b480b9017a0c6c187845b9252249c48f844f08a50c6e4b989410cce258a187c0bf0a12252c4a9895101cb113c09a40bd929a25a405f892081730adc0728a29153e02e45f8405f880e103403c855d0eee23e201ac009046a08fc11e81f30d261ae438c80050c6e049c32c890f0d4a00d41b48411081e01e43bb874311f214bc2af87a7010e16bc6b980830492093c8d78c590b06180402f831b0b86014c05e8f150af23c4a05ec2f5061e) (ReplayFast.packedGroup 6 0x66e1098299104906461548b2a82f3097c18f8a5282e700b43028171840a0ebc0838773072d041e083933282df0e7c0d1936b070d059e052895482c30afc0cd415f8d461c220abc43703b504d634e8990825f1a843154129814a16e2093c6030c3d0456012870a82171a7c35a409180420242075c025137503a62d583d081cf007c1ae40e58b121e9a06fc09f02f1036e30087f0819b1bdc2d986f281971e6451b40bf83120ddc2ef8660817b027c01482a101b902ee350862b10dd02e600185fd08ad02b61bb85fb115e0bcc38b85d30ea5025638381e903d639ca049c0150f750196032803c811307a48c0406580f2148404d824304a901860f58ec080bf142c0f481eb1d15016600c910a80ab006480f405381fa43a201ac3b9081e0dda004c1530505001634986b90012001401a824100a6382c30d8b0880a7243c004803504821a4c35c82c9000a0c0401c806106220c8c02a805308e20e3430d868c80ab002434986b9006a090431240538d2618dc487800906021ae41648035048200e402c805300ca020c0028061064a23e418486570c7e1a94393868d00be176c22486c1024e491c0ab85f90dbe17244bc85c301b603a4073808900aa024c3ba866912d9024e5828b130b3e114a02acabf134a015445340899cc21ed474a4065921e002418086930d720b2401a824100720014030832511f2186c0ff40618c6e1a4c3a1877900be186c2fc405f8d1a17843914059865e0c843a1405383661a4c4d486b8806b1a4c48786370d720b2401a8479000a17e432c80df0e3e014c3a1800906020384044815f0c4203944d440538d26243c31b86b9059200d423c80050bf2093431086590e3e037c070800901ca0c0402d815f012a014c5ad824f18b202f2029c095121e1a4c35c82c90012017c31b8659060200d438f800508f2037c070805b02be17e4126862101ca016430486a511f225e4029844900f215743f54053a45e1c9c31f82c900b60a2c03282310126017405682f5049e02ec2e9855d082a01841b480b900a502ee03c840709150196032822f044a02fc43b40ad8b5e0c8c089816680cb02b403280eb13a50196156819100ca283c3348a2e80cb019442487cf037502b64a88bf3015a279204ac90f0d261ae4164800900be18dc32c828b060200d438f800508f2037c070805b02be17e41268621067a039402c86090c7e1a94393806311f214bc04385a90892101c27d850303ce121c05b80cd0072088c03080cb02c20174049809500ca210c3ee80eb017625440568bf281770ab405d8191051103ae5d180ad128502ee1898317177902565078a2d145e27f44488a1913a624342be85a30a1e05cc30889e080cb0194200897e81271e3c04981bd02de20cc4159259080205c40ce810b045202b42bf85e91305018608a816f017615fc094817100c21e3c09a8829106620d43ee8483037203ac156816f0512064462488c7025e02520dccbdf180e143c2f4412982de1e2c17c828d1096213c93781bd025231241568c0317d22daa094c0eb18060c7453840eb86260c5418b8a5e819b02dc02d87270646020c025800d019a045407580bb833a0a34421884b24e649bc0de80ba81d7020c05682f5094e116a031c5b310b9017e349803508f218dc031805f11f216cc42f405f80c61a4c35c890f0592002418086370cb200d438f800508f2037c070805b02be17e41268621067a039402c86090c7e1a9439380870b521cf402f844909f6140c23981e7090e02dc075812902e206742bf81b9019608a42528813101e258493781bd11ee27845dd42298a26143c4af419d9896327c5fa88ed033a2e9a0dcc16f0d4a15fc0308231026a20cc40884a50a1e199c5c440619562315c47b8bbb19860c64030850f0f12175a094c0b70c7e161414688431092212c93987dd101a49bc09481bd017612942df850f11b22e1441f8a8c817731fc5518bf3017623aa094c0b70c7e032c191803904461a040dc8ba302522fca0dcc4a50a26143c4ae40eb816e1a9411480cb0646058401c805d0446024c5078a2d145e27f44488a19121a168c287857d01d5024e34088331056120c92c8093037208cc0b8409381262232119c663146508a63528115822a08a40b88a2d0cce2752114c1b91432282433389cc822b210c425927324de04540dec2310d01045650789e5133a224405dc0610c51018e34986b9121e0b2400483010c6e196401a871f000a11e406f80e100b6057c2fc824d0c420394304863f0d4a1c9c03181bd0892174c203885f0e7a017c05d822913be06e4425926f046604541118681145e27943648a1e845318dc32c86930d7200d438f800508f2037c070890f05920024180805b02be06f420385d310be018c2fc862101ca18fc3528250817718dc32c86930d7200d438f800508f2037c070890f05920024180815f0176217c2fc85ff0c420cf407283ef0c7e1a947de822904a30c1407982338916000c01f4229810608a47b3911b041e10a44e54229810608a46ee8f6a8453083c21589ca837b18dc32c81bd000a00d423c80df0d261ae438f80790aba157c0a985f90c4247dc19841bd8c6e196434986b9006a001423c80df0bf218843f588f90c6e196434986b9006a1c7c002847901be038448782c900120c0402d815f0bf218840728359000200fa0afc46b047e))))) (q (q (q (ReplayFast.packedGroup 6 0x67224ec49d07b514b6458863289e727e43a683ef26d1132e30083af0042132a24bc49701de0dca265c399020e13cc0c9432f952617ec2208717065d01de00e83af04da0dcc27288d70a4e12dc51380d900ee051a1ebc1d5027a132c1eb806f123114a62d6873919ad068e351827903460b2a057c2ef015e055228bc56f05dd14560e1801f1462016c0d441ab8356016c33c451384f60d0c1a9861500020872287c50f1f19141e35183670a0e17e2287c00f1d5d14361c38a13032d142e1b391648a1312bc1424507814e0f440aa84418de61cec525442d86ce10b41a79164885f09f454d40e5869e10bc22082b701ca0e6a280c4ed095e0d22233c467072d13f6351891c89af135c66b431f87c20c7c0a740ed81da1f8c7c240ed89a213f426083c51fe61a94239801d1f0a19144cd88050d32038c1e880dd01da09ea27ec2a51fe511362ae855123ee0ef61de844c89f7003c7c2421fa082087c2bb44eb9f0a138e0078ea684e70a8c0aa82d1084e00944178f348003071c0e58ac90072251c1638000817b02f401c882f038e3cfa05ec2c704e602f47cb908509821f8a25cc8d104b9105e293852300790d6634f8419082e12a431d835915b109ae76a8ed104d63b6a0a4c149007903c62f080f088fb2384090446789ba0a5a119c2331f81114e1d8807885871bc416186fa887715cc41c4431894a10dc023847d07cd0c5e218831687530eac1d441678092158c30983e71b56059a21ac5230a3a07621f5c5cf0ba212e21f2c4ad037201e41f58467000e12421c9c4ad118a0024464843b07250eae25483ab06e90ea61d481f107ca10d422943a985aa17b42f9837b095212b41bb83a9096a01e4248843500060e6a252c4a50fe90cee01583990bde0cec17044db85de07642ad8580898b009c1ca44b780420e5225ac4a90371129e03a84a58bda2182217c4af0d2a1222080c6010d3610bc08043bb877606f224dc049014a1b1224bc01d008108ae28d822a891719d477842d589ce137416a848b07520dda245c4e709ba0b54462837a87cb07c40dc83e480c3018478081e9217d01860f7806087ef02941fb4167886e059a243c51d0a3647da1dcc01b0772026401e43498d2a0d22241c3a923ed018e3a080630e9111868998675225d06f62fe83ad0379103616a84ad14b611841bb42d58812244a043c049010e18e402482d507d1021e31c840d080e021c1aa4471858227ec07844678b5216c41f24457808e2292229d2c500f10fe63fa858900e909ae1358ed31db20fe422b8edc87f309ac7698ed906c2182423384d3099e3a54767809f0056003422983f905e5114e2a1845288cf2a6c8bc827d245e3aa222dceb9002a39fa22bc54108a7191473f426b84d63b62227d2bd25da1862135c0a70d460de473f8493257a098c13583e1029e0c7c75c444d877201e2224c411258910fe17684150843103c21f44158d3e01e40a984eb09211006053837887f308342148ed523fa3b5c1e592d507de079459a867323ad0fde0248563068d0f7e2c684b687a3098417d825c878700649a041b98aae06e21c6cf9b002239fa1bfc00f1f99067e0cf803885e306fc0e0803881ab011c205853d05e20dec89f80d509710dce8fb8a4106ed09fe053827e86bb0d4c13d418383d6060a1adc76708b90cf629281d8866b1654379433388be1052198c5570a9616040ec432f8e3a09ea18ec9f708fd01b652e82b080030004020803b00da08e4634431b8d4209844008744862b467c973917c8627133c5b641c7838e045208fc577014a053c361811e861f0094468419d833a0972162c521010d00ce01989ee857f0afc16283e085eb147427e42af868a0aba179cea9008a399a173c6ff0d990ac64f6835b052200e2060c2e705ea0c6c158909b21420c542fd90a522ae000c003841b08563d0c06082cf813e401a158c2cf073a0c6c17382b11f3e0bcc2fd8fa485e749747d542b185ce0ac4167839d0636497417942cf86360b9c8fb8493059e0c4c192831d17b60bce17985fb061d0c765ed8fa50bf63eaa189cf451e9617ec1ed8f4e859f0c4c18d82e7059e17ec18e832585623e7a18ec31d06473b240078faa863b000c00384cf0712106c0608807001e027c749431b814e0c668dd800f1d810c5e21c8078862b42842ff908a86270b3c2ff830986123e6a187c00f1d910c260078eb8860b005c7d542f5811a185a173c2e705ea029c30b909e85ef18e42fc42f581720b9c05390bc85e7003c76142e785e602e417380a320910bce173808d01464102173c08d05ce0bcc85190a10bfa0bdc85382f5086e3d0c17cc2d9105d0bd604685fd05ee429c001839b09822db2179d33705ce023417a90a3214217f417982f78016221217ac0b9059d0b9e17385fd059d0b9e17384a1250202e47d242e785ce023443482f3905a429a173c0b910d220b486442cf9d86003c7d242b7875613741cc42b1801e3af2157c2430eb90ab609289c0853300547d9428f8756138a146c1b50f690a2e00a87c2851300547f74255802a3f92128c0151fad093e0078ecc8467005484d423183d64b52117c1ef07f108a62a18644844b00547e6422387de4a9a0ffc0151f9d079e001800707361fbc19641db8c661cd431641bd8ea618b20ddc20d04123d4a0dcc54b00f1068e35d86bd0a4a36520cec8d104c1) (ReplayFast.packedGroup 6 0x108c07a904106924134173920d04fa080c1f083d10c2a09ea0dbc0d72086029c0cc9051209e143c6c68d890852022402b85ef04e641041a48f85209a1bfc10f8493095a12a495e86af04c60994134898b0e9e0f8401a827d00f20b9c0cb8a9b0b261dac90c81b7098e10743f9427384e63a9a06bc19920a2015c4c28605207e413c28784290bde17b4104845d2096210406b8ff307de4b7c170442981124b7220ac6030c0241521fac0a1082906660cc808900ae0fd430192db07fe0bb21fac1990112015c1fa92db0852029c371842f802217bc1bc84931d6e39ec40c8eb4885300542168f8887eb00640cc42c38c0214220ccc0570bde17b428780a7033240fc302860323ba410c5008b108333143c044904900ae0664821870f08460e741cf930d208109ce1fa816e8333180410485ed03c60b440aa824d029d051e89d84c118ca1242044c0890a1e015c2fe85fb0bfe051c82e905503da41620a3c50f00ae17ec2fe8089028e14f40cc82c30a1d066628780570bf617f404481470bfa46040f48eac8113022402b85fd0bf617fc287819904e6417484483cf20e909ce28780570bfe17ec2fe8089033209cc176850f00ae02240cc85ff0bf617f4139850f0bfa0b0c2844273a07e4144827857f208506662ff85fb0bfa066413982ec8587082421192650ce21b2489d42738bfe17ec2fe8199032b08248c0817f0329066681f90430412413c1618479033212b40538287087e3fca044c0570bfe09cc00c808885874c9c0ec4089a0a60224755427380ae17f4287904120863a9c1fa8ddc83fb0b0c40181fc828f413c82181ed208d015e21782730852119c02b850f0402145a02bc42f0a1e051c233805705f64d54836442f88ce05cc02b427388ce051c13980570d32160c151801f0362080c6b3858484e710a40a3846700ae143c7f98273208e05cc1ee90428853051c02b80298052027c29d42b783d23ac20a3c59d028e154428782b7058307b428442b78a1e07b482142a593c636920a3c5510b3a119c02b8147054a15bc49680a7018a007c27e827d0f6e00547c584d908510a960a3859d08ce015c8239043209a24b40538ff309b2007c06284fd085e41220a3c59d0b02119c02b8553095e0a9201ec92d005a029c27e82b706c20ebc8b282c107f600f4020824300de051a214cf971f222a6c7ca4393804a084c6a543358a823692197c6a123910bee00f8426854f027c3508029054212e491f42a5925a0a9a09ac20d105e2e44214872e81ff15042be40f588461f6a02bc057070d03b6239850f208641444cd86cf079a1e8c38740e38846179a02bc2a501ea119c02b850f0b3a03fc19780ed01c60e4c3db867d09a21422071c69d01c6037c19a82fb149503b682180ed209903fe2ce846700ae0a9407a850f065e03fc09a4517a0ee0f7480140ff81fe143a09ac4732086266c23d84c109a23fcc07180df026a09dc525432f8d3a160c19783ff0a0f410c825820908464dca197d0491eaa41f210fc21f09190a9607a846700ae0a94197856f01ea015c96d81b5032e09f405783e10b2a141a280c27d032d0cbe216856e854b143c82382a520860cbc1e79050865f1a7428785832096108c8d38ea6854b029c34e836109da082c28081d9235e14a425482c281ff080426a40f5865e119c02b850f01fe03d439682a50726150433e851709a241cc3228f8a8a2f3ffc3228f70872741dc7cc90030df2421a07ac50f00ae119c19780ff0e2e1cb415285170e2e14243db84d1072603d228bc50f0a2e410a2bcc71b06e503fe2c3869d0b06412c104937526e603fc79a841b2086009c9984497877e125a197c0570af2119a152c69d01c6037c15282fb065d15e628785790b0f1cb400a80ff1f1515e6823848101fe410a28bc69d0a2e0f747f945538ade411a28bc0df054a211a286c4ed0d36082c24680210b0d03fe104842301fd0cd607182a5066a04d21d5c4f10a2d0e4e13e850c80af015c1c3d03f05db00547c340578aa21604176857908ce143c0b883930a82015a100c201259e1b3a02bc509099e015c1c34393a59a41da176c57908ce160417683930ade0eac8bb92da8757029c351827d07c215cc0aa439388ce16042bc82ed0ade0d26053834885db143c26a83930ade0bb457583ef07561612176c6a3237e0efc57582ed0ca218c431682bf0e4114260088eac872713542878361119a14241df8aeb07de0e4c83c83ab8aa60f321c9cd9b0ca21f5a05cd1bf01720eb4328868307560e4c1ba45798b02119c28790510b1205c42bc90428b3f29348c1873f252d0d26257834911f51626823855f8abe09f493245818b02162429e459d82e2119a2c4c58108ce143c35085830b1105c601081708b1307242c2c0151f2516062c084668a031404072458386c247222c0d04f0a1e4c1c31b847888cf119c372455383d6154c327457f8412108c906457d95763e1a2bcc4cf0cf90f3e211820903c61cbc1e742a78aee0a9c0ec457387a20bac1a1827a8adf00547c740d78ece08248c080d70cd9157e104916302a9119e00c92e88733009c23383988aab005c7cb4551a09e14f600a8f9688f3072482542f584c6060a0c9c4930009061e51c81f5030d03d638b86910dee130423b849308f1033630186f30dee033423280f5122e0bd40c9406da3ba01b229dc69d0546)) (q (ReplayFast.packedGroup 6 0xe820c2c63703090c6624085fd05ce167c273831885cf0d3c1734319875a227424a41bd8bfa167c0de920b06a61c82181c54707a50bb6053854f0aee163c36542e7a6064cc425784e70906110a16bc41700de0e52167c67513810b160ca812c854b0a940278195056f3e840078ebe854b0b140ca82a5100a1e040468111059d0a96162819505ae023415287d102223e72152c2c505ae013c15b800f05ce0a940ca8ec885cf0654265810885af065418c42c5832a0b1416b82e706be2012173c2c507ba0b5e0ca8324858b06548dd90ab002e4d5484f421f8d3e0b842a684ef0866087a161c04504d10b061318b06856f028c05e42a589a645e2149c01506d909ce17491cb008a056447483031491051e211814684d30d848a44265899e1344813423b812e00ea0c9c19321ed02b61df80ac84730724773409d86c20272116c361230d088e22a8aea843f12a41fa4219802a3c6a107c4ed0c020812103d1990a5e1ebc24841bb84462baa0dbc0150c8d04ce0108dd08223088c4ff40b58d3e158431d800705ae0fb40dd84090912040c8fb404f822202d4027869f0ac20bbc2bb84c1036e309452d4111809e1a7c2b080b5022208b205ac0b50211013e02780b5025904461d482d503761222027c13300f6044402784ea82670444027813301a23a9a099c0d10222013c27d407b8146159c369804706ca0ba403d92ca81a301242b386d30c76028c0688132813b02748c3413381461a8417481330b6e1d2a099d22f05d24a8409040d18ace0d9491782e9001a0344090404f88e6013a084c7110ead03b61d9810881833b140078fa6809f02d40278ec10ee20302059c4d10745013e07686a10166013c02380b50c760d948a68a5102661d5c06a80c30c76081c7498e7d09a20e2420d83ed0a5e1574226864504de3b1a103c209001e0862079c4cf074d03b61e1808d0183294402740b3809e081c0598047031e18ec079822d0fea10dc1fc80750aba03b446740b3816a18ec30480b321364c1c0608a50840f0f0c05a808d119e49e2059c5fd04cd019e2688bea809f02d409680b5009e08d202fc20924ca4b9c0f1404f80be02d45ed804f1d9210ac103817f1d260e2403484c1028202ca027c42b040e019c0279180825b1dbc760405f843e02d40c7820f025a3d24855821b016a081c84f81f100be3b02096c20f043e08b405a812d046b39940078f12825b063c10d80b50eae07c4103805f1d8605c41d7812d0c0247dc7628ec9092611dc93286c908b9017e007812d1f4a07ec7d3805f0d1219d458e422d816a0c9210fc0b5041e1d5c3968324841f02d4388417f840e10ac3fc40b5816a0044088827f0ec5044600a811100220ffc74441118022083c05a81110c760d944508047002a3a3c0bf82090433017c0ef417f845a106c8ab40b5816a004400a8e5e816b05fc0088207016a1d52107c0190ea1075e21587e883771a7c0dbc4050b1a102c2b081b7000e0d620cbc6a10c7615840538196836f15842f18199045506d6215820f163106662d98ad882ff00640bf80111cd20efc45f8198832f04bc45a411181fe065c1c88019036a05c40c78110836b0e443968011003239a40bfcd9b02fe46b20cbc0ff07fe065a0ccc0952301065e2fe80110ea904460dd80b500223b9207fc01126c503e6436804281db009c04f832d08d601e404b83b3072a0b1402081d7068625ec29b40e380321b5206bc5e30d3e158431d820b00c502260088efe80af003c7ea402f805e06dc28780bd00ae038c26a4057811200bc1be850f084606dc05e90490fb603b4820402f836e143c05e80d70112015c2f7802f03321b0407c907713d6181c15287371ff20b4491c40f98a1e06dc02b802f017a035c302905f111218141e680ff07de27fc088402f836e143c06b80bd01f2022402b8197058614f42f7802f036a453c10c808d10e208043534219802a3e642a0873705a206d42f7850104c100be8408541066e3ff48408767031e08240f18b9105a20dbc130825f05260a743bf8bb7043200bc11c823b169e23d465b81eb03d2112a0cbc1b701ae02f407c808900ae17bc2f6899b2086065c300820903c60b447c28645209a087c9878804843f4144824835b20961d9c130825f04fa0af413b853909a63fcc14e877f00722edc11a823b0cb506de06b85528333105483a860520b9065e8218601209d0446830860520a503d61f78746817b035c02b850f01ea065c0cc80bd036e180c08841b7a0b241541ee841e817b066402b80f5017a180c17640bd8332143c02b808901ae065c2f7860723ba15bc0db907507ba400491f82a108260b4416f80bc836f143c06b819703320b042b741998a1e015c07a903f0c06413c0cb90430846035c8ab9046832f03d402b8605070d044600c80150dca1f4c08892cd0dcd03d607a83ff01ea022415b918081eb065c82180892092143c07a90410a1e022402b9043084617b428383cb07de06120cbc19707fe022496d8197832e138c3e8419780ae180482785ed041221040f18ff305a24684126838081af035c02b86030852066417686010a1e06d40cb827d015e130400a913b1f15066606b81990a1e015c300860320a240fc1e7904281af029c21480d70112015c00c86e5069210ba06bc19920a2413c28784290112015c2f780a701ae410c0db903f130a) (q (ReplayFast.packedGroup 6 0x42440af9091008e0d94934889b2009057e0238365211602340064153808e142a0a5cf41211a424c21587db211605ac10691fd212905262a08736827b004400a8e84812300d40484133882e052a080c3af004208141cb810709ea110a070c3af00420ddc8fb849301c103b61d7802109620524235837e80cb0ebc010803d040a01941cb40e187de376a032c5b1113e178403240c983d24b52063c49f0d9d02e62a08b9081334d5c86b40658a42176403240918b1a12c4070826f072a16a4031408787fa1d1a03ac3af236a165a020c36b076a04f402084bc80e7003c76e404b8c0a04ca01ec099009613bc17781d900e600f4048808719ae057403a80b88133012c277803d004e10dc25380ed094901d6261809280e701cc01e804b014213bc34f848d043e009c1b180c9001901ce01e804b014213bc34f848d0506153401384ab07ea0a5c1d8839480bb34842cc404b807a009c02580a7069d012e01e8027009609b41d784ad0952057c14b83b906de0e52025c04b060a005c0098e8e809701740c7804b007a024c06380730e06130c03a84c1014e1a8c04c80131d3e39e475181bd09462b1495e4099850e004c00b8e8915363a3202ec04b007a009c0538093114601cc28588cf0f4200f402e81670606004c179404b8126031c0254075807a0bbc0ec83cf0a9610c426680750831012e0258237031e00f4053809300e61c0c26188cf0132440480e90ff09820ffa04cc1a3079d012e1e28237031e00f40498703098601cc1e784c1009640a47fb8e9704163dda025c18f00960402039c03d004e142c26180a70d4601cc18f8271144a02640ec80c988fe10d416b4099863e09c42f680a7256600f4013850b09ba0e3c064898700720264097c153025d01ce01e8027014e4acc351881d00e613742a6847106360b941d6825d04e200e40e7823a84cf151c58542378126228c127420b8a8e0b648c541bd9d3e2a6c7514169804e084c11b8a368203210474b407580ea00f2020c1cd1b7a21cc0204075808e18e401e8027086e01d2072c00f04d501d61f48075080e0392039c03d004e01ca072c1b909ba219a039c0731039035e31c8266810f1c0c01e407389ce137401e8453073101060398042807b00f402086a3014e0b540b480d7010e13bc0158100810f039414c80d7010e06f479b8f2510823cfa0dec0e5010e0a6405386a3037a0c547fa40878082158c04382ee837b035c14c804105aa029c1dd929b262215541824101837a0b8406c81d90346152c1c340d781ae010416a80a7007a1804276820b03b2130c2a5810106310a6614c804105aa0fe214cc04101ae0b5417c871281af029c06b8040837b031c01e416780263b72076c3950aae03b2043c041009202940b38563007a137427380870d9616441aa85f3091e1b0c15740a980c6178a020c6a3014e06f402080a90ae23d6a054c03d0152024435180a7063e0de442d833a851b3b440078fb2815302a4107c6a3014e0c52072c8a3007902a6020803d1146226486a403d81260b54020803d04323d1a01ec09305aa02a40498041007a083c85c403d807a02a404980412622024480540a981260b5404980a901ca010412a40a98126039435180a90082024c01e809126220a34818403d8126010416a8299007a423a14cc09305320b560f882d506620bba054c2e701510a660208299012600f6302803c882b02d42f141698d4620f44ab85b50ac60b840b4440591a628743be433f8ac6012419f43c9802a3f9a1ddc02107490e6e3d2862e863b1e5c7708011213906f6048840506f101061cd80408097003c0098fc71f5e0c1414383ba8083029c04980230d460f14025804105de076423f855b099a10d422184b680830f1404981bd1146012c01080a700460c741fc86a309ba139c238841500f207742a785770926163c08d82d105c60b741d6825d04e200e40e7803b08de01041ce82470cc21ca48cf83c9049d046e08d8260882b029c049802307f2133463785768237144408d404b878a0084025850a881b15cc12e440582be0cea1ffc28715350f3e17784d703b10e6e0488021075e09b42548149112e02441bfc09b06a6090c98b82b2860b0dfc774424f849e3eba082c60d020907f61e78019060904163d9900681cb1a6c2768601090203942868003020a2c840fe839a8127024c3ce872b1d010fe61fc8e69001e3c5a1fcc0170fd90fb686e80131db50f9600988b687af1c0485343cf844a42921c3c9f7097d0cee1b18021075e27fc8d5800d08d633aa18ec0a70d4613bc01581d908fe1334291833b07290c663fe881e855f062c4df818c837b029c300850c8173029c35184ef00560c7406c40a9870e02e418c8387055e02a423181bc8797433c3a690ca8787093415843bb9f962a6c7e643b38d4615949b282e9245e20043a543ad861a0aaa1d4c1c91e99031e063836300420f5c00641a3814e068a1d3c5f3088102e62fe80b8874712a420643a189520f9219dc4ef06750c6616a831885db173c17642af8bc20eea11bc237055d05e634e817881c705f407143898876053a1c3c5fd0b3d0dbe25488c486db158c24d42b1a3ba0ac21acc6f505dd057e053815e869f1a6c41043498c0614ea087c40b021d0a3e1b38c18820b180414740d18b16041203dc07b01a100a63018028866f180c4dc432d804e) (ReplayFast.packedGroup 6 0x3d3a010c09b048a00b4350804f004e01ac1d78101013e17b44ff826d06760fbc07783730042165c1d48f4e80430ebc01080908137091401686a1009e019401380851e8e0a9418a408581c2423a035c3af0042180410281070a920e5a013c2450996019411b804f048a009c1b192cb005e01940358111211e402c42090b880d7091404f802d04e6013c350809b0bda09a41d789ff04da16340358297096e0214031406b804e14ac20b84e500d6036204dc1710489013e016804f01361b5c122802d0c7602763508130813700b4027830900cb05cc122404b86c602c2016c12d005a012c032809b031e02741e38f84813b063c016804b00ca026c00783c71d4d026e84c903f05f23d02032c04b00ca063c2a0809b17223c4a04dc18f0a82003c5c88e6480cb024c02582b701360912025c02d048a012c03283c5005e02741eb83c701da20b204ec3c5022200ba032c04b005a0914049818f013a423c1e3802e8097091401382b8805b091411a83c50532012c051802d069201947a780b921a101960518287005a0d2430282af09a601940a4853905a209f412c85eb13e6214a032cfad00ca04ca157cf270172404a14cc235078a091414c804b809600ba14cc283048908d614c8235048a0abc04681731e86429c17c9040855f091411a8287005a0d241578092853308d4122802d01460d241438299063a0abe30280648533028c122802d07490a1e30282a10d1e214c29989f304b108d61228283050e023411a8173213908d604f8605086e079c11a8037886e0fec15180370dd108d6046809d046a429a143c02d0692233c85d90b9005e266c1e94283805a0ae2137c6370d4248bc174934884d7028c161424580be0c920abc05f24fa017c85590b502ae42a42a0824517223d12122d0ab216a42a4012854106c24b2c82182d90e6e42cc0f8c2a30c0606c41018b1a82af017c85a81571e8a083400f81f11636410a0f8c0a30749055e1b090b5004a4b2c0ab41a38142068a065c02d0c0a032c12287c682af410c06a85750f9904ce00b90a681db3e6c24f908a813b0ebc0b8826d03e2055a04dc02100920d940f8809d075e47dc1bb813301da026c1b982430a4e0aca0abc5ed02ad08ee2da836c846f0b148484235a14a1924820422d8bfe100a10fc4c117d5086e2bb86bf05dd083e01284268413158c24784910a36140c2d882ba83b70a84094815480bf017c049413b86ce04ea0e7c1ed03f9037e09480de837b10b4351836108260a841e88512836b108c89d84c118ca0bba0d1c4f114b105fe274807880bf4d5402f415386be00ba09fc5ff065d04a6168882e80bf017c15b4103804a4882060c4b1096609bc18b855d07e102b6206826080bf017c06280c080bf040c1e2836106fa017c05681030252013c84892cd212d04a6081812921864b348684129820604a40a9813f02fe4b34191417f8f022104860413f820604a40a98209027e294411a842b02fe455c191417fa1824c3c8064153a07e42443249096827f040c1be83c500be04a41048a51045a0efc575821b117e0f541ec81fb046a10ac0da8b9700c2151424c412986fa0f1402f810306c204a4056c5fb235e18e42fd83bf15d602b42bc81da82530c8c094813f001e3e6c4208f72827f3ae44208e928253012404e41038182031409486c1032e0df40608103027e029c0a9817f014e003c5288f1282ff2944732415385f2063a09fc6a3207e083c79a813f0c72102c02691bf08ae18741d08374827f12648c0412981820df40818323075617ec41d80a70252294411a412989d60be484c817f202503061be83c50182017a081c0a7078a012419f856302a6059c2bb82ef11aa047c02f84ad02520b7409f83e7023216c422281030b8e118c1d5856c818303040d192cd0259022e00380d50115068e0d183230c0621a40c741a3834603040e780290c060a8c0eb80030362080c10f8b1b0379087e58d904684171c9432685d108c9075e00f8348839f413c8608fab0a8a0b648c58ec883470d9402480a3159103060b380c105f6065c0c740c18d46057c060872705f6068c0fd840505b2073c7618fa5218e1d9c09281ef138a04dc59841cf85b2029c0e787cd03de075c39b852f11a9075e76387670d61073e33a842d07961fec32541a3814e413c4618a511e69059e053804907ee158c0a9892d0aee0bbc08f82ed02520b7409f83e70b621b2a0a5c4a90011017e15b814b009e017c0b39049078e43220b3c05f0296013c0b39043078e42d20b3c05f0296013c0b381a307ae1d5c1e392e88347013c1b281a3008e45340de83c71136404a0dec89b1fe5068e02781a31ea2075c0b590cc8347068c0b583c71e69068e10481e323020b6424c418f9f5a003c765405f8296059c02f90ad0d5a028c0248a51045a3d2c033900e80bf028c02f818f2136068c5288f44834745f418a919f04fa1a7434b82d104b242cc16090b0831f028c024804f216a0824528808b1e8a42bc1ad90b30d3a0c5202fc18f0346028c027805f0d3a06f47a183831e9d06f621587db214e230c85241a3831e028c0248209045a022c0d18f4d05a639920d1c42b03ae2f9c80841538ac615dc177851b009212b40948152831f028c5284167825a157c0a5415f8c72102c01a83a106f5052e0a5908e82a70c5c1f3414b8296006c0a5908d02a6)))) (q (q (ReplayFast.packedGroup 6 0x19dc0208031009e038c0208031009e001c005c01526aa1ef2003c0a3013e002c01986a10c7621a405885ff1332038c31d8007018601840fd8689011602247f6907b08c20ab478240898d12024426c8b45016603dc1ce91f706e614945a3860b011102ce00380c1253247da048c76d0ec21d943c6875f024a0b3a045c13701a21d22020c0310082447c43580310066444c012834903924482020c025069200c4027804100d7004478240418062013c020886b09b244ec32a40418062013c0308041009b004474e40418066495491f4031806600c4020800b009a02ac09f808d00d622cc87c80d52236150c8b8818480d7028c03584d301160354017809122f23f446e7911881234ad4002408b811a3f046e7819326ed01ae046809f1062406c06a92d304ad013602080a3001600c401080330d4200940268603054602c402581af04b606cc131818304a10136010803100d600c4020808d01460084019802501220a4c269937708f6124c29780b3005e022c8bc911721de07ac02640b3800e0d5c1f883ef087202cc05e80b921e902f68fb8409077902ce7ea800f1de102460188041011a0314119408ba24a1f9c88a40418062008402080330c6e00941a4886b00e2024403584d308f614bc0bd802f0a8619aa020c031004a0d24010803310d6022c017801100e20104335917909a63bda045c033006200941a4886b244601040108025069201ac01284d308f614bc06b4041a05640bc0e4902c8063031c01080310066002c055808d0146027c04580bd0166032c0209026819717340db40b3814602f4005813f0156027c96680ec8117023404582250c6e001c079404180820f6a025c603004a0a8c0d881af05be0e9c166819a8063032c063808d0146008401980250062012c05e80b3044a218c30182a3035e06c40e5820305be359c10884c90f0e1f2a059c09f004a036405982a30362080c6b3889b25a640ca06cc6030167226c96990348097002c003863b016202cc02540318146027c01984cf006202f423b849301b245e40db40d991360dec96983ef206202e48194031899e027c00380330c7621a406c80b308ee28ac2678477092647dc23d839d0061036631d800701b202cc08240d98d82001c06180c1120a47da065c0c5012501c68ee86a1247e104c16f82a1004a0d240e381cb007206a416380fb01ba057403880f8818f008401980cb10d600941a48637018e036406d80e1017a03b607a84d1237a1e1c2e6839d092647dc07640f586be40d2070c025069209ba06dd1dd247e0b4416f81e30406072c29a40d9804a133c008801924ba0f6c23d839d092614bc8fb80d7017a45e4770406d8c6e031c01283490d4201b4002890b0d7609340e340cb804a0d24010803310d6032c0088f0d03d60d24350810105a2077c8ed83810406098c0c181b3035a17b49a440d7a59617d40bd40cb802200540f68e84818f00941a486a10bfe02141e1819c817307ac3a3404d81ea0dea025c01504a501062498005145500c6018852f08360fc201bc10f07820132019c033006e4ce4010403382e600dc02780410066028c017828926ba005402887bc808300cc01b80d5009e0a2402086a9051501060198037014615bc0274037817218140198007020e00dc04f8169018e036c431804b05461a743c1863d0dd21bcc37d82cd0196010432640cb90c60a8c37482cd0072147c04f81230bd6036c4bd869d0c0a001c38b8a5d0422032c10b86610d7a163419640c7806602340638037020e00bc4cf809f01ae008406c808d07a6440a06bd1111b4a40a201bc107018e02e43028033000e035c21b886107f61474298809f03ce00dc27f85cf0b520382083c0a30065038620c83e6818f05cc05cc033011a0384119803301720384012808d0146027c0ab802f018e180c15181b104062c6c0ff40c7811a031c1328b6c81c300cc05180b901c2041c1a892d0820f02e407090a90066028c88e802f01363bb2070c0e10402038401980a30172143c08386c70b35041e00a81568173024c05c80ff02ad02e601980d501c200940ab80a3020e151416c8737020207c405c41079136027c05187b681c3055c03f8033013e226c0708ea4820307ac0f040ef811a1b42070c00f111d036616c814901b1031e87d835f2209013e02f90aa806700cc0638fa300223a1a019c033119e013c01780c7004a0d243028dd11fca19247f340c7802a0082027c2830067013c019867710d600cc0ab80ef018e00bc1a8809b05b21cdc77b40c781de21ac019815701c2031c7ed8fd1066a3de2063c66b0a8202446d280c7058643e2077c03302ae01fe00a8fdc806700cc027c025069100ce4358033009e00bc02f865500a20a22027c86b0066017c0a9850f04aa0c4c1e4403380be01140198269267100ce435805f008a03bc0198269036e0f740824033808a00940ac82a9066e064401984f700fe19042b4804e81df21ac02f804504d2073c0db40eda25a4b6488140e1804a0a8496587f70bee0e2c09540d99dd2026c88840b9a1063c3489a809b83d21f32048c0111d3102162ff839280eb0e6c318406b802a3f6a032c1c70071013e0ac8045088e0bfc08c402d924a15da013c6a3014e00f40b383f7125a0822010c021007a0912010c10900ca08dc122804f004e01ac03280850136008403a8f271082) (q (ReplayFast.packedGroup 6 0x96c0d08868825720dc0144121825601547b280290242070c0eb80231ec63d9c078874d25ca4d3a095cf6100523c640518f390a8a070c523864501e104a616581c30536061a084c8dd0351015601481210faa377c51881f300aa1ea4084801f0052070c0d2829b232e0282092c67b061a00e2091d2f5067a1c82087c10f01ba0272087c05b005103c60788f2080b70c7c51c80a11462070c29a805b071103c60078e74814328e40e1801f01e228c204ec10f1e29019e050869f0ac202740334121844e00a208cca39082648fc1508514821f003c7334091947204fc0878090822702841fa84e1020d009e0be802704fe001a088c2f1031103c6313846f01e2342a087c1bf0f51042e51c81f5146104261888514820f1a7c0a5848c820b003c7dc407380e63efa080c40b15d600da040c0450101038e0ca80e281ff3b3c07dc00f1f6103e676d800f1f7903d60078fb481e7158434f803d0922042c28d81990a0503be0be8015071903b679e8b1b1edd038e382805e81c318e419f40dd832a1c14010403f84c600fa06dc0a1028d01b60098eec8087075497183bf00da0b2416386351272010a01fc4930af500761df81d510ca2bac00e8dc3007d034605182e9256623a402280d081b3031c05c81f505be09d418340d784e20c3412e40d5818e4acc06680b88163006c058406d80da01c2068d2b3245e472c174847d04e20ca415540cd85ca0a7c8ed40cb85ca0a748d0407180e202aa064c36505ed031e13881d2818709d459c40c19de24af477b4009863e09c413a86a3014e0de425484ad05b600e40fa817523ae103c00440bf8c6e0c7c13882750d46029c1bc84a9084204bc04440bd803a02aa05dc1e5017d02e601c81f5138500b659e802c816b00f450340b3890a1aca00bc0b31d06005c76f40b3802621f2054c177015102c60ea886525c619ec01d8c67058e172a055c1d510ca4b8c1df8aeb050a370c52a40a983aa21941df867b18ce00fa026c69f016a0134085409d8ac2068a04ac45107bd00ee0c4867b18ce00ea004c17f001102460fa8188811714b4317408983ea067a03fc25d13a2097a038c1d5077e006c193406d83aa125a02ec36900b9012602483e080d700f410d400b80160f5a034c6370cb1018607f832480b300f450b4055856a00a2018c0072121009e0be8026800f001c014400186c20002014c021004f00a417d802700620512027c353011d009e01486a30062009c053804f028e0862027c03d0671009e0188029032e009c02780950022398c3e68e76809f1a8c0af404983b20a041ac4031809e00a40188049043e0182024c02900621bb402c804f014e075c02486a3014e051c81a88c3206d0126053803d0ac6012410d8a1708ea01541f34061854205541778113131900c601480a703ae00a402c804f006200bc03081db003201a400a806c80c3013c018802900b201ac00c86a3014e0054030806da67e3dea018c02900b2013c0cb81db003200c480088c3200500c6018806985f240a2018c6a302be00c496a40678c7602a2030c1472039016601482fb00b2013c014806109821364177852f17220952030cbeb009d016605b8029014e00f402c80490ac6086c23a812902410166027802917d6136429e820d0982029c2f184d916360044787404f805201640308135009d018601e807e80b300a402780a723ba075c500820d17224cec0f1404f8032013c01480a7007a016480d892d0542012a02cc029007a01640648e9880b3029c0de404f809e00a4053801103ae00f477b404f8052013c01e805925aa07a477640598d8202dc01e80590ac6012410d8a1704760f9a02cc6c1080a00f441e80111d5a050c02c82d9041a1d9c52f8a890a0a470202cc03d1df1013e053804f03ae00f40cb911a809f00f436081970cd5012e2f7812904c100a60259339009605140258061009e00a40338104809f012c0308bdb03f9012e03080150096016478e80610096016400f8015009e180c01482a303ae3df40d887bd0eb2080c21287f8809f0184025804e80b3005402c806d00523c441ee8f1a80b30164062801f06c20df402786030d3a0a8c50680ab097606c4066821d04160c8412d86b702a204f2025c01500223a1c030801500d201b4014804a80db4b34791406980c205ac44d806880d708348b1923e80d32fac106842b098201a496a8141131a00c2030c0ff02e6024a027c015009d016600a933f04623f82027d33f009d015602486c4809f3f7c5ed8fe4809b158420a81990745012e44d8f10806f00d401b40338bfe0a3a018c1e903d63a82005c01903fd001e019800b0c6e0274003400b804a002c018804b0042038c1a4404b8016008402580ef0099012e0198007006200841b187910d3222f4151804b0dd2096c0d982f4809b00941a480318062008400580190da100c6010800b006200cc0e4804180320892018c0210066001c3028391036e002e0b980078062013c020800726ba002c07140078062013c9ae802506920104018804f000e013402c801926ce43f2026c007006600c4027807100a9001e018804f0066001c0368025069201040268061073a03dc0354061858600941bb841123ee0d2431b83eb0ad602ea026c031009e00cc038804c808300c4003804f0082038c435404180660d9409f86370816115c01b40078062) (ReplayFast.packedGroup 6 0x41f0829b05d60bf40c64017828e0bec3518367002e17fc2fc813b147204a40e2890300e9005e01e801704ea018200bc147007a00d42168016806b001417d8001009a474c031802913b207dc01a8213068a090429a814113ba020c074805880c71a8c51c81f50536145405e404d9462012403385c080930d741f1403580ce00a40d6880b02950016002804c805b030477a40098d4600140148067005a011400482fb0072052c01a814f0092025c03e404988ea0dc40354035800a00a403381c7010a011412480a5006a06b42f68049010208fc123865a809300f4110843d08be277201ac0050052019c0e38249014a1a8c004803d23a6194c1218081087a117c330402d8012104c1508159027204b403240058d460014004c2e30179001635180c314720332000c009005a112434f8583085a0124034800500020a5405784e909be00d403c40018012008434f802d0b0610b4004804900d200140008353024a065407740018002018c34f802d0b0610b4004804900d2001416482bf007a181c1df863480031a7c0168583085a00240248069000a0af4000802880c71a7c0168583085a00240248069000a0af405182d1057e018c9a880be80c71a7c0168583089218dc01e86070d06044c08380910ab2018a05fc067035101fe355837680d318dc16f812d02da1d0c3758784800b00b421680090092001434f858304f600e41f0807f0dde034c03480290826069c04885b1012e020a048c03d012208ac20040918ba614fa03fc69f005a160c083840f0d0e2772034c02d085a002413d80490072112431b869f024601fc089840f0d0e197411e8069076e18d2034c0690059012634f83410686034406582db04f601fa004c009017e00b2004c009005a0124034c69f0b0600f43034009801200b2024c69f005a160c1b38090805b001403480d5005a18dc34f804901b204bc19587428123034404840698e5600840ca80690f3a3b32034c029041e0344014822d02660d3406d81cb00d1036e13f869f128a08fc8eb80db13b501a600280d1005204cc1098535028209fc01e808300b219042d5843d08c60ccc0344133880608b431b869f026604b40fb83e282a30424146414b8426085401c408783de021a0a4c82f021202720a3c03d01fd04d61f98134828b1c141f24143807a0374869414188ea059209fc0dd0dad04ee01e8060817b0a6c05e40b58ba6178405a413188da1a2a07cc0f901e102de2458ef2815302a40e285ff00ea22c405b92f2815302a438688b109f101de86d84231af500ae1368131018e4c5a006c36300560034011807681574b4c82a401d803a02aa001c00308b101fe001807e8273000c4be410d80060432094c003025102b600180ac820f000c08340f3800603ca06bc00301ad02d600180b48097000c02541378006051a09ac00302dd046e001811a8267000c1e1413180060cea097c00323b50006001800080ef000c03b412d80060f42092c0030561048600181788047000c011411d80062892088c003068d04260018a5081f3000c4fb40f5800621aa078c00308fd036e00181dc81ab000c95940d180064772006c003001902f60018260815307042ff80f0814304ac05040a78e0a0a3202ac10f00a9028e0018adc813f07bc96a40958152006c05e408d800e4bc203dc01900bd01c69668fbc8007029c001807b01ba03fc06e808d00e2058a046c0dd013e01c40078e9480e3023444d8070811f0374127407b80f6023606e8071011a093a03dc0dd013e01ec74a800f02c501ee03880dd099609b4249937701f101c605380dd00e23b4c03880a701ba03d2038c0a70007001c0e180a7000e000c0c4818b03ca092c0844067804a00a2026c1030051001602686370766472c91782bd00f61a84174807100ce1d0c19580a30602023c120827b00d2025400240a38cbe196c23485d480e3028c06a80a32566472c91782bd00e24774066c1f5022101c6382807b00ce0a340688c6f0139019e31b86a105d21d22026d1cb245e18dc17486a10b060934375874280930b9409b80d8807f00fc7de8263007a3ec421680e7014e1a8c033827106f2124c95e80711f6d00fe21680e7014e09d44cb80db1f6e012405c8fb9007e3efc026828d045e39fa024c42d01ce00f47d880a7053e03340248fbf098200fc89d8fb902020a3206dc3ab132e01c2033c0db051a108c0338fbf0d46027c103809d17c61ee47c340db80ce3efc1d58fbd02023ee43a6876711861ccc04e813b05b23e1a033c0db00ce0a3206dc6a301b503c6386862e81d717b40758025014e477447282a72566058409240bb87de02ea076c30f00510296052855b02b648a2073cfbb001e3b62021c177008500fe351831f007e0de205bc5e10e4213e202ac0e7016e048402a80291472007c0e18a47034a03c46ef82750c4e049c28a81af035209842f68203023a028c3a180ed0272226c37c8f16824f28e414d87690071039e09080550052070c073812b1e623ccc2678127031504ae00f81c3034a28e404f82a113661454130412784f203c43f18f108243228c01440b3908a008a02acf6102423da478c80551ebe04ac07884a104523ce445e92231ece4ddc7964055825603c435080290c760c2c02a82631e3212843f186b30166130437e812680ab39ac350802900aa3d949b682d10316))) (q (ReplayFast.packedGroup 6 0x3a52005c0210e0a001c96a81ef0209000e010800300120014000836113fe09b41d7810d001a008c0639317148200ac8d5848700de1312001c00500be0004382837d000e008c0018043013a181c00590eb267e029c43488c300e5002e382800700e21c1400392cd001e3b6a003c001000d0016010800500160084382824e8017051401040098016065400480208017000404680098e0a00240028ece80131c1400280fa800f001c002c1c30312079400292d500a9000e00080dd0016001c97880010016001c08480dd000600240008007051a133c008826b22f200ba008c001000e1b5a005c00b000603740848005051a004400983ed04d64b4c82e40138046039c2678383168245e47d7826b1f0d004608480dd000a0a340018dc904d602aa005c0050016000c06e8109051a0044135809525a6416a008c0dd0016000c6e483ed099e008c073849d0fc63eba005c001000603740848007051a002c84690e1262609ac0dd84288017000408480dd000e0a34001809304d610a42a192430002001c004d09700223b6a001c0dd021200040018099000b000400280068007000400d80030d42002404a80050c0e43ac146858300a5002600080030d42006c00390eb051a437c07e90e90b06088c3034003800209ac0018005051a3b4c82c807304ce35843e680bb21d10016063801b038604ac33f86270296049c0d440038002001c018802f1da6026c0394001800600040aa83e1000a17fc00440058d46001400580e3026e0a32005c0dd00020554168814880030374002800100be002c077400180060254005801309861c14001828d0d46000400a805d03aa165c04e801b016200ec06780f8802b001400080768027130c00181d5002a000c0ea8013018e048c00c86a3001600041b3926902220aac05a8345002d005602381890f3e043a009c0030bf60a5414f8015002600640e8803904ea048200cc0030002022c432401584f20532009c69b03f21c6c078400b8006000417d800b0052021400c8125002600540194017802e06e200cc2fb05220a6c001800b0052021401c827700270bec14881230006002c01480850bfe00040e68012800b001417d8003000a000401e800b1b7a15d446e40178d1610d431a401581ea18f2009c075026218ca005c0030002071405980a90311002607682710355001606e8146800700f400480dd01fe002417d86a30006004c2008493063e098c216803d005a000401e800900060bec005810f0d46004c2008493063e098c00a8017257a00148944017800200f40048003085a027c893400b803e004a002c1ef0012000c3518013063e098c2008493007a0bec00a84f3257a44ac11792d5000a002c7af4015807a015a009c03d00120182001c009000200f4001810f002643d404f8ede802700f400a82fb0012000c08780290002004c77880b71de63bdc106835b1df200143ec8eec80070024000803d0006005c87990f521f63b7c13f822f21dd005e00a80090026009401e8019002e3af2001c01506ce03d4001801505f6002401e8035004e43e4830830321dd009e004803d004e151c0364035800200f401a802705b21cdc8948ef71616446a013c001007a009a01ad0f907a64182013d06f20e2021c756401581ba002401e8dc50285002600a8009014200a2004c015003e017c084813d26aa0022005c0d105f628e406a80eb063e00e4178824d0229002600a8025002e0054005800900be000408186d103d600443e68eaa80170054004803500be002c00082fb004e00440208239063900d600a801f804a005e51c86a30002070c095811d0075005600480e3049e0054071935502a100560718009002a1a9404e842b041a00045f5866f09820e1496a839d002e436c99f91f706ee0bbc146898f0969005e0f786751da9005600480dd01ce10b412740098012004c00a80dd05f63b52004c01500263c2400484c300f50026009801500123c1c00b8f0b11861d9c3a68e710e621ccc29782d105b23ac4022811e802f004c00a80dd1daa002428c8efb000a009c02f40158d46004c0048015026a037414682fb1dfa0e7c07b8e9b02561e5a00ac00902121f94087400585f6001407940098026000438a40058d3e0462000c001000a04a42168092800b00042168023027d000600282fb01ba005c08080dd000a0bec36b800500021a8c0708009019204840848275021e02e414f804a800b001400a801f012500560268005011d00261a1834b05d6028a002c035003e00d401f8051000a0004033805f00920a4414d804f029e0b4400482eb069a0bf40f181e107c6080c0f481ad002a06cc7448e8d1d1e060422740098d462ce4004404f806a014401f80490522001402f827b069a0c0402783ef00b214bc17784c1227604f202cc05f079a04f2027c07f0cc1012603386a300020f840968155015a239400482e3009e012201fc0c5006b014406e8005000201cc1468059063e00fc02d800f0069016e3518059063e100436180dd007e035c02880e50d46100425684a9063e09d4210808900f2136c17181170ab6046a02cc0dd08b603740088308802f005c1464051809a042408780050d4600040af871311860c12026c005009a007c03d404d81ba0f9201ac0511d51007e085805b0386007c10a88f2802f06d4002c0dd028e005c002813b029e) (q (ReplayFast.packedGroup 1 0x84003800126aa029a001c4cb0005000600280030996001400080210212007401b40018002008400281090e0a001c04e80090006002c769889b01be) (ReplayFast.packedGroup 0 0x1ba001c07780050002000c0044001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38362 : (runProg 6 (evenMask 217) (s38362,get4 s38362 0) p38362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h70 h74 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s38362 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3660,Z7305,(R u65 Z24 65)⟩,⟨(R Z1147 u70 70),Z5160,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1948,(R Z5703 u126 126),Z1948,Z1948⟩,⟨(R u113 Z2615 113),Z6448,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z349,Z4751,Z7478,Z349⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨Z2115,Z5824,Z2115,Z2115⟩,⟨Z2866,(R (R Z6907 u70 70) u74 74),Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4907,Z7745,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),Z5404,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2239,(R Z6076 u70 70),Z2239,Z2239⟩,⟨Z3055,(R Z7017 u70 70),Z3055,Z3055⟩⟩,⟨⟨(R u2 Z900 2),Z5053,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5543,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2362 48),Z6282,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3260,(R Z7186 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3761,Z7356,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z5181 u126 126),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1984,Z5734,Z1984,Z1984⟩,⟨Z2662,Z6584,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z447 65),Z4779,Z7525,(R u65 Z447 65)⟩,⟨(R u89 Z1400 89),Z5293,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2146,Z5849,Z2146,Z2146⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6927 u70 70),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z670,Z4930,Z7780,Z670⟩,⟨(R u96 Z1600 96),Z5430,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2275 112),Z6116,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,(R Z7050 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z971,(R Z5071 u126 126),Z971,Z971⟩,⟨Z1824,Z5566,Z1824,Z1824⟩,⟨(R u48 Z2408 48),Z6318,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,(R Z7207 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3864,Z7401,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u96 Z1242 96),Z5203,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2026 u119 119),Z5760,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2748,Z6652,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4819,Z7550,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1445 96),Z5332,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z5870,Z2189,Z2189⟩,⟨Z2999,(R Z6952 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z724,Z4973,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5487,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2312,(R Z6170 u74 74),Z2312,Z2312⟩,⟨(R Z3152 u126 126),Z7082,(R Z3152 u126 126),(R Z3152 u126 126)⟩⟩,⟨⟨Z1017,Z5098,Z1017,Z1017⟩,⟨(R u68 Z1863 68),Z5585,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u48 Z2461 48),Z6352,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,(R Z7248 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z309,Z4212,Z7444,Z309⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5236,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2061 112),Z5791,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2786 u114 114) u126 126),(R Z6885 u70 70),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩⟩,⟨⟨Z564,Z4875,Z7599,Z564⟩,⟨Z1502,Z5374,Z1502,Z1502⟩,⟨Z2219,(R Z6038 u70 70),Z2219,Z2219⟩,⟨Z3034,(R Z6993 u70 70),Z3034,Z3034⟩⟩,⟨⟨Z771,Z5028,Z771,Z771⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5519 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2338,(R Z6212 u74 74),Z2338,Z2338⟩,⟨Z3182,Z7138,Z3182,Z3182⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5132,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1913,Z5671,Z1913,Z1913⟩,⟨(R u112 Z2481 112),Z6396,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3579,(R Z7267 u74 74),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,Z7311,(R u65 Z30 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5165,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1955,Z5712,Z1955,Z1955⟩,⟨Z2628,Z6540,Z2628,Z2628⟩⟩,⟨⟨Z353,Z4757,Z7488,Z353⟩,⟨(R Z1381 u25 25),Z5267,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2130,Z5828,Z2130,Z2130⟩,⟨(R Z2887 u119 119),(R (R Z6911 u70 70) u74 74),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z653,Z4915,Z7749,Z653⟩,⟨Z1572,Z5411,Z1572,Z1572⟩,⟨(R u48 Z2243 48),(R Z6090 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3066,(R Z7025 u70 70),Z3066,Z3066⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5059,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z5549 u126 126),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2376 112),Z6293,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7192 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,Z7361,(R u65 Z128 65)⟩,⟨(R u32 Z1210 32),(R Z5185 u126 126),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1993 55),(R Z5741 u126 126),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2673,Z6602,Z2673,Z2673⟩⟩,⟨⟨(R u2 Z470 2),Z4789,Z7531,(R u2 Z470 2)⟩,⟨Z1406,Z5303,Z1406,Z1406⟩,⟨Z2164,Z5856,Z2164,Z2164⟩,⟨Z2959,(R Z6933 u70 70),Z2959,Z2959⟩⟩,⟨⟨Z678,(R Z4935 u126 126),Z7789,Z678⟩,⟨(R u96 Z1604 96),Z5455,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2285 112),Z6132,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,Z7055,Z3108,Z3108⟩⟩,⟨⟨(R Z983 u81 81),Z5077,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,Z5571,Z1845,Z1845⟩,⟨(R u112 Z2428 112),Z6324,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,(R Z7212 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3876,Z7405,(R u65 Z238 65)⟩,⟨(R u89 Z1281 89),Z5211,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2030,Z5767,Z2030,Z2030⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6670,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z544,Z4825,Z7556,Z544⟩,⟨(R u96 Z1452 96),Z5337,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2198,Z5895,Z2198,Z2198⟩,⟨Z3018,(R Z6957 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z738,Z4992,Z738,Z738⟩,⟨(R u96 Z1647 96),(R Z5497 u126 126),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2319,(R Z6176 u74 74),Z2319,Z2319⟩,⟨(R Z3156 u126 126),Z7088,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z1022,Z5106,Z1022,Z1022⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5624,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2467 48),Z6367,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,(R Z7252 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4632,Z7452,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1326,Z5248,Z1326,Z1326⟩,⟨(R u112 Z2070 112),Z5801,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2807 55),(R Z6891 u70 70),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z590 u4 4),Z4882,Z7613,(R Z590 u4 4)⟩,⟨(R u89 Z1511 89),Z5381,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2227,(R Z6045 u70 70),Z2227,Z2227⟩,⟨Z3042,(R Z6999 u70 70),Z3042,Z3042⟩⟩,⟨⟨Z775,Z5036,Z775,Z775⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨Z2342,(R Z6230 u74 74),Z2342,Z2342⟩,⟨Z3223,Z7144,Z3223,Z3223⟩⟩,⟨⟨(R u21 Z1101 21),Z5137,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1920,Z5683,Z1920,Z1920⟩,⟨(R u112 Z2485 112),Z6411,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,(R Z7272 u74 74),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3713,Z7315,(R u2 (R u1 Z41 1) 2)⟩,⟨(R u55 Z1168 55),(R Z5170 u126 126),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1967,Z5721,Z1967,Z1967⟩,⟨Z2648,Z6548,Z2648,Z2648⟩⟩,⟨⟨Z377,Z4764,Z7494,Z377⟩,⟨(R u89 Z1388 89),Z5280,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2135,(R Z5833 u126 126),Z2135,Z2135⟩,⟨(R u113 Z2921 113),(R (R Z6916 u70 70) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z659,Z4920,Z7768,Z659⟩,⟨(R u32 Z1576 32),Z5416,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2254 48),(R Z6098 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3075,(R Z7037 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z941,Z5063,Z941,Z941⟩,⟨Z1801,Z5558,Z1801,Z1801⟩,⟨(R u112 Z2389 112),Z6298,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7196 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3830,Z7371,(R u68 Z177 68)⟩,⟨(R u32 Z1219 32),Z5191,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R Z5745 u126 126),Z2007,Z2007⟩,⟨(R Z2677 u114 114),Z6620,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u2 Z476 2),Z4802,Z7536,(R u2 Z476 2)⟩,⟨(R u32 Z1420 32),(R Z5308 u126 126),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,Z5861,Z2176,Z2176⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6940 u70 70),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z694,Z4948,Z7824,Z694⟩,⟨(R u96 Z1608 96),Z5463,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2300,Z6142,Z2300,Z2300⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7061,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z988 u81 81),Z5082,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u68 Z1851 68),Z5576,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2432 112),Z6338,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3434,(R Z7218 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3880,Z7410,(R u2 Z260 2)⟩,⟨(R u89 Z1287 89),Z5221,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2039 48),Z5778,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2763,Z6684,Z2763,Z2763⟩⟩,⟨⟨Z555,Z4853,Z7566,Z555⟩,⟨Z1466,Z5356,Z1466,Z1466⟩,⟨Z2204,Z5934,Z2204,Z2204⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6963 u70 70),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z746,Z4998,Z746,Z746⟩,⟨(R u96 Z1651 96),Z5503,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2329,(R Z6184 u74 74),Z2329,Z2329⟩,⟨Z3165,Z7094,Z3165,Z3165⟩⟩,⟨⟨Z1028,Z5110,Z1028,Z1028⟩,⟨Z1899,Z5646,Z1899,Z1899⟩,⟨(R u112 Z2473 112),Z6375,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R Z7257 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z334,(R Z4724 u126 126),Z7456,Z334⟩,⟨(R u89 Z1335 89),Z5254,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2076 112),Z5811,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z6895 u70 70),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z614 u74 74),(R Z4892 u126 126),Z7734,(R Z614 u74 74)⟩,⟨(R u32 Z1523 32),Z5393,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2231,(R Z6052 u70 70),Z2231,Z2231⟩,⟨Z3046,(R Z7003 u70 70),Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5041,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5532,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2346,Z6244,Z2346,Z2346⟩,⟨(R u55 Z3228 55),(R Z7173 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1121,Z5143,Z1121,Z1121⟩,⟨Z1927,Z5687,Z1927,Z1927⟩,⟨(R u113 Z2513 113),Z6420,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R Z7284 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3741,Z7330,(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5174,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z1976 u70 70),Z5728,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6568,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u68 Z386 68),Z4773,Z7500,(R u68 Z386 68)⟩,⟨Z1395,Z5287,Z1395,Z1395⟩,⟨Z2142,Z5840,Z2142,Z2142⟩,⟨(R u113 Z2930 113),(R Z6923 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z666,Z4926,Z7773,Z666⟩,⟨(R u32 Z1580 32),Z5423,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2261 48),Z6108,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3081,(R Z7044 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5067,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1815,Z5562,Z1815,Z1815⟩,⟨(R u48 Z2404 48),Z6312,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7201 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3860,Z7377,(R u68 Z187 68)⟩,⟨(R u96 Z1235 96),Z5197,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,(R Z5750 u126 126),Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z6632,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,(R Z4811 u126 126),Z7544,Z518⟩,⟨(R u32 Z1431 32),Z5328,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2185 u74 74),(R Z5866 u126 126),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z2993 u114 114) u126 126),(R Z6946 u70 70),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4962,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u32 Z1636 32),Z5478,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2308,Z6160,Z2308,Z2308⟩,⟨Z3145,Z7073,Z3145,Z3145⟩⟩,⟨⟨(R Z1010 u4 4),Z5091,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1857 68),Z5581,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2436 112),Z6346,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R Z7222 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3885,Z7416,(R u2 Z265 2)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5230,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2047 48),Z5785,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2781 u114 114) u126 126),Z6708,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩⟩,⟨⟨Z560,Z4864,Z7591,Z560⟩,⟨(R u21 Z1486 21),Z5362,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2209,(R Z6030 u70 70),Z2209,Z2209⟩,⟨Z3030,(R Z6968 u70 70),Z3030,Z3030⟩⟩,⟨⟨Z761,Z5008,Z761,Z761⟩,⟨(R u96 Z1655 96),Z5507,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,(R Z6200 u74 74),Z2333,Z2333⟩,⟨Z3176,Z7128,Z3176,Z3176⟩⟩,⟨⟨(R u21 Z1044 21),Z5116,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1906,Z5658,Z1906,Z1906⟩,⟨(R u112 Z2477 112),Z6384,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,(R Z7262 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z342,Z4739,Z7469,Z342⟩,⟨(R u89 Z1342 89),Z5259,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5815,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u55 Z2844 55),(R (R Z6901 u70 70) u74 74),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z628,Z4900,Z7739,Z628⟩,⟨(R u32 Z1535 32),Z5397,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2235,(R Z6068 u70 70),Z2235,Z2235⟩,⟨Z3050,(R Z7008 u70 70),Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5047,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5538,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2351 48),Z6270,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3250,(R Z7179 u74 74),Z3250,Z3250⟩⟩,⟨⟨(R Z1143 u85 85),Z5147,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1934,Z5694,Z1934,Z1934⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6432,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3653,Z7298,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7306,(R u65 Z25 65)⟩,⟨Z1148,Z5161,Z1148,Z1148⟩,⟨Z1950,Z5704,Z1950,Z1950⟩,⟨(R u113 Z2616 113),Z6533,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z350,Z4752,Z7481,Z350⟩,⟨Z1370,Z5264,Z1370,Z1370⟩,⟨Z2116,Z5825,Z2116,Z2116⟩,⟨Z2878,(R (R Z6908 u70 70) u74 74),Z2878,Z2878⟩⟩,⟨⟨Z647,Z4909,Z7746,Z647⟩,⟨(R u96 Z1557 96),(R Z5406 u126 126),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2240,(R Z6078 u70 70),Z2240,Z2240⟩,⟨Z3056,(R Z7019 u70 70),Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z5056 u126 126),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5545,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2363 48),Z6288,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3261 u119 119),(R Z7187 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,Z7357,(R u65 Z125 65)⟩,⟨Z1201,Z5182,Z1201,Z1201⟩,⟨(R u55 Z1989 55),Z5737,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2663,Z6592,Z2663,Z2663⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4780,Z7528,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1401 89),Z5294,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2156,(R Z5852 u126 126),Z2156,Z2156⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6929 u70 70),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z671,Z4931,Z7781,Z671⟩,⟨(R u96 Z1601 96),Z5445,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2279 112),Z6118,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,(R Z7051 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z972,Z5072,Z972,Z972⟩,⟨(R Z1840 u4 4),Z5568,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u48 Z2409 48),Z6320,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3393,(R Z7208 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3873,Z7402,(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1244 96),Z5204,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u119 119),Z5764,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2749,Z6656,Z2749,Z2749⟩⟩,⟨⟨Z539,Z4821,Z7551,Z539⟩,⟨(R u96 Z1446 96),Z5333,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2192,(R Z5871 u126 126),Z2192,Z2192⟩,⟨Z3005,(R Z6953 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z735,Z4975,Z735,Z735⟩,⟨(R u96 Z1644 96),Z5488,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2313,(R Z6171 u74 74),Z2313,Z2313⟩,⟨(R Z3153 u126 126),Z7085,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u68 Z1018 68),(R Z5100 u126 126),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1865,(R Z5586 u126 126),Z1865,Z1865⟩,⟨(R u48 Z2462 48),Z6361,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3462,(R Z7249 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z310,Z4316,Z7445,Z310⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z5792,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2795 55),(R Z6886 u70 70),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z565,Z4876,Z7605,Z565⟩,⟨(R u89 Z1504 89),Z5376,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2223,(R Z6040 u70 70),Z2223,Z2223⟩,⟨Z3035,(R Z6994 u70 70),Z3035,Z3035⟩⟩,⟨⟨Z772,Z5030,Z772,Z772⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5520,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2339,(R Z6216 u74 74),Z2339,Z2339⟩,⟨Z3184,Z7139,Z3184,Z3184⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5133,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1917,Z5679,Z1917,Z1917⟩,⟨(R u112 Z2482 112),Z6398,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,(R Z7269 u74 74),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,Z7312,(R u65 Z32 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5166,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1956,Z5713,Z1956,Z1956⟩,⟨Z2645,Z6541,Z2645,Z2645⟩⟩,⟨⟨Z356,Z4760,Z7491,Z356⟩,⟨(R Z1382 u25 25),Z5272,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2131,(R Z5830 u126 126),Z2131,Z2131⟩,⟨(R Z2890 u119 119),(R (R Z6912 u70 70) u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z654,Z4916,Z7752,Z654⟩,⟨(R u32 Z1573 32),Z5412,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2248 48),(R Z6092 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3067,(R Z7026 u70 70),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5060,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1796,Z5550,Z1796,Z1796⟩,⟨(R u112 Z2378 112),Z6294,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7193 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,Z7362,(R u65 Z129 65)⟩,⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1996 55),Z5742,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2674,Z6604,Z2674,Z2674⟩⟩,⟨⟨Z471,Z4791,Z7532,Z471⟩,⟨Z1411,Z5304,Z1411,Z1411⟩,⟨Z2165,Z5857,Z2165,Z2165⟩,⟨Z2962,(R Z6936 u70 70),Z2962,Z2962⟩⟩,⟨⟨Z679,Z4936,Z7796,Z679⟩,⟨(R u96 Z1605 96),Z5456,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2286 112),Z6136,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7058,Z3109,Z3109⟩⟩,⟨⟨(R Z984 u81 81),Z5078,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z5573,Z1846,Z1846⟩,⟨(R u112 Z2429 112),Z6328,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3399,(R Z7213 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3877,Z7406,(R (R Z244 u70 70) u85 85)⟩,⟨(R u89 Z1283 89),Z5213,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2032 48),(R Z5772 u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6672,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z545,(R Z4847 u126 126),Z7559,Z545⟩,⟨(R u96 Z1456 96),(R Z5338 u126 126),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,Z5914,Z2201,Z2201⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6958 u70 70),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z739,Z4994,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5499,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2326,(R Z6177 u74 74),Z2326,Z2326⟩,⟨Z3157,Z7089,Z3157,Z3157⟩⟩,⟨⟨(R u68 Z1023 68),Z5107,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5628,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2468 48),Z6368,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3467,(R Z7254 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z328,Z4696,Z7453,Z328⟩,⟨Z1327,Z5250,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z5803,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z6892 u70 70),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z591 u4 4),Z4885,Z7616,(R Z591 u4 4)⟩,⟨(R Z1516 u85 85),Z5389,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2228,(R Z6046 u70 70),Z2228,Z2228⟩,⟨Z3043,(R Z7000 u70 70),Z3043,Z3043⟩⟩,⟨⟨Z777,Z5038,Z777,Z777⟩,⟨Z1723,Z5528,Z1723,Z1723⟩,⟨Z2343,(R Z6232 u74 74),Z2343,Z2343⟩,⟨Z3224,Z7150,Z3224,Z3224⟩⟩,⟨⟨(R u21 Z1102 21),Z5138,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1922,Z5684,Z1922,Z1922⟩,⟨(R u112 Z2487 112),Z6412,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z7273 u74 74),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3715,Z7319,(R u2 (R u1 Z42 1) 2)⟩,⟨Z1180,Z5171,Z1180,Z1180⟩,⟨Z1971,(R Z5723 u126 126),Z1971,Z1971⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6552,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z378 u4 4),Z4767,Z7495,(R Z378 u4 4)⟩,⟨(R u89 Z1389 89),Z5281,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2136,Z5834,Z2136,Z2136⟩,⟨(R u113 Z2924 113),(R Z6918 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z660,Z4921,Z7769,Z660⟩,⟨(R u32 Z1577 32),(R Z5417 u126 126),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2255 48),(R Z6100 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3077,(R Z7039 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5064,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1812,Z5559,Z1812,Z1812⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7197 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3831,Z7372,(R u68 Z184 68)⟩,⟨(R u32 Z1221 32),(R Z5192 u126 126),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z5746,Z2010,Z2010⟩,⟨(R Z2678 u114 114),Z6622,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R u2 Z477 2),Z4804,Z7537,(R u2 Z477 2)⟩,⟨(R u32 Z1425 32),Z5309,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2179,(R Z5862 u126 126),Z2179,Z2179⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6941 u70 70),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z695,(R Z4950 u126 126),Z7825,Z695⟩,⟨(R u32 Z1628 32),Z5473,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2301,Z6144,Z2301,Z2301⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7066,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z989,Z5083,Z989,Z989⟩,⟨(R u68 Z1853 68),Z5577,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2433 112),Z6340,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3436,(R Z7219 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z261,Z3881,Z7413,Z261⟩,⟨(R u89 Z1292 89),Z5224,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2041 48),(R Z5781 u126 126),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2764,Z6686,Z2764,Z2764⟩⟩,⟨⟨Z557,Z4854,Z7588,Z557⟩,⟨(R u21 Z1475 21),Z5357,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2205,Z5943,Z2205,Z2205⟩,⟨Z3026,(R Z6964 u70 70),Z3026,Z3026⟩⟩,⟨⟨Z747,(R Z5000 u126 126),Z747,Z747⟩,⟨(R u96 Z1652 96),(R Z5504 u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2330,(R Z6194 u74 74),Z2330,Z2330⟩,⟨Z3166,Z7097,Z3166,Z3166⟩⟩,⟨⟨(R u68 Z1029 68),Z5111,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1900,(R Z5648 u126 126),Z1900,Z1900⟩,⟨(R u112 Z2474 112),Z6376,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,(R Z7258 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z336,(R Z4732 u126 126),Z7458,Z336⟩,⟨(R u89 Z1337 89),(R Z5256 u126 126),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2083,(R Z5812 u126 126),Z2083,Z2083⟩,⟨Z2840,(R Z6896 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z618,(R Z4896 u126 126),Z7735,Z618⟩,⟨(R u32 Z1532 32),Z5394,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,(R Z6062 u70 70),Z2232,Z2232⟩,⟨Z3047,(R Z7004 u70 70),Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5043,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5534,Z1749,Z1749⟩,⟨Z2347,Z6260,Z2347,Z2347⟩,⟨(R u55 Z3229 55),(R Z7174 u74 74),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1134,Z5144,Z1134,Z1134⟩,⟨Z1930,Z5689,Z1930,Z1930⟩,⟨(R u113 Z2515 113),Z6422,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7293,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3758,Z7353,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5177,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1977,(R Z5730 u126 126),Z1977,Z1977⟩,⟨Z2659,Z6572,Z2659,Z2659⟩⟩,⟨⟨(R Z403 u70 70),Z4775,Z7522,(R Z403 u70 70)⟩,⟨(R u89 Z1397 89),Z5288,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2143,(R Z5841 u126 126),Z2143,Z2143⟩,⟨(R u113 Z2933 113),(R Z6924 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z667,Z4927,Z7774,Z667⟩,⟨(R u32 Z1581 32),Z5426,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2269 112),Z6110,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3086,(R Z7045 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z967,Z5068,Z967,Z967⟩,⟨Z1817,Z5563,Z1817,Z1817⟩,⟨(R u48 Z2405 48),Z6313,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R Z7202 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3861,Z7378,(R u68 (R Z188 u66 66) 68)⟩,⟨(R u96 Z1236 96),Z5198,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5751,Z2021,Z2021⟩,⟨(R u113 Z2724 113),Z6636,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z519,Z4812,Z7545,Z519⟩,⟨(R u32 Z1432 32),Z5329,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2186 u74 74),Z5867,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z6949 u70 70),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨(R Z720 u74 74),Z4967,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1638 32),Z5480,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2309,Z6164,Z2309,Z2309⟩,⟨Z3146,Z7074,Z3146,Z3146⟩⟩,⟨⟨(R Z1014 u4 4),Z5093,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1858,(R Z5582 u126 126),Z1858,Z1858⟩,⟨(R u112 Z2437 112),Z6348,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,(R Z7224 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z267,Z3886,Z7417,Z267⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5231,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2048 48),(R Z5786 u126 126),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2782 u114 114) u126 126),Z6710,(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩⟩,⟨⟨Z561,Z4867,Z7592,Z561⟩,⟨(R Z1489 u25 25),Z5368,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2214,(R Z6032 u70 70),Z2214,Z2214⟩,⟨Z3031,(R Z6969 u70 70),Z3031,Z3031⟩⟩,⟨⟨Z765,Z5015,Z765,Z765⟩,⟨(R u96 Z1656 96),(R Z5508 u126 126),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2334,(R Z6204 u74 74),Z2334,Z2334⟩,⟨Z3179,Z7129,Z3179,Z3179⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5122,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1907,Z5659,Z1907,Z1907⟩,⟨(R u112 Z2478 112),Z6389,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3564,(R Z7263 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z344,Z4743,Z7472,Z344⟩,⟨(R Z1359 u74 74),Z5260,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z5816 u126 126),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u55 Z2846 55),(R (R Z6902 u70 70) u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨Z634,Z4902,Z7740,Z634⟩,⟨(R u96 Z1546 96),Z5399,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,(R Z6070 u70 70),Z2236,Z2236⟩,⟨Z3051,(R Z7010 u70 70),Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5049 u126 126),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5539,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2352 48),Z6272,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3253,(R Z7180 u74 74),Z3253,Z3253⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5152,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1937,Z5698,Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3654,Z7300,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7307,(R u65 Z27 65)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z5163 u126 126),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z1951,Z5706,Z1951,Z1951⟩,⟨(R u113 Z2617 113),Z6535,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z351,Z4753,Z7486,Z351⟩,⟨Z1378,Z5265,Z1378,Z1378⟩,⟨Z2121,(R Z5826 u126 126),Z2121,Z2121⟩,⟨Z2879,(R (R Z6909 u70 70) u74 74),Z2879,Z2879⟩⟩,⟨⟨Z651,Z4910,Z7747,Z651⟩,⟨(R u96 Z1559 96),Z5407,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2241,(R Z6080 u70 70),Z2241,Z2241⟩,⟨Z3060,(R Z7020 u70 70),Z3060,Z3060⟩⟩,⟨⟨Z920,Z5057,Z920,Z920⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5547,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2364 48),Z6290,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3262 u119 119),(R Z7188 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7359,(R u65 Z126 65)⟩,⟨(R u32 Z1206 32),Z5183,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z5738,Z1990,Z1990⟩,⟨Z2671,Z6596,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z450 65),(R Z4782 u126 126),Z7529,(R u65 Z450 65)⟩,⟨(R u89 Z1402 89),Z5298,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2159,Z5853,Z2159,Z2159⟩,⟨Z2946,(R Z6931 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z676,Z4932,Z7782,Z676⟩,⟨(R u96 Z1602 96),(R Z5452 u126 126),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2280 112),Z6120,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,Z7053,Z3104,Z3104⟩⟩,⟨⟨Z979,Z5074,Z979,Z979⟩,⟨(R Z1843 u4 4),Z5569,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2410 48),Z6321,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3394,(R Z7209 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3874,Z7403,(R u65 Z231 65)⟩,⟨(R u96 Z1245 96),(R Z5206 u126 126),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u119 119),Z5765,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2750,Z6664,Z2750,Z2750⟩⟩,⟨⟨Z541,Z4822,Z7554,Z541⟩,⟨(R u96 Z1450 96),Z5334,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2193,(R Z5872 u126 126),Z2193,Z2193⟩,⟨Z3006,(R Z6954 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z736,Z4978,Z736,Z736⟩,⟨(R u96 Z1645 96),Z5495,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2314,(R Z6172 u74 74),Z2314,Z2314⟩,⟨(R Z3154 u126 126),Z7086,(R Z3154 u126 126),(R Z3154 u126 126)⟩⟩,⟨⟨Z1019,Z5101,Z1019,Z1019⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨(R u48 Z2465 48),Z6363,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3463,(R Z7250 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z320,Z4512,Z7446,Z320⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨(R u112 Z2065 112),(R Z5794 u126 126),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2796 55),(R Z6887 u70 70),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z586 u4 4),Z4878,Z7611,(R Z586 u4 4)⟩,⟨(R u89 Z1505 89),Z5378,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2224,(R Z6042 u70 70),Z2224,Z2224⟩,⟨Z3037,(R Z6995 u70 70),Z3037,Z3037⟩⟩,⟨⟨Z773,Z5032,Z773,Z773⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5524,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2340,(R Z6224 u74 74),Z2340,Z2340⟩,⟨Z3211,Z7140,Z3211,Z3211⟩⟩,⟨⟨Z1095,Z5134,Z1095,Z1095⟩,⟨Z1918,Z5680,Z1918,Z1918⟩,⟨(R u112 Z2483 112),Z6400,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3595,(R Z7270 u74 74),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3710,Z7313,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5167,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1958,Z5716,Z1958,Z1958⟩,⟨Z2646,Z6543,Z2646,Z2646⟩⟩,⟨⟨Z357,Z4761,Z7492,Z357⟩,⟨(R Z1383 u25 25),Z5273,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2133,Z5831,Z2133,Z2133⟩,⟨(R Z2891 u119 119),(R (R Z6914 u70 70) u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z657,Z4917,Z7753,Z657⟩,⟨(R u32 Z1574 32),(R Z5413 u126 126),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2249 48),(R Z6094 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3073,(R Z7029 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5061,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1797,Z5555,Z1797,Z1797⟩,⟨(R u112 Z2385 112),Z6295,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7194 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,Z7365,(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),(R Z5188 u126 126),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1997 55),Z5743,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z2675 u114 114),Z6608,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z472,Z4793,Z7533,Z472⟩,⟨(R u32 Z1418 32),(R Z5305 u126 126),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2167,(R Z5858 u126 126),Z2167,Z2167⟩,⟨Z2965,(R Z6937 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z680,Z4940,Z7806,Z680⟩,⟨(R u96 Z1606 96),Z5459,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2287 112),Z6138,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z7059,Z3115,Z3115⟩⟩,⟨⟨(R Z985 u81 81),Z5080,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1847,Z5574,Z1847,Z1847⟩,⟨(R u112 Z2430 112),Z6330,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3432,(R Z7214 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3878,Z7408,(R u2 Z258 2)⟩,⟨(R u89 Z1284 89),Z5217,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2035 48),Z5774,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6680,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z547,Z4848,Z7560,Z547⟩,⟨(R u96 Z1457 96),Z5339,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,Z5922,Z2202,Z2202⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6961 u70 70),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z740,Z4995,Z740,Z740⟩,⟨(R u96 Z1649 96),(R Z5501 u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2327,(R Z6178 u74 74),Z2327,Z2327⟩,⟨Z3163,Z7090,Z3163,Z3163⟩⟩,⟨⟨(R u68 Z1025 68),Z5108,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5642,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2471 48),Z6372,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3509,(R Z7255 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z329,(R Z4716 u126 126),Z7454,Z329⟩,⟨(R Z1329 u25 25),Z5251,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2073 112),Z5807,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R Z6893 u70 70),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4887 u126 126),Z7617,(R u68 Z599 68)⟩,⟨(R u32 Z1521 32),Z5390,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,(R Z6048 u70 70),Z2229,Z2229⟩,⟨Z3044,(R Z7001 u70 70),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5039,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u2 Z1727 2),Z5529,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2344,Z6234,Z2344,Z2344⟩,⟨(R u55 Z3225 55),Z7155,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u21 Z1104 21),Z5139,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1923,(R Z5685 u126 126),Z1923,Z1923⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R Z7276 u74 74),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3716,Z7323,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1191,Z5172,Z1191,Z1191⟩,⟨(R Z1972 u70 70),Z5726,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6560,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z379 u4 4),Z4768,Z7496,(R Z379 u4 4)⟩,⟨(R u89 Z1390 89),(R Z5283 u126 126),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2138,Z5836,Z2138,Z2138⟩,⟨(R u113 Z2927 113),(R Z6919 u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z664,Z4923,Z7770,Z664⟩,⟨(R u32 Z1578 32),Z5420,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2259 48),(R Z6102 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3078,(R Z7040 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5065,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1813,Z5560,Z1813,Z1813⟩,⟨(R u48 Z2402 48),Z6309,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7199 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3832,Z7375,(R u68 Z185 68)⟩,⟨(R u96 Z1229 96),Z5194,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,(R Z5748 u126 126),Z2014,Z2014⟩,⟨(R Z2680 u114 114),Z6624,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z478,Z4805,Z7538,Z478⟩,⟨(R u32 Z1426 32),(R Z5312 u126 126),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R Z5864 u126 126),Z2183,Z2183⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6943 u70 70),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z697,Z4951,Z7848,Z697⟩,⟨(R u32 Z1629 32),Z5476,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2306,Z6148,Z2306,Z2306⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7068,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z993,(R Z5086 u126 126),Z993,Z993⟩,⟨(R u68 Z1854 68),(R Z5579 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2434 112),Z6342,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,(R Z7220 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z262,Z3882,Z7414,Z262⟩,⟨(R u89 Z1293 89),Z5227,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2044 48),Z5782,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2770,Z6688,Z2770,Z2770⟩⟩,⟨⟨Z558,(R Z4857 u126 126),Z7589,Z558⟩,⟨(R u21 Z1480 21),Z5359,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2207,Z5946,Z2207,Z2207⟩,⟨Z3028,(R Z6965 u70 70),Z3028,Z3028⟩⟩,⟨⟨Z748,Z5001,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5505,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2331,(R Z6196 u74 74),Z2331,Z2331⟩,⟨Z3167,Z7098,Z3167,Z3167⟩⟩,⟨⟨(R u68 Z1031 68),(R Z5113 u126 126),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1901,Z5649,Z1901,Z1901⟩,⟨(R u112 Z2475 112),Z6377,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R Z7259 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z340,Z4734,Z7459,Z340⟩,⟨(R u89 Z1338 89),Z5257,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5813,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u55 Z2841 55),(R Z6898 u70 70),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z621,Z4897,Z7736,Z621⟩,⟨(R u32 Z1533 32),(R Z5395 u126 126),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2233,(R Z6064 u70 70),Z2233,Z2233⟩,⟨Z3048,(R Z7006 u70 70),Z3048,Z3048⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5045 u126 126),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1759 u114 114),Z5536,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2349 48),Z6262,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,(R Z7175 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1139,Z5145,Z1139,Z1139⟩,⟨Z1931,(R Z5691 u126 126),Z1931,Z1931⟩,⟨(R u113 Z2516 113),Z6424,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7294,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3759,Z7354,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5178,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1978,Z5731,Z1978,Z1978⟩,⟨Z2660,Z6576,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z443 65),Z4776,Z7523,(R u65 Z443 65)⟩,⟨(R u89 Z1398 89),Z5291,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2144,Z5842,Z2144,Z2144⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6925 u70 70),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z668,Z4928,Z7775,Z668⟩,⟨(R u32 Z1582 32),Z5427,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2273 112),Z6112,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3087,(R Z7046 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z968,Z5069,Z968,Z968⟩,⟨Z1818,(R Z5564 u126 126),Z1818,Z1818⟩,⟨(R u48 Z2406 48),Z6314,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,(R Z7205 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3862,Z7380,(R u68 (R Z189 u66 66) 68)⟩,⟨(R u96 Z1238 96),Z5200,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u119 119),Z5757,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2731 u85 85) u119 119),Z6644,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z522,Z4817,Z7546,Z522⟩,⟨(R u96 Z1440 96),Z5330,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2187 u74 74),(R Z5868 u126 126),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z6950 u70 70),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨(R Z721 u70 70),Z4971,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1640 32),Z5484,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2310,Z6166,Z2310,Z2310⟩,⟨Z3147,Z7075,Z3147,Z3147⟩⟩,⟨⟨(R Z1015 u4 4),Z5096,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2456 48),Z6349,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,(R Z7225 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z300,Z4124,Z7421,Z300⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z5233 u126 126),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u48 Z2050 48),Z5787,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2783 u114 114),Z6712,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z562,Z4868,Z7595,Z562⟩,⟨(R u89 Z1498 89),(R Z5371 u126 126),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2217,(R (R Z6034 u70 70) u74 74),Z2217,Z2217⟩,⟨Z3032,(R Z6970 u70 70),Z3032,Z3032⟩⟩,⟨⟨Z768,Z5017,Z768,Z768⟩,⟨(R u96 Z1657 96),Z5513,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2335,(R Z6206 u74 74),Z2335,Z2335⟩,⟨Z3180,Z7131,Z3180,Z3180⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5127,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1911,(R Z5661 u126 126),Z1911,Z1911⟩,⟨(R u112 Z2479 112),Z6391,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3572,(R Z7264 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z347,Z4744,Z7474,Z347⟩,⟨Z1360,Z5261,Z1360,Z1360⟩,⟨Z2110,Z5817,Z2110,Z2110⟩,⟨(R u55 Z2847 55),(R (R Z6903 u70 70) u74 74),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R Z4903 u126 126),Z7741,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1547 96),(R Z5401 u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2237,(R Z6072 u70 70),Z2237,Z2237⟩,⟨Z3052,(R Z7014 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z883,Z5050,Z883,Z883⟩,⟨Z1765,(R Z5540 u126 126),Z1765,Z1765⟩,⟨(R u48 Z2360 48),Z6274,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3258 u119 119),(R Z7181 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5153,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1943,(R Z5700 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3656,Z7301,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3677,Z7310,(R u65 Z28 65)⟩,⟨(R u21 Z1160 21),Z5164,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1953,(R Z5707 u126 126),Z1953,Z1953⟩,⟨(R Z2626 u119 119),Z6536,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z352,Z4754,Z7487,Z352⟩,⟨Z1380,(R Z5266 u126 126),Z1380,Z1380⟩,⟨Z2122,Z5827,Z2122,Z2122⟩,⟨Z2882,(R (R Z6910 u70 70) u74 74),Z2882,Z2882⟩⟩,⟨⟨Z652,Z4913,Z7748,Z652⟩,⟨(R Z1570 u126 126),(R Z5410 u126 126),(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨Z2242,(R Z6084 u70 70),Z2242,Z2242⟩,⟨Z3061,(R Z7024 u70 70),Z3061,Z3061⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5058,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5548,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2375 112),Z6292,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,(R Z7189 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,Z7360,(R u65 Z127 65)⟩,⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u55 Z1991 55),Z5739,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2672,Z6600,Z2672,Z2672⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4785,Z7530,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1404,Z5302,Z1404,Z1404⟩,⟨Z2162,(R Z5855 u126 126),Z2162,Z2162⟩,⟨Z2958,(R Z6932 u70 70),Z2958,Z2958⟩⟩,⟨⟨Z677,Z4933,Z7788,Z677⟩,⟨(R u96 Z1603 96),Z5453,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2281 112),Z6130,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z7054,Z3105,Z3105⟩⟩,⟨⟨Z980,Z5076,Z980,Z980⟩,⟨(R Z1844 u4 4),(R Z5570 u126 126),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2411 48),Z6322,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3395,(R Z7210 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,Z7404,(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),Z5208,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2029 u119 119),(R Z5766 u126 126),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2754,Z6668,Z2754,Z2754⟩⟩,⟨⟨Z542,(R Z4824 u126 126),Z7555,Z542⟩,⟨(R u96 Z1451 96),Z5336,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2197,(R Z5879 u70 70),Z2197,Z2197⟩,⟨Z3009,(R Z6956 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z737,Z4985,Z737,Z737⟩,⟨(R u96 Z1646 96),Z5496,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2315,(R Z6174 u74 74),Z2315,Z2315⟩,⟨(R Z3155 u126 126),Z7087,(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨(R u68 Z1021 68),Z5103,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1873,Z5603,Z1873,Z1873⟩,⟨(R u48 Z2466 48),Z6365,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3464,(R Z7251 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4536,Z7447,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1324,Z5247,Z1324,Z1324⟩,⟨(R u112 Z2067 112),Z5795,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2797 55),(R Z6888 u70 70),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z588,(R Z4881 u126 126),Z7612,Z588⟩,⟨Z1508,(R Z5380 u126 126),Z1508,Z1508⟩,⟨Z2226,(R Z6044 u70 70),Z2226,Z2226⟩,⟨Z3041,(R Z6996 u70 70),Z3041,Z3041⟩⟩,⟨⟨Z774,Z5035,Z774,Z774⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5525,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2341,(R Z6228 u74 74),Z2341,Z2341⟩,⟨(R u55 Z3222 55),Z7143,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u21 Z1099 21),(R Z5136 u126 126),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1919,Z5681,Z1919,Z1919⟩,⟨(R u112 Z2484 112),Z6409,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3596,(R Z7271 u74 74),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3712,Z7314,(R u2 (R u1 Z40 1) 2)⟩,⟨(R u55 Z1167 55),Z5168,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1962,Z5720,Z1962,Z1962⟩,⟨Z2647,Z6544,Z2647,Z2647⟩⟩,⟨⟨(R Z375 u4 4),Z4763,Z7493,(R Z375 u4 4)⟩,⟨Z1385,Z5277,Z1385,Z1385⟩,⟨Z2134,Z5832,Z2134,Z2134⟩,⟨Z2892,(R (R Z6915 u70 70) u74 74),Z2892,Z2892⟩⟩,⟨⟨Z658,Z4918,Z7760,Z658⟩,⟨(R u32 Z1575 32),Z5414,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2253 48),(R Z6096 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3074,(R Z7036 u70 70),Z3074,Z3074⟩⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨Z1799,(R Z5557 u126 126),Z1799,Z1799⟩,⟨(R u112 Z2387 112),Z6296,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7195 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3829,Z7368,(R u68 Z174 68)⟩,⟨(R u32 Z1218 32),Z5189,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z5744,Z2004,Z2004⟩,⟨(R Z2676 u114 114),Z6612,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z475,Z4799,Z7534,Z475⟩,⟨(R u32 Z1419 32),Z5306,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z5859,Z2170,Z2170⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6938 u70 70),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z688,Z4946,Z7821,Z688⟩,⟨(R u96 Z1607 96),(R Z5462 u126 126),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,Z6140,Z2295,Z2295⟩,⟨Z3121,Z7060,Z3121,Z3121⟩⟩,⟨⟨(R Z986 u81 81),Z5081,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u68 Z1848 68),(R Z5575 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2431 112),Z6332,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3433,(R Z7217 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3879,Z7409,(R u2 Z259 2)⟩,⟨(R u89 Z1286 89),(R Z5220 u126 126),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2038 48),(R Z5777 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6682,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z548,Z4850,Z7564,Z548⟩,⟨(R u96 Z1458 96),Z5353,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z5930,Z2203,Z2203⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6962 u70 70),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z745,Z4996,Z745,Z745⟩,⟨(R u96 Z1650 96),Z5502,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2328,(R Z6182 u74 74),Z2328,Z2328⟩,⟨Z3164,Z7093,Z3164,Z3164⟩⟩,⟨⟨(R u68 Z1027 68),Z5109,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5643,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2472 112),Z6373,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R Z7256 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z330,Z4720,Z7455,Z330⟩,⟨Z1333,Z5253,Z1333,Z1333⟩,⟨(R u112 Z2074 112),(R Z5809 u126 126),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z6894 u70 70),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R u68 Z600 68),Z4888,Z7733,(R u68 Z600 68)⟩,⟨(R u32 Z1522 32),Z5391,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2230,(R Z6050 u70 70),Z2230,Z2230⟩,⟨Z3045,(R Z7002 u70 70),Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5040 u126 126),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u2 Z1730 2),Z5531,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2345,Z6236,Z2345,Z2345⟩,⟨(R u55 Z3226 55),Z7157,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u21 Z1105 21),Z5142,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨(R u113 Z2512 113),Z6418,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,(R Z7277 u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3719,Z7325,(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1195 u85 85),Z5173,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1974 u70 70),Z5727,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6564,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u68 Z385 68),Z4769,Z7499,(R u68 Z385 68)⟩,⟨Z1394,Z5285,Z1394,Z1394⟩,⟨Z2140,(R Z5837 u126 126),Z2140,Z2140⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6922 u70 70),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z665,Z4924,Z7771,Z665⟩,⟨(R u32 Z1579 32),Z5422,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2260 48),Z6106,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3080,(R Z7043 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5066,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1814,Z5561,Z1814,Z1814⟩,⟨(R u48 Z2403 48),Z6311,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7200 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3859,Z7376,(R u68 Z186 68)⟩,⟨(R u96 Z1232 96),Z5196,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u113 Z2712 113),Z6628,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z512,Z4808,Z7539,Z512⟩,⟨(R u32 Z1430 32),Z5323,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2184 u74 74),Z5865,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2988,(R Z6944 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4960,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1633 32),Z5477,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2307,Z6152,Z2307,Z2307⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7069,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z996,Z5087,Z996,Z996⟩,⟨Z1856,Z5580,Z1856,Z1856⟩,⟨(R u112 Z2435 112),Z6344,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3439,(R Z7221 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z263,Z3883,Z7415,Z263⟩,⟨(R u89 Z1299 89),Z5228,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u48 Z2045 48),(R Z5784 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2776,Z6704,Z2776,Z2776⟩⟩,⟨⟨Z559,Z4858,Z7590,Z559⟩,⟨(R u21 Z1481 21),(R Z5361 u126 126),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2208,(R Z6029 u70 70),Z2208,Z2208⟩,⟨Z3029,(R Z6966 u70 70),Z3029,Z3029⟩⟩,⟨⟨Z749,Z5007,Z749,Z749⟩,⟨(R u96 Z1654 96),(R Z5506 u126 126),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,(R Z6198 u74 74),Z2332,Z2332⟩,⟨Z3175,Z7100,Z3175,Z3175⟩⟩,⟨⟨Z1037,Z5114,Z1037,Z1037⟩,⟨Z1905,(R Z5652 u126 126),Z1905,Z1905⟩,⟨(R u112 Z2476 112),Z6380,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,(R Z7260 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z341,Z4737,Z7460,Z341⟩,⟨(R u89 Z1340 89),Z5258,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z5814 u126 126),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u55 Z2843 55),(R Z6900 u70 70),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z622,(R Z4899 u126 126),Z7738,Z622⟩,⟨(R u32 Z1534 32),Z5396,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2234,(R Z6066 u70 70),Z2234,Z2234⟩,⟨Z3049,(R Z7007 u70 70),Z3049,Z3049⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5046,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5537,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2350 48),Z6268,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3249,(R Z7178 u74 74),Z3249,Z3249⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z5146 u126 126),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1932,Z5692,Z1932,Z1932⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3652,Z7297,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3760,Z7355,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1199 u119 119),Z5179,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1980 55),Z5733,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2661,Z6580,Z2661,Z2661⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4778,Z7524,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1399 89),Z5292,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2145,(R Z5848 u126 126),Z2145,Z2145⟩,⟨(R u113 Z2936 113),(R Z6926 u70 70),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z669,Z4929,Z7777,Z669⟩,⟨(R u96 Z1599 96),(R Z5429 u126 126),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2274 112),Z6114,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3092,(R Z7047 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z969,Z5070,Z969,Z969⟩,⟨Z1821,Z5565,Z1821,Z1821⟩,⟨(R u48 Z2407 48),Z6316,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,(R Z7206 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3863,Z7398,(R u68 (R Z190 u66 66) 68)⟩,⟨(R u96 Z1241 96),Z5202,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,(R Z5759 u126 126),Z2025,Z2025⟩,⟨Z2734,Z6648,Z2734,Z2734⟩⟩,⟨⟨Z531,Z4818,Z7547,Z531⟩,⟨(R u96 Z1444 96),Z5331,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2188 u74 74),(R Z5869 u126 126),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z2998 u114 114) u126 126),(R Z6951 u70 70),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4972,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1642 32),(R Z5486 u126 126),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2311,Z6168,Z2311,Z2311⟩,⟨Z3151,Z7080,Z3151,Z3151⟩⟩,⟨⟨Z1016,Z5097,Z1016,Z1016⟩,⟨(R u68 Z1860 68),(R Z5584 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2457 48),Z6351,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3458,(R Z7226 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z308,Z4172,Z7422,Z308⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5234,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2058 112),(R Z5788 u126 126),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2785 u114 114) u126 126),(R (R Z6884 u70 70) u74 74),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩⟩,⟨⟨Z563,Z4871,Z7598,Z563⟩,⟨(R u89 Z1499 89),Z5372,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2218,(R (R Z6036 u70 70) u74 74),Z2218,Z2218⟩,⟨Z3033,(R Z6992 u70 70),Z3033,Z3033⟩⟩,⟨⟨Z770,(R Z5019 u126 126),Z770,Z770⟩,⟨(R u96 Z1658 96),Z5514,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2337,(R Z6208 u74 74),Z2337,Z2337⟩,⟨Z3181,Z7137,Z3181,Z3181⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5131,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1912,(R Z5670 u126 126),Z1912,Z1912⟩,⟨(R u112 Z2480 112),Z6392,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3575,(R Z7265 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z348,Z4745,Z7476,Z348⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨Z2113,Z5819,Z2113,Z2113⟩,⟨Z2853,(R (R Z6904 u70 70) u74 74),Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4904,Z7742,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1548 96),Z5402,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2238,(R Z6074 u70 70),Z2238,Z2238⟩,⟨Z3054,(R Z7016 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R u2 Z895 2),(R Z5052 u126 126),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1770,Z5541,Z1770,Z1770⟩,⟨(R u48 Z2361 48),Z6276,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3259 u119 119),(R Z7185 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5156,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1945,Z5701,Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z6446,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3658,Z7304,Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38362 ok38362)

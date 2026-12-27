import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35108 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 3506487) (lf 7231862342004387381256) (lf 122889)) (node (lf 12684992677) (lf 9371927857734559154200) (lf 882798990016725014) (lf 12684992677)) (node (lf 14027432139) (lf 6862999539014284247086) (lf 14027432139) (lf 14027432139)) (node (lf 15638241445) (lf 738668406630522894) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353871) (lf 3260777) (lf 882782497342144524) (lf 11745353871)) (node (lf 16577405111) (lf 7896044218846057807900) (lf 891797393312727066) (lf 16577405111)) (node (lf 1522266157846528083) (lf 9298113875234985246772) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 131957436039342) (lf 141300532297750) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 972878685320454280) (lf 7526974222785304559632) (lf 1107963581577740302) (lf 972878685320454280)) (node (lf 16980091053) (lf 8043600158137004769310) (lf 8781596025174830497828) (lf 16980091053)) (node (lf 5973401685) (lf 9298239979323086733370) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 909820588183601185) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319069) (lf 7822131139562495524888) (lf 945833994858676238) (lf 1319069)) (node (lf 1026937276964864197) (lf 8855401018067335692328) (lf 7748542345840383574084) (lf 1026937276964864197)) (node (lf 14832853149) (lf 10805583988) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 1157555960211685458) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 9224137723566407106568) (lf 110512261243017)) (node (lf 16040452239) (lf 9150296715071022415900) (lf 891820483057057814) (lf 16040452239)) (node (lf 61029271330887) (lf 8043699246124900122670) (lf 61029271330887) (lf 61029271330887)) (node (lf 136904835899593) (lf 945844441963970574) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82209907429036952849055752) (lf 3211639) (lf 7748398199865981878284) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 8043708243428550230044) (lf 891797396399898650) (lf 12416639129)) (node (lf 64327135158293) (lf 8043618185729653817398) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 882790193923629082) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698143899) (lf 7895918111459421437968) (lf 7231862345302922264590) (lf 14698143899)) (node (lf 12819325103) (lf 8043699237328807100446) (lf 8560172049193664806954) (lf 12819325103)) (node (lf 14564368537) (lf 9371927884122838220872) (lf 14564368537) (lf 14564368537)) (node (lf 1135045111048782010) (lf 141301337702450) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12215238824) (lf 7379481339386699038744) (lf 693635714260353044) (lf 12215238824)) (node (lf 1646665) (lf 7600869300864496861228) (lf 909835984165224518) (lf 1646665)) (node (lf 8523604047) (lf 1157533965012746248) (lf 8523604047) (lf 8523604047)) (node (lf 3162395) (lf 141304022384756) (lf 3162395) (lf 3162395)))) (node (node (node (lf 909820593553129612) (lf 3457357) (lf 9224281838754483224584) (lf 909820593553129612)) (node (lf 11879686313) (lf 8855211860285916020764) (lf 1107996566926999574) (lf 11879686313)) (node (lf 122609439662223) (lf 7527091336166825705524) (lf 122609439662223) (lf 122609439662223)) (node (lf 1007659) (lf 1157515274120101908) (lf 1007659) (lf 1007659))) (node (node (lf 1243039680132481045) (lf 3391869) (lf 8560199054298754662412) (lf 1243039680132481045)) (node (lf 94905178124558541550665754) (lf 7379454321087469649950) (lf 1125984577426194458) (lf 94905178124558541550665754)) (node (lf 990910679573217476) (lf 9298086854736732602422) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537855774774) (lf 1125988427864424474) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 103914386186381) (lf 9371765723749927010320) (lf 9076563774274997141518) (lf 103914386186381)) (node (lf 466993) (lf 7822194198753371848744) (lf 9076707904856236048426) (lf 466993)) (node (lf 121510733439179) (lf 9298122896727891165262) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634747966) (lf 1157555959272161348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15637815465) (lf 7600878297068635340824) (lf 8560172037099036901396) (lf 15637815465)) (node (lf 128106595147973) (lf 8043618180232095678508) (lf 1044946172009840714) (lf 128106595147973)) (node (lf 778321) (lf 1157506477490077708) (lf 778321) (lf 778321)) (node (lf 3522847) (lf 7453124191697502322696) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112710479126669) (lf 3473751) (lf 7305550241306580729868) (lf 112710479126669)) (node (lf 64324987297813) (lf 7822230220953321111580) (lf 7748371185964799000602) (lf 64324987297813)) (node (lf 5436448785) (lf 9150485879449511854132) (lf 5436448785) (lf 5436448785)) (node (lf 138553767592108) (lf 141297177231380) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 5838725143) (lf 6346364587667236257808) (lf 7453151216593801478158) (lf 5838725143)) (node (lf 4094124061) (lf 6862972508620426952734) (lf 1071946878650040356) (lf 4094124061)) (node (lf 103367511432038939215151126) (lf 9298059835337991585850) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1157552658589745188) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 7379400274593406222360) (lf 9224254820455253835790) (lf 34636696838159)) (node (lf 1515681) (lf 9371783751342576058408) (lf 1126007667169984562) (lf 1515681)) (node (lf 9224362949183415074970) (lf 9372026971011221946454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 1157555959406379078) (lf 2105599) (lf 2105599))) (node (node (lf 102266259734699) (lf 9371846792941266337816) (lf 909811792090447894) (lf 102266259734699)) (node (lf 6107537483) (lf 8855364991469339918380) (lf 6107537483) (lf 6107537483)) (node (lf 2105567) (lf 1157540562351046668) (lf 2105567) (lf 2105567)) (node (lf 3457325) (lf 74770146312200) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 581647) (lf 3506491) (lf 738665113464373256) (lf 581647)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1044928579017981974) (lf 1433647)) (node (lf 13758980237) (lf 7896017207143898185774) (lf 13758980237) (lf 13758980237)) (node (lf 1908841) (lf 1157518572252381198) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318991) (lf 3285391) (lf 1044912086343401484) (lf 927837191354318991)) (node (lf 3825655861) (lf 9297996768450533867548) (lf 1071941381091901466) (lf 3825655861)) (node (lf 120410953392339) (lf 9371909858729212428340) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209296) (lf 141301337702422) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 693632411296284686) (lf 50029859676187)) (node (lf 4228341815) (lf 7527109338470707314718) (lf 9224443983734231646244) (lf 4228341815)) (node (lf 5973385289) (lf 9372080998813587701818) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 1044928582843695146) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078370853) (lf 9297870665461944008728) (lf 1044913186661007374) (lf 29140078370853)) (node (lf 125358554316997) (lf 9371927866530652176424) (lf 9224281871739832057924) (lf 125358554316997)) (node (lf 16980353229) (lf 725157614459142152) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 1126015363751493665) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109962438312073) (lf 3342661) (lf 8781532959386884407304) (lf 109962438312073)) (node (lf 3288719377) (lf 6862945485923151052828) (lf 107759924707350) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 9298113871936450363438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905372803241) (lf 1071934784021995534) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697043081) (lf 3342711) (lf 909804095509250060) (lf 114908697043081)) (node (lf 16711622837) (lf 9371900838335818137628) (lf 8781559990880253329434) (lf 16711622837)) (node (lf 64327135043605) (lf 7822320307239519846454) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407239156768852) (lf 909811792090505242) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 15944730714125) (lf 6641602564839673528336) (lf 8781388847497343172622) (lf 15944730714125)) (node (lf 12819292319) (lf 9150539910550412492830) (lf 9224254835848416624682) (lf 12819292319)) (node (lf 1794139) (lf 9372081006510169096264) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 17247928370) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 9297942723055982067736) (lf 738671710534139924) (lf 1384489)) (node (lf 40136939708425) (lf 8855247897879028072492) (lf 8781596043866528170054) (lf 40136939708425)) (node (lf 14967070935) (lf 1157552656710696968) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 7231754255613330292744) (lf 3326235) (lf 3326235)))) (node (node (node (lf 42334217707533) (lf 3457359) (lf 1071931485890396168) (lf 42334217707533)) (node (lf 16174686377) (lf 6862972507520915324956) (lf 1126015363751493654) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 9371765743541136310324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175112397) (lf 882786895388745748) (lf 16175112397) (lf 16175112397))) (node (node (lf 117110136316053) (lf 3506557) (lf 9224281840953506480140) (lf 117110136316053)) (node (lf 138001528610987) (lf 8043537107742221467678) (lf 7305676355290286866468) (lf 138001528610987)) (node (lf 990910679573102740) (lf 9371900852629469298742) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140204444672215) (lf 90163309215777) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121508719730829) (lf 9371783738148436525072) (lf 909805195020877838) (lf 121508719730829)) (node (lf 1056817) (lf 7379508369780556333096) (lf 9224317886243199926314) (lf 1056817)) (node (lf 138003542139035) (lf 9372081009808703979598) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578889967) (lf 1107993268392067105) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 101716168319113) (lf 9297978751853001097240) (lf 9224254823753788719124) (lf 101716168319113)) (node (lf 119310502125705) (lf 7822320301741961707564) (lf 9076870052035007725642) (lf 119310502125705)) (node (lf 761937) (lf 693631310643806220) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 639585921662042120) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171471) (lf 3539291) (lf 8781289767206029213708) (lf 1171471)) (node (lf 101716973625493) (lf 9371756723147742019612) (lf 9076536759274302636058) (lf 101716973625493)) (node (lf 14027448525) (lf 7896125296833490157620) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 88521021014038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 7526956208386795044880) (lf 9076464695083194810382) (lf 1253401)) (node (lf 8389107765) (lf 6715425577628246376478) (lf 8560172045895129923620) (lf 8389107765)) (node (lf 135804250415303) (lf 8043699252721969889338) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 141298250973220) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550765582) (lf 7895909108658213191704) (lf 8781541969884674048014) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 9150485872852442087464) (lf 945866977925742642) (lf 2105505)) (node (lf 6241869901) (lf 9298276025712291807322) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 1157562556476244038) (lf 3350935) (lf 3350935))) (node (node (lf 11068316686594672508940) (lf 9371864807339775852568) (lf 1107970178647539734) (lf 11068316686594672508940)) (node (lf 14698520779) (lf 9150539918246993887276) (lf 14698520779) (lf 14698520779)) (node (lf 2105565) (lf 88520082227212) (lf 2105565) (lf 2105565)) (node (lf 3506479) (lf 945830694041600008) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 4899086345) (lf 3375425) (lf 7231889363602151653384) (lf 4899086345)) (node (lf 11879702699) (lf 6862900449926877265948) (lf 1125993373518610454) (lf 11879702699)) (node (lf 13758931085) (lf 7822257252446690033710) (lf 13758931085) (lf 13758931085)) (node (lf 66527500509225) (lf 1157532865903755278) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898509) (lf 3457393) (lf 6272586616372495335436) (lf 44531361898509)) (node (lf 3825639465) (lf 9371846795140289593372) (lf 7305793443383040573466) (lf 3825639465)) (node (lf 1089990970954121427) (lf 9150666023434607001652) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16175194345) (lf 141303753916438) (lf 16175194345) (lf 16175194345))) (node (node (lf 1270064576834273307) (lf 6198817656675055681552) (lf 7748326143371455447054) (lf 1270064576834273307)) (node (lf 4228309039) (lf 8043618172535514284062) (lf 1044928579018047530) (lf 4228309039)) (node (lf 5973286937) (lf 9371873840927309676616) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140411) (lf 93469293838378) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 99517413531813) (lf 9371702677753190219800) (lf 9224443971639603740686) (lf 99517413531813)) (node (lf 5839069255) (lf 7600842279266732589100) (lf 9224317900536851087428) (lf 5839069255)) (node (lf 1826911) (lf 141296371154952) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 127554154299496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1400973) (lf 3457353) (lf 891787500795248648) (lf 1400973)) (node (lf 7583703085) (lf 6715389547731715719196) (lf 1071965570347876374) (lf 7583703085)) (node (lf 131405666967755) (lf 9298140893534214635566) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117024664621449384) (lf 1107974028549603342) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7748515293456293724172) (lf 7674638256168252850312)) (node (lf 1531963) (lf 9150566931048665137180) (lf 8781596019677272358938) (lf 1531963)) (node (lf 102762974726248130400518164) (lf 9371846809433940754486) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1157540563290570778) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 8043555114444149587984) (lf 765690005334343694) (lf 51129237069837)) (node (lf 17114325151) (lf 9298122870339612098590) (lf 8781541985277836836906) (lf 17114325151)) (node (lf 67626341195803) (lf 9298113888429124780108) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980598973) (lf 1157533969039278148) (lf 16980598973) (lf 16980598973))) (node (node (lf 10920724719606218129416) (lf 7527082313574408159256) (lf 7748398204264028389396) (lf 10920724719606218129416)) (node (lf 57730333745221) (lf 7379517379178834346028) (lf 1071965570750857286) (lf 57730333745221)) (node (lf 14967038159) (lf 141296371925000) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 9076428662987640897544) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1207006484530069517) (lf 3227987) (lf 9224479997138087886856) (lf 1207006484530069517)) (node (lf 168229171789875) (lf 8043564128240474112028) (lf 130849669234710) (lf 168229171789875)) (node (lf 8781650092016033906830) (lf 7822257255745224917044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16174915757) (lf 945837291111456788) (lf 16174915757) (lf 16174915757))) (node (node (lf 116560313385109) (lf 3408255) (lf 9076743917160580661260) (lf 116560313385109)) (node (lf 1126004373065261226) (lf 6862963501421172195358) (lf 8781415881189735350308) (lf 1126004373065261226)) (node (lf 52232641470535) (lf 9371909859828724056118) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310421687) (lf 891802890870751265) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414157133615939724) (lf 7896161305839299887120) (lf 1125977980355887118) (lf 8117414157133615939724)) (node (lf 1564849) (lf 9371756729744811786280) (lf 9076870034442821681194) (lf 1564849)) (node (lf 138003676356811) (lf 9371909876321398472788) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 909835987185123398) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 32438747504683) (lf 7896044216647034552344) (lf 909808496374530068) (lf 32438747504683)) (node (lf 128106595131529) (lf 9150485875051465343020) (lf 9224416987425234813010) (lf 128106595131529)) (node (lf 1056857) (lf 765700456734605324) (lf 1056857) (lf 1056857)) (node (lf 3457321) (lf 666607514997129224) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43432789811215) (lf 3375457) (lf 7231790286609372577804) (lf 43432789811215)) (node (lf 103366442524820) (lf 7822239228152575868956) (lf 7305676349792728727578) (lf 103366442524820)) (node (lf 14027432137) (lf 9371864822732938641460) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 93469293232150) (lf 8523735087) (lf 8523735087))) (node (node (lf 84628054144109948558278664) (lf 9297843639466133225488) (lf 765690004797308942) (lf 84628054144109948558278664)) (node (lf 12685107381) (lf 7600869293167915466782) (lf 7748524313849688014884) (lf 12685107381)) (node (lf 135804653068487) (lf 8043735281518988918842) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315186392) (lf 93469293297706) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8191210140627843104910) (lf 6198817661073102192664) (lf 7748542316153569624078) (lf 8191210140627843104910)) (node (lf 1459212463857270853) (lf 7896125290236420390952) (lf 1107996566926999602) (lf 1459212463857270853)) (node (lf 8389369941) (lf 9372081028500401651824) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 1157552661139882058) (lf 3514795) (lf 3514795))) (node (node (lf 95119232770189) (lf 9371873814539030609944) (lf 882795691481792534) (lf 95119232770189)) (node (lf 42336231399437) (lf 9298122878036193493036) (lf 42336231399437) (lf 42336231399437)) (node (lf 1777825) (lf 1125988426924900364) (lf 1777825) (lf 1777825)) (node (lf 3227955) (lf 6051225685288554807304) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 40134926082057) (lf 3506497) (lf 8560054936911655288840) (lf 40134926082057)) (node (lf 16040452267) (lf 7822131141761518780444) (lf 115454224252950) (lf 16040452267)) (node (lf 61028197556295) (lf 7822320302841473335342) (lf 61028197556295) (lf 61028197556295)) (node (lf 1621361843598065704) (lf 909805195020738574) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82208726765350394861289480) (lf 3178869) (lf 8781388846397831544844) (lf 82208726765350394861289480)) (node (lf 8120639529) (lf 9150503880653881835548) (lf 7453376403172240179226) (lf 8120639529)) (node (lf 133055538446547) (lf 7379535399074901999670) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846348531) (lf 765700457674129434) (lf 16846348531) (lf 16846348531))) (node (node (lf 120407194837147) (lf 6862900443329807499280) (lf 9076491716680959082510) (lf 120407194837147)) (node (lf 8523341871) (lf 9371783745845017919518) (lf 1125993373518676010) (lf 8523341871)) (node (lf 16711885015) (lf 8855401035659521736776) (lf 16711885015) (lf 16711885015)) (node (lf 140204578857147) (lf 1157562554597195818) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 125355869667493) (lf 7527046284777389129752) (lf 891794094777614356) (lf 125355869667493)) (node (lf 117661570236615) (lf 6715425585324827770924) (lf 9224444001326417690692) (lf 117661570236615)) (node (lf 6376087583) (lf 765700456466169864) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 1157560360137310318) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1663119) (lf 3244363) (lf 8560199052099731406856) (lf 1663119)) (node (lf 11879702701) (lf 7600833263271384809500) (lf 945866977925742614) (lf 11879702701)) (node (lf 113813078204559) (lf 9372062977818008420398) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007727) (lf 88520618328084) (lf 1007727) (lf 1007727))) (node (node (lf 46731190542357) (lf 3187075) (lf 7748524300655548481548) (lf 46731190542357)) (node (lf 32439015923739) (lf 9372080982320913285148) (lf 1071941381495046170) (lf 32439015923739)) (node (lf 121510330785941) (lf 9371864823832450269238) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826975031351) (lf 88521021751322) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736280076) (lf 9150395787665754980368) (lf 7748398200965493506062) (lf 85837127663781805736280076)) (node (lf 516129) (lf 9371927861033094037534) (lf 7748542331546732412970) (lf 516129)) (node (lf 67626072629275) (lf 9372081008709192351820) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 945863682545041476) (lf 2089087) (lf 2089087))) (node (node (lf 12416524453) (lf 9371756720948718764056) (lf 945837291111596052) (lf 12416524453)) (node (lf 99135754527527676485877768) (lf 9371765739143089799212) (lf 945866980207509578) (lf 99135754527527676485877768)) (node (lf 14966972575) (lf 639588115115261964) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 6272532570977943535624) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11611119757) (lf 3391829) (lf 6051171644292049518604) (lf 11611119757)) (node (lf 64324987412517) (lf 6862999529118679597084) (lf 6272631660065350516762) (lf 64324987412517)) (node (lf 7583965263) (lf 9371783757939645825076) (lf 7583965263) (lf 7583965263)) (node (lf 138554573095116) (lf 1044923634168954900) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 30238650343447) (lf 3539327) (lf 6272559595874242691086) (lf 30238650343447)) (node (lf 1126004372998013082) (lf 7822194193255813709854) (lf 882795691481907236) (lf 1126004372998013082)) (node (lf 65427317907527) (lf 9372062982216054931510) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144050661371822262) (lf 1157536165915082788) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52228882915351) (lf 5829873772398985314328) (lf 8560172033800502018062) (lf 52228882915351)) (node (lf 1548465) (lf 9371765736944066543656) (lf 9224480015829785559082) (lf 1548465)) (node (lf 9224371956933029675210) (lf 9372062998708729348180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 1157540566243360838) (lf 1056895) (lf 1056895))) (node (node (lf 102816082665643) (lf 7822320290746845429784) (lf 765696601867108374) (lf 102816082665643)) (node (lf 8560262142083443753096) (lf 8043699245025388494892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 106390194915959185433296928) (lf 891789696731193356) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260715) (lf 7748299118475156291592) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13892722831) (lf 3490145) (lf 9076464693983683182604) (lf 13892722831)) (node (lf 1499191) (lf 7379535384781250838556) (lf 8781415875692177211418) (lf 1499191)) (node (lf 14027399313) (lf 9371873829932193398836) (lf 14027399313) (lf 14027399313)) (node (lf 132507191861423) (lf 107762944606230) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 101715094446217) (lf 6420169578360718196752) (lf 909805195020648462) (lf 101715094446217)) (node (lf 12685058221) (lf 9371756724247253647390) (lf 8781559996377811468324) (lf 12685058221)) (node (lf 1108004270019068102) (lf 8855419042361449857082) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153058409375531192) (lf 891806189405683745) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 270365) (lf 6862900447727854010392) (lf 9076707889463073259534) (lf 270365)) (node (lf 178126521466949) (lf 8043735271623384268840) (lf 7453376426261984362564) (lf 178126521466949)) (node (lf 8389369885) (lf 141296773898254) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 141300801110090) (lf 3244301) (lf 3244301))) (node (node (lf 97318390243469) (lf 8043744270026546003992) (lf 1071946878649925654) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 9150666019036560490540) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990885) (lf 88520215674894) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 7748326140072920563720) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 188425) (lf 3522871) (lf 7453223270889304653832) (lf 188425)) (node (lf 11611185293) (lf 9372026936926361485336) (lf 891806189405683734) (lf 11611185293)) (node (lf 121509793849541) (lf 7379508373079091216430) (lf 121509793849541) (lf 121509793849541)) (node (lf 1876165) (lf 738678859104550926) (lf 1876165) (lf 1876165))) (node (node (lf 13892837519) (lf 3309929) (lf 891789696731103244) (lf 13892837519)) (node (lf 16577454263) (lf 8043618171436002656284) (lf 909811792090644506) (lf 16577454263)) (node (lf 185823237144659) (lf 9371900851529957670964) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144046262788145326) (lf 111055640731670) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7969822190145161560200) (lf 7600761199080276983824) (lf 1125977980355657742) (lf 7969822190145161560200)) (node (lf 16980091037) (lf 9297978755151535980574) (lf 945846089486581796) (lf 16980091037)) (node (lf 5973401673) (lf 9372026955618059157562) (lf 5973401673) (lf 5973401673)) (node (lf 8389615675) (lf 909820594022334506) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319065) (lf 7895918115857467949080) (lf 9076743918260092289038) (lf 1319065)) (node (lf 116561924391109) (lf 9150548923247225389096) (lf 8560199085085080240196) (lf 116561924391109)) (node (lf 14832804045) (lf 137449759055994) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 115456506216481) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92369178460297) (lf 3227973) (lf 909801896485994504) (lf 92369178460297)) (node (lf 8781505959783715651726) (lf 9297870667660967264284) (lf 909834881834975254) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 9298077843139431333934) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835899561) (lf 1157540562485264398) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 79724190736521) (lf 3252619) (lf 8560054939110678544396) (lf 79724190736521)) (node (lf 16711622839) (lf 7896161312436369653788) (lf 9224263834251578359834) (lf 16711622839)) (node (lf 64327403610181) (lf 9297996782744185028662) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867061) (lf 882794047985975322) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073901723) (lf 8043492064049366286352) (lf 7305649321597894688782) (lf 120409073901723)) (node (lf 12819325087) (lf 8043708244528061857822) (lf 8781532978078582079530) (lf 12819325087)) (node (lf 16711885001) (lf 9372026963314640552008) (lf 16711885001) (lf 16711885001)) (node (lf 1144052310303523002) (lf 127550328553505) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1425576) (lf 7527055291976643887128) (lf 7231862348601457147924) (lf 1425576)) (node (lf 44535120453701) (lf 7822230229749414133804) (lf 9076707920249398837318) (lf 44535120453701)) (node (lf 6375989279) (lf 909815644542287880) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 1157562559697469558) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155085) (lf 3490125) (lf 8781596009781667708936) (lf 1155085)) (node (lf 11879686289) (lf 9297933718055750565916) (lf 1126010965704917014) (lf 11879686289)) (node (lf 131405532684431) (lf 7822239241346715402292) (lf 131405532684431) (lf 131405532684431)) (node (lf 614443) (lf 765700457271476244) (lf 614443) (lf 614443))) (node (node (lf 1243039680132513813) (lf 3416479) (lf 8781559983183671934988) (lf 1243039680132513813)) (node (lf 94905178124558541550600218) (lf 7600815249972386922526) (lf 9224480007033692536858) (lf 94905178124558541550600218)) (node (lf 990910679573217428) (lf 7896161326730020814902) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204444672243) (lf 1157562553523453978) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 103914386137229) (lf 7527109330774125920272) (lf 9224137726864941989902) (lf 103914386137229)) (node (lf 466977) (lf 7895981175048344272936) (lf 9224281857446180896810) (lf 466977)) (node (lf 138003542139091) (lf 9371909873022863589454) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 107759924707361) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416524425) (lf 7822239225953552613400) (lf 8781532965983954173972) (lf 12416524425)) (node (lf 110514274869385) (lf 8855274919476792344620) (lf 9076843030437243453514) (lf 110514274869385)) (node (lf 1056863) (lf 76968028717068) (lf 1056863) (lf 1056863)) (node (lf 3178789) (lf 7748272096877392019464) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552868493) (lf 3359067) (lf 7453124193896525578252) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 7896017197248293535772) (lf 8560027925209495666714) (lf 93089501971846011145191444)) (node (lf 7583965257) (lf 9298059832039456702516) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 1107974028952256532) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 6420151563962208682000) (lf 7748299121773691174926) (lf 47832447049751)) (node (lf 8389107771) (lf 7822203200455068467230) (lf 90167738515492) (lf 8389107771)) (node (lf 103367511432038939215052822) (lf 9371846811632964010042) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 1071946878649925665) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882882575) (lf 7526974227183351070744) (lf 7453376396575170412558) (lf 52228882882575)) (node (lf 2105529) (lf 7822320299542938452008) (lf 909835981346619442) (lf 2105529)) (node (lf 9224371956382669815962) (lf 9372081014206750490710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 108859436351521) (lf 2105597) (lf 2105597))) (node (node (lf 1417261) (lf 7600977376260437671960) (lf 945840589646282774) (lf 1417261)) (node (lf 1486237360290627659) (lf 9371873825534146887724) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1826977) (lf 1157552656979132428) (lf 1826977) (lf 1826977)) (node (lf 3506477) (lf 882780298318888968) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 581655) (lf 3522875) (lf 9076536749378697986056) (lf 581655)) (node (lf 61026049810447) (lf 6420178592157042720796) (lf 1071950177184858134) (lf 61026049810447)) (node (lf 14027432133) (lf 9150395804158429397038) (lf 14027432133) (lf 14027432133)) (node (lf 66528037642313) (lf 88520215904270) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3375473) (lf 76973598752780) (lf 1187857)) (node (lf 3825655849) (lf 9371783744745506291740) (lf 84670180376602) (lf 3825655849)) (node (lf 133605092925651) (lf 9150566944242804670516) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323012656) (lf 141302814277654) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 50031738724379) (lf 8855139796094808195088) (lf 7231817309306648477710) (lf 50031738724379)) (node (lf 4228341807) (lf 7600896314765679738910) (lf 891806189405749290) (lf 4228341807)) (node (lf 8120901717) (lf 9371864833728054919240) (lf 8120901717) (lf 8120901717)) (node (lf 13946306041455445753914) (lf 1157552658992398378) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 160531650773029) (lf 9371657641756916432920) (lf 9076842997451894620174) (lf 160531650773029)) (node (lf 1630279) (lf 9372026945722454507560) (lf 8560235113882099269700) (lf 1630279)) (node (lf 14832738461) (lf 725160912994074632) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 1157562557281550418) (lf 3178773) (lf 3178773)))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 882780301540491272) (lf 900812294652559497)) (node (lf 7583703087) (lf 7379454319987958022172) (lf 1126007667169984534) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 9371900848231422787630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 1157555955648282638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559497) (lf 3375481) (lf 76973598982156) (lf 114910844559497)) (node (lf 12416524441) (lf 8043744272225569259548) (lf 909811794909413402) (lf 12416524441)) (node (lf 102762974726248130400632900) (lf 7896107283534492270646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675407239156768820) (lf 909815645750247450) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 33537051025429) (lf 6862963493724590800912) (lf 738668411999256590) (lf 33537051025429)) (node (lf 17114325175) (lf 9298113863140357341214) (lf 7453376411968333201450) (lf 17114325175)) (node (lf 51133398278219) (lf 7896161338824648720460) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227422780) (lf 135247849472033) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 57727649128485) (lf 6715425574329711493144) (lf 7231889370199221420052) (lf 57727649128485)) (node (lf 57729796874311) (lf 9150395803058917769260) (lf 945864781184254022) (lf 57729796874311)) (node (lf 14967070927) (lf 1071945231127920648) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 7748263089678137262088) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217805837) (lf 3539279) (lf 9076870015751124008968) (lf 42334217805837)) (node (lf 16174686353) (lf 7379481341585722294300) (lf 1071984262045827094) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 7379535397975390371892) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175112365) (lf 882794047583322132) (lf 16175112365) (lf 16175112365))) (node (node (lf 117110136348821) (lf 3539325) (lf 8560235083095773691916) (lf 117110136348821)) (node (lf 138001528610971) (lf 9297915704756752678942) (lf 7453250307880231714852) (lf 138001528610971)) (node (lf 1761367) (lf 8043744286519220420662) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 90168610930724) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6936696433977169445004) (lf 8043681215233716191248) (lf 945833992576712718) (lf 6936696433977169445004)) (node (lf 96718788214909369626001440) (lf 7527082322370501181480) (lf 8781695107665167712298) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 8043744303011894837332) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824415) (lf 1157560357318737988) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128104447385737) (lf 9371765728147973521432) (lf 7453376399873705295892) (lf 128104447385737)) (node (lf 128106595147913) (lf 7896107278036934131756) (lf 9224444004624952574026) (lf 128106595147913)) (node (lf 1056861) (lf 725164211797442572) (lf 1056861) (lf 1056861)) (node (lf 3326245) (lf 9076437670186895654920) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2080514063) (lf 3162463) (lf 639588120685297676) (lf 2080514063)) (node (lf 103915996881045) (lf 6863008536317934354460) (lf 9224110711864247484442) (lf 103915996881045)) (node (lf 14027448521) (lf 8043699249423435006004) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 90162369667094) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13745439023113) (lf 7600743184681767469072) (lf 9224038647673139658766) (lf 13745439023113)) (node (lf 4094009373) (lf 6862999530218191224862) (lf 8781532974780047196196) (lf 4094009373)) (node (lf 122609976631495) (lf 9371864826031473524794) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 1107975676205760545) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 855771900802187406) (lf 8043483061248158040088) (lf 891790799330131982) (lf 855771900802187406)) (node (lf 9445588753034933305504) (lf 9371846801737359360040) (lf 1044946171204288562) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 9372063002007264231514) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 945866983227408458) (lf 3416479) (lf 3416479))) (node (node (lf 11068316686594672459788) (lf 7822347312344609701912) (lf 1125984577425457174) (lf 11068316686594672459788)) (node (lf 14698537163) (lf 9298113870836938735660) (lf 14698537163) (lf 14698537163)) (node (lf 1810593) (lf 141296640360460) (lf 1810593) (lf 1810593)) (node (lf 3522863) (lf 1071931485487022088) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 22541666230281) (lf 3408193) (lf 7305676339897124077576) (lf 22541666230281)) (node (lf 16040468655) (lf 7379409283991684235292) (lf 107756703334422) (lf 16040468655)) (node (lf 14832738445) (lf 8043618181331607306286) (lf 14832738445) (lf 14832738445)) (node (lf 1621361844068098120) (lf 891790796242821134) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 26939175854089) (lf 3482023) (lf 7305604284502109274124) (lf 26939175854089)) (node (lf 3825639449) (lf 7822338307344378200092) (lf 7453367395972985421850) (lf 3825639449)) (node (lf 119861130461395) (lf 9372026952319524274228) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175194321) (lf 137449758998550) (lf 16175194321) (lf 16175194321))) (node (node (lf 1270064576834289691) (lf 6346391609265000529936) (lf 8559982882616152113166) (lf 1270064576834289691)) (node (lf 4228309023) (lf 8855274911780210950174) (lf 1071950177184923690) (lf 4228309023)) (node (lf 8120901657) (lf 7896161336625625464904) (lf 8120901657) (lf 8120901657)) (node (lf 139105067229403) (lf 141298653626410) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 125906229502117) (lf 6641602569237720039448) (lf 1107963581578510350) (lf 125906229502117)) (node (lf 5839118407) (lf 8855220876281263800364) (lf 8781695121958818873412) (lf 5839118407)) (node (lf 6376087639) (lf 725164211529007112) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 141302814376040) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1663117) (lf 3490121) (lf 9076689871766028861448) (lf 1663117)) (node (lf 3288670225) (lf 6862963500321660567580) (lf 108859436351510) (lf 3288670225)) (node (lf 131405666967751) (lf 9371927869829187059758) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080992018976014504) (lf 1157560353694859278) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 8781532961585907662860) (lf 7674638256168252833928)) (node (lf 67624059232283) (lf 9298140883638609985564) (lf 945840591928442906) (lf 67624059232283)) (node (lf 119311307530437) (lf 7600977392753112088630) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 1044923634571608090) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51131384569877) (lf 8855211853688846254096) (lf 7231889366900686536718) (lf 51131384569877)) (node (lf 516157) (lf 8855419026968287068190) (lf 891806192492920874) (lf 516157)) (node (lf 67626072694859) (lf 9371900864724097204300) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067049149) (lf 909834887673495620) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10920940896786848227336) (lf 7822230218754297856024) (lf 765693308298412052) (lf 10920940896786848227336)) (node (lf 57729259970569) (lf 7527091331768779194412) (lf 9224444002425929318470) (lf 57729259970569)) (node (lf 17114587351) (lf 1107974028146950152) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 639585915353808904) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10537279629) (lf 3277139) (lf 5460875833932270125068) (lf 10537279629)) (node (lf 168229171806259) (lf 8855220867485170778140) (lf 1108016358136594454) (lf 168229171806259)) (node (lf 1712209) (lf 7896044232040197341236) (lf 1712209) (lf 1712209)) (node (lf 16980418765) (lf 945844442366623764) (lf 16980418765) (lf 16980418765))) (node (node (lf 116560313417877) (lf 3441023) (lf 9224317869750525509644) (lf 116560313417877)) (node (lf 1126004373065261210) (lf 7379472335485979164702) (lf 765702104391434276) (lf 1126004373065261210)) (node (lf 65426781003847) (lf 9298140897932261146678) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 1157533966891794468) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414157133615890572) (lf 9298122862643030704144) (lf 7305793436785970806798) (lf 8117414157133615890572)) (node (lf 1564833) (lf 6863008542915004121128) (lf 9224443987032766529578) (lf 1564833)) (node (lf 138003407855819) (lf 9371927890719907987540) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099197104318) (lf 909835985037639750) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3154485291) (lf 8043618169236979400728) (lf 1044916485195890708) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 9371846803936382615596) (lf 1071972167820623954) (lf 8560262142083443769540)) (node (lf 729121) (lf 882794047046451212) (lf 729121) (lf 729121)) (node (lf 3506473) (lf 7231790284410349322248) (lf 3506473) (lf 3506473)))) (node (node (node (lf 43433863553039) (lf 3408225) (lf 7305577262904345001996) (lf 43433863553039)) (node (lf 101167217803412) (lf 7896026204447548293148) (lf 7453250302382673575962) (lf 101167217803412)) (node (lf 16174948557) (lf 7822347327737772490804) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 141298653020182) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84628054252200188107210772) (lf 5829873768000938803216) (lf 78068681195534) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 7822230222052832739358) (lf 891802893958037540) (lf 12685107373)) (node (lf 9076798002144061571270) (lf 9371900854828492554298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186360) (lf 141298653085738) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 999903581619609742) (lf 6346391613663047041048) (lf 8560199055398266290190) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 8043699242826365239336) (lf 1126010965704917042) (lf 1459212463857270853)) (node (lf 6241820701) (lf 9372081032898448162936) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 1071967769371164705) (lf 3547567) (lf 3547567))) (node (node (lf 11611234469) (lf 7896161310237346398232) (lf 891802890870751254) (lf 11611234469)) (node (lf 44535388872717) (lf 9371909854331165917228) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105553) (lf 1157562552583929868) (lf 2105553) (lf 2105553)) (node (lf 3277107) (lf 6272586614173472079880) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 92919001391241) (lf 3522881) (lf 8781415865796572561416) (lf 92919001391241)) (node (lf 131403384971407) (lf 7895918118056491204636) (lf 130849266090006) (lf 131403384971407)) (node (lf 43435743043599) (lf 8855337970971087274030) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282196226605859799080) (lf 909815644944941070) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 82209907356971112272592904) (lf 3277173) (lf 765688905822715916) (lf 82209907356971112272592904)) (node (lf 8120639513) (lf 9298077833243826683932) (lf 7748524308352129875994) (lf 8120639513)) (node (lf 1744981) (lf 7527109351664846848054) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1157518573057687578) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550643867) (lf 7379409277394614468624) (lf 9224065669270903930894) (lf 12550643867)) (node (lf 8523341855) (lf 7822320294045380313118) (lf 7305793452179133595690) (lf 8523341855)) (node (lf 14564384921) (lf 9150548940839411433544) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663513306) (lf 141300398063666) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 125356406538405) (lf 7822194189957278826520) (lf 909808493555531796) (lf 125356406538405)) (node (lf 13826064583) (lf 6862999537914772619308) (lf 7748542346939895201862) (lf 13826064583)) (node (lf 6376054863) (lf 1157518571849728008) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 1157562559160598638) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1400987) (lf 3293515) (lf 8781559980984648679432) (lf 1400987)) (node (lf 11879702697) (lf 7822194192156302082076) (lf 1044946171204288534) (lf 11879702697)) (node (lf 131406606491851) (lf 9372080992216517935150) (lf 131406606491851) (lf 131406606491851)) (node (lf 909387) (lf 725164212334313492) (lf 909387) (lf 909387))) (node (node (lf 46732801155093) (lf 3219847) (lf 8781541968785162420236) (lf 46732801155093)) (node (lf 67623924949035) (lf 6346436652957855711262) (lf 9076870025646728658970) (lf 67623924949035)) (node (lf 117112149942421) (lf 7822347328837284118582) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684415537923154006) (lf 141297579884570) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 85837127663781805736230924) (lf 9371756716550672252944) (lf 8560054940210190172174) (lf 85837127663781805736230924)) (node (lf 499769) (lf 9372026940224896368670) (lf 8560199070791429079082) (lf 499769)) (node (lf 104575551798932480008470554) (lf 7896161339924160348238) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 69827243729007) (lf 1157540566109143108) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11342749833) (lf 6863008534118911098904) (lf 1044916484390141972) (lf 11342749833)) (node (lf 99135754527527676485861384) (lf 7379535393577343860780) (lf 9076743951245441122378) (lf 99135754527527676485861384)) (node (lf 17114587295) (lf 725157614727577612) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 639585917232857096) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13758603405) (lf 3424597) (lf 6272532573176966791180) (lf 13758603405)) (node (lf 64324987412501) (lf 7379508363183486566428) (lf 7231862351899992031258) (lf 64324987412501)) (node (lf 5436465169) (lf 7822320306140008218676) (lf 5436465169) (lf 5436465169)) (node (lf 138554573095084) (lf 1157552657516003348) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 47830836387863) (lf 5756068777307456864272) (lf 666610813532012558) (lf 47830836387863)) (node (lf 1548349) (lf 8043555122140730982430) (lf 891802890870865956) (lf 1548349)) (node (lf 65427317907479) (lf 9372080996614564446262) (lf 65427317907479) (lf 65427317907479)) (node (lf 1117028513516011702) (lf 945846087204503585) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 34636696870927) (lf 6346382606463792283672) (lf 8781532962685419290638) (lf 34636696870927)) (node (lf 1548449) (lf 7379535391378320605224) (lf 891820483057057842) (lf 1548449)) (node (lf 8191345281055680184474) (lf 9372081013107238862932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 1044943972181000225) (lf 1056893) (lf 1056893))) (node (node (lf 11745468587) (lf 7896107267041817853976) (lf 84665750994966) (lf 11745468587)) (node (lf 1663051) (lf 9150503889449974857772) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 1157533965281181708) (lf 1827037) (lf 1827037)) (node (lf 3309867) (lf 666607519426314248) (lf 3309867) (lf 3309867)))) (node (node (node (lf 96217938927759) (lf 3514795) (lf 738667307118805004) (lf 96217938927759)) (node (lf 65424633258007) (lf 7527109337371195686940) (lf 765696606833295386) (lf 65424633258007)) (node (lf 16174948497) (lf 7896161325630509187124) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 107760797122582) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 119307280490633) (lf 6641530507245635469328) (lf 945833992576483342) (lf 119307280490633)) (node (lf 12685058205) (lf 6863008537417445982238) (lf 909817292467552292) (lf 12685058205)) (node (lf 1108007568621101254) (lf 9150566947541339553850) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056315) (lf 891806195512819754) (lf 2056315) (lf 2056315))) (node (node (lf 270361) (lf 7379409281792660979736) (lf 9224281842053018107918) (lf 270361)) (node (lf 117111747322053) (lf 9150539916047970631720) (lf 8781541999571487998020) (lf 117111747322053)) (node (lf 14832853205) (lf 88521021857818) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 1157560357721391178) (lf 3260685) (lf 3260685))) (node (node (lf 11879686309) (lf 9298122867041077215256) (lf 90167738400790) (lf 11879686309)) (node (lf 12249052440094493458444) (lf 9372026947921477763116) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1982692) (lf 141296773808142) (lf 1982692) (lf 1982692)) (node (lf 3424565) (lf 693629117190586376) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 581641) (lf 3359035) (lf 7748371176069194350600) (lf 581641)) (node (lf 12684992653) (lf 9372080980121890029592) (lf 909820588183601174) (lf 12684992653)) (node (lf 13758980293) (lf 7527082325669036064814) (lf 13758980293) (lf 13758980293)) (node (lf 1876133) (lf 765690004797399054) (lf 1876133) (lf 1876133))) (node (node (lf 13892968591) (lf 3342697) (lf 909804095509020684) (lf 13892968591)) (node (lf 135252682408119) (lf 8855274910680699322396) (lf 945840589646479386) (lf 135252682408119)) (node (lf 185823505580115) (lf 8043744285419708792884) (lf 185823505580115) (lf 185823505580115)) (node (lf 139654017433774) (lf 111061479538710) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1269787) (lf 7822122127965194256400) (lf 6051225688587089690638) (lf 1269787)) (node (lf 9298010295745849426076) (lf 9371765731446508404766) (lf 9076743930354720194596) (lf 9298010295745849426076)) (node (lf 8120901719) (lf 9298276008120105762874) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 1157536166317735978) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 8043492068447412797464) (lf 9224317870850037137422) (lf 1319057)) (node (lf 125358017413317) (lf 9371909852132142661672) (lf 8781560013969997512772) (lf 125358017413317)) (node (lf 16980353237) (lf 725156514947497992) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 141301337981010) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109961364504713) (lf 3260741) (lf 74774575726600) (lf 109961364504713)) (node (lf 3288719405) (lf 9371657643955939688476) (lf 945863679390810134) (lf 3288719405)) (node (lf 61029271330831) (lf 7896161322331974303790) (lf 61029271330831) (lf 61029271330831)) (node (lf 128108474212521) (lf 1044923633766301710) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015049) (lf 3277175) (lf 8781415867995595816972) (lf 97316511015049)) (node (lf 12416622761) (lf 8043735265026314502172) (lf 7748542322750639390746) (lf 12416622761)) (node (lf 64327672045637) (lf 9371783759039157452854) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 891801247240732698) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983952629915) (lf 8855148803294062952464) (lf 7453223274187839537166) (lf 981886983952629915)) (node (lf 17114325179) (lf 7896161313535881281566) (lf 882798993238163498) (lf 17114325179)) (node (lf 14564270233) (lf 9298276015816687157320) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 141302814277682) (lf 2072701) (lf 2072701))) (node (node (lf 1491112) (lf 7822203197156533583896) (lf 7305649324896429572116) (lf 1491112)) (node (lf 48933166964805) (lf 7896017206044386557996) (lf 9224281872839343685702) (lf 48933166964805)) (node (lf 8523603999) (lf 1157536164036034568) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 6051162634893771505672) (lf 3277083) (lf 3277083)))) (node (node (node (lf 24740957921293) (lf 3539277) (lf 945830696323792904) (lf 24740957921293)) (node (lf 16174686381) (lf 9371720694350722990108) (lf 1071972167417741334) (lf 16174686381)) (node (lf 131406606491791) (lf 7896026217641687826484) (lf 131406606491791) (lf 131406606491791)) (node (lf 1630370142699995178) (lf 1157518572655034388) (lf 1630370142699995178) (lf 1630370142699995178))) (node (node (lf 99516339658901) (lf 3441021) (lf 909804098328018956) (lf 99516339658901)) (node (lf 138001394393259) (lf 7822176178857304195102) (lf 765702099962249252) (lf 138001394393259)) (node (lf 972894631594852500) (lf 9150539923744552026166) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775538391) (lf 765702107411333156) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 121506572181645) (lf 8043618164838932889616) (lf 882783596854001678) (lf 121506572181645)) (node (lf 1056825) (lf 8855211866882985787432) (lf 8781596028473365381162) (lf 1056825)) (node (lf 121510733439131) (lf 9372026966613175435342) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186097745982) (lf 107762944999492) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15637881001) (lf 7896026202248525037592) (lf 882786898610257940) (lf 15637881001)) (node (lf 114912455614601) (lf 9297996777246626889772) (lf 9224416983027188301898) (lf 114912455614601)) (node (lf 778273) (lf 88520081457164) (lf 778273) (lf 778273)) (node (lf 3195173) (lf 8559928836122088685576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112711552966797) (lf 3391835) (lf 7748272099076415275020) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 8043591149838238384156) (lf 8781388854094412939290) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 9371846808334429126708) (lf 5436416017) (lf 5436416017)) (node (lf 8523751535) (lf 1157560354097512468) (lf 8523751535) (lf 8523751535))) (node (node (lf 5838921751) (lf 6641512492847125954576) (lf 8781316789903305113614) (lf 5838921751)) (node (lf 4094074925) (lf 8043564129339985739806) (lf 7453367401470543560740) (lf 4094074925)) (node (lf 119311441748167) (lf 7822338323837052616762) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 1157555957124677668) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550798358) (lf 7600761203478323494936) (lf 7748524301755060109326) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 7896107275837910876200) (lf 108859436351538) (lf 1450145)) (node (lf 1810525) (lf 9298239996915272777818) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 141300532674630) (lf 2105593) (lf 2105593))) (node (node (lf 33538124898341) (lf 7822338305145354944536) (lf 1071941381091704854) (lf 33538124898341)) (node (lf 120410416455883) (lf 7896161321232462676012) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810649) (lf 1071933684510367756) (lf 1810649) (lf 1810649)) (node (lf 3522861) (lf 891787497707847688) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1122313) (lf 3211583) (lf 9224110701968642834440) (lf 1122313)) (node (lf 11142328850567662002190) (lf 6641539521041959993372) (lf 93466273333270) (lf 11142328850567662002190)) (node (lf 14027432077) (lf 9297969756748374245422) (lf 14027432077) (lf 14027432077)) (node (lf 66528037642281) (lf 882783596853862414) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3408241) (lf 1107962482066112524) (lf 9346855575561)) (node (lf 3825655833) (lf 7896107269240841109532) (lf 1107970178647736346) (lf 3825655833)) (node (lf 133605361361107) (lf 9298140896832749518900) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991730552880) (lf 10805477398) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738740763) (lf 9150287701274697891856) (lf 7305604285601620901902) (lf 50031738740763)) (node (lf 4228341791) (lf 7822257243650597011486) (lf 909820588183666730) (lf 4228341791)) (node (lf 5973385241) (lf 7896134315027861192776) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 1071950177184858145) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 160532187643941) (lf 6715371531134182948888) (lf 1071934784425279502) (lf 160532187643941)) (node (lf 47834058006599) (lf 9372080988917983051816) (lf 945863681672626244) (lf 47834058006599)) (node (lf 16980353181) (lf 1157506477221642248) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 1157555961688080488) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171597) (lf 3408201) (lf 7453376393276635529224) (lf 1171597)) (node (lf 3288703017) (lf 8043537106642709839900) (lf 909835981346619414) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 9298122879135705120814) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835670185) (lf 88520216444942) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 7305793435686459179020) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 9298122869240100470812) (lf 9076707896060143026202) (lf 16711622825)) (node (lf 102762089264516544363790356) (lf 8043681236124437119030) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675405039931916340) (lf 909811795781828634) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 51129237069845) (lf 7379472327789397770256) (lf 9076536752677232869390) (lf 51129237069845)) (node (lf 12819226783) (lf 9371900839435329765406) (lf 7748524317148222898218) (lf 12819226783)) (node (lf 52232909905947) (lf 8043735291414593568844) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020102025498824769596) (lf 137449758998578) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 57728185999397) (lf 6862999526919656341528) (lf 7305676346494193844244) (lf 57728185999397)) (node (lf 57729259986953) (lf 9297969755648862617644) (lf 9224317901636362715206) (lf 57729259986953)) (node (lf 17114587355) (lf 1157555955245629448) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 8781280757807751200776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1206988891270283277) (lf 3162451) (lf 9224443968341068857352) (lf 1206988891270283277)) (node (lf 32439284441139) (lf 7600842270470639566876) (lf 127551134302230) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 7527109350565335220276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517069) (lf 1157532866306408468) (lf 16980517069) (lf 16980517069))) (node (node (lf 98966516727957) (lf 3359103) (lf 8781596011980690964492) (lf 98966516727957)) (node (lf 138001260044443) (lf 6420241643651337650206) (lf 7748398213060121411620) (lf 138001260044443)) (node (lf 65426915254355) (lf 9150548930943806783542) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775308983) (lf 882795697723179044) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117288054694580748428) (lf 7822338300747308433424) (lf 1071934784022134798) (lf 8117288054694580748428)) (node (lf 1564861) (lf 8043591156435308150824) (lf 1044928579823796266) (lf 1564861)) (node (lf 138003676356819) (lf 9150548947436481200212) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578824383) (lf 1157562556342026308) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8560118009301034107016) (lf 7527109335172172431384) (lf 8781541973183208931348) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 8043681230626878980140) (lf 1107996566927343690) (lf 128107132035269)) (node (lf 761889) (lf 738678858970333196) (lf 761889) (lf 761889)) (node (lf 3408169) (lf 9224011622776840503304) (lf 3408169) (lf 3408169)))) (node (node (node (lf 5301739535) (lf 3211615) (lf 9076437672385918910476) (lf 5301739535)) (node (lf 846777897163456660) (lf 7379517370382741323804) (lf 765696602404110362) (lf 846777897163456660)) (node (lf 16174948559) (lf 9150503893848021368884) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 90170758299670) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48932092846101) (lf 7822104113566684741648) (lf 693632409685639182) (lf 48932092846101)) (node (lf 8389107757) (lf 7379508364282998194206) (lf 882795694703280164) (lf 8389107757)) (node (lf 135804653068499) (lf 8043708259921224646714) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 1157560355171254308) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 999887088878043278) (lf 8855139800492854706200) (lf 9076689875064563744782) (lf 999887088878043278)) (node (lf 1613893) (lf 7600977385056530694184) (lf 1071967769371164722) (lf 1613893)) (node (lf 6241869853) (lf 9372081016405773746266) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 1157540566511796298) (lf 3449251) (lf 3449251))) (node (node (lf 11879686315) (lf 7896134288639582126104) (lf 765702099425329174) (lf 11879686315)) (node (lf 119860593524939) (lf 9371900847131911159852) (lf 119860593524939) (lf 119860593524939)) (node (lf 1777873) (lf 1157560353560641548) (lf 1777873) (lf 1777873)) (node (lf 3162419) (lf 74774575497224) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 40133852274697) (lf 3440961) (lf 7453250292487068925960) (lf 40133852274697)) (node (lf 12819226795) (lf 7526983236581629083676) (lf 108856349179926) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 9297996778346138517550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621361844068098088) (lf 891801246435426318) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 26939175837705) (lf 3506545) (lf 6272631652368769122316) (lf 26939175837705)) (node (lf 8120639541) (lf 7896125283639350624284) (lf 8781532969282489057306) (lf 8120639541)) (node (lf 133055269994707) (lf 9372062981116543303732) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175194289) (lf 141304022384662) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671595675) (lf 6420178585559972954128) (lf 8781343811501069385742) (lf 10671595675)) (node (lf 8523341879) (lf 9150422816960100646942) (lf 93466273398826) (lf 8523341879)) (node (lf 14564384981) (lf 9150539933640156676168) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229371) (lf 1157560355573907498) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 98967590600869) (lf 6715389545532692463640) (lf 1125977980356427790) (lf 98967590600869)) (node (lf 1468220762757857351) (lf 9297942734051098345516) (lf 1071964471239229508) (lf 1468220762757857351)) (node (lf 6376087631) (lf 738678858701897736) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 1157562558757945448) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1269903) (lf 3539273) (lf 9224263824355973709832) (lf 1269903)) (node (lf 7583703081) (lf 7379472334386467536924) (lf 1107994367903711254) (lf 7583703081)) (node (lf 122609439695047) (lf 9372026949020989390894) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117020815994978472) (lf 1125988427059118094) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1220629) (lf 3506553) (lf 882782500563746828) (lf 1220629)) (node (lf 34638576050203) (lf 9371927859933582409756) (lf 8781695098869074690074) (lf 34638576050203)) (node (lf 119311307530389) (lf 7822338321638029361206) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827109511223) (lf 1157552657918656538) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85835946946058649289785356) (lf 9150359758868735950864) (lf 7305676343195658960910) (lf 85835946946058649289785356)) (node (lf 516153) (lf 9150566932148176764958) (lf 9076689890457726533674) (lf 516153)) (node (lf 50033349713947) (lf 9372026965513663807564) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980353213) (lf 1157536168062566468) (lf 16980353213) (lf 16980353213))) (node (node (lf 89464347826477860678565896) (lf 7896017195049270280216) (lf 882786895388885012) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877828) (lf 7822239236948668891180) (lf 1126008766682005574) (lf 99135754527527676485877828)) (node (lf 14967038111) (lf 1125988426656464904) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 5682236760618164142088) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11611021453) (lf 3293523) (lf 639588114377064460) (lf 11611021453)) (node (lf 1482805) (lf 9297942725255005323292) (lf 1126030756914511894) (lf 1482805)) (node (lf 5436465229) (lf 8043618184630142189620) (lf 5436465229) (lf 5436465229)) (node (lf 16980418733) (lf 1157540562887917588) (lf 16980418733) (lf 16980418733))) (node (node (lf 954862087519273109) (lf 3473791) (lf 1071933684913651724) (lf 954862087519273109)) (node (lf 9224227824150619963546) (lf 7527046288075924013086) (lf 9076563786369625047076) (lf 9224227824150619963546)) (node (lf 47834326425623) (lf 9371927874227233570870) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 909817289648668705) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17044242358287) (lf 9372026932528314974224) (lf 7453367389375915655182) (lf 17044242358287)) (node (lf 2105535) (lf 7379517376979811090472) (lf 1107978974741299242) (lf 2105535)) (node (lf 138003407855771) (lf 9150666041026793046100) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881518900173848766) (lf 1157536168196784198) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3959791659) (lf 9371783742546483036184) (lf 9224416953340374351892) (lf 3959791659)) (node (lf 7969930299079227113608) (lf 7822338316140471222316) (lf 9224444009022999085138) (lf 7969930299079227113608)) (node (lf 1056849) (lf 882782501436162060) (lf 1056849) (lf 1056849)) (node (lf 3522857) (lf 7305577260705321746440) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10671497359) (lf 3440993) (lf 7748299120674179547148) (lf 10671497359)) (node (lf 103366241058964) (lf 8043600157037493141532) (lf 7748398207562563272730) (lf 103366241058964)) (node (lf 14027432081) (lf 7896134304032744914996) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735759) (lf 10804936726) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107210760) (lf 6198808649475800924176) (lf 882783596853772302) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 7896017198347805163550) (lf 9224263839749136498724) (lf 12685107357)) (node (lf 999917878962176198) (lf 8043744288718243676218) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153058410315055288) (lf 882798996258062378) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1318945) (lf 6420178589958019465240) (lf 8781559984283183562766) (lf 1318945)) (node (lf 178125984563269) (lf 9371864816135868874792) (lf 1108000964973576242) (lf 178125984563269)) (node (lf 8389369933) (lf 88519813898248) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 1157555959674814538) (lf 3178765) (lf 3178765))) (node (node (lf 12684992683) (lf 9298113859841822457880) (lf 909817289648668694) (lf 12684992683)) (node (lf 51132458639373) (lf 8855419034664868462636) (lf 51132458639373) (lf 51132458639373)) (node (lf 1712289) (lf 725160913396727822) (lf 1712289) (lf 1712289)) (node (lf 3309875) (lf 7305604282303086018568) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 110511187435657) (lf 3547567) (lf 765686711228645384) (lf 110511187435657)) (node (lf 12819226767) (lf 8043492070646436053020) (lf 7785037846) (lf 12819226767)) (node (lf 52232104534031) (lf 9371846805035894243374) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905372803301) (lf 909805198712061966) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 7231889365801174908940) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 9371864809538799108124) (lf 8560181047596826542106) (lf 12416639157)) (node (lf 64327135158341) (lf 7822257256844736544822) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 88521021210650) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 7526983229984559317008) (lf 6272631653468280750094) (lf 14698127515)) (node (lf 96114251522628260181950494) (lf 8043681222930297585694) (lf 7453367404769078444074) (lf 96114251522628260181950494)) (node (lf 14564368585) (lf 9298122893429356281928) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663513274) (lf 111055640870945) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 125356406571173) (lf 7895981166252251250712) (lf 6272586620770541846548) (lf 125356406571173)) (node (lf 14362935495) (lf 7379508371979579588652) (lf 8560199086184591867974) (lf 14362935495)) (node (lf 8523604055) (lf 1157532865501102088) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 135247850012705) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1663131) (lf 3375437) (lf 909801899304763400) (lf 1663131)) (node (lf 11879702673) (lf 7895981168451274506268) (lf 1071967769371164694) (lf 11879702673)) (node (lf 131405532717199) (lf 6863008549512073887796) (lf 131405532717199) (lf 131405532717199)) (node (lf 909355) (lf 693635715132768276) (lf 909355) (lf 909355))) (node (node (lf 46732801187861) (lf 3244411) (lf 891789699818504204) (lf 46732801187861)) (node (lf 67623924949019) (lf 6420223629252828135454) (lf 9224443978236673507354) (lf 67623924949019)) (node (lf 119311307415701) (lf 7896134305132256542774) (lf 119311307415701) (lf 119311307415701)) (node (lf 1684415537923153974) (lf 1107974029354909722) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 86322065875085) (lf 7527091316375616405520) (lf 8781415869095107444750) (lf 86322065875085)) (node (lf 499761) (lf 9372080983420424912926) (lf 8781559999676346351658) (lf 499761)) (node (lf 104576584825608357357961242) (lf 9371900865823608832078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243728991) (lf 1044942872669356065) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 15637749925) (lf 7379517368183718068248) (lf 81371645493268) (lf 15637749925)) (node (lf 114912455614661) (lf 7527109346167288709164) (lf 9224317903835385970762) (lf 114912455614661)) (node (lf 778333) (lf 1157503178955145228) (lf 778333) (lf 778333)) (node (lf 3473695) (lf 7231763262812585050120) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13758734477) (lf 3359063) (lf 639588116256112652) (lf 13758734477)) (node (lf 33538661720085) (lf 7527082315773431414812) (lf 7305649328194964455450) (lf 33538661720085)) (node (lf 5436448841) (lf 7896107282434980642868) (lf 5436448841) (lf 5436448841)) (node (lf 131956697825452) (lf 81371645354004) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 47832447000599) (lf 5829855753602429288464) (lf 7231790287708884205582) (lf 47832447000599)) (node (lf 4094124085) (lf 9150359766565317345310) (lf 909817289648783396) (lf 4094124085)) (node (lf 65426780905495) (lf 7896107285733515526202) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371592886) (lf 1157540563961659428) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52228882915343) (lf 6641530511643681980440) (lf 882783600075374606) (lf 52228882915343)) (node (lf 2105533) (lf 8043618178033072422952) (lf 945863679390810162) (lf 2105533)) (node (lf 9224371956933029675162) (lf 9298140915524447191126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 1157552660871446598) (lf 1056889) (lf 1056889))) (node (node (lf 12550774955) (lf 8043681219631762702360) (lf 882790193923571734) (lf 12550774955)) (node (lf 50033081294923) (lf 9371864818334892130348) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 909815644810723340) (lf 1827033) (lf 1827033)) (node (lf 3326251) (lf 738665108095549448) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113810124972175) (lf 3539297) (lf 765688905285681164) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 7600896313666168111132) (lf 9076563780872066908186) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 8855392017465150701620) (lf 1728595) (lf 1728595)) (node (lf 139654084813006) (lf 108856349040662) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 828750302635262088) (lf 6862891436130552741904) (lf 1071934784021905422) (lf 828750302635262088)) (node (lf 16980091061) (lf 7527091324072197799966) (lf 9224281854147646013476) (lf 16980091061)) (node (lf 1108007568553951430) (lf 9298140900131284402234) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523849851) (lf 891806193365336106) (lf 8523849851) (lf 8523849851))) (node (node (lf 270353) (lf 7526983234382605828120) (lf 8560235084195285319694) (lf 270353)) (node (lf 125907840344261) (lf 9371900844932887904296) (lf 891820486144081988) (lf 125907840344261)) (node (lf 14832853197) (lf 141302814277665) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 1126010965704917025) (lf 3326221) (lf 3326221))) (node (node (lf 11879686285) (lf 9371909843336049639448) (lf 1125990074983677974) (lf 11879686285)) (node (lf 12249052440094493409292) (lf 9298276000423524368428) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1908965) (lf 725164211931660302) (lf 1908965) (lf 1908965)) (node (lf 3359031) (lf 9224065665972369047560) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 188431) (lf 3391803) (lf 8781388844198808289288) (lf 188431)) (node (lf 6936768500368374268044) (lf 6198817663272125448220) (lf 945849385739436054) (lf 6936768500368374268044)) (node (lf 14832738507) (lf 7822230230848925761582) (lf 14832738507) (lf 14832738507)) (node (lf 15369543845) (lf 765700456868823054) (lf 15369543845) (lf 15369543845))) (node (node (lf 113811198828687) (lf 3506539) (lf 945832893064855564) (lf 113811198828687)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1044919782925025306) (lf 1515577)) (node (lf 185823505596499) (lf 9298122882434240004148) (lf 185823505596499) (lf 185823505596499)) (node (lf 1974385) (lf 141300800765974) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 7895909104260166680592) (lf 6272586617472006963214) (lf 32437673631771)) (node (lf 1564735) (lf 7379535385880762466334) (lf 9076843009546522525732) (lf 1564735)) (node (lf 5973401625) (lf 9372062984415078187066) (lf 5973401625) (lf 5973401625)) (node (lf 8523833403) (lf 1157540564364312618) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 8855148807692109463576) (lf 8781695092272004923406) (lf 1351717)) (node (lf 125358554284229) (lf 9298140890235679752232) (lf 909834884653596740) (lf 125358554284229)) (node (lf 14832803997) (lf 1157502079175065608) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 1157560358258262098) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438246537) (lf 3293509) (lf 7453367386077380771848) (lf 109962438246537)) (node (lf 3288719401) (lf 6420223628153316507676) (lf 1071964470836232214) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 9150539919346505515054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 1157552657113350158) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059465) (lf 3309943) (lf 765688910251900940) (lf 114908697059465)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 8560199061995336056858) (lf 12416622745)) (node (lf 51132995510293) (lf 7527172402059630149686) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329169461) (lf 891797397272313882) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 9297870661063897497616) (lf 7748371179367729233934) (lf 1286173)) (node (lf 12819292335) (lf 8043735266125826129950) (lf 9076680883258471776298) (lf 12819292335)) (node (lf 16711884953) (lf 9372062992111659581512) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084829) (lf 141303216980018) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1491118) (lf 7895990173451506008088) (lf 7748371182666264117268) (lf 1491118)) (node (lf 57729259987013) (lf 8043591158634331406380) (lf 8560235114981610897478) (lf 57729259987013)) (node (lf 105785658223678075989245982) (lf 1157540562082611208) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 6272523563778688778248) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42333143965709) (lf 3359055) (lf 8781695088973470040072) (lf 42333143965709)) (node (lf 11879653521) (lf 6641611578635998052380) (lf 115456506216470) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 9297978767246163886132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517093) (lf 141297176690708) (lf 16980517093) (lf 16980517093))) (node (node (lf 117108525703317) (lf 3473789) (lf 9076707888363561631756) (lf 117108525703317)) (node (lf 138001394393243) (lf 7895963155152276619294) (lf 7231889378995314442276) (lf 138001394393243)) (node (lf 990909030104334484) (lf 9298113876334496874550) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538359) (lf 1157518573728776228) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 121508719730837) (lf 9297996761853464100880) (lf 891790796242960398) (lf 121508719730837)) (node (lf 401441) (lf 7527055300772736909352) (lf 945849388021465130) (lf 401441)) (node (lf 138003542139083) (lf 9372062995410194464846) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711701987074490430) (lf 141300398456900) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15637749897) (lf 8043600154838469885976) (lf 9076680871163843870740) (lf 15637749897)) (node (lf 128107668906183) (lf 9371783753541599313964) (lf 1071967769774112842) (lf 128107668906183)) (node (lf 761945) (lf 141296639590412) (lf 761945) (lf 761945)) (node (lf 3260709) (lf 8781289765007005958152) (lf 3260709) (lf 3260709)))) (node (node (node (lf 918828892453732493) (lf 3490139) (lf 8559928838321111941132) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 9150395794262824747036) (lf 738675009069023258) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 7822338320538517733428) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 1125988427461771284) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777044239291973655) (lf 6862873421732043227152) (lf 666610817961197582) (lf 10256777044239291973655)) (node (lf 4094074909) (lf 9297942726354516951070) (lf 7748515306650433257508) (lf 4094074909)) (node (lf 135804250415315) (lf 7896125300132025040954) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077753) (lf 90167738400801) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572614550798350) (lf 7822122132363240767512) (lf 8560181040999756775438) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 8043681228427855724584) (lf 1126008766681628722) (lf 2105521)) (node (lf 6241869909) (lf 9372026973210245202010) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 1157560357452955718) (lf 2105585) (lf 2105585))) (node (node (lf 24741897609229) (lf 9298077831044803428376) (lf 84670180179990) (lf 24741897609229)) (node (lf 13893214411) (lf 8043735273822407524396) (lf 13893214411) (lf 13893214411)) (node (lf 1810641) (lf 1157555955514064908) (lf 1810641) (lf 1810641)) (node (lf 3359023) (lf 909801896485765128) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1677860873) (lf 3350935) (lf 765686706799460360) (lf 1677860873)) (node (lf 11142328850567594852366) (lf 6715326497336932417564) (lf 1107978974740693014) (lf 11142328850567594852366)) (node (lf 14832738501) (lf 9371756733043346669614) (lf 14832738501) (lf 14832738501)) (node (lf 62129453998121) (lf 882794047180668942) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 3441009) (lf 1125976880844029964) (lf 26939175854093)) (node (lf 8120639543) (lf 8043681221830785957916) (lf 1125984577425653786) (lf 8120639543)) (node (lf 133605361377491) (lf 9371927873127721943092) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161131920359472) (lf 17247928342) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1270064574955225115) (lf 9371648630159615164432) (lf 7453178238191565750286) (lf 1270064574955225115)) (node (lf 8523341883) (lf 7896044219945569435678) (lf 945849385739501610) (lf 8523341883)) (node (lf 8120901705) (lf 8855365006862502707272) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140443) (lf 1157555957527330858) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 160532187676709) (lf 7895963151853741735960) (lf 9076870019049658892302) (lf 160532187676709)) (node (lf 5302198343) (lf 6641611587432091074604) (lf 9076743947946906239044) (lf 5302198343)) (node (lf 9298154428528259072156) (lf 88519813021704) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293461) (lf 127551134302241) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1269901) (lf 3424585) (lf 8781541966586139164680) (lf 1269901)) (node (lf 3288702993) (lf 6641602571436743295004) (lf 945864778902454294) (lf 3288702993)) (node (lf 114912858300615) (lf 9150566940944269787182) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621449416) (lf 141296774578190) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 7453367388276404027404) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 8855419025868775440412) (lf 9224281848650087874586) (lf 16711622809)) (node (lf 102762974726248130400632852) (lf 9298059833138968330294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675407238955171892) (lf 945844442769276954) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 33537051025421) (lf 7895981161854204739600) (lf 9224110705267177717774) (lf 33537051025421)) (node (lf 17114325167) (lf 8043744273325080887326) (lf 8560181056392919564330) (lf 17114325167)) (node (lf 52232909840411) (lf 9150539935839179931724) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980599005) (lf 141304022384690) (lf 16980599005) (lf 16980599005))) (node (node (lf 57727112224777) (lf 7379508360984463310872) (lf 7453250299084138692628) (lf 57727112224777)) (node (lf 57729796874309) (lf 9371756731943835041836) (lf 8781695123058330501190) (lf 57729796874309)) (node (lf 14967070879) (lf 88519813791752) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 630578722407284744) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1207006483456327693) (lf 3195219) (lf 1125974681821544456) (lf 1207006483456327693)) (node (lf 168228903354419) (lf 7895990175650529263644) (lf 1126027458379579414) (lf 168228903354419)) (node (lf 8781650092566125265038) (lf 7600896326860307644468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517037) (lf 909808493555621908) (lf 16980517037) (lf 16980517037))) (node (node (lf 116558702772373) (lf 3383707) (lf 945832895347048460) (lf 116558702772373)) (node (lf 855787295844155546) (lf 6641602572536254922782) (lf 8560054952304818077732) (lf 855787295844155546)) (node (lf 65426915254295) (lf 9298122883533751631926) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421719) (lf 1157532867380150308) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939732) (lf 9150503874056812068880) (lf 78073110609934) (lf 8117414157133615939732)) (node (lf 1564857) (lf 9150395800859894513704) (lf 1071950177588068394) (lf 1564857)) (node (lf 122610245066907) (lf 9298122900026426048596) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388927) (lf 909835981346619425) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400875) (lf 7822257240352062128152) (lf 891794097865015316) (lf 1400875)) (node (lf 114912455598217) (lf 8855337969871575646252) (lf 1126010965705261130) (lf 114912455598217)) (node (lf 729169) (lf 1157515273583230988) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 6272559592575707807752) (lf 3424553) (lf 3424553)))) (node (node (node (lf 25840603766799) (lf 3318163) (lf 9224011624975863758860) (lf 25840603766799)) (node (lf 103366442524836) (lf 7527091322972686172188) (lf 7231889373497756303386) (lf 103366442524836)) (node (lf 14027448465) (lf 9298077846437966217268) (lf 14027448465) (lf 14027448465)) (node (lf 8523735119) (lf 93461307203606) (lf 8523735119) (lf 8523735119))) (node (node (lf 84626873552489231146975240) (lf 8043465042451602014224) (lf 738668406630432782) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 7527082316872943042590) (lf 7453376408669798318116) (lf 8389107741)) (node (lf 135804116164807) (lf 7896161328929044070458) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 1157562554194542628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999903581619609754) (lf 9371648634557661675544) (lf 9224263827654508593166) (lf 999903581619609754)) (node (lf 46734412161093) (lf 7822338313941447966760) (lf 111058459639858) (lf 46734412161093)) (node (lf 6241820749) (lf 9372063014101892137072) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1044946175029739594) (lf 3482023) (lf 3482023))) (node (node (lf 103915460059301) (lf 9298086838244058185752) (lf 90163309215766) (lf 103915460059301)) (node (lf 1679437) (lf 8043744281021662281772) (lf 1679437) (lf 1679437)) (node (lf 2105561) (lf 1125976880844120076) (lf 2105561) (lf 2105561)) (node (lf 3195187) (lf 1125974681820774408) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 40134926016521) (lf 3473729) (lf 7748398197666958622728) (lf 40134926016521)) (node (lf 11745452175) (lf 7600770212876601507868) (lf 111055640870934) (lf 11745452175)) (node (lf 1695823) (lf 7600959373956556062766) (lf 1695823) (lf 1695823)) (node (lf 1621357445551554600) (lf 1157533965415399438) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 44531361882121) (lf 3539313) (lf 7305649320498383061004) (lf 44531361882121)) (node (lf 3825541145) (lf 8043699236229295472668) (lf 882790197145141274) (lf 3825541145)) (node (lf 133055538430163) (lf 9372080995515052818484) (lf 133055538430163) (lf 133055538430163)) (node (lf 9445818464106941382832) (lf 738675003700289562) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008792731) (lf 6641539514444890226704) (lf 693632415725469710) (lf 102815008792731)) (node (lf 4228243487) (lf 9297996769550045495326) (lf 1107978974740758570) (lf 4228243487)) (node (lf 14564384969) (lf 9371900862525073948744) (lf 14564384969) (lf 14564384969)) (node (lf 140204578857179) (lf 1125993376136511530) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1026919682631073957) (lf 7379472332187444281368) (lf 9224480000436622770190) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 9371729710346070769708) (lf 9076870048736472842308) (lf 118211393167559)) (node (lf 8523604059) (lf 1157515273314795528) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 141303217029230) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1400975) (lf 3162443) (lf 7748542312855034740744) (lf 1400975)) (node (lf 7583703057) (lf 7527046286976412385308) (lf 1126008766681628694) (lf 7583703057)) (node (lf 131405532717255) (lf 9298276001523035996206) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621220008) (lf 1157562552718147598) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 29139004497941) (lf 3539321) (lf 7453376395475658784780) (lf 29139004497941)) (node (lf 67624193450011) (lf 9372026939125384740892) (lf 9224416956638909235226) (lf 67624193450011)) (node (lf 121510330785989) (lf 7896125297933001785398) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440148023) (lf 1071945232335880218) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280084) (lf 7822230214356251344912) (lf 7453250295785603809294) (lf 85837127663781805736280084)) (node (lf 516145) (lf 9298140884738121613342) (lf 9224263843047671382058) (lf 516145)) (node (lf 67626072694811) (lf 9372062994310682837068) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606779068) (lf 945863679390810145) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11879653541) (lf 9297969744653746339864) (lf 891794094777843732) (lf 11879653541)) (node (lf 99135164195684672269221896) (lf 8043600165833586163756) (lf 8781596046065551425610) (lf 99135164195684672269221896)) (node (lf 17114587343) (lf 1157562552315494408) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 6051171642093026263048) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758505101) (lf 3342675) (lf 5682236762817187397644) (lf 13758505101)) (node (lf 29140480991253) (lf 9371729701549977747484) (lf 137447141703702) (lf 29140480991253)) (node (lf 5436465225) (lf 9297996781644673400884) (lf 5436465225) (lf 5436465225)) (node (lf 16980222125) (lf 1044916484390002708) (lf 16980222125) (lf 16980222125))) (node (node (lf 2080579607) (lf 3506559) (lf 666610811652964366) (lf 2080579607)) (node (lf 1126003273486385306) (lf 7600833264370896437278) (lf 9224137738959569895460) (lf 1126003273486385306)) (node (lf 65426781003799) (lf 9372026953419035902006) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371822294) (lf 909817295487451172) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 34636696870935) (lf 9372080975723843518480) (lf 7748515294555805351950) (lf 34636696870935)) (node (lf 1548473) (lf 7896026211044618059816) (lf 1125993373519216682) (lf 1548473)) (node (lf 138003407790235) (lf 9372026969911710318676) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 945864778902454305) (lf 2105473) (lf 2105473))) (node (node (lf 1342104577880981547) (lf 7527172385566955733016) (lf 738675003700232214) (lf 1342104577880981547)) (node (lf 8560262142083443769480) (lf 7896125292435443646508) (lf 9224480053213180903534) (lf 8560262142083443769480)) (node (lf 663585) (lf 1157532865769537548) (lf 663585) (lf 663585)) (node (lf 3195179) (lf 7453151213295266594824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11745239183) (lf 3473761) (lf 666609718449569804) (lf 11745239183)) (node (lf 846777897163456660) (lf 9371765730346996776988) (lf 8560054946807259938842) (lf 846777897163456660)) (node (lf 16174948553) (lf 9150512901047276126260) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 107756703195158) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107194376) (lf 6346382602065745772560) (lf 891790796242731022) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 8043591150937750011934) (lf 7748542328248197529636) (lf 16980091067)) (node (lf 1108007568621101266) (lf 9371909862027747311674) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302006923448) (lf 1157532867782803498) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270367) (lf 6641539518842936737816) (lf 909805197839646734) (lf 270367)) (node (lf 178126521434181) (lf 7896161319033439420456) (lf 130849669234738) (lf 178126521434181)) (node (lf 6241755165) (lf 88520082333708) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 111061479882826) (lf 3195149) (lf 3195149))) (node (node (lf 11611234445) (lf 9371900836136794882072) (lf 945846087204503574) (lf 11611234445)) (node (lf 12249052440094493458500) (lf 9371927868729675431980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9445732885817342951584) (lf 1157506477624295438) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326259) (lf 7453178234893030866952) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 110512261177481) (lf 3178821) (lf 9076563770976462258184) (lf 110512261177481)) (node (lf 16040583343) (lf 8855148809891132719132) (lf 137447141163030) (lf 16040583343)) (node (lf 61028197556239) (lf 7822338317239982850094) (lf 61028197556239) (lf 61028197556239)) (node (lf 132506789388457) (lf 1157536164438687758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 82209907429036952849072136) (lf 3342709) (lf 7305676342096147333132) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 7822347314543632957468) (lf 8781541976481743814682) (lf 12416639145)) (node (lf 46734814781461) (lf 7896044233139708969014) (lf 46734814781461) (lf 46734814781461)) (node (lf 137455464243410) (lf 141297579343898) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 12550660251) (lf 7822131135164449013776) (lf 738668407570071566) (lf 12550660251)) (node (lf 12819325111) (lf 7822338308443889827870) (lf 7748515309948968140842) (lf 12819325111)) (node (lf 16711885013) (lf 9298140907827865796680) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663316666) (lf 141300800766002) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12282355881) (lf 6641611576436974796824) (lf 7453178241490100633620) (lf 12282355881)) (node (lf 14362984647) (lf 7527082324569524437036) (lf 8781560015069509140550) (lf 14362984647)) (node (lf 6376054815) (lf 891801246032773128) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 137447141703713) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1663147) (lf 3391821) (lf 9076707886164538376200) (lf 1663147)) (node (lf 16174686383) (lf 8043555121041219354652) (lf 111058459639830) (lf 16174686383)) (node (lf 131406606491847) (lf 7379517383576880857140) (lf 131406606491847) (lf 131406606491847)) (node (lf 1007691) (lf 738671705165406228) (lf 1007691) (lf 1007691))) (node (node (lf 1243039678521868309) (lf 3375485) (lf 7748542315054057996300) (lf 1243039678521868309)) (node (lf 67623924883483) (lf 6862945487022662680606) (lf 1107970178648277018) (lf 67623924883483)) (node (lf 121510330671253) (lf 9150512902146787754038) (lf 121510330671253) (lf 121510330671253)) (node (lf 1684412239320891446) (lf 1157560354500165658) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 103914386186389) (lf 7896026197850478526480) (lf 765690009763528718) (lf 103914386186389)) (node (lf 499745) (lf 6641602578033813061672) (lf 909820591002435626) (lf 499745)) (node (lf 104576584825608357357895706) (lf 9150548944137946316878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243663455) (lf 1157552660737228868) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11879653513) (lf 7527091320773662916632) (lf 7748515297854340235284) (lf 11879653513)) (node (lf 119310502125765) (lf 7896044227642150830124) (lf 8781695125257353756746) (lf 119310502125765)) (node (lf 778329) (lf 725160913262510092) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 7305550239107557474312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95118293082253) (lf 3424599) (lf 7231763265011608305676) (lf 95118293082253)) (node (lf 64325524299813) (lf 7600869292068403839004) (lf 7453223280784909303834) (lf 64325524299813)) (node (lf 7583965261) (lf 8855337974269622157364) (lf 7583965261) (lf 7583965261)) (node (lf 138554572898476) (lf 88520619098132) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 3691241495) (lf 6198790635077291409424) (lf 7305577264003856629774) (lf 3691241495)) (node (lf 4094124077) (lf 6641611579735509680158) (lf 945846087204618276) (lf 4094124077)) (node (lf 103367511432038939215151174) (lf 8043681238323460374586) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050111280234678) (lf 1044925280483049505) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 52231030431771) (lf 6862891440528599253016) (lf 9076680867865308987406) (lf 52231030431771)) (node (lf 1515697) (lf 9297996775047603634216) (lf 1071964470836232242) (lf 1515697)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 1071965570347876385) (lf 1056881) (lf 1056881))) (node (node (lf 12550791339) (lf 9298059816646293913624) (lf 891797393312530454) (lf 12550791339)) (node (lf 5302231115) (lf 8043708252224643252268) (lf 5302231115) (lf 5302231115)) (node (lf 1827025) (lf 945844441829752844) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 765686706262425608) (lf 3391789) (lf 3391789)))) (node (node (node (lf 113811198713999) (lf 3211625) (lf 76969169567756) (lf 113811198713999)) (node (lf 11437512784544570728470) (lf 7822257242551085383708) (lf 9224137733462011756570) (lf 11437512784544570728470)) (node (lf 50033618231379) (lf 9150539922645040398388) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654084812974) (lf 108862456250390) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 972878685320454292) (lf 7379400270195359711248) (lf 78073110380558) (lf 972878685320454292)) (node (lf 12684992669) (lf 7822239229252087496734) (lf 8560235096289913225252) (lf 12684992669)) (node (lf 1777753) (lf 9371927876426256826426) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 1157533967294447658) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319071) (lf 7600770210677578252312) (lf 8781596013080202592270) (lf 1319071)) (node (lf 125908377215173) (lf 8043744278822639026216) (lf 9224263857341322543172) (lf 125908377215173)) (node (lf 16980353243) (lf 17247928353) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 1157562556744679498) (lf 3375377) (lf 3375377))) (node (node (lf 103915460010125) (lf 9298140881439586730008) (lf 93461844148246) (lf 103915460010125)) (node (lf 114912724082885) (lf 9372080991117006307372) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241477) (lf 1157509776159227918) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 6272631650169745866760) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p35108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32943b0876519b2335c66d87570bd20da41ae8b0516b20a6411a848b016a5204a4386ed115a22bc3b5876d1182223c34785c908ce1cb44a082ef00c65232a43c48b016a1d843b28cd90bde0da41b1851301fe272aa40c48b016a1d8c3b0876519b2336c1b1835d0d4609c4624448b8ec21d9466c8b0516b20a6423e87670ec6196432d8ca519b61d5c2f7836906c6521c66494812926122c37686a318925254a4b94911282004c4e580c9020552462f9836906ce5242a4bc7670eca18c46d454958ec21d9c66b82350eca336414c8ca50eae00340da87cf0fa21db43b7888f0f361a3c2eb846308ce03dc6588941003a272a245c7570ec61d8466d876519b2329423e8b0516b20a64a438cc90a0a334424585faa9271d843b38cd7046a1d9466c82990ec6196432d8ca50eae17cc1b48367115e22cc3b6876f111e1f4434781b508ce00344a0949180c602caa43c6a10a1615c437684af10b222b2a40cb050ece1d8c32c83ef0cb6078c65287610eca336466d8cc928fa396c25d8f931e7e1a8c794cf2906f151f63b287670c6151ee1b88f2990521f2c0c74d7f8f92209e4378826960b1d9c3b1865b0ec21d9466c8cdb06c60d741aa85fb0d3a50bc62486a3160a5214a434ca59afe1d843b38cd70eca33643068b590c121d8c66d836706c6520432d942f18921a8c79481cd27ee17ec0d3947b0d3a3292794c7610eca33643b18cdb0ece335c3068b5906c6520432d942f18921a8c794860b196200840dd947c994b5214652547d8ec21d9466c876319b631243518ee904ae39840668059160a51f2a40c7610ece335c3b28cd90c1632c43068b590c121d8c66d85f30bde17a41b4836306ba180c30283d904de003400f8021189225044e586a3052a05f411b84670a263ca477482571cc203dc3cc80cd0eda52043c1815100860282a45c8b1118935fe3b0876719ae1d9466c860b196218345ac86090ec6336c3ab85f30bde17a41b1835d2916180c30284c107b209bc664800d00423124350850b0ae2272c17482951afe1cb405d88cb01ee523e3b9879ea9171d843b38cd70eca33643058cb10c1a2d643b18cdb0eae17a41b4836306ba196c32c942f18921a8c174948b06da10441bd8cc90a1615c439688c50eda216c25880b5017a52360a98a76a9171d843b28cd90ec6336c62486a31f0a1d9c66b860b196218345ac86090be617bc2f484c11e8e0f64664849f004203447304e659cca1b8c72d548986ba0d8c138548785a23292a42cfa11e260aec7944ebb8d4609bc6244b0580763aec3b085e106d20d54747816f160a055401b8e2ea8fb3c4c6f5876106ce0d74a3e8ee8a90704dc3d9877111921cb2a40c7630ec2336c08d811d194a3354a3fc7050e3e3e82a3ec20703ce2ee2a3dc7670ec60d741aa85f90d3a502416854798ece1d8c32c54778ec216dc2fb54758b0204740a854738c521be2a38c56d0b26512a521d47105c60b7c521547194660bb454443118a0a1d7414783110d6e51be1a586eb289a2052a31c47128c5512ea25813aa8ab17843b09454a8db0d542f08170a8d31d642b387090bb251a43a1546b8bb2505ca34d43710e151860c0858128c1233646688cf117d519e0c082f5063e0daaa32c6010335518e1bd83d4a8c316ac2fb4dd79ba6375c1b5545f8d320a12a2ec37b0b061052a2dc3e508915166409834aa87350e41a5545783220732a2ac67f089d514ea1b87aaa8a31414a25544f8ee621f2a26c76d115d512e2ec87ad118621caa22c56728895126a1481348fbf230c3ef54458b265112131c30904c5511e0c0858b00ca0542a22c50108fe1764256887310b3230c42c48798ee221e42ec544385da50faa20c5dd089150fe2ba81eb07fa1f8c421c87b108550f614486b928770d2ca0b9439902250de46788cc8f2722ec3c9426385ba0a24126834b04c61fe44618812a86b044c42887a391461e8a766cecf1d9a0daa6e7c5ff070d18b631686f89b9b090417c81911b9e37341b554338306507c2f7836a8ff722c43fd54318d3217eaa17c19105f209baa16c5fd0bf503f60c180fc82d705fc0b5542b86f60f62a14c7b306961dc440c54279de63bc41b554258e9a19faa11c31f059d391613481b90335390e7218e4506d550860c185250201507e0c18100a82b0bbca0a47478eb216743a3541d8e921b7a402c8cf10090fe61ee83f8a837210444987b0a8331d642d08746a82f1d643a354158eb615e41a5813b1026504e46187aca8231d7c346940f869622444498816917b228c45e540d919e2172423c8cf108d357e2f9836906ce018c05747dd8ece1d946af47698ed21f726afc60f0c22357aa05c7670ec219f241cc8a3107150260ec865a8f971da43e5540787de0de2a02c6030bf5500e3b3876327e5500624e848527ff0de49fec81f10994fde3b3876327ed1e86094811101861e843c5c8b90f154fee35186a127f309449f7848490ab21bc42a48539112214a9fbc1f30cb54fd61e0862ea7e7101432c53f1890e094c9f7c85510de1fd29f6c12901854fae12c93e9a7ca4f9e0c787ed0f8722e43e153e584b209423bac8b90ee91fce44487f2a7c718ec31e8f049a8f1adc6a3483b90de20ea40fc8b9103d4f863b2876109de1b5a9efc2b904a520ae45d882aa7bb13d436b53db8ece1d8410c867ea7b3118c11a860f0d19) (ReplayFast.packedGroup 6 0x530459d878114061d8c6b887651ade22bc0658d570ae21a84a71881529dd032e3b187610ece35c45fd82ed016a1e04501817b0086032c55b8ee900ae15e409d837b12aa1eb4691822f1186537a457c7610ece2fec3b18d710eca35bc2f985ef0bd20d8c1aa83d9115e348c3508d9d1aae0e741cd84c129ea13bc14248158ec61d843b38d7105da530459d87651ade1e04501829b0a2605ec3ab836306aa2052457c7630ec21d9c6b88bfb05da530459d87651ade1e04501829b0a2605ec3ab85f30bde0d8c1aa83d91a4636741cd94f5102b067c61a8317044a0d2c40a876d115e1ba4a7cc6b1050953d63b187610ece35c417694c116761d946b7878114060a6c289817b0eae0ed40d380d9062653d44aa822f002a53de1a580f5102a1e664588798a9eb17cc1b4836700fe02c2a79c815069553061b4802d298153c61698d02a9df03641da54ed8bfe18baa75c7670ec219faa2ac7670ec217cca2a8682a9d305ec07b80a129cf1e644588782a9cb355c0658c92a9c702d43b087650ece35bc3c08a030536144c0bd80430ec635c474780f30d421a8c3cb8d5719261dac06587ad29662adaa70c6010c5d3afe3b187610ece35c43b28d6f0d421a8c6ab80c91925200e3b988028ffb233c3fe478186ce0d8c1ae835528660da41b185ef01fe02d43b187610ece17841aa802d02e62cec3c08ab71027016c02c865e8f0305dc017803100861d8c3b087671ae21d946b7875706ba15e417794b30f5a1dac409878117f63afc5c58299045a0d2c189830d076a508c6814ebf8ec21d9c010801b1a46255411794de8f031d8c3b087671ae215e40bb804329661ecc3b888c90f5a1dac416878105de00cc017802d001a1d946b787570be6178402a805d12aa064c23080a1013608a41198071186a2e2c6a280210892067c691838b0a1e0ee4a3c944b0e5a17e40ae86e31b423afaa6fc7670ec211940bc87810bde0d8c050800d002a507c501546d8ece1d842f985e906d20d9c1ae841507d200e401e83e71ace02bc0a8946d1a8a255455b8b3b00e204246ff54dd90f61e72a6dc22b0d1d52e630794b8a9b3112422387670ec2088433f54d79a16081aa59c2ef0275525635194949b3b52cc6ce8f31075a3cfaa5ed4ad034d52ee3b387612976182ca5e54bb8ece1d84a5d8d22a8af0d9c1b194569e5318347944cd98ece1d9466c54d58bb2534e3cc88b110e953462fe94aea99f1dbc3c247b7919e1edaa45d48b10b5533631f8f78a99703dca4d813aa9931fbc450c8bb1141531e24194c5a7de093aa61c44d073d5306017946ca96736741d994b2a97f09ec7434d7f9afe0ddaa5ec611171552ee3068b6aa973005c6d454b78ec61d843b28d730ece35c42f985ef07b234a430580151b5152d63b287630ec235cc35b8d62a9670ea47ae54b18ece1d9431b87611ade280c5c58d230c2200646d454af8ece1d942f985ef07aa18baa56c36306aa0a12a55c3d1070952a61bc94a79afe0632a52c7670eca071c318547b8ee61e22794c0131b513bb60aa8e269dd317cc1b4836700ce00b40584d378a2603da69ac5f306d20d9c00f80b29a1718043b38765037a18c20c9d4a504aa1d8c3b3865f03c61d843b28d371a7234d42f985ef0bd23ba43508d33032651e42fc85fd0c06130479486e30c16342c1e993e11e9651ec7764f299dc23ca479f41938ec652943b3865f03261962774d4a50ec61d9c32f87610eca34dc69a8ee90322064c5ba860d0c623e4aa52c7630ece1d843b28d371a7234d463886a31dd2528e30286589dd31d8c3b3865f03c63ba4a3c85fd0c063e4c7a3860b0c1a52861ba949f9afe062aa4ec36306ba09baa4dc7ad11861e5aa49c7630ece524aa4bc76f1121524e2fe8658a9231d9c3b28f931dd2072c31b4da18eca1d8436c4d9d9b4236741d38da8a91b224c4184ebb8406196a66cc5fd0c5d335e41788b1111d32961b68b59816a13224a0c7730fa9122e0c88276876b1d843b28cd90ec6336c1b1835d194a0ed430285fd1d763e4a1dac7610eca33643b387630bde17a432c848b076a142c2878cc919620dec26043b589161d9c3b18659194a1d843b28cd919b61d5c2f785e90bc2523405a89410d421a8c6648c4909820324065836d080a0dec4e58a77196205ec2bc82ef076a1dac3d688c1026e1cac082855b19aa14dc29c8f6c876b1d843b38cd708c61d9466c829b02f61d5c2f785e10f2e20b445680f3076a1bac26e86b109ee33424a0d48d016a32943b0876519b21d9c66b876319b61d5c2f9836906ce524453b81790af20bbca43872d06820a6414d88c111922d644e5876b0ee222343d9868f0276118c23380431962250401080b2a923523405a87670ec6196432d8ca50ec21d9466c8cd70eae524c37688ad115e22d43b5876d0ee22304447879d292e272c0bd80f7001a52444a09499846e119c34754978ec61d8466d8757018e03146648c490ae25256174872ca9270a6c14a89cb018a3122a46c48b0ece1d8c32c865b0ec217a41b4835d291a524c53b806502a5524e65287610eca33643b38cd70ec6336c3ab85ef06d20d8c2bc82ef0e5a521c460834105320a6c3b58b5913962234081868f0042118c658548d8ec21d9466c876319b617bc2f486a109863322a43c2ef0af21bb43969481915a2c1646188c089171d9c3b186590cb6)) (q (ReplayFast.packedGroup 6 0xd541ae836307e650cc501829b0a2617cc1b480cb0166255416a87631ae20bbc2bc876d0d421a8c6ab8c930dd2517469194b1002a361c3b58045016a122c5fd476d8be6032c16a87610eca1d9c6b7836706aa0d741b1878107e650cc501829b0a260da40598955024e1d8c6b887571b62521c6f580eb002a004c30480451cc2348c5c58bfb28ba515c06a44af850a06921f9c7630ec21d9c6b8857905de00342578d570dd20fcc50187651ade144c14d876b016e204c649476b82f21dc21f9c6e90ec61d843b38d7105de15e40bc87570bde0da41f946e985aa032c3b387610be617bc2f485e106d20d8c1aa810502de2cec0848d670ab61ba450180ff1d7e12ec6f58f471ef210541f88192895f0b543b187610ece35c417785790eca35bc3ab85ef0bd217841b4836306aa1a8428588c1020a05bc59d81091ace157c2ad86fb08fa1ca4462876d10b612bc05a80b90ed523063b087650ece35bc3b18d710d420bbc2bc81790eae17bc1b483630f5a280c07f80b529051eb62858179053602e43b8c0f7293604da16ac03d05a91dae07f8a0285ab1e043b387630ec217841b4836306aa05bc59d82d51ace04243b58a0301b20ed43b88ec328be1c6a3b8c7630ec21d9c6b8835d06aa1bec38294f08ed71d843b383550bc20da40b78b3b02121d8c6b882ef0af205e43ab85ef07e70d8c3b542d58ec61d843b38d7105de15e40bc87570bde0da41b182d507e6280c3b5c0ff016a3afca4143f385aa1d843b383550bc21e041b4816f16761d8c6b887651ade17bc2f480db01b235841da83f30ed6355c244855d09ee1b4c38e476b8536144c177857902f21d5c1b183550d4202e409b87ad0ed60a121f9c7810ec21d9c1aa85e106d205bc59d80d901b61d946b7851305aa14a43b18d7105de15e40bc82b10dd2355c35080b9026e1ebc74f876d27e2216c25742d58ec21d9c1aa85e10f020da40b78b3b06ba05640838d030ee2355c1f98a0301720b521f9c7670ec21dc46ab83550bc21e041b4816f1676041c68181590bde0d8c1ae80ff016a0b561f9803f0df60b523b8c7610ece0da42f783630dd2280c07f87610ece0d542f0878106d205bc59d86e91406055475f80391c5d1ba63b0876706aa17843c0836902de2cec3b18d710eca35bc3ab85ef0bd2144c14d80db01b235841da848909ee157435886d30df617ec37486a30982324c303949c8dd30bbc2bc872929021ba23b5c76b0d6222b437443f38ec61d843b38d7105de15e40bc80cb0eca35bc3ab85f306d20d9c350850b0e52230446288c90ed61db43b8879710e6216c3d985d9096252cc1f9819307ca351422d845712aa348c0598d35003a00345c58a03053203da732c4890985371e1ae8367040e1fe63b387630cbd1e063b187610ece35c42bc87810ed61fe43ab87651ade2304a4a949d19251fe63b187670c0a19643b387610ec635c43b28d6f05de1e043b588c10af21d5c39686a11aae1fe4065837b28d91fe63c0876b11821d8c3b087671ae20bbc2bc87651ade1d5c3fc8dc71aad30d630383868ff31d843b387f9186a324c05b8a0306d20d8c05a85ef01fd30d63fc8813816a52223fcc813030e1e043b587f90ec61d843b38d7105de1d946b78c35192606ec3b38765005252ec31b80c91cb530d6351829504cd204e3c0876b0f5a1d8c3b087671ae215e40bc80cb0eca35bc2f9836906ce02cc4aa8e651aae50fc3518c93186a52cc0228bfb0322204c69194b101923ba2409c0cb0ec21d9c2f9836706d202cc4aa87631ae215e40bc87810ed61eb461a94b3008e064c7328d570bde204ca154c358ece1d847328d570be60d9c1b480cb0166255441f87ad0ec635c42bc85ef0bd202d461a84c906da0dec0c9804708c20ff2a1fc7670ec21e043b588c10ec635c417785790eae1cb261ac7610ece0da41b185ef016a040c50180b7192617cc1b380cb0166255469194b1186a06440228bfa9dd31d843b385f306ce0da406580b312aa17bc1b181031b1a00545014e658ec21d9c46087631ae20bbc2bc87651ade1d5c6e3c6a10e5930d63b087670be60d9c1b480cb016625543b18d7105de15e40bc85ef06c604ec6c380b5002a040c50148138c021d843b385f306ce0da406580b312aa1e043b588c10ec635c42bc87651ade1d5c3188dc7008a2fec0c8949519251e063b187610ece35c4177817901961d946b785f30bde17a41b483670f2e1e0464988131406144c14d80f501e6003405a80b90166355c4aa8013002a2e2c6918c35030e06445fd8045099208bc1b6837b03261184a1f4c3586c60d7413b48138bde0da41b180ff1d7e3a3a3c0c7630ec21d9c6b88765102635ba065c7810ec61d843b38d710eca35bc0658c9310271a8c74747818ec61d843b38d710eca35bc0658c930d46530459d878114060a6c28980430eae0d8c1aa80d9076a0a1435886e9115a1dac3d6881510262ada40ac17b0af202dca5948138ec61d9c409476f9cca3982065c36306ba032c685826e8197032c1b1835d0ede09bc303820303311f463cd88930fa11dbe06588150be617bc1ec800d0edd22be0bd94ca8edf1d843b380cb17161d946b7878114060a6c289817b06c60d74138826f016a061c07b879b04061dbc5fd87d1045a06c240ac781005252c2065c7610ece0d8ca178bfb06ba09bc0dd8d0b2912) (ReplayFast.packedGroup 6 0x17841aa83c3079613246ad850b0ede1fe47178f931e8e18342538b8d0bb20084502829b1a6a03d23fcc7630ec21d946b985ef0bd213246ad836306ba340a3b7ce611c9a1dbc24e8ab71ca918de09987630ec21d946b985ef0bd20d8c1ae87f900862ad469486371cc22fec1e084c91ab6340e3528271192d2fee73087630ec21d946b985ef0bd20d8c1ae876f04e2325c3528d5b09862ade34d93e08c6f1d8c3b08043156a34a41b483630bde040c502808b02661d946b980cb0bd218dc55c80b91ab613241e08e4717f52ad63b0876306d20d8c2f78103140a1d946b980cb002a3ba46d88d6f1b191fe63b0876306d20d8c2f78103140a061c06585e906ba054c6e08ab9017202dc6ad8c970992181c3fc8045008e2ffc69c819106f62e34a3e8ab48ff30db43b187610eca35cc065836306aa361c77480131a522e341bd8dcd0ff104ce6fb87610ec617cc1b38369026602c44ab87670eca340c55b85ff1c2e371c3174e179a060d9c1aa87610ec617cc1b481330162255c2f0844f1ac2088c6fb8ab70bfe1d9c0ed865a9b8f1d9c3b087630be60d9c1b481330162255c6818ab71bee17fc3b286310c12385c0658467046e35cc3ab85ef0bc2198ca2a93db0d1a067c4488cdb11260a3c6e388b328c6356c28586eb0d6213eca5a4d038be604cc2f78d031a160f5a681ce170ec21d8c2f9836706d204cc05889570eca35cc0658d290c16340c7138da9011a378a681cdf70c0e340a6fbc7610ec617cc1b38369026602c44ab87670eca17bc1ea8df71a5253846ce4df7a9a22ada6e0cdc11b1a02346fb4e178ec61d841b485e106aa385c0b98b3c9c2f00cc3b187610be60d9c1b481330162255c3b385e1089235240388e1f1c2e106433e8e2a9dd3144c233823702fa182c00a80a107761e24761c81d10692d861b485e106aa05ca59dc0d90f0f067c66d463786d217a41ae80b5167504ce3b187610eca35cc06583690be617bc2f4835d001a18dc304860b0c1a34a45c68ebf07a6008400f8a0512ae05ec14d851308ce2d8405094e90f0e1e243c280b510f62074449881910fa1e6c07a81331676391e05a87630ec20d8c1ae8ab9017202dc6ad8c9706f609dc0c8806682671d8c3b085e106aa0da40b98b3d016a1d5c2f4835d1b7a054c0b0816315720d2c09985d896c31d843b180cb0eca35cc31b860d171a06ec5b04e418196119c3b187610eca35cc5028513053605ec3ab80f70f3a21ec44a868a96c3010c06587610ec61d946b986370c1634a43068b8d003e255c0108a050be617bc30483d316c2359c720949d01a1390602187630ec20da42f4836706ba0dec69c804700922ae45ff81510076081a6b3c7630ec20d8c1ae8e6104ee390464b82591c8d2d863b1876106d217a41b1835d016a054c13b8ab9016e325a31bc7630ec21d946b9863716c218dc75f8d6707a2173c3b087631d86255c0be800d1dd221ec7798891112622cc3ce87651ae61d5c7768b8d0042072c502851301ee1bb405a8e9e9de7032c3ab868e9ddb06a43b387650bfa18c2774c7610ec618dc6b38ebf001a1d946b987d3038e2e3414c81b29d8718dc6b383d11d7e00343b187610eca35cc1b485f306ce02bc00f801d00862e34502829902f6144c02b8ec31ab63ba45ff805f157202e46b880f705ce1e7464b887b293a1f4c0c381b49dd31d8c3b381e30cbd3b0e3b0876300ae34e43b28d730a26010c2f785e9099202d4029805515722ffc2bb82eb115d35c605c8573115d173e00687630ec21d946b980cb06d217cc2f785e906ce173c2e4846708be255c69c80af003e0074031806100862e345028bff15720a6417588af017235c272dce5b04ee098464b4ebf81961d8c3b08235046e2e3400f89569adf1d8c3b085ef0bd20db42548d6e9d3f1d8c3b087651ae617bc2f4836306ba09dc2648c970d4a356a31bc7670eca359c0e386369d371e1c43d88952931359e3b187610bc20d541b48173167a17cc7138f5d1d16055475a803d1acd35c605a8d6f8992356a6b3cf710892106c6a44d618ec61d846a480cb187619b43b187611a921d9c61d868300e638aa6abc87b0f0d351611b8467013934d60b981631679348e3ab949912ad340e3b28d029a0f1d943b086d69a071d9c31743f98ad20fe2649c95717f73ca45c64b8b8ec61d84a60802f005a2cf47768eb496c30a6414d8b8d0042281259dc02f029d1b7666d86dd12a92ade06587630ec217cc2f7836706c607341eb8b8d156b52e46944a0387860e124aac7630ec252d44aa8d628f6721ec3d9495581ba3a421f9c3f3156a2a2c0868a2487e70fcc58c810919fd204e4098955057a0afc77949559e320ae479748c18ec61d8438f47c18ec61d842f485e10abe156c34e871c8ee71dcc3e048139d363b0c15d8e9e8f030d8c07f80248ee3183414c876da81e1a3a374c3c3004d122e06587650ec2341c3068b6087e7042c0838b3885ab00543b5419387860092065c35d019617a41b487610ece064c55b82d502a21d8c6b8811b28ea340ca3f8d6685ab0d7406585e906d21d843b38193156e054c3b18d710eca35bc35086a329c9064e06587630ec21d9c6b887651ade17cc1b4836706c60d741aa83f3016650cc4aa8a0305aa064c0238d87002a004c6918b8b1bd61a8c649865f28ae1894a3c42d58ec21d943b38d6f06ce))) (q (q (ReplayFast.packedGroup 6 0x34fa6b6cf5909ae3a026b3c4d309ba3a225c0c767170134667c384d51d212e065c087dd1a313586381870700c52e0e3058b8299471d8c1da8ca10dfe328a69bc7090e0a018a5c9cb930cd22e4269ac3a706e919b6339866d0195348e0dd8dac9a2301c40398ae49a1f104432c4c17982e34443358d0e9a1305e405c829701ed1e7e07b83b91d861e7a683c015045e0114a744d038ebe08d4307868e82a717c42f282fb02a5336612180ae992716b43aa40f981f2034261dc47b049602c25ffc46928b52fee238857d0bed1a363af868c971b060c0b94b8b88f202ba5b0c22b0d152cee3b182a90de92ad60c0815292ab0bbc39548918bfe52aa42ec2a1094d20c630183849027180c1c447f98a2e16c423585f68fab0dbc22e83fc8fa314241b783b68f3b05e4170810b026d1e2628380db01e51e160be80470aee04ea3b7c17905d6011409d47578eb615c4353872c8dbb096413091b68c6f0a6c28985cf8bb2534c07944a78a3603fa0b0c6990e3904ce30183868203517c0d3406380c61d8c3b0835d06aa00d401b8039059e342440987c11181018e3b187610eca35cc065836706c604cc031810102c2058c713860b0c1a34a45c68369878607320b1c7670eca0f04a764161820204cc3b187610eca35cc1b485f306ce058c55b84a702c2255c05883cb19b105860808d7901961d5c304816100863a6c6a24295a93e0dda0b1c1011c2238bc3b187610bde17a43b78e2282c31d8c3b08b61167a04046de80630ec61d841b485f30bd20d740b081511bfe2ae408480471ada34e41f4841482c31d9c3b185f30bd20d9c1ae8294820304cc1b485ef06c605840b183cb020204cc0b081630782018c2f785e906c60d7431b84c104de173a31bc7630ec228143b087630be60d9c1b4813302c2058c1e580b112ae17841aa8173167a01bc0388c3b1a920e5c6b1878501b625546c88cdb0026067c5c645cf80c604cc0b0816307960f0406887630ec20da42f785e906c60d7413b81031d3e132464b8a050b9e39820b1c16100c604cc3b187610eca35cc06585ef0bd20d9c1b1835d02c609dc3c48c970c1a2e340e683c30042359c2648a050b9f02ec6ad416382c2018c09987630ec21d946b980cb06d217841b3836306aa058c3068b8d039a007c0108957140a05cc59e806f00e230ec6a4819f072e1b720b1c0b502c21d8c3b083690bde0d8c0b18a050b9e04020b1c7630ec21d946b9851302c5173e0b0806302661d8c3b0876706d217cc2f485e106ce0d741aa83c302e63a2c59e81551d6a2e2c14ac03b007a097e10384150cbd058e099825f001a0f0c2e7816284bf018c3b187610eca35cc06583690be60d9c1b180b1039a324a0b1c7630ec21d946b9829b1afa032c3ab8da901ee3afc3ce887b112a1a3a0b0c06302660e2c3b187610eca35cc0658d2908c6182c2878637077220c4449879b19b235f43c480b502c2281414d80f682c31d843b18161192e018c06587651ae634a4305863719b21e246be84630a1e04cc1c583b9105e22c443a875706d217841aa80c9018a05cc7458d5b15722cf40b185730bb1058631b80cb0ec61d843b28d731a52182c66c80631afa3e4c77084630a1e04cc1c583b9106621ec40c875706d217cc2f0836706aa0a5412f81731d162e2c59e8161015e0d2c11b89568f133e4c77087630ec20d8c1ae8e5a8c6f1d8c3b08d2906d217cc2f7836706c600340588957002a040450244a79c5e389c3718e3280c718dc3b087630be60d9c1b484a70162255c0be8063016a04cc1c585ef0bc20d8c1aa810102e6281459e8015002634a45c68789072e35246b08071167637ea3c4c7630ec21d946b985130536358c06d859f1d1e03cc3ca88cf10ba138c3718d0b1d1518de25387630ec21d946b983690bde0d8c0808a050a260a6c31b47858d36341a3b7c4c1093a356a31bc0cb0ec21d8c2f9836706d2129c0588957046e05f403180b506aa03a407b879d10f6225431b8609296e181c72086630ede1e04111476f8cc61d843b185f306ce0da405889570bc23584a01844c8c6f032c3b087630be60d9c1b484a70162348a253c063016a061c3b187610eca35cc065800d094e3afc31b801f003a2e34502860d05321dbc0bd85130fa203da31bc7630ec21d946b980cb0c6e18340dd8b8c8f0318149fb46378ec21d8c4ab817d094e04cc1e185cf1d7e003403180b5030e1d946b980cb0eae18dc331868d1122225c449881d0f361f543b78b8d0042281414d8d368edf0a640da46378266129c1e58e270ec61d841b485e106ce0d540dd81a3044605cc7458b3d02aa00ec75a44a7894e06ec01344a786d217cc1b380af094e032c3b187610eca35cc694860b17163a2a253c7670eca5382031c18702661d8c3b087651ae6032c1b485f306ce0d8c1ae84a712ae02c405786371a52182ca4887f90c0e0e140318271033918de3b187610eca35cc06583c30796007c3fc8b8d0c1a3e4a253c1330ec61d843b28d7301960da42f785e906ba18dc253815315721dbc1e183cb09921fe46ad8f931cc237ac05e860d008a325c5c6819117fd1dbe1b48637011617bc3c044a7801a032c233823702fa04cc1c587630ec21d946b9804301421e243c2881d112621f441a879b094e34a4305850f0771129e00681330ec61d843b28d7301961d5c1b485ef0bd2) (ReplayFast.packedGroup 6 0x500c1da87670eca1d8c2f985ef06ce0d742fe862f0cb6196431883d50812072c10354e38c7a3c4a691cf61000a348aa70c63d1ded500e3019402a9bf17842f994eb29b700e422754d38c863c4aa68c67b0ea9532e05780ad048e00a2a63c14d02a20bec06854c18b0e0bd40a854bb8af6157a0e2c1c5034952e6111823b034952de28e8515073138467078e110bed52d634e8555092d18563718614a967082472354b1864e0a12a57c0031f5552ae5829458a88f09e4a2354a584f20692a4fc1bd0349527600190fca933001c7f554958996126c24a54918aaa5122a44c1bb0345521e13d82529d630be411c836a9bc30e6c28b84f69bbf37846ef836a9d5f3ac4757836aa84b087ca1254838dc61862a40c49d0d5d1aae37186aa9f53417c0008fa8a8ff148407f547d84aa066aa3ac46d073551ce0de81a2a87350e43a2547180063f1aa36c48328d30e84265839ca8c74bc400591f6a8bf001c890545d8d3a125c24a84e50a99516e219940ea8af0c9c111545585461bd2a27c3c30739512e25c84968a9b150c2a685f6a8931a7424c544784aa093aa1fc2130382068aa1ec00121e950ce2508482a85f09ec94e542b87a2373a3bec37500a21df441454158536206aa07c3bd07354ffe1e0839aa7ef1efc1a54d079a0e229a9f0c3c107394f7628c86f4a7b317fc2fd529d84b2093a8dbcdc10e893ca69508009222d3bfe13c8ef383520692776c1bb03293ba637186ac9d87001c8c34ebfa53a00248894eb5853e0a1274dc2c71d353a7e12d824e9d370b2c1b54e9184d60672747c70d0bf53a2e2c6830315693a263a5867c9d03084c730c1b70345396e43987ec9cab02340284e4d800e44aa723c279034d39060d481a29c6721543e44e2b8442068a713c4430735385e12b8dea9bff128412d94c69bf70e8420b839a9bef09646f5d3e7049d373610481a29b8f12742414dc190f2235a6b8c3a10735342630383889a0f21542414cbfa7fe120a5c1c535090d2d863458955a92e21c23cfc31528791dc6288879e846b08d43b848cf82f2512a461c179289122ee0bc947091730c3ca3448b188ca341a31bc17b0c6d228e3ad9486913714346b847ad8ae61eb244cc1792829224e1da8cbe91130ed45c148878a1a342243fc75f16c11f4622e87d08f1305ec3c447d58ade1f5243ec75b12a921ee3ae949490df1d7ca6d486782f252ca40ec76528e518b63b2862c8ddb1d7437646eb8eba1baa09cc179027104de0bc8136826b05e409a413b82f204ea3a1c7590e851d163ac87448e831d643a0409982fa026204dc17d013502860be80a0813b05f404e46898ebe1a22347c75f0d1d03de0bd80f681e305ec07840f382f603ca077c17b01dd03d60bd80f48e531d6c394472d8eb61cb2395c75b0e551a2e3af868a9017207440547eb903a1faa3f2c81d0fc91ed640e87b4906721ec433480f90f620ca3dfc87b0f7d1fde40787f68f53203c3d44791901e1e423bec80f0ef91e9e43787a68f1f21bc3c7484991262122420c89310811f8644987e090bf22c442f485b9162216a417c8b1105d1ffe45887fe90cb230c432483f918620fa403c8c3100d218e467886290ef222444d47a591121e923c6c8890f191de64518778902f22ec40b431d91760c7243ac8bb10fd21ce45c88988c8b221c32245d990fa1762438c8770bb121b643a85d890d721cc2ec481990e217622d3c86b0b4d205e43685a6869720641a5480d902e0d2a18ec80d063905960bb816482cf05dc0b3409f82fa027a0b4c17702d1340e2318d02971b16d45c64bff8b562ffa649c761192533660c28cd8971706145c544a78306129a3abc2e90ead35160be8d448f3b15b43ce4dbd8ebe52626d8c51d28c536b60c094749b5311c4a2e4d91854a50ba059c185016502b60c280ac81630614058414f8302053a057c185015d05360c0814c829706040a54151830205420b9c17f02e505be0bf816e8d2f1d9c34b4d8d8ebe4f62081c183020503fe0c180fe8df31d9437c47558ec21d5237bc7650ded1bd63b286f48de71d9437946f18eca1bc20b6c17f02d905c60bf81708ea71d843a947518ec21d4239bc7630e6d30ee0c28c3a90bb060c42e4d7d85fe511a6bcc3b51dfd1f3e45887ce90370d2c2ec944f10352046408834a9ae70d2c40e881a88a3110c1cf444b88a2177c2254d6f8d3a50b26b6d4a5295d1f9e46787e68cdf3dec2698f6c876b4f6c3b187611ade3d841da8d730d3a1c6c2a98d78876b1d943b085ef0bc235cc6b68d6f006e17842f993db089e3d842f78f6709e60ed4065c66f0cce032a6bcc63b1ea935ce6b793db1ec218e47b44d6f806e002c0048dfa9adb1a649ee43b586c60d5414283b4997b002471b43b5876a1d943b08cbc9ad700247134d478c7218fc7ba42cd859a05863b1876102c1155e3b187610aae1a6438d4cbf9dfe3c2c1d38ef6876b1d943b08cbf1a8e0ed265fc6b30d7232fa6b3c6e30d7d350e3b187610aa61c6a452c889114932f665e8d4297032e047cc4b839e2a3c1c2698efe8fbb1d943ee8d6697033d842698f808fbb1d945c087dd1705359e5c08d1b0c1a2d92669c7650ec2032c6b5860d1711328e6518d370ec60ed4651870119a535963b38763019635943808cf89a7f14a42434c178ece1d8460b4d199a3235b47b34d199ace346265eccbd0d6a)) (q (ReplayFast.packedGroup 6 0x19c62ab8063172e0f94a7281dd28061d9c3b287610bde17a42f08c1b182e130427986711eba3d647b3849d0dc635546ac8d4d0c1e1ae45bd819f198919c6a0181dd172e53941f285570196224c31e8671087a0e9c6b540cb8bde17cc1e9940b0196224c31e86719f1a0e9c7b040cba8160ed42f785e90bc219b460b84c109e6032c7c08b810fb9032e2f085ef09e618f406588891a19155e5cb83b529ca500c2ab8c310ce2502c6174c319126190460d4671972e0ed41ae83550aae0b442f785f3280653941e987630ec219c46b08ce30dfa3382338cc2f087a2e5c1da85570ce130be5cb83b5185e18e43208f0e985f2e5c1da85570cd9309e24e8d148aaf0d741aa85568fbb1274689455782c2155c16743e5972e0ed43b3876306ce0d743ee83e50cbe00cc10343e58fba309c2fc9403172e0ed477b87630ec230bc7a6871b07ca502c31e8f40985f0ed43208ef6984f2e5c1da87670ec60d9c1ae86590cb6102410347dd83ba500c5cb94e51e7e0ed477b8f310bde17cc1e987650bc22f8c3208f4d182e1a6479d84f31e96134c37187dd1a3606ec6ce46bb8dc61aea60bc69d1a852e5e01f8063172e0d9c1aa80390445302e241825929892e5e3b38761086e19f2338ce3700123da2336cf190c7a3e6a0eec7670ec200fc789863d1f2e19f421e84371c5e00247b241d380c61d9c3b187610cbe19640ec85f90e39072e03187670ec61d8438d88c10bf25022031d4eb172e018ca718f9680c72e5c0ee940300c6072ca7587650ec2305c0e9866d18163c3c7cc8e41156e1b5c7c084cb093a120c42687c3103e19c40c54c0b83a62e5c0ee80630ec61d841ae863d0c723c5478c8da10e3a155ca114671982e53ac0e581dd28062e5c0e9866d0ece1d8c1b3836306ba0d540f181e70cbe0fbc20483791bda127455b8dde83a72e5c0ee940329d6074c336d4e11e81074e60b8c0b0bfa2e5c0ee940300c6072ca7586711e1e3e3472086e30eca1d8c3b085ef0bd219047cd871b0aa614a47c084c1093a309c33681d30f92062a338cc0b0bfa2e5c0ee940300c61d943b187610bde17a431e86391e323c2c38d85530dc61304783849d1ab219c46134c1780c62f8c5cb94eb1dca18f47634c0b80c617ea5cbc03f03b919b642a88270cd9120624e84808cdb12741bb94690901077603181cb29d61d9c3b185f30bd217845cb87810bf6180c01884150cbe078c0ee8de71eea3d0477283f11c82062c3e4882706ea0e841cd8037089907763b3876300c62e5c2fd86030be617a401884150cbe53ac3b081dd0e3a19b25cbd3e3172d2f8e30285fa97272c144354853800636da105d4690c31018e3b387630bf219644298063080a4f8c0e5806302c617e43b187670346069c32d836706c607cc0e683c3182d018e4298b9300c618ec79a406380c62e4c42985f30bde17a42f080391c22082c01f8ef68cdb18ec6a38f7e80c719b42fc87630ece196403184051ef218ec429466d80c6072c0d181a70ece1d8c2fc865b0cb21d94a5e86d31b220e741bd866d186e30343528c288cdb19b45f18c268cdb1a8460540638396069c13c81a31726214c3b387630bf2196c0f186590eca17bc2f480631e8e19b47a5873b185e3d3461b869d098236446138c0b8d4e302a336cf470ec617bc2f48ab70d321b4c79d84c11e9a3c6c1cf8c3107ca19b437f8c2d08fe30a2617cf470dc63cfc6858f1b1bee3b3a031c1a317261d9c3b185f90cb61d943b08c3900c636446178f4698633cec2f485e11e6a1564299866c985f1a8c6074b938bf21d8c3b38659172610241b6865b0396068c01f85f30bde0d9c1ae82070376342c0d383d9182f0e7436994ac97c71a8c6034be189ee530a5c9c36d0bf21d8c3b386590be617a420a805d0cb5214ea7581cb0bf21d8c3b3865917263dd4a018f411c8e3c9c1f781a717c23e6455b86991f023e6c7cb849d10a52f861b1835529f1214e1bc8829104a1fdc42982531a6e12125c9d4bd29d61a6431f8f9a8cdb1d943b18761186630bc61883d58e024fea1d6c03502dd072ea758be1075a17f43b387650c5e2e4c2f994eb0bc2111c1da836706ba2f8c0e583d11a16081c33683d51af23b4c0f38dda87ab0f540028d8703ce365a1eac0051b35072e3b287670bfa18c431783b50be617bc1ea81cb04bd2f8e3b383ad0bfa1d8c6878d6c8cdb1d9c3b0866c875b2e4c2f994eb0bc2111c1da87670ec60d9c1ae8be30c06348c7ba8de30cb6081ca448f551ee217cc2f78da507ae0eb460b4de397c6180c3b387631a1d375ea4b88d49a4718eca7583b50c863c3a5f1cbe30bde17cc1e994eb0bc22e4c2238c170c7a224a60dcf691e9a0e9c7ca4b97a9d62e5c7874be3a9d62f861da8f0f17262e5e3218f7484bf1d9c3b185f30bd20d9c1ae825e97270ed4a7587670ec60d9c1ae940329ca537c60d86050066081c32f83ef172639046914b9386ba0ed41b382070bde17cc1e987670ec2305c4498be117c6079c336c66d17262e5a5f1c36706c60d741aa8ee11d9a0e9c7694be186ce0d8c1ae83551bc6376c1d38dd68cdb19b43b3876117c219ac5f14d23876a3c3c7a08f611f1a3b946f381e7183b0e9ca504c1ba9ca537ca0194eb0ece1d8c32d86590812068c1ae83b506ce081c2f785f307a606ec6ce8d23182f1d9c3b08c170cda306c3348c1ca9cb) (q (ReplayFast.packedGroup 6 0x76606584f280c707641b3836300c6110c321855686cf4f6c031c06303b20d8c2f980cb0bc2021422643639ae2058a166c1bb0331076632181cb28160ed431d8f0e8397032c2f985e129b1058e3b3876306ce0d740ec86030396058c1da865b0cb21044a6b41d384c206320e5c1d31f26032c0e98f710396502c31d8f8c8397074c16687811dc2076430194790ece1d8c32d81e307de105c0e588370f860d8a0e5c0cb1ee20f8c31f852903963e521b1c18f04b23c92166c1d306c507660e980cb03b20b347b886431e150d8e78580cb0c863dc2166d49307de076468585fd0ece1d9431881a901961d8c32d81e306c60b34a5086431db10d8e79a86431ded0b36a508ec683b3032c3b387630be617a40ec85fd0cb619640fb841483b3074c0658f710c764f6c7c641d38196018c3b387650ec61d842f985e903a60f541da8ab7059a072c0ec803106d20d8c20a86590bf21b5c36c84cb033e0df47bf8f8b1e9a37cc24e83f106ea4ff4241436386d20f540ec80cb03a60b340e583b50f0218241b1837d1e5e1ba41e1848a86c71e041da80cb00c617cc2f0836706c607349ed85ee86d30f540ec80310196074c16681cb076a1e0430485f30bd20d9c1b1866d082a3e84247836906f919b603187670eca1d8c3b086590bf23e843ec86d883b30f5406581d3059a072c1ae835505a6032c1ea806303b21d9c3b1865b0cbe17cc2f48603005e1052166c3b5156e17a42f08559059a156a1eac1d3019607741f283d51e0a058406586411efd0f560e981dd07ca0584031866d0f820f543eb87d9833e0df21eac3e502c21d9c3b287630ec21b642fc869b0cb61f5c1be8d9129a60f543208f0687ab1d943b1853307aa33ec3518cfc8f8319b40e981dd07ca05843b387650ec61d84a4287c10db217e434d865b0fae0aec69b8ca31e0e09341ea8d9106f90f563b287630ec2322c64683d5191d1f06031819f03ba074c1f281610cda0df43eb46e98ece1d941b1835d04de3bbc12c8c611692183462f466d83a607741f28161019617a42f085590f821a6c12fc5fb0c0600bc12f448b90a63a521f2c0cb0eca1d8c3b0835d06aa0ac416882cf0d321c6c36b86d90a521554265827927e219b47b641dd81960d9c1b1835d06aa3c7c321942683a7074c0ee83e5091517be1e18217089a0e6a245c06308fa085c1da80cb0be617bc2f08be087cb4f6c0eec3e503a6190c23e86090eca17cc2f785e91e2a3c4c371863b1e1e502c0ee84c11dee127468a83d3072e353426b8e7283bb502c03187670ec6180c32d865904420d741b38411040e032c2f985e11c1211246af80011b3606ec37441d383ba074c7d081dd03a60f9424587d78c863c62245c1dd03a61e047778fa30dc60d8c1ae8f2f04de09643b2876719221d8464a80cb00c617cc2f093db042e3e6c226866918ed074e1f286090eca0d9c1b1835d03a63e1c7c286e30c863c1c1da878109163b741378f2104b231841e18da7039a06bc5a7466d8c863c1a0e9c3e503a6190c78993db0c763e5a0e9c69d03a61a743b087630e3a0d741aa871b0aaa0b3a2abce09000e39ca0e9c7610ec61c741588be303a617ec1f786030c764f6c7728f411e4e0dd441487f727c90f9606583e51e6a07747bf8f7b0ec61d841ae83550aae3db434e871d0e362f8c2aa8ed91ef219b4413837507de074c167466d8dc60ac4065806304121f6c441889d114e18640d481a504f2077c35f8f050996075c24a818909363ba22abc0cb1e6a122c782825f0cda3b643eb88290f961fdc78f80cb0aae07540c782591ef11f5e0658377093a3de22abc0cb27ca3de2245c0cb0be617a40e9803108290f960658f7b0ece1d8c301865b03c63de478f83e51e0a1e0476c94bf1bed0f9606581dd1efe1d843b18f7b0ece180c32d865908223de437183e50e3a3c7c34e88c10a520d9c1ae81cf040e4f8c7ba940b0aae213c42b88750fee122a2abcf6d090e12142ab849b088630d470f83c300023692337d4a5049d122e30c81a90336511c0d243e581961d9c3b186030cb6196420881e300c608241b3835d05620764782820703ae1f5c3ec8f1f10ea1fcc30c8251035251f20eec64103b90df6337848a83bb0f9403181dd0062076c1be448b891634dc669437d81961d9c3b185f30bd2197c32d837d082919be3b387650ec619bc69b86ff1a0234143068b5e8cdf1d8c6b2866f0c1a2e1c3808b5c8cdf1d943b18d690e0233ea0eec0cb03b90f963ee80cb0eca1d8c3b0863f07ca3dea336c7670ec6181475d425f81961d9c3b185f30bd21054a51825e891f180c03187670ec6123c32d81d90cd9123e30186fb0196018c3b387630bd217842fd865b03b219bc2ac848f07391f7606594cc8ce30e742f785e109ed19b669b87630ec219b2337c7630ec2337c69087011a3d19b667186ff19c1155e3378f5489e719040eec63f1e09032e3b287630ec217cc2f7940303ba2e5c1da94e507a6155c06586fb186219047858f1507cb1b8c69286fd1a4d032ea0181dd172e53941f285570ce21f7406583b509e6305c336843d197913ce3388557172e17bc2f9940329ca0f4c2f485e1098213cc4448d191a2522262ab8b9728060774a7283e50ce21f7406583b5093a3c1c31e8f81087a002471147dd8bde17cc1e987650bd23da47ae8f67182e1b8c2608c271eb1) (ReplayFast.packedGroup 6 0x364a59cc29b0a2651ba0ecc1d90e0a1c0459c41d983b22c427bac0b5026d3dc6582872a9e83523ca3d8f409edf05fc1cb8437160e182c7b74f6b8bc617d422384ef1ed52ac65588467046e206c1a5812d0262355ca6e8d4502aa03ca558c23715613db611b851305360bbc7b68ab182be05740ac834b1aae53745584f6d85de15e423382370a260a6c40d85d902b6055ca3d8d45025218da7b4c17f1622060418d831307e63d2c6504f67a9ba355c2888f469ecb17c40bf82970c5a2b227b0c5f106c223647aec7430d621bd27acc5f106c21b2437a4f5582fe0604184830f16023cfe7a583f29c830a5c1198013069639046ab8f3e9e9b17c4a2a4f4b8be21b2ca2a4f47802a11947a0c0f71e7f04a40504e41802608cc72080f69e7700341eb4f358ffa09f2798c17f03020434085870514453cbe0c2817f123208dc5894f2b82fe060458a8109150d1d960bf81810ec93c9e0c2817f1232119c22d8b130cea2c2a559c17f0302060c4af810912f12ac66a2812901e50ace0c281750302060c5418ab3156224244b58aaf05660adc3ad829b046e119c6b988970d152cd6558810716693c960838579166d3c860bf818103062614083896a86cf1d7414d851306ce1baa78fc0d9051a4fdc0b44f1b82fe0604384870106f92c5e0bf81810dfe1d963b28b169e33178c2fa8037007e113278acf132352127c9764f13893a12848d14f0f83ce062a6accee51ab13c2e0bc817d02ee23cc00e8a12809b05e40be804c842f085c0d14eeb9e5609647754f078b020542782c5b502dd3bde281859b0bb101960328d189ddf0aa437c4ee5873a11ac1cf4ee1860208e41034edd8d321c8a6f3cde70a6e50d276ccb8d0a360d3c07f40bf90ea1f12027c04f017d3b4e2dd87509d9f127c2424ecd89de0e7a763c1e727da063c75dc78d0f8d3ac61e085ff0c653a6e3a4867c9d2b06140c18024890312746cd84809d0f135c9f84e73a7ce0942723c13702ca1edc3d54e418f3253ca449c333066a224c09d4e378b4a0c6c0b34e2f9b12000c6fc4e2386160d2a70fc185030606a4009802b1b09384605c80b70dd138260e18d4d0055349e2378d269be70a9414e81a49bdb080c0ce4de78a6e121a6f1c3cb0735377e011802908f233623bec3f10ef9376e14e8db78c0a066a6d3c23708ce1a3227ec29b0a2603d4a73809e89f313f42ee84f89b4b16ec0b94da18a6e1212100c51d0a2a0e720ffc5610abe16ac275839e83f708040fd82d683f307e40ff82d69b3b120c6cdd3fd06ed365e19585b30daa1d526c3c827110535e668694750d2d35c658287cc9adb08fc5c38d0d073535ae28c86f09ad31e444144d6583760b34a448e810336087c0b080629ac306ec300947303360b346afc1a5064e0a7403141619a9a008c5c581609ab30f641ce4d55866216ec0b846719dda0a743384d4d854206926a3c1bd0c0206640ed94729a8706f415181a49a6f181432e4d27847a01fc0574d25865e3382691c5b71a430cac3a84d1f87360e7c646c5a91919346e1f883749a33162c55a482190420dda68ac19d054a0662687c4850ec23ba2686c4770d2d0be60dd82f89a1708840d34b818b060b6217cc19905f2066a0f7c60503de0d640ce819905fa06f45c04d058db21b7c28c86f89a0316dc3a94623855a188c0e64ce18b6e5342669c5ab0b621262662c3a706ed32f62a994489947084412481a2992b071c0d14c91914a2202646c5170f0131de15186f898c30a0416b4c5f88060efc16c4c39865216d40b94c37865216e40b94c35843230d45bd8329186530d62dc85bb0d0930ce01d8170986312a41bb4c2f837a18d2613c4850f22215a60dc3970891305e7368d8f17f706140c181bb00452f8642b8482972f4ff42424b8788da19e411f86969703198432d84730d2d2dee10c81a696bf16d40b643238e921b5a091c3230b5e048c0b74b4f8546515437c86c728592c66366945495a3146437b4ab78a2a122427b462d855a18b2544c309051251623efc579160a504c3ef872b02720afc0f4423184621a2a459c5b31165230604485b506520eb2459c32b0daa1d42027c00f009d227629380fe8c4b18942fd4893a93603ca444c7bf10f202440b348538a4e1be241bc601032d1fe62a987dd8d3a125a3ecc6910d0115f62be8583092d018e0318eb08faf018ca2e454d80c615323e0c0631d351e060318bfa8ecf018c3fc45f780c651821b5c06328cd0b6603185f685af018c1b5427585ae0d3416c427384ea0d5c139437d86fa2cda3b2c10915111d8e413889c8ec3215444e46e9a94e0dda338c1bb034919b624e8cbe8be71a742fd45efa86e1d122f4ca971642041c67445e194122b6c0858ad08aaf2b5406b899889e704e4247cd45299e1ec2245c1a90c310f9643a88a10c323bfc35f43d58536144c375868d076b525c459437d99fa041c55943698a6a12121b3d44d10d90d8e24e837686bb1fcc127435587de14a41f6425f827a034a0f8cb0f15f603744bc41dd903e0de20ecc6ff1631072e0f8819882c71ac43a14161837600a2065c1650ee61762031c1610196018c74380370395058606580630ec61d840ec8f7f02c6058438e41cb800e387a0b1c0cb00c607647bf835d06aa0b3c12f81618d3a4f8c7ba940b039605840b183a10ce1058603180cb03b23dfc0b083e503b9))))) (q (q (q (ReplayFast.packedGroup 6 0x25140c189d3020217c41b081751ed2360437c86090eda33e440e862716ba00ac0098dae85df060c4e9829b0a560a3416a85f1169d057e0c189d30be2057c146829b05aa2d3c295415f86b617ac0af8cfd0e6e060c4e985f105de02d405c8cf10992130c312c6030be50bbe0c28945102a2f04117812b0306274c080817505de17442e385130ede14ac3d98f6906950bbe1ad85eb02be33f439b8185128a20545e08045045e060c4e981010be205fc0c085f51162337c17785c90aee15cca7485e919e20034009837b16ba0f64260869d0c490bbe0c289450306274c40a8bc11162337c022822f025605fc58881010be205d43b788af0f5e1ecc009879916ba03cc31681570a561d741a5415f830a251440a8bc1008a08bc0c189d302fe2c44080857905de14ac289829b02be02d444c81571125057e177852b0d4233c43518c550306274c14d815f030a251440a8bc1008a08bc09581010be20d841ad85eb04ee13240c3837b03d6337c7b387e285df06144a28815178208bc1778cf90eb604ac0c189d3020217c41b081750df23da440e862716ba337c14b8f670695057e0c28945102a2f0411782ef19f201140c189d30be20d840c08ce900ce057c29586f9103a189c70f8b5c82bf06144a28461102a2f04022822f0256060c4e9817f162204042f8836106b617ac35186a10a260a6c62a8cf102be02d413b84c9030e0db4a21415f8af21d6c44c815f119d20560958185128a060c4e9817f162204042f8836106b604bc1be875b0af20cec1a08233046e2d7467c881d0ca214ac67486a30a2611840238c55032209dc05a813b119e1ebc0ac879901e50cee097837d0af206144a2817f1622178c2fa82ef19f219446748461008e0ceca678841013a0fec034806f00e20f6c6098ced0cf2113219dc185128a04bc1be82ef19f2194467480470256060c4e9836106b61ec43c28815016a09c462a42ef8af21d6c0958185128a060c4e9817f162204042f8836102ea06047b684670a561be47b486091b7a225444b94971aae35cc4a4828d16ba0b543168f4b19be0fcc28885a510e104be0958185128a060c4e9864f0cae33e467480470aee04bc3d8813b016a0bbc05b8c5485df0d841ad8270825f06144a28467046e178c2fa94cf1082525c6a283fb0d1601a420f83db0cc61134676412b82020cec19e82eb025e0b9c09582ef1782315467e864f19f2255c0c2894508ce060c4e985f1014253a46ab8513112a14ac34786091ddd255e0c289450306003c4e9495590b612c23b6c23708ce1db24a7c181030a24245418101045e08dc51f864f1295253623389551b79252e0bf8181155e041c599473b82fe060408085e306a61d441f985f106c21bdc790818503061a4431486270056253439d80130032252a4a6c17f030228b40838ac89293004c14b80a1025e35ca39dcdb51b661cec6d5452b820214ac67d437d820205fc0c0837c927f0c3c3a148098be20d841ad85eb016a02e405b8271098631423eec1f303c11b960838a648a5705fc0c08b3485ab04040bf818119422bec0848a6a820305fc0c081250202372c0188e990066190c7554101929217c42f1852b1caa1a7434c84f702fe06040928e6902fe060409289491d72010c080852b1caa3a741a9835b06c20d9434e8eaf0d323af42f886f515321f740c2818304f60a146ff8ccd193e29cc49f89c5199632ac14d86e505c215b416a47dd8bea17ac20a8da90fba06040c187ef109e120c2508e3b01aa09544ab824e8fbb0e841f28eb307820f44404452b82fe060409289491d720d841ad836506a6253c2fc869d0d323abc75e852b070a1f744a68a9989ae39a24a6c3a10906213c1f28eb307822244404cf791d490f9637183e48fbb126c1c4452b86c217c44a4817f030204940808eab129e1a6437a835306b60d9434e8eaf1d721bec6bd818502ea17ac0c18ea309820fc43ee8ce51a5a25345498b1f13ca34bc17085990a56144c3218808929f2524390817f030204940808eab1d7217c41b081851b263af437a942d0bf63acc30186550dc63a8c1f88bdb129e011454c4d9392921c8c0bf8181024a040475587490c763ada080c17f030204944a4810107da00fc74c8d930e463e543a4863d1d6d3e562f885e306c206142fa836506a6060c67087551f1a10dc2fd8be30346180c0e683d30049364e2f885e306c206140c0835b06ca0d4c34e86991d3a3abc75e8d931cd213dc13d84d7196e29cc023893e9b270d4c1b08284820325246c981011cab1c84329872282030d841a981009b270d4c4a4803f02fe060409284051d460fbc75c87dd06f2209443b88230ef2010c1ad83651f2a00e46fe82231f2e19dc32987210bf2196c0f182071caa2fec6c946538ca63a3a7cbc71f0c9a19f27cac17f030204944a48eb91d461f742f885eb06a6060c7c987250ca61abc12a8e8f0e461a7474e84c104b6035471d4f938e421c7c34c8ce08fbb0d841ad836506a6126c24e87dd1d5d3e362fe8691285a3e2c3868658929305fc0c0812512923a6401b8dfd000e39a27c5c6910cfd3e1e11b868a96c308dc2338b609f0b144ca0a4f81808a29ea4abc27b1cd125260bf8181024a19047604947928e1c1437f8948928f251c38489569eff00545dd4f7b8ad61c1429f48898432068a404c30d111220241614f79800a) (ReplayFast.packedGroup 6 0xd4c33d8f19044502260c08185013224240bf8a1d00d602241ad85eb013a1bec39b409d830202640c1896b030a242400785f106c2027415b8181030a0264484813102fe28740c1896b06c20d4c27e80d9050a29d204ec181030a02644848131013e1dfca1b8d57150605fc50e830d030625ac08086b1013a14ac27e80d901b6056453a8aab0e861b541f9409d8112060404c8a8302fe28741868175013a086c1a582df05ba28fc5328655025e1b0c2fd421b83020264541810102fe1d7c3ac8d8312960fcc38681638c8e17ea04ec183030202644b5828d052629d45328f4b025d0226098818101322a0c080817f143a0c340c28909056616f4044809d07e6086c212809f0efe1074a1b8162884b060c0c0896b030a003c484441d83020264541837d05c61d6c0bf8a1d061a060c4b585f106c205d46ab834b05360ade37a852a8437027438f817f030204041598089013228740aa8e92813b06040bf810106fa0acc2ba85e9013228740c289090bc60d4c04e8aa1043601bc528867b19c21d4c34c8e54843702640c0809d15420df41598571154a05fc08085750bd216f454182e30eb604c450e830d030625ac0c2890902ea3c7c53a8f4b0a560a6c406834b299e1efc04f8169001a005406d8a8f15560e5c6d8409d830202641be82b30ae22a940bf81010aea17a42de8a8305c61d6c0988a1d061a060c4b58185121205d40388f1f14ea3d2c295829b101a533c424809f013a003400a8043151e36a46d883db071610a2044c37d02fe060404c8a1d030a242454181010bc60d4c37d82bf0e021c9c09683f315421d4c0388e2d1e22086c04442b383020264541837d05c61d6c098817f143a0c340c1896b030a24240808175056e1c041f9812d154201c42d18f1f1f0a29d47a5852a825b1bec2f1835302fe0604080837d01322a0c38083f30ea21d4c33185f106c204b415986f90d8650b215bc18101322a0c171875b02fe2874186818312d604042f8836102ea1cac45f88cb286e35cc146829b14ea14ac7a583f30b4a3d72098c18101322a0c0bf8a1d061a060c4b58185121204042f881750baa1724230846708b617a44a58aa10ca219341be8a43025a1cac4658d73052e0a3414d8a2d14ea14ac3148c76825b04042f1817f03020d4c37d870102570fcc33a8752813304040c2817f02563c840838923026210940968335056e3d542958513083a0df4792887d118a231c3cc94cf0dda03dc07a8129000e0262376c1010256041c0bf818512463c840988425025a0c2c57283090ede2c0220ec10102563c840838131084a04b47aa852b0a2605fc0c0830f07e60c2c572830916020ad40c2892305c2178c0ba85f50dda252c23387df0bc2195c59080470aee1cec44a8d57108621e404e83fb083a01a41ed8b230cf6113239dc18502fe248c233868f0c1a1cea3efc467008a07a43f18d5701421dbe009873b833e2b22376c5e306a6191c33b875328621d52212c18502fe04040958107124606043af875b12962cdc326864f1642019c0238d76826306140bf81010256041c49185e303020d4c1178229046e1784572894b0c9e04c433b83138ea61d54177c6990e4104c60c2817f020204ac0838923046e252c0c0822f0bc2194459080470c9e0df438f81d91be200c478b82b91e5904b60bf81010256041c1708f2102ea06041ad85eb025a16fc28385130a222cbc2958b1d1eb23d941f98d731ec21bec39b8f1a825b05fc080812b020e3c840c0812d051a0a6c1498b010a562bdc7a583f3025e0df4792871f1e3621f446488bf286e04c42ce8b2f0d9a3d32098c18502fe04040958107124605d443c84670e86252c358873a825f17c41ad85eb16763b7439b412d830a05fc080812b020e248c1708f210be205d40c085f5101a35cca2c834b0fc22104a4b88cb282653747b38b1d0262390409782ef10363c942bb812d0ae617a407b8b270c9a00341bd894b07b218243b642ef820204ac083817f15922c740c2892305c217d41b285bd05de1a2c4a5862b0d2e0c4c1be872b03b219d433b8d1116450c4e0c2817f020204ac083892305c23c840c0864f0c9a1784590804503d61dbc70883fc85df16f4034817f020204ac08381851246178c0c085f506a6198c2128b23089a113c1ed8397165e16741f987530eaa1a6439086531642011c1fd412f82ea04ac1709459026235cc465880d292e533c0c2817f0202041c49185e303020d4c097809d0b7a011402385e10bd2195c328837d12961cac7c386fb03b2198c3a94131830a05fc080812b020e248c170818108c2119c2f4894b0c9a19441be85e1008a1f7a097c80d1036533c098809c8257060c4e988150a56144c3ae82ef025606144a2817f162204040ba812f19f208dc2338ab102b6055c18b831309fa304c16a8013033e2d72097c17f162204042f181810bea0d941a9812f06360c5c1f98c130cee1a5c19dc7530eaa057e34c942c825f060c4e988150a56144c3ae82ef02be04ac0c2894502ea06042fa83650dda182434b812f1ae60cec4658bc1008a37a4033864d06fa15e4396412f8306274c40a852b0a261d740af812b030a25140bf8b11020205d40c0822f04522f04609812f0ca219dc1be8ce907e615e439684610b4a2e4a376c75d11461bb467e88b70c9e35cc1178bc0902b0bbc0af812b030a)) (q (ReplayFast.packedGroup 6 0x29ec326809d0eca290c37d86ff10360fcc18b87530cee2922098c159030a060447e8ab30536144c1b0835b06ca193c3b2887b14b2064413b80b501ee003400a81cd0c5629e2095c185030223f42f885f5045e012405083fd001a00541b68a790c560f6204ec159030219443268a430e561d9204cc089020201cc084818101de28a40c288fd00562acc14d875d02fe118422d846514f629f453c86510c5628cc04c822f07e60c6c098809c81df0404044810902b206140c088fd0b3200ac559829b0a261d742f1817f02ea0d4c077846108b629ec53e864d0eca055c37d86ff0255055e0848181030a23f40ba8ab30b320564077846114f619343b286511486004c119809d0e56055c462879901e905660c0856b0ad21d943268a7a81df004c119812f0bb251ec04f409d830a060447e81750b92118453d86510c9a290c3b28d7311961caa039c02b02020224559829b0a2617c40c2817f030217ac48c8a110ada01cc55f8013013a0fcc0ac813108c2119c5848b130ca219342f0871f05d601146f8889b115e10445ac8b0c813b05fc0398abf030a246401580890202178c1a9809d08c2119c7938b0916261d543a9864d05dd0276559817f030a24640098233030228442b6829b0a261d740ba835b0bd63d0446588970bb214c42ca887d16161d9439b870d01262c4ca168098812718346de407382fe061448c8101030217d41b280731e5e08bc11485e115c21944584846102b2027433b869680e702240bf8181142215b40c2891900560404559829b0a261d740ba807307e6165c0498b0701de04c40ac846108ce116c5848b13161619443268b870bc21d9457082eb0e560c64a554159820202240bf818107e604c42cb8a110ada00ac55985130eba17c42f1836102ea0d6c2f58353030621e4464887d0eca1cdc76e87230d3a202431b828509ee07c2098c35b0bd61bec39b8b1681df05fc0c2891902ea182431580ee812700542328f410bb101ce044817f030228442b68185123200ac0808ab30536144c3ae8175012601cc304809d01df2534589409d8bc60d4c348833a80e705fc0c08a11030a24642f881750bea0d9404e8b130d2e02643318f270cee2c2c40c85d915c2211ca3d948f1e8201cc2168f47001a0e2c1eb8b06813b178c1b0817506ca0d4c2338b610bb2198c7a087550ea6003434c8be30399024e0bf810101122acc01585e306a61704297852d0b2a164c5858b0f0126026458980ef0eaa3dac36a8039013a069a077c17f030228440c289190536144c2f885f50cc63dbc7c38895112e3d9c7a08f3b160d02662fa83650cea1a5a049c17f0b262c3c2e085e306a61824049868f16261a443aa86cf2859024e304817f0b2a2c2c2988181142215b4559829b0a26178c1ad85eb06a622344478b05289a21f437587650d621cdc3298ce11f1a1d52015c089020217c41b0818502fe05d40c08183005604242b6810b123225e458a80990c5a1be440e8b070c12024c5898f2f0a221d7c6de88951ece21e414685971e7e0b5204cc089020200ac084817f02162afc08080890056042c0c1817f021225e40c28919002608cc58a85f106c2060437a86f9012602640508045008e17845848657285a1d9436186c70d8a1a640ec81f11d2502660bf818512320d842f886f9012618240c18979002608cc14b85eb0f06355c3cc882f112a221c3478b0d1626189c58385110776329407b409388ce11945898627160d00ae04481010be20d840c2818101321be40498131156623f401580ef08ce1194542862714f103be0c2818111fa28a4009823302b2027a015c185030223f4514801304660a5c0bf8a1106c217c437c860902ea0d6c0aa815b00562a143af8dbd0eda225444b94dd128203bc0da80b5030e097413b8a58805706140c186270056363a0acc185030223f4514801304660a5c0bf8a110b320d842f886f90c1205d42f581830f06355ca3d8799105e22543478a850c4e00ac53c8d750a220eec2ec80f706da159c05a84c914fd04c61b085f101121be43048101030a05fc0c08183021a23cc4ac8a07052e08cc0098131143e189c348802b142636ac0ac87d3036505660c0818502fe23cc232818312b214442f185f51aae203c04f83b900d20e2c211844f142d04c60bf818303020404044810d12b20614479801304660a5c6de8897128206ca096c709127d024e080808901320d842f886f90c12024c316812d030a05fc0c08ab311fa28445428a79046e119c6de8015112a355c035809e825b0d842f880890df21824080818502fe06040c1810d11e6256450f8a13046e119c6de8511002a22546ab880f013e00241dc409982fe0604795810d1441024e2f883610302024c40e8a868127022408085f106c205fc0c0810d103a2882044c1010be20d840c2818101322a0c4848089046608dc516894b0126207429540938132022408081811506061448482371296024c1198a2d045229441a0817f143a060c4b58513025a03d406c819f14e904b604c8089129e0df40c08185121208bc51f8101150608dc4a58651152e15d4230833d069205fc50e81750f2e1e64582886d0e56168c0968aa0825f05540ae94d501e9024e0c08185121208cc516822914a208bc51f818312d60d842fa8365001a005404a8093151e18ac0e68697040608846dd409d86ca) (q (ReplayFast.packedGroup 6 0x17de2fc8495073e3b9424c84b9040216ac2fb82d90306033245cc8b921ce095c8a74a338af61322516c4eb05b238c47168df9285e382a514c4e5078e0e72511c0031b11287613c81a0942306341aec35d0f8d07f610281fd05ad20563ef88151421228e15c88a2942300cc458c8b122e1205640a8a0f8066274e8bb89578c8600c489f4815902a17f4019894d04b225244a7c829103b1f2c3fb881c929b00c444e494ba1f2190c878466f8cde0dda49fc93f090925261bc837707de0e841ce839b09962524426848292931f0c439818d031e1abc0d481e30e4a068c4a2cb870cbd24fe8a48535221122e612c826121b522de12c881c9163190c451c0312271223600590fa8fbf00cc446803300161f7a44ed1490c8644c23efc7df21f122665cb83768cdf20a437487f70cdd224e00590fe911b458c32180312269221e3e1881f10e606341bb86110d5921f672d86ae90f714d415c93f890cf1d2436c48538f921fd440ec18d0cdf06a4337481580662036892864300624472404c3c507351f8e895849d224d1f86272839c8fbf190c01890f08ddb126c71684a90dd91e7e21b839e8f07438432190d88eff15ec16c47718f861dbe3f693e4898f0f2c1ce44c5898e1794262476d84b206323b2c00b21f11cee31f864322851bb60c1818101aa37d2345c4d50ca70af429b93f08c6f1574015463184b218b615e853727f117a6a0f94210bab146c1cc4563801643ba2b0c7590f3d14c63af894c8a5f05ec59c452d863e0a12295c17b0ee108d63ae823489fb165c45c436782f60d9a230c4571ded05860dd816088532fec6b2442585ba2a2220ec3bd18bd106628888b088231d7431b415788d2055a1fec29f1bb50fe61088e6087e711541fc409d855a0272039c51300e50df615080fe867b16a455b433b8c0230ba19bc69928390c8e34c83228663086434243138af2219a177c2ad10390b561948f0480cb0bfc03242b78c0a37b215ac3311da50ace1988da484bb2fec6b0421b8a4618b2101c2af10a507c628c8b1883b30abc44e41b58c0e0e120c8c3b306ed057615580fe82b711bc05741598d2218c20abc5e70bda11ac2618382826315bc1fd412f8ac6176c2b0412b8a1e182c375410185fa0aa4077c7370bca1be204ec51f1039026617b87150e6d024e115868c8113459c8c3841922e501ce14d86ea8057178c0bf818106a6040404480730216043404e83f30132024c2de85c10b2a285c0158a2305c61cac4639497062606040c2817f11e6198c33a8f87143d00ae0bf8181020202741f9808900e604340858099012614bc2e085bd0056060c4ac829b030a23cc3ae817501de1c3432985fb142a19542f08067009237741fd803f108a374415a812a81df0d6c2f5873681330d6c2f586fb0e6e3cc2049c17f0302040404e83f300560224039810b030604344ac8513030a23cc3ae85e302ea0d4c07783330616282c0ab809314461cac464887908ce116c50f8a170cee3e4c3a9409380561d74080808900e6042c086817f030606044ac851301de0ccc04e83f30612283c1858a0b02ae04c43f282b5066e06144798175013221c4a4b812f142a05642f0864f0126287a0acc04903d104be0bf81810c9a04bc50f415782fe06041ad85eb0ad615a45118a150ca61cda097c181030a05fc47980938126067c50340ef82fe0604080809d07e600ac04480730216060c08689590a260614479875d0bc60d4c0778897025e178416f822f026217242b58569144628543268a1f0d16198c32987528263232c0bf8175030217643958099144504be0c0818502fe23cc0ba812f0bb211842338a150ca2287a097c17f030204ba077c02b02020224039810b02fe060c0c0810d12b20a6c0c288f30eba05d409585e101de04be2b585691446195c50a40ef820206040bf808900e604340ba802b0eba042c0c288f30306256414d812b0bc202741f985130bc60d4c0778a230c9e195450f8b610cc63a3c3a9412b85be08bc6b940ef805604040448073021605fc0c18181021a256414d8513030a23cc3ae817505c61cac6b988c9046e08bc43c8a1f0bc211843288a14813b00ac080808900e6042c0bf8183030204344ac829b0a260614479875d02ea1c242cb830f013a288c2b582e30e56232446588791ae61184233822f142a287c32885e0813b01cc18780890b2e1c240158101021605fc0c18181021a256414d818511e61d742f881750bea02742b48567142a28643268657143e178411b82df0eda35cc304860b11b2284c3a2874306f619a435983d3142e0e5c50d409d82020224039810b021a026418785970e1200ac0bf818303022564289875d06c205d41a98819286e1d0c35886b5050a283a04cc181030a05fc479846108ce28543268a1e80e70224080807302122acc0958101011202740398109030215a453d856714fe061447e8099150a00ac559806b01dd04ae0c08185001e23f2077c185030223f423382370536144c2f885eb013e1e0c6ab8799112a03dc6de80b50c1613241bd8a78813b06140c08089020201cc08488fd01322a1423382370b3200ac559829b0a261d740ba85d928f6003c097809e813306140c08089020201cc08488fd0b3200ac559829b0a261d742f1817f02ea0d4c0ac80ef145202642ec887110f251eca478841119204c4519822f0256) (ReplayFast.packedGroup 6 0x13c4220839e9e43001c8bf4f1f80023fea78dc007222d3bde24e8ef69e33190c92c4f058afe156a77bc25910a6221c42a87ed090603941274eef8c764d3a769c0e118ab31541294ebd8c764b426dac63b25c12d666da8b589d77190c9854eb789e210fc1cf4eb58bf21d24547871b087e10cc39782d8954308445504eb3a61a18f49b64eafa67e3a9631e93c69d3b36f4749c259103939ce31e911c9cc318f48a64aa1842a2a8272dc00722913956003914c9c83001c8844e3180063eea59dc007229d230622884430442342c7158e1f1676230270fc451088608846858e2b1182007c1cd4d0789ae09ec6838d669c2321544534dff800e44da1e4c4e9079137b60aa94350909379e00391669bb7001c8b54dbd90ae20a45904db5893e2c8a6d9c007224936c6a1487849b57001c8bb4da5800e45ca6c9c007221d34061958d009b07180c94b4d818c0618149724d7b908221c26bbc60525a535d642a88529ad317f499d4d658bfa49326b0c5fd27810da624e8368901b20349f64d5980164782697c00b2409344600591ee99fb12a44434cfb8016421a67cc3a100511c8e3a4872299e3162c0a6478b8f161fb2676c00b20f533a60118b8b0051339600591ec98bf127c62f4ce1893e12748e94cdf90662322666c2590572079c73948cba91e232a662c00920bd329612c82572365324e24e8cc498ff06a44444c7d801243b2630c00b23b1317e24e91b298ab044c3d387f4989f002c8f141c983923bb413582d6985f001c9124bdb800e484a5cbc25703192d8600591fe96bb002c9084b5984ae214a5a7c1a7053e068a59dc247165d2ce615e8de684d306ec71541c9839209a40ca4b3784aa063259ac5af02dd2cce0d48022965f068c593c1a7053e073244cc49d11312c7e06f93f0962f4ec431e933295ef18f49644a738016481a528c00b23f218f48f64a2d893e095ca544a0f9d7603024abc0eb04c212840d780c11d76074a4a4c0032459251600591f482bb0574013480d9ad20de2102c20500451f7e00592468edf08f416b44f5835238aa209c49d093e473a206c00b21e9081607e80ff0a4a009a064c5db0bca13d202ec05d04aa1f7c6f9876f021a17f40198273019213bc1378af7069a0bec17e8205050a069c0d281a9101a06343e387f30972126c067801b00ce10342098a2c89731ba4a5483a107de25141cd40c9821a09541b685f9073a0e7c24a84991dca35641d0849b097203242d582d9030a380c01181a90dd124fe87c88a380063f023b7c03300621dbc58b8b1f093a255a3b7c02f006200cc52885fd04aa24fc8c0917d2222452c44388a30edd24fe4a487ed109a120c49f824f04a2039453949498bfa207c4a48a0e94a300c40198255005e2942591c82710aa2c86a368376962f45dc24e917094a3449c3f19125223a441443d911e949309bc17d80ce93a7001452848b1801643c2376c3b30dd91cee39d917b10cf190489b46ed835e1ba2093cdf305ad0446093811084bf37cc13741ff8bf2219a0a1d3ef090501762fc805d09361bb40a18b1704be22c452484950066043424b80d3006213ac0ff805b00b20b6458384330d2619f4387865e916300cc4e98033093a22c258fc64322712c6615c87f701ca094a58bc0330062274c2548782946709ec36cd42f028b53246b341438bfa1bb424d85f91466097c06980d1028a050c1018033162e125424b85a90a36157c16c84fb0db200c45834b1780662c5c58c89d2946728cc4498a33001612a486b4b1d80063f2258cc49d11192c5e8b5849d22c92b9614184af843e069a0e0c35106be07042574a33a2d612a486f46d58bf21b54391871b05ee508a45cc31f05ad20560d38eb5034517de0e381a480bb20543ef805d0066203451f8a49021a17dc27582d9006600c445c889d160e10cc1cd83a10cdd22e60198031113a09644e9405d8fbe20541b685f9006600c440688b9021a28cc02e84ef15c22b941ab820505ee0a140d381a5297206a437494a907420fbc1cd8b138cf2197a572c02f15c92b8618f8ae095ef0d341ac8357050a1b960e681a480bb20543ef80330062203408688b900b904362fc8b1280bb00bc2fe836d0bf228cc2778b5f0de2017458b84890b0e2a24084c109021a28340858af6821b0434372410994b231540848aea962f125c6288c7f15e6160458c405d8bfa17e451984ef0de200bc5af84eb0992125c6288c7f15e6157c02e8b1716332984083911722261b8c88c4b17805e17e402d814f069a0d5c39882850e3a197c0d386771925017602e864b00b201546338c7d14c224dc1708577020e13ca1e4c3c907392c4e272820109292c3e87780031f6d2c1e5838b0da2ea18f489b4b0b913e3ba2584c00b12952c1e31d864322791b662fc86930e92509433f86d904263182580cc4f071a312a57dd1730c76461a572d423059e2b8619081a6956f087c0d3832b0d092ace340867d043e1d42550caa105ad2ac62ed85dd09912abe2f385ed09912aae3a4871a95430a0454cc1c303492a3e2fc867d0c8e1c6a544d10f0c86441a543c00b21e52a0e6228ae901b626aa53dc5af02d929d62fc84948dbf1b7c63b86d694cb299457a80d9136929ce87990f1057243b2532c0e301ba25da519c49514661262528c00b1f65292625c814501a5290e21986930d0128fe0c181810199)))) (q (q (ReplayFast.packedGroup 6 0x50c01c8de71dee376a21ccb390ca5085e15e8e8682bf0f2c31a4143801610e410b814302be11f412e862d0072000c318849d1d3a3fec15c8d991ffe1b4e3008d5e8c634074321903c8c5b001c0018fb90c623f2221cc15f028600dc003847d04ba000c7e48e9d1a8e3eda12ec5fd1bc6131c1e581c70b6218d428c84f6842f001c10b814302be10e400186d304ba18b48968e9d23251b4e80f8643207d18b66f183cb038e068c2fb807f064e38241424439842e057c0a181c1087200e48f744399bc6071c0d185f7086e10e4a2b42178286073c0af8007000600dc30491931f963a7412e900a828718b400382170286000c81890130c63127415c8ffa828709740e38631093a050c7fd82b9259118c68b58e2b162d18b610b815f266a18b432193a28c5b057c003803922d9085e10b8007000618b40a180371f7e0974891462da9b245aa10bc15f000e000c8b6821720650cee97d864325a507761f881dc82bf057c31686311da6190c31f887b0c7e366c2fe83a100060e742fd86d30d8a069419d81c720193b4e31f8e9d0c8621ee9ab8007006e4652318c62d0c6214d4769853506d2214442b80030f461fdca7392f48c6318b429a8ed3093a18c412c887b000e4cdc90ac03722dd3b4e9da82bd000640c40e381a504f23b4c3294f4b903a36f2316c15f0c5937b63fb8007049e094c12c82b9227d3686000901c997f093c6f587f503c6209ca034b1986f232fc58c88288c5b17f431693b30cc636849d280070006519a6d0d2151b420ae401f93369b43368400192f49b434ed424e825927ca1fb43e18873031a1ab40d486e102b118b62fe93b31e9618b46d0849d292600c4320933e9b430af46d08ded10ae1fdc12982791a162dec433462da74253ac24e862d04aa06f4a324f4b9e96485621b85fb07360e7c36986cf034a18ac33e4f4ba42a09740de940b093a3d2aa05c62d04aa519290ad40b29da127490a54ed857a36846f688570fee094c13c8d0b224618c48b554eba5de18c49d0540b806e376c24e86311bda448a9d9d4eb28164f2c9d980072322000c21c8de32099502ea758537057a53b4a778da110a2215c3d1940aa9df12749e354eda9da127401f8641269d53b615e8da110ae1fdc1298279034a06f401f864125a218c49a74ded857a14dc6f65493800640f46f183cb038e524a97ad2f504ba40d2a75c63d0c7253aca018007006e5312a75c03f007253a60039142a9cf0af49fd54a78c7647e2a0ad415294d3fd60008ff4a9cb1a443174be189a62f82a71ccef1546041c59254e18c864e7e31e939e9d9f095c29a8d751d9d3a4e24e8e9317c1537e1d38d9d89a63672983c6432459402e96a93072016085c89654c9a9921afaa6cc2172061535e141821d034d534e001902c99af118c1dc8cd70d1153467498856a99b134c24154c5a32218ec8bd5453a8a6505a90ac6412665451e8a3800724293a1e13d8e86a9870c7c16954bfa24647ce00391f2a97b001c9194fd580023f52a56d4ad274a190c99b54ad8c8218fc99554ab8016485a10bc1c7042d52a69fc863f2579529e24f885710523b3c1f08378a29b18e48a654a58c764532a51c63f243d524e0d18d27004d5216003889ca8fb110c22882211c3e0e6c28b8a4307b14fc69f8920b0c724842a3cc63b24354c4e321863b262551d6321863f242151ce32191fe8c671a443195183800e460a9a2c63b0c864d12a37c6430c76482aa03d4070cc1050e26b849d028650baa36c0031f992ce606f8b38a8cf41049e58e1f22f53e663488f98a7cf3a7490653698c7a4da291ed3e724795186320863f2409517632191eca41f190c90754599fbe00048785447800e44eaa21c0071e4d50d691e863d240950a6000894aa84f156c015541d837a0662a0ac2571039453e8a7863920414d26a0a93390c7e4d22a0ac6410c864ef2a05c7f727f5500e9a1863926794ff63fb8dbca7f7094c06f8112a7f318ec31c92ae9643127459053f7a81a138a318c49d0c61226629b88989b3712746cd83688c6f0d4c2f5835b05a618da9f8c63d0c8249529f7c64124854f9e321920aa7c74f8c31f863924794f8e921863b24a94f6e90593698c764812979c63d0c8648f2970c0011fdd283e507818ca52f001c9214e5b9cb6485a926d1311f2b001c8ff4b979f2a481a1aec35d172d491606a8e38a3df000c7e54dff9bfe48128e9c4431c5623047cc862b073546cea4788d8a353001c8fc51a3a23a001c8f6517d893a341a8a7d20b223f000c80d510f800243f2876c0011fd5436e00090f8a1af000489b4ffb89ae050ca434fe997f6049a7eec00722350be60018da2824f0be4a4481bb059a06940cd8239064e049a7d1c0032075357ea3981bd0336357c0cc4fa180023f7a031cdf300c5340636d86d71a020e7a790cf2124893e6e19287549f33110c11086809f2f001c8934f95800e44e27c6c00724ad3e1e2fe932e9f0b17f49ce4f7984b64bca7b7c00120453db62c6865e9ed700047f34e9d893a3a727b4c0011fd13d9e321920c9ecb13bc1ce4f6190821e6a7aed03d000245da7acc0011fd93d560008fdc9e9b0e7410d86da9e97000c8184f478c7a4be27a0c04714c13cfe00391649e770984254880d87e22032798c64326d13cbe31e93b69e5712a48d84f2780063ee2792c5fd269913c62fe91888883) (ReplayFast.packedGroup 6 0x3b7c72b82571e45072e3e781b0839333840e5826d03920d341a8803f064e0c7c19585d302f205dc006803b006200dc4a3801b0496056c05786830bce05447858a07143e285c5058a250c1e19ac7b98e290836335a4a3c0b50ba6173419f817902fa05dc47980c5018e36b40a88917123e248c2c5858d128e2474493871f1efa1a9c6f783f10962522c39441c982ea338413682a102f205f40bb81c911e6284c17f81ed05ad284e0e5817d04da05dc0bc81c911e6031401b803100762ca4776817d02ee072c136891302f223cc06289170542284c0f082f506d605441248db98b163db2509c17702fa284c4884b2982fa05dc4898917006e067c4888aa1832a284e0c48ac4839300dc0188175039609b4150817902ee006c00e824b050a068c10881db154202bc0e484751652284c5048cf18606197a509c17902ee197c6788303142536466dc80071b8533c60bc81770cba197c2fe8303140e287c506860f03123b7a594c2fd0cbd2c6e23a865c958b39ac50cc0071c0109b61948037007605aa0e5c1cb06520df42ee803702e5072e150947f0395092e23d824a839705e40bb8cf11432072c01d8daa839705dc678817d123e007458d801b158a05e450c8d910542017c0e58ad904da2bcc0ec863503122ca43088ede99e300c401d8d9102f205f40bb8cf11b5623cc785801b003a281c0ec8a210c2218d479e8f8f0952395a6dec2a11b4936ae150814d1b4b179407f4cf1870e0e241d08cf11e15364642e817d02ee17e401b8495007600c46c883a1003a3c2c48f814b029a0bec17a83030b02245c48c8721124e248c35387051f3d36460bc817d02ee36442f3814d11e6286423a83831b3536466c881331b37366c79b8e5109523e0a6cdcd9b1c9212847a14d9b893a127c72e4d9182f205f40bb891f143202bc1ac814a84db0bec1364ce199c239ba6a3c2ff05ae09046a34117822e357e17a94229a8f090c0114ce180163be40038e050072387c780863b1e1930d617f8059029522e614e88b8984f128461393ec95070334068858702a129965328a82970315ec2d682d88a7314e429a8537271114e69c8853927012ce6651867e89f3378427c429185ba0a4258fc58d02a1200e40188d8963b162c0a842918522204258cc7eb11b1092e12580ae962f0c9c11f82d69133148c37840eb887e3a22060c0eb018121ee2fe94e48fc7197432c83010b0a1cda316c57b0a2a16a416c45d5870e0e2464684968ac306a45084531870e0e1428a8b808883127479541c997f6072202ec04300b910e62ce856086ab05f4298416187b652a20acc35f02c1050e2fe8158824f14942ea41138016049c1aa84390c8618b408984410286511c003914122fa44fa220c1130c5a10e4321814306da51f443d863b26a245f49a74113888200dc316843902260ac4082847d00621f8c31d889904322dec0d181e10fba09e40d4829f1b22078c142832b284a0cc4327843f0e3e156c2c0857b0bca034c27b839d0742366c7268e1729420fc483b4899800e463c8be918c8fc7110401b862d0872044c1588143020a11f431d8ec3043230d45bd81a303c20a7c6c8828506565094198864f087e1c7c2ad85810af6179406984f719c2538c00384d7231518b621c8113056218b43f186990c86041423e863b11322c463a48eb71dba3c1438e47e38c8618fc0a1836d0fc651f4a7448998d322f8c9a78e9d25a121ee0a184390c860db4a3e863b26951f8e31d93528c5b10e4220863b28621a6408982b1006e2f8c3f180070c591f8e10c874903c2192c33f462da31a3a7489444418872044c15880370c7618fc0039191232a086474e87dd225d10e621c84410286369400387e2888310e43168143088221ec31e836d28fa4f248be93c690f74d048be933e888310e4316814326764f0c15c8ffb093a4f0221cc44108721a645f1887b1d3a36ca43dcdab088310e431681430d320db4a3e8be3088218f49e38e9d25f111069658e9d267d10e6003862d0e76041422094d702de18b4082827508fa04bc0a1843906da4d0ca3e87a38c7a4f2a21cc537057a10e40708b108c5b001c316803702861e8c3f1d17922fa45da3d1c007006e45ca316c0070c5a00dc34c91771d3a2f8c892462d800e18b401b917a8c5b10e4265839d0742226401b917685e70bcc1674355828618b43d1811305721f8c43d800706a921ee99a917d26650d560a1803706a91f8e9978007006e459a3d1c62d024e050c9ce93a322fa4e82316c0070c5a1e8c08982bd05724cdc34c87e317c64b223f1c1130572050c9978ef726651ea631d93308f4718b4093916326561e8c977939f04425224a6947a3824e050c9ce8ef7274118b6093862d02260ac415e92150d3200dc31882190e92078433f864f0e3918c631d91688c5b00dc8b141138a6a18b408987a30fe2214412980e5170518b60708b1e86ab45b48b3917d22d5049e3168007007e0d5423e80390c621ea424e87e30c0a38b40938b1c8f530ae46de800316321ea43fb83ef27f6094c294827907da069431e8437225206ec7e34631a23a381c3188f2686ab001c1aa4769886e0e6a1aac03f1d3a00e489f803320d6079c3b48857105218f48c684370f3e0e6c26583a1090e0d541ba476985721da46f694b303ad18b63168039000e000c70a91231f7e18c630281268c5b)) (q (ReplayFast.packedGroup 6 0x5dc0bd8059009a07240e780a7018a25cc0a9813f05ea0bec4bc897703a225d40cf836b12e1054e026811b0392013402c817702f6073c05380c512e605f446e817512f207444ba8065053e031e67c897b006a2e2a062c2ff040d029e0be817702f6016446e81c9048608f44b9897503a225e408d804c80b301340ba82a100b204fc053833f0b9a0164062817702fa245c0a98927018e247c3538343016a072c0c3826483970164062817702fa245c0a98927018e247c353804d027e04f405a81c9039e09b408d81cb12260904103426d8b9a0d0c19f817d02ee2444136891303120996132872c84db07240e78207047308e40d1415380b20314026813d0392073c0be817702a609b4489832b0042124477081a2865705f40bb815304da244c02c80c7123e0314026813f027a07240e785d70ba6003448d832b0376124632a819a8657081c12282410cae24944888d03123a183c44a836f101e0eea136c153009a046c0e5c1e302fa01640bb80c5122e01340e4891903a224540cf8911032a062473580351431054e02c804d027e05d415080a7857e0196193876e80b3016474580a70036054c0e58db700c9072e150947e80cb054c0e580a7003a006c02c804d02ee0cac1c1942b00ca2aec5698acf040609b43088adc8657217415081771b7a2ad41a682ff15b204742488d9a82a7016415081528397016415081cb02a7054c07f41cb83c6029c00e801b00b2217402681c902ee00340ca832b05ea072c5768af515d6074456f8d2715e20e6433c432b80b20a8419541cb83c606540bb81cb15960dae0c48e3f1d92096c77341cb85ea078c0ca85cd068e0d0c19f817706d62afc0c48e3f1d92096c39681cb11890dae0f181950b9a0d1c1a1833f03a20dac39588c50f9e1ddc0c481b08eef05dc5608abd158e349c1cc8ac30cf30e346ec81e71da10dae0f1819502ee0aec3828ec90312047456440a780b22174150804d02fa05dc49080a7122a0dac17a830305f62464a3f86788e5306c46b8872a8cf305dc0be8917124e04142e6833f123e1a9c08e89230e0a19e466f87288cf317342e28705096311fc29e436b864e05d455a8d19162e0b5c2c682390cbd029e02c82a1039205f40bb80a70657369455a40a785fe0bd448981d112310166017804d80b207240bd817502fa05dc016804d014e2374052807712ea07444bc82f51172225a053c059014e01dc15fc01b0345029e0bb817d00b2013401680a705ea0c0c49382fb1b5605dc0be81c91232074448a891706860cfc05a80c7033e247c48886a70eae0624132c8c50ff6099a053c5d30b9a0d0c19f817d02ee052c0a880b5018a031c2c5858d122e247c48e89270d4e1d5c46287fb10b6099c258818906de2444010891a809b016401681c902f605f40bb804d11ba244c17f8d7d04ca2472026c059007200b40e481cf02f605d40bb80a500f2013417f8d7d186a081c6d6815107fa18142c6836b05ae0cac38f80a712fe25f44c2898912f21c1450540a7803603140cd404d80b201e40538039005a05ec0bb8973003a0134073c58b029a10540638132809b05dc02c8039005a09e456a82bf01ce05dc0268ad6857f372475483f110623a82073cdc31d060fc44188e76809b002c073804d07363762073c17b02f205dc3bb877b0f261e94073810f09960f741cc8f4e80b307240bb82bf00b21df400d801d12d60314063819500a6261c5698ad90cf20e0c56a836f1c1a001c73b467988ea19e41ac80ae930f2b140f38d9092d71df4029896a8923124434d828492d7052c0a683590bce02ba3bec17d02ee07240e7877d1abe24623bec05902fa05dc48982bf0392074448a819f1222009c292837d018a2a8448b4059857e07240be817703c60bfc6be896b123a0164132c1cf02fa05dc0a58f0702a202d406280c71246163448b891f124e0994a11891884cb1a9c2e985cd06860cfc2e2817d0e0a1ca445f88c510c61fec42d826509620ae41b78dc90efa3dea15fc17b02fa05dc46e82bf12d70bfc02f896b0bce054215fc17d02ee05ec46e81c9039e175c1a38343067217140ba800d12e628944bc81d112ea067c193823d044625c43318b1305ae0bec4bb818903621f3c7768e9711a6223c15f87450462262c33b8986962705dc0bd897303920a74338897703123a5c15c8ec8944b07240e78d5e92d7017c66c41eb839205ec0bb81eb11d707444ba489782965304068467980c22c720f5c1c90cf205f40bb817b11ba08f4693804303d519e60be817702f6237423781cf069a0d6417f82f5060602bc4b9897900c207444ba8b13044507ae0e481cf0bae0d1c19f817b02ea05dc0cf8327044619e44b882d70cc637cc4c389770462062444b87e503d5072667081c9007600c401b896b11d605dc0bd817d11ba092c51294cb0bce11d40a882ff19e128960bb817b02fa2374125801f1716377c1ac8db902a123ae4b58ce1006e00c401d803f039205ec0be83291aaa05c42ed85df0b5e16e4a63815129820d6418180af11e21c7c01288ef11d6239c3828da91efa0f74474496b99c200dc018803b007e07240bd817902fa05dc4ac88db065235540b8824b12de176c2ef85af0b7225b405794cb12d62594334823d0d0638a47b9841b07ba3d7c4b183c30829284e19481191669282e1ee8f7c928f008c14f8d4684db) (q (ReplayFast.packedGroup 6 0x33c24d8242852b3e442f88361030a05fc1ad85eb099209dc72c826d84c212a4579806b126d09960f1836506b6081c11c85f90bfa00b411f85f1030a06042fa818304ca126c067826d052a0e841ec83d3004606a40c587c5054212a424e8e53092a132c27783e51cc50a863218f76852b0d841ad82770be21be40c28365030600940e68295000236ba14ac4a91b1606bc1d98b490d4a2da2136ce2d095237d2132c1e304720d941ad85fd040e00b411f82438486091e2f881850bea060c1d083d916660a52121c1850306009432182f91d0908fe70180071cd908ee2f885eb031e072426441958bc617ac2af819484733ccc3218ef483d70b3ca1341d1806e07446c780011bf1074601b80071445072e70a80071cfd072612a8a3e83671a6455541b19c5e00040038d8e832b00ac1ad835305a105f63218e7082eb0d6c1a9802b005e0b3a0a9c6431d89050625e84bf05b104fe3b18ee8827b163455a411f8b6213da08ac11501fd047629194548237147c24a4117834a08ec0d341158a36148424a40c790260f4a062c247016502a628a858505b1029601780330abd020e2d08759046e19a4a1d40818e221d42032c3dd0ad2014e43588650a7d013602980a506520194034804d0bae0d1c19c85c502f205f40408083006a01d447c81a312060b540b78907004216ec47f890f071a19cc216820d0fd6212a052c065009a05e40be817711e601dc05240a7871a10b2052c17702f20134029817d057e23ca032c053009a175c1a3817902fa05dc0068065014a23cc785801b0496281c50f860f014e1f3c447868e814f0d1c1a181b2814b0194029804d0392073c1a38343067217140bc817d001a0ca40b982b302d6177c2d785b9014e02a406288ff1206243c484802111ea047c47e87090346031c052823f0446198c3a281b312822362063c5d7068e0ce42e286690d1a375c3a240a980a60ca40b58173187216e41cf85df0566019402681c902f205f4054801b049602bc66c80a5047a1a0c08a80c7149a28e40e8811f14f9031e1c680c6822b28f452781d1023e2a02063c1791ebe37343348a5681530e84053832902e630e42dc839f009a05e40be890712060e347ad81c7004d029e029832902e630e42dc839f0b5e05ac159804d039205e40be80a7003600840cf89071206243c48488ff11f20e34339811f007a3d7c7a788fd0d060f740e889010ca223da053c60900a60ca40b58173020a16bc2ef82b300ca01340e485cd067217140bc817d014e02a4062890f1212047c47e87090346031c052823f0d2e198c3a288d110ca039e321853e818f182430682031219031600e80af19b208f451a8a4b03a2047c53c40a991ea007451540a7865205cc2ef8065009a05e40be80a711ea02bc11e8dcd144d029e1d0832902d605cc2ef8065009a07240bc817d0c1e02941258026814b242c0578cd9047a290408f8a5303a22a12032c0a5186e014c026817902fa05dc4798f0b0036281c03286090c2228842938c7680cb05e4026817700a605f4479801b1e160194006817902ee281c2eb85d3068e0d0c0d987d3101e0e441dc4065814a014c150804d0bae174c1a3834302f205f40bb800d018a006c05480651e16281c50d80c70b6206cc3e9880f07720e2c0198448814b014c026817902fa05dc05380c500ca0074785839b014a05e40bb804d00ca0e3c50b40c78c12184451086cd15a103164798c39120d029e265839f00a601340bc817700ca3c2c50b838d014b384c0038e7c80cb0ca4017816a80a705ec026817902ee2564029832902d6072415981730bbe16e4017817902f625944b7817d11b6092c0578cd912da091c11e895b0cd21a0c6f281e71dc6017e302819880a705e40bd804d02ee25640be807511b50136029804d065205d4032829d05f60b5c02f80a5022a05c42ed815080bf017c02682fb02f605f40e481cf022e0ca40ba829d05ae031c6a380a680cb017c02685cd068e0d0c19f817b02fa003403280c505ea0c0c08d80e711ca238447388df11e2062450981b111de1f343828f7081cf046c07380590099046e07380c505ea019402f804d039205ec0be819f00ea029a073c0c506060bd41ac806500be014c0268329039205ec0be80e7033e029c05785df022a05c2073c04d00be014c2e6834706860cfc0bd817d001a284c07388e511c2239c47788df11e206243828728818b017c029804d022a0312073c24b015e11d432f40c78476008a062ca830295029e47188e103a2239a032c1750392073c026832900a60bfc032835f07fa081a032c2ff05ae06fc11c405f809a0454026832902d60204026832900a605bc2ed815106060bfc1ac85b90b76177c0b581a3004200e407381c70cbe1a1434b405980f6068a029c04d0652014c016817280a7013402983290bba0df409e802d02d5014e029804d065207240e7817b02ea05f44a3802311c2067c47181d1022e239a026c17b00b205dc0be88dd014e01844be805f12e6028c026813d028207240ba811d023626144bc81d103d625d44bf803300ca0f7414e86711c9e3c744bb82571da9029e0be817702f6016446e804d018a25cc12180c70376029a062c17702f6016402681c9018a046c4bc819f11d503160f180a703920ff40be817702f6016446e804d02ea065417d806512ea074408d8978814f) (ReplayFast.packedGroup 6 0x33a40d4806b07de013c003837510522fec3e58e030392063206bc0d7009e054c00182391b31054e0e880d7808a17ac2fa841506c20d6c017803102ea035c51f8be304dd035e2f585f5008a1054018802f030a060c01281750742008c0168be3035201ac02283ef009e08fc1ba8829000e1f2c6fa808d83a638b2035c06b1ba607dc0168e0e80d717ac2fa80450086064420a4045809e01ac195803900d6013c0c28181030607dc707803703d6019c0468dd301ae01140a98047009623820a9c1850302060c022895b0092236a046c06b030a060403382471ba501ae0278007011a00f403580391bf901ae035808d009e00e414a8e210226382a046c04f030a06040a9817f02fa372c033808d03d505f601d817f03d6013c0c2818100ce00d40be417f82a605fc1f88eab007606520bfc04f02fe00dc0f5804501ae091e123825a808b06040c1804512c505fe0278153000e37f40bf803b009e07ac70380031b122fec0228e0301ae079c12d4045830a060c4cc804511d105fe027817f0302060c50a80d712c5091e0c2817f0302091c50a80451239091e0c2817f0302012c02488f282a70a8401b8153032b06140c081eb00ce013c00181831e0637746d18bfb1dae079c12d80d70329054e150803703d6013c001800b0bea0d940a982b317f6367ca3e86971a6d054e0c28181054200dc0f58067009e000c0a98d851b3236541f881e7048d054e1508037020a06140c18023004a06a41d08185030207ac03381530c8609c20a9c3f106ea20a43e5815306c20d6c1b2835303063c3c0c68f1104aa09845418e428543013c0038003030a060c6c48e1b17f6380c011802503520e8471682a11b760fc479d83751bea20a451f87cb166d0a8601882be84e306140c082a11ba106560ca88e084b706140bf818115aa28240238912848f013c0bf81830aad06560c0818312b6011c4cc40a58016013a035c06b007602920c8c04f00720caa052c35306b60b4c03585e30bd600ac01f855e811b00dc0038dfc80d717c41b0818106b617ac1b2835305a20d740468271099202940c8819500d63c5c74c8e431e220af4123406b8302060c035825b1d72397c0948a7f12be02ec52c425b80d6096c1a18e3a84b706043208e67048f04a42548a7e832b06047a28ef51d46392c12d806b025229620c8c0a5032a00e40ca8033032102962f885eb011a13241ad836104e20d741a982d10056178c01e8035014a091c6df8de91ba637c41a38dd0811b0d741ad835305a200ac2f183610bd6023401e8035014a28fc13782471b7600045fd8d84811b0654027808d009e001c32080391c690d7679686411de10d1e15d83438952096c628432b800e383a123c1eb009e091c0038e06848f013c12380071c69091e0c28181057607dc7078e1b07e22ef47c0894283ef001c0274191809e05f60038dba811b001c01c8e0680d70ae415d8ec0809f3a340278df9006e05f402780391bf1013e123804f06c20d6c137404f868e0dac0278df9032237140358187147e07dc0468c1683ef17c42f58e3909920d0a035ce6d147e06446e2806b06d60d1c2f881810bd638e426482611e820d0a0c8c34700d600cc1f78e79030a060474283f11b8a019c15b81f7032101ae0278df906d60d1c2f8817f0bea17ac1958a3f1c7213241a1835d082a0adc736826100d62bca195ca3f065600cc6e2432b9c720dac2f885eb068e13241a1804f1bf205fc046806b0656305a027c035009d0d760c0818318ce2a4c05b89e4809f0d1c73c836b071e0d741bc88290f22208c3bc8a3f1c7239a49f6812904c2013c60b435d868e0dac1c78a3f1c7217c42f584c906860604023835d14c10dae1a38e790302060c24d84a924890d1e1b58df9068e0e3e0168dc4868f0dac6fc8347093628fc71c838f072200ac29480351cd212443d0439186d60e446fc4347868e37e41b5c18503060daa1a3c347147e38e40bf81831cea096c1c884bd017225dc21689ac897b060452c8491806e39d47388035057239a21a3c3471bf20e3c1c8817f15e606045308c51085b041c01a8e6887230d6c1a98035006e0b3a1c7ca3f1c720d7612d8e74868f28fc71c835d030606141a381930002363a1aec0331b8a060c0c28a3f1c720d0c046835c86d700041aecd8f0326002473f43479cfe01a42f181810bea060c7428449083627ac54f80b718e50d0e0c28181030624dc48280b711d90cae1308af280bf07cc02f432984b2284217fc6030cc10be6517895b017628ea15fc1850302019c0198190852b154c14a802a85671804a0e42a183d6019a14ac35b06a600f401f82ce84ef095c1ae426d880a20c211dd431047509961e08dce8477178c31b42078d322f8a0f5c20703d600d40ca41eb8476081c01a81ea82fb05f474242439df6190c7a84207848637e41218207048f061c0008c168487081c5fd80071c36190c0018d9884771a7411d41eb8bc60d6c2f5835303d508ee5f1820786b60d9410381910c0608ea0c8c36506b6081c0c8823b805e17ec0bac1950bc617ac34e855b02e908e63218da283230d941ad8239040e078c1b0818502fe06041a98183005a08fc1218f111c0e06440678e4304ee09b20c8c5fd1e1206140c1849b0476091c3e48025104e06446cc424383c60d941ad8207047217f4016823f0302060c1328e25052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1420f853e844f0bf418080fd174a0c0c5178573044e14545d1413585fa0c0407e8ba505ee2e6c1818a2f020e0d5c16d8137016a04d42538490826b0bf418080fd174a1d741ab81fb01522e9c2d98baf026a144c14cc4a7132504d618082f705fa2e6c384830d060628bc083817905b60d6414c83430e8a2e7c334808e81fb0c0417b82fd17360c341818a2f020e1d740bc835705b60d6428281350f6e0ee440c845908aa03f225ec64d173d0ee61ac82db06ae0bf41808303145e0bdc5cd8107061a04d43dd885f0a0a0d342b9856d17462e9c11385dd0a4214744c98b9d01b60e3427186b10d662ebc3878750844f0c0417e8303145e15b45d38565044e05d209ac5050eba05e40b3816500d201c406d8929132602bc058801b0086003400e8b3f173a184422b838d077220b4a46941310e204d42b980b528fe2e8a14cc17911a2235ca0987bf10f204e40b3845b008601a425e422786020bdc17e8b9b061a0c0c517810705b60d642d485ad174a2ebc28286b3044e506446888d728261efc0b3816500d201c407180db12522e644c980af06fa010c05a8134844f0c0417b82fd17360c0c51781070eba05e416d83590cc619a45d486970c9a18245cf857708aa206443583670f6e504c4c98f7500dd05c6083810b159e2e9c2d7817083b30c0417e845d08c603f65cf808f8c9a2ea2037cb9b061a041c0bb835705b60d640b2816700d203fc07e81d9094e17b427f852517562e945ce875d01c62e640378929003602bc59f80430532184409c87af0f661ed4a26834b08c21bac1138ba10d621acc5c78d25175d01be3ae8b9b061a041c0bb82db00de11945c7886b282604e4047881b0532067c59f44d988ba21aca0981390086011c25ec0af12511246248899301722e8a248c0bd016e266a245c48b09222a4c2b38a96892315a42b78aa4891715cc2bb856d1a59119e2c1847102e9110629382af0de910ce35c8742814f166c053442d82f6144c43c41218af61224090855c883b0e3406e84e2864b1b249ee4081864a020220ac757017615c4353895511890b4623382d0868b0a4c1a2441181b603d2204c56b0e590e46178832101ad018e1938062871f1a4433e437f8bfa18ca1b5c46b02e90bae91f91f504b2485a173c2e105d60b9c5cd436596ee15bc5b84361886605d20c7cd7f031d0d7623f8f3928890d6e78a92e7260612a48d3435388824c7c25091aa868f317c9924345817603da1a1c59508aa019216cc2b10e410b5e283886a857f0a6430686ea856702c403fc2b300fa01fc56642b395ae01ec5c842a58456388a074c4ff0bba17b40bd84cb01d202dc05c8ba717362e8c5ce8ba90b26042c28f875f0bb221b45d587b5291e5134417829b0c1604e40958043054a03d426e83b881d313fc2f682b305ae00340748bf5057e1d7c05880b30086233c2cf859b15b601f45ef40e9801a13fc2f6817b0b2603a445d85d900861ed4059879d1efe24aa074c00d0bda03a43af8bc317f22f3c085851f0032005406a8b45126638f401780c485af13fc0bd82d70b260b642ec875f068a2f0c195c10b0ed50b663da948f0f3a03dc1498b9a85af13fc2ee817b17822e9c5e68bf505261d7c3b580f7020a041c3cd948f0bc2533c230817117be01a403e893105a308dc04f42b389fe05ec3ae829b056603dca6e8799116a21b42c98bcd17ea182c09584d90a550ace3ae86e1099613fc2ee85ed001a0a9402188cf1176167c2cd8adb057e2f7c03e80b0854b05ec00680b3054a0acc15f856d0b260b443ae886b28260b5c05b8b9d002a24a216bc41101b604dc082816f0bc10b465e8801512690afe5e6801512610ace1598bcf08ce24b2159c01508c624ca152cbcb002a24ba015c4bb0055015602a8022854306fc0e180d6829f1634181814e852b0a5481282611fa10a5612c82571fb509c61bf80a90739099634c872284b711a41e68384848f16c41c2846903fd090e1ab82a5150500ae0158494847f11ac23b8e9a847700147ff423980023ffa015c02b0ba9018e015806283ff00ac298414180560502054c02b015107f60158b8083f700ac31641f9805622e20fbc02b0da507ae0158eb483a300ac0fe41cb8056347a0e4c02b03f106c601581fa832b00ac6464193805610720c8c02b0fad0616015854c830700ac3e0418180561e020bfc02b0ecd05f6015947682eb00ac16c40d780560b5a052c02b073e16ac7728495021a1dfa035c8a711061b8c03586650c2a184c0d483a1034a0e7413c84cb1acd01ae37188a711061aec35e84cb04f20e740d283a1091501160158435086e0b642c28044809f101440940458cb219841228d0c805700ac01a8045009e06140c1800b000e06c40c98e14805700ac01c806b009d00ae01580d7014a090a06bc04f006e01ae00581cb00570d6c1a9806b00560b3c0c18045030a05d2035c35301ae0d841428183008a06140c985e30bd60d94035855f0ab61a740be85fb0c0e1b92035c183008a0614035417d808a4f8419e826482eb064c0e841538e9207fc0cf867e81af011430180d680d7064c03540d78476023634d85fa808b035c01c804507423a540d84045808a035c035c0390361011602780d7008a102401c806b07de0d940c18ce90352054c00383751bea20a43e58bfb011a08fa0a9c18306ca035c02284090072) (ReplayFast.packedGroup 6 0x14ac56785af0b7616e45d38baf17421c24032401d85fa0c0417b8b9b060628bc03c859100262e740bc82db07de00744948051159e0c3403688d900de01c42ec8463011d01c617e830105ee2e6c1818a2f00f217742ed8b9d0eb22ebc0be85ad0b662e840928ba5071a0e64753406f8bba164418082f705fa2e6c1ab850f0a062eac5d286f50b5216cc3588ba7175e1c243a1406d85b60d643da8773027214ac0218069015d014603c859102f216bc2dd85b90b6a2e9c5d78ba1174a1c243ac830f08ae1184281887910161ed446b82c1027210cc12780510eea1fb200ec2fd06020bdc5cd8303145e01e42c88013173a05e41ab82db08ca007403689930a2201bc56785af0b7616e42da8ba7175e2e845d287090eb20c3c23088191016218c07382c280df17742c885db061a01bc0388ba102fa16c45d78ba50eb2036c065406f82ce1ef43db94cf10320d2404f406d85b60c0c18082fd145e0bdc5cd807900262e740368137016a0d5c00e84650b2205e40518acf00de024404b40a38bba16442d785bb0b6a0df45d38baf174a2e643848759061e140c6e08432812311942ee85910bb605e4038806f17421edc0be85b1175e2e943ac8503103101b62328b9b145e01e42ee85910bb605e43d587b5016650dc4318109159e01c45d0817d0b622ebc5d287590a06176200ec5dd001a0054a0f899280270c0c18082fd145e0bdc5cd835705b61cd400e8929002605d403c816b026e04e405a8047173e01b4006810309220dec558406d85b60bf418082f717360c0c51781790e6a0074494801302ea01e40b58139008e2e7c036859101222ebc2dd8acf061a059c04bc0a30f79024616d82fd06020bdc5cd8303145e05e439a801d1252004c0ba807902d604e40238b9f00da16443ac80910b5e16ac0ca8acf17422e9471b80fd08b61ef43db8bab1032533c28382d113262ea4313820281230b6c17e830105ee2e6c1818a2f02f21cd400e8929002605d403c816b026e04e40238b9f00da010c2c88ba70e12024429e853f02e20f6c5d28da90b6a1cc45d1812509424b02048c30105fa21a4a3d809680db010c0ba809102ca2b3c2dc806d174105960ba8591061a01c45d0817f02fa16ac5d28baf174e1d64384817110d2218c41987731032235c0b284cf0e8505c629e853f08fe0f6c6d48ba282d72e6c517817500f216443d594370f6e218c0598109159e0c340388165174205fc0be85ab174a2ebc5d387090e86135c29e41098b2216bc2dd85b9174e2ebc5d0830f077102ce3d588630f6e50dc3da8b9b145e01e42c8817902122e942958acf0b5e16ec2dc8ba7175e2e843ac830f0e121d0c22d853d099a1762009c2fd060200744948303145e0bdc5cd82db069a177427f85230a2e14942088bab174a264c14d809500d2004c45780f7008e1e6c5cf80a3a99e025e168808e812b007c09b87af0f321e240b98ace803f04140b8401385fa0c0429289930a462eac14d875d0a2e2e941818a2f082213fc2ee817905ee2e6c16d8359069a01a40098095012e007c02cc059026d007e3d787b328261e641a5886b0f120c2c2cd8acf171e021c5d040138a4a264c0098b3f0a462eac14d8517174a104427f813b0f561ebc3d887e70f32533c0798d4501ba2ea45cc862b033e34345c78663061608a4106401d86060c0417e8a2f02f20bdc5cd82db06b20d3400e8993003e177427f85230a2e10445d58ba50eba0a6c051800d016602c4021813b0f5e1ecc3da87990f122b3c03d807d171e2e84152859b1752176422a84bc81470a6c3b58059820a041c0b78ace803f0bf4180801d13261cd41818a2f05ee0b6c1ac817501462e2c0598069001a007c59f829702d602d402c849082d72e6c51780790ed604dc28387ab174a1edc0844079820e042c56785af174d016618082fd06b2028c059801f001a2e2c39a8175003a264c17b830306ae13241bd8891173e1be45d5875d0a26016422a80791741016659f829700d216445178179103217643db948f021203d45d280db00b22b3a051c73502ea0bf4180801d1326010c298800d003e028c59f8297005e0c0417e82db060628bc44d8ba305ee2e6c1a6817102721eaca1b87b710c611640b58ace88b3164418082f705fa2e6c186816502ce036c5d285b108b22e82298c359005a02c2084c591173616d42d48acf021214ae1868166803b0d5c00e9420882314742928490844f0c0417e818101fa2e8417b8b9b061a0c0c517810706b215942e385730aee15b45d18b9f174e16ac0fd8175174a148428e8993173a036c14d81650f761e64208800d002a24a402b80b283030c0417b82fd17360c341818a2f020e0d342ef85ed044e15dc2b68b9f174e060423a847308d22e744948ba91742182c03881670f7a525c6d386630cd22ebc3878752844f114c18082f705fa2e6c1818a2f020e1d740bc835705b6089c3dc87b72826206409b85050a2602d414cc2991749089e5cd830d020e059c0038164826b2e6c083875d02f20b6c5d1850b10d61764a098773026e02d4037849081fb0c0417b82fd17360c341818a2f020e1d740bc82db06b203f45d28227026a1eaca0994370f6e218c0b3806900e224a4058800d08b22e8c28587ad10d6264c22b801d1739116618082f705fa2e6c1868303145e041c0fd80a9174e16cc5d783b98e12)) (q (ReplayFast.packedGroup 6 0xc0c18082fd145e0bdc5cd82db069a146c4c9849101aa1e74039870f174d024618082fd00e22ebc00e834d0122198c3a987550e1e2e9c2c98595174a2e8427494db088d024618082fd00262e740288ba91756182c03f8071175e01e400e806f060628bc17b8b9b05b60d641a68091174a146c4c9849101aa01cc3878ba70b2a025a039c75123aa1ac403988ad2376504c15e813681230c0417e8b9d1756182c2f28303145e05e416d834d0996164c2cd859f174e2e84567870f056a1d4c33d8b8f04560c445cc86d102e6125401c855880ff0c0417e8071175e004c5ce80511752118c00e834d0152147c0488521174a2eac38789930c161d4c3a886630d620f541b3822b0b362e3c33d8ba080e30c0417e8051175200740098b9d00e205d403f851f1756182c051407f803a01c40ba84ff00f20c0417e8013173a01445d4846300de0c0c51782f717360b6c1a680b31756182c398807f0b3a2e9428d8993092203548ea873d0e7e01cc062c3b50d1101fe0bc8359069a21e409a8355112a24a4344886f0cc619a45c78ba100fe349c0188222816713fc0bc85190a4e2e94248859d00b317643da805880f30c0417e8013173a01445d48463003a01bc1818a2f05ee2e6c16d8359069a182403c87310bfa1cd43a98175175e18bc28f84ff02f214642938ba50922167443c85d9119e0d5444a87b5008624a4344886f026e02bc334810700fd01c600e806f06020bf40098b9d060628bc17b8b9b05b60d642c485850afe2e7c5d18ba70a1201c2051c30105fa004c5ce80511752118c00e8585015205d45d285210b3a1acc1b3899280f30c0417e801300a22ea400e806f00f215fc0ba84ff0cc6182418082fd173a118c1818a2f02f20d34398887b0d121bbc28c88950ea22e9443c859d175d01e603c84170cc61824028801d00de004c18082fd05ee0c0c16d8359069a2e9c0498091012e149c43d40938cc60c0417e8013173a01445d48463003a01bc1818a2f05ee2e6c1ab82db06b205d42c48585173e2e8c1b7850900e22ebc33d8b8f012622543d9880f0f3a0eec05a8491001a040a04bcba309fe2e6c5178ba702162e745d4846302f2264c24880e90f3a2e943d894130a32525c4358bab1b4e024c2cc87ad12520034159409186020bf40098b9d00a22ea4231801d060628bc17b82db06b20d34054809080f3004c00e807881232e9429080e9132501e61a68731071e50b443d86c30ea101965d1850908c605e4085859510f2176444a87b51b1a369c3ce8139167e24a4248804300360312028c01d06020bf400982f700ca2ebc03c86770cea0784028830105fa2e8c5d08b9d05ee2e6c1a687310c9a191c3a88b9f070217ec1b786cf174a0e641c6935b26fe0aec98d405186020bf40098b9d00ca2ebc00e80790cea2e8422b80511756143c0378303145e05e41a68585015205d45d285211326166c398864710da1d442fd885f0d621b4420e8b9880f30d34398875280cb0c0417e84bd003a1cd40ba806506020bf40288bab00262e741818a2f05b60fbc03c85a50b4216745678ba1174a02a428d8ba31326124406a836f01222e6435a91c70c8e0e02048cc3905aa01f40828929002a1eb203cc07906020bdc17e8707173501e6181830105fa28bc0bc801d00de004c5ce80511756143c22e8819286e0fbc39a817505ee2e6c18787430d662e94054851b0e62191c5d1849101aa0e041b791c880e311740bc810b0e120d0c2cb84d91742176403487b50ee614ac09c8acf008e01f4494406d8b2e46da032c30105fa004c5ce80511756143c00e8303145e05e417b8b9b0d6201940ba85890b0a15fc038406580a2004c032887b00ca18242f286b106020bdc17e8b9b061e004c5ce80511756143c00e806f060628bc0bc87310c9a191c5cf85fb08ba1a6c0368079174a167440c887106ce50dc42089930e8614843848ba3174e0dbc2ac83db07ed01e618082fd00262e745cf845d003a0c0c51780a90a362e8c1c08993092203541b783670e7e4722036c30105fa004c5ce8b9f08ba0bdc5cd830f003a01bc1818a2f02f251ac2ce8ba50152146c5d18381092203541b791c280cb1794358830105ee0bf45cd830f00262e740288bab0a1e00740378303145e05e41ac834d0d2e198c398864d0c8e17ec5cf869b08ba51ac2d285a10b2e2b3c5d08ba70ab210f40b94051803a01bc18082fd00262e741818a2f02f20d5c323805100ca19345d786f904061bcc5cf84ff0a3e14644c984910bf61b1c22e8ba51732167414680dd0b9d014632385fb06020bf400e8051175e18a459f806f00262e741818a2f02f20bdc5cd806d0d621bbc3628175174a16242c2857f0a0601c65cf8ba3174e117427e406d86020bf41818a2f02f20d5c9ee86f508822e9427f851f132612442ce8019052e03dc3cc81d910d90146323834d00da0142037c2fd06020d343af87590eba2ea45d78bab00a2191c032806d8dde3a3c3a840658c8e0d5c2fd86c30de501461ab834d02ea1ccc3a886f90d8618742fd401d86020bf40098b9d060628bc17b8b9b05b60d642ed85dd00f200745cf806500a21d645d785bb02fa16b45d08ba7024a0f741f68eac80cb17742ed830105fa0d5c284850f0a0614445d18bab174a264c37a86f909da507c44884c080a3117403c859102f213642ec80690ee6) (ReplayFast.packedGroup 6 0x2e7c5d0892917522ebc187866900361e1405a84a680371eac3d89437292e505c6d386b10c121bda00bc01306060c0417e8a2f02f20bdc5cd835705b6006c5d4847708f611cc5ce8929173e005c2e8850f0a0614445d58ba5132607c404e947f17322cfc05a830904660a2c6d8401786060c0417e8a2f0026006c5d48473173e15dc2368ba108f624a423b8b9d0bbe114c0bc82db003a02d43c287b10f6a533c00b85d908c216842ca85a3174a2ebc5d38acf0e1e048200bc30306020bf4517801300362ea42398b9f08f624a40238477173a114c3ae83491756028404e8017167d0076181830105fa28bc009801b175211cc5cf857708f624a4023846d174211dc5ce85ed08a6179c17b8b9b06ae0b6c1a68065003a2114028883506da0edc1f9838d174e39945d24051955e004a00ec7b528f604e404d8069003d006e00985ed08a60c0c18082fd145e05e417b8b9b06ae1d7c00d8ba70ada007423a847108d224a45ce8ba10b2a01445d284610a060e343da886d0f3a20bc05a8065076e0db45574065801a0054081899280a30c0417e801b174e004c00e8469174216542388b9d08ea24a417b8b9b060628bc085856d0ebe17b42ef84530bce05e41a680650f3a02d40378bab0a1e182c43c8819112a218c6d386630cd22ebc3a986fb00a214f2037c30105ee0bf45cd8303145e006c5d380650f3a02d4009801d08d22e842ca8475125215b43af85ed08a6179c0bc835705b61bd419284c30d621b145d7830f0cd20454041946b01da264a032c30105fa006c5d38013003a11a45d0859508e22e741818a2f0ada1d7c2f6845302f20bdc5cd83570f56504ca1b886b0a1e2eac37a83250d6204b45d7401d86020bdc17e8b9b060628bc00d8ba7021615b4009845305b60d345cf801d0b2616542cc8ba517422b3c237846b12522e740238237027213cc3d88069299e2e3405080151325007618082fd173e0bdc5cd8303145e006c5d3810b0ada1d7c00985df08a605e416d834d003a2eac0c08acf00ca01c4494804700de04e4a288ba480e30d3417e830105ee2e6c1818a2f0026114c2ef85ed0ebe006c5d38181159e0194085856d0bce05e423c846f173a2e8428783dd1032218c028853a80df1d7c0bc8047027213cca09806910d63b64289899280cb15b40bc80b50f3a504c43585050a262e944c983ad1719007618082fd173e00745d782f717360c0c517801b174e15b43af80130bda114c2f3817906ae1bd419286f90d862e9403280b50f3a504c4358503173a0f3424c84c080cb17b42f384990985007618082f705fa2e6c1818a2f00362e9c085856d002617b42f38357061e1c242cb801d17561bd4358874311a2504c432879d0a7a02d4028c47d098500762cb830105ee0bf45cd8709061e0c0c517856d0ebe004c229817906ae0b6c1a68181159e007405a805111ae21e42168505053101463a187450d661ad4334866b174a2e645d08b8f010e30e200ec5970e120c3c00e87430d621ad41428b9880371cc400d401d8aee114c0bc88d111ae504c43c87850a1e24a423c8b9c80370c0417e801d1756004c2ef84530bce0d3400d847508e211a44948b9d174208dc287860b08021a3c2ac888b08fa1224a068ba5071a166c26f86b10d661d445d7401b86060c0417e8a2f173e00745d5875f0d0e004c2ef845302f20bdc5cd835705b60d641a680510ea22ebc1878235167e197451785770bda114c2f385fd0c0a180c0e68aaf098202d424480cd174a006c282859d1252011c4674051973e15dc5d586870bda177c22985e70d621f8c2fc8603155e130405a8489174a1b6c36b85050ea6198c0288137020a007c01c94ba80a31ebc3d8944d292e0afc43f8b3f033e2e3a00ec75f0d0e004c2f6830106ae1be400e85fd0cba177c2f384010ab212342fd401d86ae004c2f686f50d621be422985e706060c0417e8a2f02f20bdc5cd86fb0e1e1c4ca188baf27b2188418784c1173a11f42448ba50a0616743a188d311ae217c43c84df0aee0e345cf84691741004e17e8301060628bc17b8b9b06ae004c2b285bd0b9215cc2bb856d17462e7c5d38051175e0c3c0328bab0a3e05d437a86f90b561ac43048ba10c9a2ea43349417003a2352032c30105ee0bf40288baf060628bc009856d174e15cc5d181fb0aee2e7c2e585bd0aca0b6c1ac834d044e2b3c2d781750a3a14844c9808f05362e745d286b317360c3c305812b0a5e22ac11b822b286e24a45c7941700f6198c619822280a30c0417e8303145e004c2b68ba70aee2e7c2b98ba303fa147428f8521173a2eac4c9808f05360d3418082fd060628bc2b68ba70b5a1c3c3a987510d62198c2e4860b018a04aa00ed4970d11004e181830105fa28bc17b8b9b06ae0b6c1a68013173a00740378051175201e40388baf00e605d439985850afe1d4c37c8ba70cc62eac305809300ca2e82039c30105fa01c45d78013173a01445d48463003a0c0c51782f717360b6c1ac834d00fe01cc28c8527174a264c24880e90e1e1d4c3a886cb17320a34685809480e70c0417e807f174613fc0388baf00f2004c5ce80511752118c00e806f060628bc0bc834d1756182c04888790bb2206445a88950f6a218c0398ba5012e1d4c3a886630d621a341a086ea812f0c0c18082fd145e0bdc5cd86fb0e1e2e9c08584b080e7))) (q (q (ReplayFast.packedGroup 6 0xdbc05d944485231d6418785ef052101c63ac80710e8a235c46c8d73044a0a6c15285690ade2de2152cb730ace2dba14dc75910f2005c22e8b6d170e2d1a038c30f062a2d4a00cc59d0eb203d43a288d700e200645a68b4b0ad20a6622e887880e305ec2e685d7135626c44d9836f05350066116859d01ea1d1446c87591ae60b7c4d6801900e103d61878315187901c62ce87590e8a234c46c87991ae603d416f80dd187901b63ac806d045a01c46428c69136a314c2cb856908ba05ec18782df103501b63ac8b5716e20d944c78b7f062a11740bd806c80e30b9411681890532327c66589c5061e165c0bd807085331d6418a829919ea339c4e885970ad211740bd881a8533093496c92e325be127424187610d510a3e3ac828f1956317468989db19ba2d940bd80bb045a0624131428f8eb216741478c3f18962d244d7831505be08b40bd9438851f0a3c5ad8b5516c60a945b3428f85ca08b40c482b3051e32a414c89d8856732b44ee829982f610e2147c59d08fe4c1476d86b919320c3c038413d857604f4245828f053212441738179056626745a18bef177e006419542b38eb21674159845d056a21b44cd8b410f32006407b42bb97722ebc5fb8bf317ba2f1c5e98bed049a11fc1b7935c827b04f414ccbb117922e745e58bbb054a2f3209ec759027a26745f28b4317ae2fbc5d2817b003215bc22e859729aa0d1209ec7590b3a0acc22e813d016a0a6415ac45d0eb20dbc2b7829b132a2edc0bd9444853716743ac83150d723d24a35413d827a010c14d42b397aa2f645d98bbd173e0a9623f86b9049a4dd214dc59d0eb2117414b8299976a266c5f383150d7205ec2b4946a852f11746cd87d50ade35ea147ca31146e28d406a8a45091628f451d831508ba366c3ac859d0d7251aa145c51910f5096e1ff8174846f226437884b3070d08d619185fb02360cda119c3ed03f60e7a115c42f281d046e2fe85f903e2046c63b41fd85e22b8408b81fc8453126424b822789d612dc0ba41ff80123ee20fecdf301ad07e61ba8dfb07c507660049012839317fc1ce839b04b617fc076411f873a047c1cd402b8d3a00aa0cdc00b1cdd066621f8360832b513c050839a8303161c260417f893a537a0bec74f050634120b8c5f900c706940cd81a300c606620b5c26b01ad059e7e18fb31f76044c7da40b198762c6c0584165800e488a0abc00b18f904e68998135800e4802096d2210257001c8a941258bda5102028c1c700a104861c183e707350456277810b893212541cf8ee50b5615ec100817482130b741268425100e0b02083c28d01ba03ca081c17b05ad03fe17881f881fb148c37a40ed8b6207fa074c5ff098e50ac5018de30a2a160c2d8825b02e9039e1e08f64819718042fd40c58c0e3fa2059c157281d02be127878b018101460d183d11122009c23a807700ae0142053d3e127fe0f04050c5b10141029612c81e71bd5028e1408283039102861c2838708d2050202dcd7d0b16067402d82fb02a102762a3871702ea11dc33e409b8052008c23c83d2812f29240684095817e1862049c63f26ad024697882592755023ea4a8d668117531c06740878bf2029424c4083a93604ea03fc249053e035a03dc2e1020e036c723407985e2530a03ac7490cfd01ce22b80a680e31d6416e8709287101bea0b8b190419019e2f68519073a113a032c34d06b2088a02cc3c30735014611e80ae808f0cbc3a8401f896e0e0c24985e50bb60e5c24b869b09f500762ff93f51d620ab49ee93e0803710dc1f685fb080e1004324839f073603ac28b8174802f168422b887880270c0417e830306ae28bc00985ed002e007418082fd0026011c4948017174611ec5d4875f069a0b6c1ab82f717360c0c517801b0ae6114c0bc80510bb21ed409b8107003e01d4567405186020bf40098047125211bc5d08479173a11ec5d48303145e005c5d185730bbe114c0bc82f717360d5c16d834d0b42166c2ca85a3175e2e945d38acf0e1e0c9445987530ea22eac5cc86630d620a3c305830902565044456822b28262e3c09b807b003d011e00b801305fa0c041818a2f05ee2e6c1ab82db069a014402c85c300ca2e74238846b08ee2e7c5d08ba9008e1e142d0859b0b2a08dc3d88baf174a2e9ca67870f064a35144598bab00d22e64147801f0612230a032c34d05b60d5c18182fd06020bdc5cd8013002e014402c8a2f174615cc032801f026e1ebc3d8944d108201bc5d48071174211a403340718026177c17e830106ae0d342d0859b0b2a168c5d78ba5174e2b3c387832518721d445d58b990d620a3c095406f85b60c0c18082fd145e005c5d1857305ee004c028834d1736019400f81370f6221042398067973e011c3ea4065869a0b6c1ab830305fa0c0417b8b9b0026005c02880590b86177c22985e7145e05e40348065174216842cd8595175e2e945d3870f064a22cc3a98bab1732198c147830900ce2ea42398677173e00e45c780470abe08a408288c280cf08dc305941080cb11a42368b9f1752011c247878480b328bc00d8ba30ae6177c229817900ca2ea43af805880cb022c5178ba30ae6114c23b8473173a2e7c033836f008e233c1c18dd480a30d5c51785ed003b02d407f849080372e8c2f685bf0a12142c2868501173a2eac4c98ba508e211ac23c8477064a) (ReplayFast.packedGroup 6 0x92c1018be518f601ec1128293102250dca0b87410b4a1c04592812319dd092e12482ef0a32147c147817b0d6213fc33182ad0ae202f45d282ed044a092c2e085a504fa2bd4146872b119a1d02146c7010246314a125c2ef0a46146462e817b0eb21ac427f8663282e51ac46c845d1ae631a41468649188a1b1c2fd406182f61d643318249055a01842b880bd18ba30245c38c750b4208be22b946a80c305ec3ac866304062f9463d8d13184a0a4c5c38d3b0b42115ca0c809911b215d42bc8d731a562a8c117895100c20884125428f855a0c5418c828f017a330c0cf8c24851f31140cf8c08817b1a9c05e40178eb227cc4da89db13f61d5c2b888bf119250dc14783390632005c4d38b8713d90a3e35894170e8216942cb8701130627e409189d081bb1ae418a828d01ba01c4401827e84cf099c14789bd13be01c44668290851f167414788bf052227244ff80710ab223541ed8849032e27ba148c5710e590a3e2ce9437108e01c44e089c7071a115c2ac83db084d099e5008a0504ce27c42ac85710e5a166c1c6845707b622fc423842680e31ae4038428781b603740b98b02849b164c23f856703521d6c20488c511922c1442d84ab049a099c143887902063d5c1c689f0850f0e8c1d793a684cf319405e89e0849b1d6c2c986ff1f124eb49e888790756186c6c38d3484370b6c06b831f0436093417282dd1789093610d8bad05be315a10dc2ed05d20b8c5cd420384062fac1728c8084070bb41748ba280f7353c5f28c7b1aa227cc6128d4b05da05ec1498319044a165c37f807a83a31d645f589f518520a4c18c822529ed065e1c68457084d062606d80dd15fd058e10d8196827b32046338af318b6320c2ba85a508ba026205ec0bb05261d5c174824d118a00343fd81cd030e099a05cc49b027a00340268163017a02e408489b482c7126c09e818902c616740a7941711a61e640e8845d14ba02ec4b141978c960ab410186f30bf61b1c0cb427d8eb2053ca3585971909098e2cb859d1ab9093604188cb0ead08b60bb817b130107464b0808314b5065e1248697032e07446858cd8821326c44d781091371074625781d0832f092401281cd095e06c20b1ca63152a2ab44b481631519062654e896f152229a455c816386de105207ac45d01e9053e2ce8098827b04f40a785710ae62a6a0a7c13d152615e4698413d8ade15d42bb8aa68203279c22e89de81eb0dbc1fb40ef858e1c7206ac6cb0cee069a05ac643202102663ac946a810714341a2407b8eb250e2036c56f0a1221c442087d480330d4c1a3934680270064009869902c5004e00c86b10202058c2fc869b0d8a1b0c36382030c9a193c03686970cc603bc1a682db06ae0bdc18187350df2177427f851f0a4603541c080b5002601ec04180bd017625a2041c08301ea093466e809919cd03d665b80991955020e8dc91bd093a46d203dcd9b01ea02f403d808301330dbc8da91c5237e09640ce8f12810715cc04c8bd313c232c40258083020d02662b9859d01322ec464c804b061e514c09d40998ae601c446888d328261e6409d81890096265a03dc0bd027a01ec4eb8099194d04f64f48cb919d60a4c08380dd0612093479a879480f715cc05e87590b3a04f45d989bf19360a4c1878419282e51ac03d893d11a2115c57e9413196601f409d8043049504f63ac8573017a01c421c88d111a6235ca098799002e04dc0c489e3020a26644e68b870aba08943ce8c2081eb04f407a8a9d12c629bc05d8098827b2a445368a79027a258207ac56f08ba0dbc07a896f14ee2a2c05d824d236903d63ac859d28d60c3c18a8a6a8027366c18182f705b6004c0a780f5032e31c44dc8c4918ca012c0c48f610fa9053e6348a63136a31742b7804b01721f54a0d813a816b035433180b5029e31ea05ac663016a29c45518aa912ce29fc09ec28900e20c5406e824d11a61ffc13e40b58cc604f413180b7045a02d2131c17913b227dc4f289cf08ba1d642ce8577061e51aa116c663016e08b46998099196908b605b82930aee012c09d87af0f32041c3c48d0b02e62bfa09ecbe51a5627cc6898cc319de15dc0258293016e093445791bb076646d207aca6914ba296c3ac859d01ea04f20cbc5730eb2167407a941711a2234ca098799032e02e40c4813b009631020cbc9b1135e012c14b41898172041a0a7c9b318ce29846218c8318b605ec2bb831502131d642ce8108827b15bc084c45d28d503be39b85e505de069205acbb517da026603891b3020d01c618a874680db0d641af80ee80331bcc32387250dc20d7c1ab8287055e0aa415682a30d2e193432786630bf6065c44c86f10bca13fc28c851f0e6e02641c086fb0e1a1a74389813d003201b40388c5916a231946388c8f1892320c64482df061208b422e856906de164c23f8f39103501c60848071196232e466a8cc9139602d4668410996ea2e245be8b6b170a264405ac45d06de02ec1ae4071845a062403880b519e6338c67f8cf719d611fc1b792e6816b09341848ecb25b24b8c08482630952041405a80b7029e2aa2038c9e113d227544fb824d06de4b62036c17b139626e44c889d5031209347644019851e01b400c807105221ae47758f9c852305ec4c689c3138e062423f8eda80e30b942ce875900e208b421c82911942326c64e89bb08ba)) (q (ReplayFast.packedGroup 6 0x124417c41018786065207bc2690851004e3148012814f17fc05340f58c064fca079c211167103c628e846681c7066c77c40dd9ada068a06dc039004a00cca6540d98b6216cc34240d5847e13e205ec5b10b6619f205dd25125724e5408993d28173027c9b286dd25b502de398871c8133166c04c40b18aea1d7c5c9872a813f027c12b8259239d027e7bc91a48133140c1c6845727ee2062041c46f004d01f619783210e3901ee2d98f9a80e7091434b4071a46a490420d910080df08a42a7817480db0a0c14080d680c3154c1f6404d8572096443e93e480971014301826d0a3a0e22024c82710aa2c8200bc2c901ad00561e081c88027004c3708687055a092434b866302c60bbc2f285dd09fe146428f85270a461bcc35880d5002a005c2ce839d0092012c5c3819f043e08641108d05066e17e434d866107de05cc026822d00c2270c4f589d9130201c41c680e311a6217c271406181ba062465d8aff19520c6c22b838d029e48cc3939236809b035c16d8061009a00340ce81cc80c302f4353824d04cd01362b8817305b61674026941711a2234c58294130f32217c148872b0e02299427184e11602128417a827501e225740828136809b0c6c18a817315d1012e02482ad0de6005400b859d0eb2035435882ef0a46149c28f851909fe17743318249034e1b1c10d82830bf62f8c06b86490c46003402680610ae201bc039807b06320c3c5c78c03180a300422e806d05ea012c523407b8ae20134006859d282e026446888d3160a504c3cc872b0dfe1c0403d8c4d18d60bd409180b915de036c078407b88ba312c5ce82f514b602e4025831280e7267c18c810880df15c43ac80bd0eae22fc464943710f2505c18c89a108ba268a030c59d0eb201844d28c19180e307c149857508ba1764081814f291e2c1418d830f01ee1cac5718c11016e1bfc09182f5154901863ac8319282e235c46c8073044a35cc037806902e60184149813c80c3279403089d880e72f545e480618aea0a62024c2ef0a32148c1ce82ad0de6005400b859d01aa1ac4293851f09fe1774331824900c21a140d386c704360a0c2fd8be30c92188c006804d00f601a403e804917d601cc614407d975a3034039c319044a01ba024c66305de13fc28f85270a460ab437986b1002a005c2ee80610492069c36385fb0c922f8c311804d00e6003405d8049010501ee27f80730b3a1774092817307b601f403d941706360c64573407d9902074406d8b2a80f7234c3cc88d1107e020c6318c6f0ade03d2039c9f513ce26a4080856f0632053a030c59d0cc62e1c0cf821f0442018418a807101ba234c4db87ff051209fc07181731311018666389c9188e33046578287052602ec1c680f309c650343ca4049855a092437986b10cc6005c00a859d0f2a50dca0b830701ae0c3c18c83330f2e504c0d38b95182a1b1c17a85fb14aa19242b9813b0096308a00bc2ad0de6005406a86b105de148c293851f09fe17743318249002e28146948c971ab605ec05d8049034e1b1c2fd8be30c0619243118d39001a11741b780830f2e1e6c3cc8859291a1f442b784ad09aa134473d886c80932e1c6a4859b071a01243ca8847281a01cc20e84e300d2336c06d832702e62cf2024c0bb020e1e1a00bc2ad0de6005406a82ef0a46149c28f851909fe1d6c00b89f713c226e42b886a70eae2314464882f10b601245c3839913e2166c1c684571ec621e2024c2ad0de6035417785270a46278428f89f709fe09240d386c70bf62f8c30186490c4627a4006836f0fa212ac26a9228802f1d6c15686f3002a035417785230a3e13fc124801704062fb468b8c830092069c61586c7044a17ec5f186490c4634cc00682830aea117406b80610b26167c6a98b2d0246284c1824061852605ec2ec881b291e0c2c07b8cf3016e0bd4554404985de148c28f80d51a2e1ac427f85dd0bca198c5c38d3d0b3601246a980610aea34cc32485fb2862067c34d8cc90ab210741ed88611092065a030c457071a166c0bd875b020620645828847281a1cac0cb84df0df60f6c23e85588093115c1c6859b02f61d6c2b5810310322c14423940d0e56065c29984de802f05ec3ad82ad0de6035435882ef0a4613fc2ee85e50cc609242b880bd175e31941768017170e31e42cd838d08ae040c40c8b05108e5034395819709be1bec1ed847d08fe15646474017855a1bcc06a8249017a2ebc17682ef0a4631942ee866303521a146078225034e09e436385fb17c6180c324862318e20034141845d01ae018457c8173002e01f419a830b1276316402482f5113629a2030c36f01b647c45089212802f05cc034807d041a24ec3f48d57013d005606a82ef0a4e147c28c8249055a00546a88d63191202f44fe40158d620bbc29185270a3e146427f85dd0cc60ab400b80611a9e321c68e8015062a0c64058401597e205ec3ac87390cc6092406c8b31002a01ec6168d5d04c62e1c2b3822f1a81036614982e5017605ec3ac85a5282e234c46c87991ae603cc11280d9016330b40cf8cce80f705ec3ac87390cc6092400a8c2d170e0cb46a085a108ae02642b98aad023205ba00ac29317e20b940bd8209044a1a141a594dd0106003400a81cd12a6181403e80b080c3198c17784ff0a32147c2938523002e05ec3ac87390d62092414780610412) (q (ReplayFast.packedGroup 6 0x54421b839b01aa08ac1bd823281ab054421b879f073603c403083ed0466154406a41e9a266000480840f1873652dc078858309d613020a8c437007a034c01981511e0e162c1f64047886e17f43ec838f0d2207a40f880470bf61c3432c8401080e0e6c1e3817483e310dc1c785fd0f3e1b3c2fd41e9817a1e7a0dbc1b70372035a0f2c8c10782389a0eac1f1054603f41ce40bb81764dda0d6d2dd24be4bdc08991f4835701dc1f883e282f317e466941778e4a5202087c2c500d901de03b810e82630f94410410f821e417401c80372152190c84d410f800e41fa047c6e3011e1862072c49d1b39023e2fc88831102209c452808f06ed02166e38e111acd01de301808500ee08f412c810f142206a40bb90ad0262039482f417782ee427431e90b3001238ac82f4177806e3312087c279010a180c08790ad0012417c01b8d0b213a18f4859410f810a180c098810f20bd04c62fc8be30c06474c01c90b30c7642ba087c0850c060396003908081bf00048354085810a17e45f180df217a422c003906b23a600dc86a863d214d037e042800b2115021611e85fd02f217e45f18259026202140d481af01be4a743f787ed1142221c67e849b093a039485c9087000e41948e98037219a18f485040e58bf212542658d6701ca41cc14d907881cb069407281a32106001c830803704420752072c1a305360c9c7d882851be603e206fceff010b04c411e82590bfa05e4508818d0f921f1c3e187a7104e1fcc43b93e5061202141d883af02ee126c14b83791dd21ab435786e705c61c0c2ba872b117e231c46494370ffa201442083fb0c8618ec1ef83e105861d04087887904fe039406f85a682ef17f40bc823d026202141d783b104b228440c687c70fe64f9418488770f92209c3d387c5114217e40bb8495092e132c29481ab052e0de477486ad0d5e1b9c17187030aea1cac45f88c7119250dc3fe8805108209fc1fd86430c760f7c1618741021e037c40b8878835717e424b849507420dbc0d581ad210506ae2658279034e13bc1cd8d2503560ac42fc827b0d761aac38387250e3a423a0d5c5291076209c1f581f9218d05de2fe8179047a04c404283b304b2284413c85f917c605dc2fe8179047a04c404283af04b228440c687c70fe64f9418482b110ee1f2442a882706f23ba435782e30e0615d439588bf118e201442083fb07b6190c31d83e10586121408290b921a2434c0a790cc82ef12a424e907521723eac0bb9086810b09640c687c9104e1f1443a8a1104f217e43748363093602142658495217206947a6948321a1021612c8a11031a1f143e4882706c61ba424d8c3104f217e45f181ab010a079483080072105079601b8d0b03ab427c31e90ba835b001c8308037006a427c15c9092810b126c2fc849504f206940d384ef07ca41e484681ad1532025c010839b000e021483641ada11a000c7d841ab84b2284413c85f917c642e483a9087295e05de0d381a51532025c010839b000e02148324131847a17f40bc83a705520ddc252849b02ee34d41b182590bf20abc5088df7035206ac0d681310996125467d4131a53a1fc445e87ef10ea20ac1ca800907be11540d18131041220f44228843107e211c44a81d50c26199c11841d58fca07543ae86a103d20cfc0f2886b0b421654210870b0c8907a63f281d503d218f421585c50b42168c18e8d7283ab0b7c0ea81e8855f08f42fe8179074e0aa41bb849b1a6a0d8c12c82791de606343e287c7105621d43f986190c2e1b8437386e308be0abc265800b072a0f7c098884327ca2004184827e855f17e436d849521a10aa611e8259129d08f62fc8be319da17e45f1909720f6001c82c91d3006e426431e9094830303341008180804706a401181a280ef180c85a40238052008c03b823d17150a964598d23073d05e60bc82a50c864302152c2a50072419a0bcc179054b001c844429b89de021a14cc2350e923a6c2738a8f0d2606120bcc5fd20ce00dc851417789460e941bb410f82ee05e408742978eb61d743544293852e0a4c2784297806e3c9414b86431ac10a5e149803909e10a4e0038d648523135c336426984d24592147c771020d040615081a281430e6c050839c81670404059428d8bf2045c0d281a725fe0a349668b7b042a35e415081f50e62196a146d2df2606190c97b863d26021e7c3b484cb007a0e8493083e505721fbca4391f68513101c0ba42879a224b6a13ec3bf0fc109a6003922e84cf10ec0ba4263845e129a006c00d000238c4879424d849a098c5f486a717f9098e35286a317d509365d68bab0d422e8a125c0072435074e0e98e33286505b65af816d0b720e7a122ce55243508be1558d4c845b001c90b4225a48e001c8c0421b834e2d3c5978351050901960328b2e84231b8c26b827b299250ba106c34f0399082e89a8203800e480a0f5c2790ac1074689f8007241907260009026833f001c913419b8a9207aa0cbcd0b1c5609e40d48276832b18ec99141898c0a4b1a0bdc63d263905ce31d915482df2f6c8a2416380063ef20a7c5f9162104f62a481b28277085406b4137800e457a057c4a1015d04960039158824715040ba410784b2041a08cc6e30416359a084c5b1183503b683281e7224d02cea2783c3016603b41cd4107835e063202dc60700b5019e29180668207) (ReplayFast.packedGroup 6 0x49940e9c1d316f50c0695182fb801647aa17cc63b0c8649e217bc64708da061438d42998d320a6217ac29b28610bc688682ef800e477a176c603048d04ce25d8132848f513c1e1824707350b8e171927085d3313c94d42e78562078c0f042e587e234d2171c0051fe50b3e31f864324fd021613c82cf28d2021216fc65503c10b6e1d3808e85af127460542d59142359c265808683ab1a442fe87190e2a50247c5405b85aa016a067c7dd00f2067202dc05b23c2033c957864124e600dc6c940cf85c20b5a02dc0cf00b64a0a058c60305bd016e05892a7255a016c13c92ab05ae497c12c824f0fde1fb445087c31ace041c0ea41d384320b6a02dc2d703a6016c170c6032861016e95582e1254e4ab492f805b250608448f042e185ae17fc058943103a502c692f82d700a202c47fb42df843202cc15281a305bb03cc59342db9f1603543ec42d7a4be4a4c06782d72555074e95793f90c82074c95441d58996513c7fb41d396f649ca058c0b10bfe4aac02d93e10782029c265919f03a606a40d281d50c690b5e02d80490f921fd445b928285a3071c1e5837e804303ec010811e823b0dfc08e8142859f0d8c098cd87290502fea4180bf0319016e02d80cf9ab24a62058c0052531016e058929300b6513c167405b81624a4c16892a7254a132c27791e1255a4aac941827b0262359c8cf88a10976033c3f7942f049e497c12a805b01a502c605882d5a3c2000c0f88ff681634a0c92f82d1254e4a9475482d5073a0e8495591e10162045495640b184b209ec371942f1bd61fbc3fa87ed10ea22841f2882710e6184c35e84cf09b60dd4355845f0dfa0bb405842d5a54e497c26584ef23c24ab413d86d925550b4694182d103ee497a168d2a505a213bc95691e104f617f42fd869d25564abc12c863914224aa40d488890c8249ca168c4c7059f3fdc00191e0822b1a6c08a42c39fe2000c8eb42c18012441215fc1750332202215dd105000e475a0aec257141d00960ae8024802711b400942b5a05e00247e3408981120ad49df841b275d0ad6211841f273903562db80d4852f00b487840db86062c7a02cc0590786513c14b842f10ba036a157c661055e197a133c3ed0862099a159c47704d90abe2fe8b86836b180c3f140c5836a342406281f70a3a0f5a14bc059289e10d414b40cf89760abc1c183c3019d0a5e217839702820e0a067c297097613ac1c18389077a0e5c2fc822902ea160406742af897629d41c4401f852e007a154c7c510ea1852153c4b701e205d411f8498852f12cc1df810d0701007e11582a701e210d400f425b852e13ac272825b085e0e5c1138382852f503c27584e504b60a5a153c22b052f03c41f6428d84f604c2099c3c3026501ee390807b0e35044608880d284ff096c25b806106d60e1212dc40304b508fe2d485b107d9007e00f817483f7102c1e788308263051474f409d8d3a12dc2a18496808f3e9c000905a803700fc01e8131008e027401c801b000e441c0899130803710dc00d809d02621e7c1cd83a10996011c8ec92110a6e12049064131808e00e401f8131045609fc3cf81fb02420f0c0a3d44328b104c6023803f240200e40a34047803600e4098804704fe08fa144c641245509fe21b840507d9011e098801b086e00e413f80470f3d09fe02c823e849b4774003910a847f19048b080072455011e01e809d08fa006c2d4855d0bce179421b839b047e011c1ec423f8036027423e85a90aba15ec1f4881281ab1b4469040cf81a603540674131807a006c01c81310c8208f67ee91ea84633c6c8f34131813a10dc00d879f099600e411885290a6e0fb41f7866d1f1a04c2118c01b013a1e7c26580390c8208c4098c131220508c604e801b086e0e6c1d084811f1907e600392e08263044c8a8409d813a04c20e5c00723ed027604e801b0072072a0f8c6051fd1072e0e580070c8246120e5c641249105468328007210d04c601f809d00722e5a093d14b000e4862091c0072231040e27584e501a103c62a58122813b006c21b839b0f3e145c27784eb01a20fb42a0809d02e90346203840102e9027623b8ab28037011c04e85f9086e0e6c3cf85170036154c2a88547024e05d204ec43707361e7c28b84cb074200fc01980d1007a00e4a1885fb0be635ac04e83ed07de11c40788407080a05340ba83d901d603642d986870d2a1934328871f06420b3c7f4835705e2129c1428ce90352054409881cb02064bb493392e3022647ea081c10303ce42ac83b8a2d2169040e08194a12389072e7f490cf03f24e340f394a0826309340e581f103f2079c85890d10262432a0fcc28d260907c61ad81e7216212a483a41cb83963c4c250849d03ce41c20e5c483109e213443a881f06e2185c8e081d325d1054600c8151263e4b3498791b104ae12e20a8c483109a207c1b98138828f001c899409d886e0e6c3cf85170aa20272068c43701a20e6c1f685470aa21e7c28b817500c2049e11f84f681ab0a9c2f440d181a210dc01e803307361e7c0e5851708e203c414485db01d603642d9808b0d2a193438f82a70721034621b80d506ae054406880d3024e0bd4181814703e20e6c0e584710e3e1d2c0ba41f1886e049c1f68551073605d41e2941e82a310dca5b839b0f3e03c403083ed046615ec1de84c081e30e6c1bd80f081ab))))) (q (q (q (ReplayFast.packedGroup 6 0xaac12141c5838a1bc2113c4b3044d0c16686826c80cf177403342ff880a0bfa084c46b02110116235804482fb0d3c0be42358d3608d205fc115017d07e63218305062a07e218dc0071ea907e651481f9285a17e434d81c502be0c6c18ed46d22050c6e18d863921f90c6e31c9470862b08645bd8115054a3e2a0fcca29285a17e434d81c502be07e4003863921d90c16a16869b060a450c8788639227a0b447934305860a0b441894305860a0c4e0038fa0862344ec00392088453058c87a406f80de1514114430f80024032073c0e706070c0c00ec6910039071637a945503890c2ea1e8fe28613079c9f5400d801a3eec183c0071fc10c160e085f728ae3252181d3e127fe13ac226846d00390366228868501b21d2427c43019c222e0a14cc29901190bee170903e85f300ec00942f184ae127c37642e98c860652171c63b26bd0b4e12c920c859f2154a6642c3a69e00b4a0083f121490b061f8940080a7209c42a837906ee120c24285930ad2140c22e80528577103c0ba42a99922359a126c69d0bf6043434e85fb010e13ac15f42318d3a0b0210dc46d0891082601890b283db098461341b3893e12748e84181a4e2006c93c41618002404a061c4a10185048e964801b25a1044630184050cb9041e24d847f0221040e82e811320a9034612c82b927d102f60818cbc815f12dc133408581a2192405e408184122872009c08505e202bc0838081010a004c091821911122dec14182ed164e0d6412082d303c1048e0408013010a00dc02d8603048e048c31d911482af1a6ca0241078102016c083863f0601048e000863f1ff9043e10c821a820f02bc04080850026016c05f8160816302c45bd40af80260054057801300a2055c18540af806e0212040c081015e021402d8107006e3ca431d803704b2043c0048123253d043e0f59114820f0c74940408180260b840098085002a02bc02d863b0102041c30185f3048e086c10c92bb23ca4ac410892b4820f4a2405fc2190c06091c10d408186da4ae46c18080815f021401b82ba810308641238b2f03da1a5407981e101d6020432d408580b60b3c04282e10025025654c8d04810b0c24009805b010a02541838f19015e190c936927b24ee08448ec40af80a2190c171409580b60c1c042801300b6180c12380bf012a190c93691d9233a49ec6528ff304f602ba04ac0a701420e843218094817f180c12382c2812f1b8c0d78618812b49b493d8ff324ee1b8c08381af01290216009805b0c4a0ba2009c013010a004c18a805a8027025c02d82cf0026025e19080968043105c1984013812e008405f81570d320e2c23e94d7021e1d2468582211c561a1433f84450d2a01fc398871d036603fc2ad801301920c8a087c2f900b5025e087805b012e060401b80bf06363a741184097817e043c1818096821f016c92e8305004202fc23e805b286218ec321926524b21d240a78b7b01e6043a010c0bf00420c4c02d824d0c7e0bea126c05b061e0c44004824d006e444c1d380e5222d093631d8037222a07562fe81d50bf508f6162810080430aa4010805b012e06060c0863b253d0606940812396f6222413c81a91422096495040978246016a010c05b00420c54042c03704990086010805b0c7e0b3c01b823c804302fc19280bf06560cb402d80211d3a4a1c31d80852511008605f832b065a11f402d928b0c764ae410c8b7b11122d3c13c81a904ee28448d082550042060404b40218042086a196c32d0c76016a196d42d03aa0cb474e9288865b00dc88b92b905a23c7a195c0bf0607016c3218302864b4afc74e928c860749b474e927a855302fc92d925d0552498c02d926924ce190c92c863b24ca02165bd888903520212154c2a900b650b4192830324d50c96a16863b03aa4992154cf1900b502fe05f82a900b60ba6321927485530aa48f140bf817e0c9418480bf05d20c9608a82f185e20c8601b815685e300dc17842e980b60ba4188c64318c10ba617a81238c8649c205fc05b017e048c93042a9806e001c8884123a566190c93a928504b218ec0f592b0817f02fc188805b017e048c184863f254600dc004911a8247016c17480bf060a048c190863f02c24a3c10c888916f64b040d482a504b219fc0c6868705510c8605f8308863739048ed412380b618fc95b40bf80b602fc091430f8012446401b83078c8649f2091d1e90c8649f401b81228583150ca2540bf85d2016c1838037017e442c31d9295030a002494840bf8c760c3c16080371d7e3ca418d83a7063a096400480bf18fe445218ec0370012442218dd281253e0c6612c81eb911207ac5bd42c1806e0b02187c037061e061610c818485df002417742c185824972183c05b060e0c56321926e860f0ba402d83070c860be492c927724e249ec93683a704b2002405f84f5220d0c1e174805b0c860be48ec88c1000e2a220c2c69d0bf6042c275810d034e086c5218b4f057e0614142872f060d0c4e00591dc82bf071c0af431180b618fc961430d8432222433f861f0bf50ba6174830d006e50b49fc81d3061f445400391e4861b0ba4184c2cf00b50ba61848d6f05d10c2e7fa910c8613016c6b7942d061249d431d92b103ab1a44a1f821903aa50945a781e103ea035a184c63d25620b447fc800323c50c1e5708720860b18fc93543038c72) (ReplayFast.packedGroup 6 0x50bc3f782d50bf500960118039004a01bc331807b26d101be31e866300f601bc989930c80df01bc331807b0c764d02037c27b0cc601ec34e863b17c617ec96580871ad205b499f84cb0289019e01c8022804b198c31d80be80470094037801b00f6007c0338023038202ac8c88641019e44f2055c0250046015431c80aa821b18f487840ab80de006c03d831c804b01bc00f806f004a006c011807b00ce07040674025804a001c037801b27e1019e34d84ef00de006c01181f71d9a0e7414d8d011dca3fa403383d880df01bc055810d00de02ac87c80ab00de1ac40118055114501be03780ab00461ac402a831081d34efc37193c6817f05d43d19402804b1a745f180238046007c0128023015602fc074893e821b04548bc40bf804a02ac011810d22ea06448bd80bf10cd043601280ab021a097a054c00120050096011801f004a01be0558115015100960118025003f096c00f839d073e10d40c94025804600540c5806f004602fc01180ab004a000481d418b8cc601bc01180ab004a0c42073c0071fcd01be07380230316189401180ab04fa01bc2fc8247252e1904a2192048317062c055810d02ea4f2a0c5c0ab021a18e40c5416da61a4cfca17920481cf1ac4011801301ce0c0c32086fb04ea1ac4055930d26764cfc90282bd0dc6055413e816d0de22c52073c0130d62008c055810d26e609d49a182b902da490c9e7827d01ce055437893c50dc62c52086c69d0219062e31e9342821b501401140a9800e4902011c0ab0046006c0549149003608b2054c0ab0046006c054811522f2043401d913722aa43e413d818b0c8245ea0c5c01b015600ec89b91250be601748bb80a520c50436011801b002602ac011801b01524494086917b057a062c39d410d803602ac87c85f3021a0a6c8bc827b04462dec10c8889169e06a41428277156e43841188198844702ac00d85f3053645e413d8087099644dc15c94871ade1fbc8b988a11ace45da054c023003602ac00391f501520944011803b0156001c00d8641240902a6011800704a202ac01d82df0036490c34e94910aaa52d4275923f005e0004842822303ce2abc9f580a905b10946011801b0026094415e800703161904130418b96f60864444811504f20a7c0d482530fda1f0c0c581e30a5a0782130c01b01564812128c007004602ac19180ab064e0b7c00d8013057202ac000832b0036466c7f3825705a2094491d87ed04c248fa195c01b0156088c921432796f6222413c81a9003609dc00083270446466a193c01b2485088e00d82231fcd0c8e00d922285cf1f243fa818b05ce094a190c2b103c10b7e00d920484c71904965425f8c7245ea05ec63d25ad008e12f80bd0046098c01f92550c82482a131c25f017a008c01f86390c7a484212fc007017a008c12f9191007e190489e425f804602f4003803f03bf18e431e914282eb1904a01410b800e4552066cdb323e902f601193e3004602ac0038083a2f618e48ba4023804601ee2a9869d0bf60a6c65e87f909d601ec05480bd085e0fb2011c2df0d3a02ac08a810b019a43e48a4912522f209ec583808304c64384001827700463f02066c0ab05be0c8401d8013000e421490b922323ea020c8cd825710a61e3c9f684a9247d020e01d869d021613ac2728115046205d4041808b067a01ec06d873104be0332041c22f283e0f141cd81df01050c86055800728690c460038f6a841b045c0d2820d29710b7e0188033015650d40038b0c85432d7c53d944883bf010416f821503be349405b82a085bf17ec0d382851b2e0b2416f871c80ab0c440dd9489034a0c9c1428671045e0152188c1bb02b25224a5881a485eb0fc483f429d8c8618fc99442938c7618fc9eb42278c8618ec31f93528427190c31f92d683570f6c0d541f9852617ea0d5c63f298901961ac8064830b035c109810080df516c037416b82d60672055c0ab05ea02ac12680ab03f20c440d58227294a0f6c0c2889c844f06ac113800728f1089e0d58185000e51ca0d5c1ab053906462f9945b010e089c0c8429d86420a742658323064b18ec87e43238c7646348948a33231d0c861ed85f3030a252c04384cb0c86450488e8a33227d06ae19081ab000e51ba190c1ab0be6021c6b580071ece483c2f9808709d6043434e86e30c8647b47d08259057e150c2be823104e631b41f08c8a83571a742f98185280a001c0d5863b244d06ae31d925123f20964018885300ee209c41d83f106ea0de41d0849b0736125c20b852903550c4605581f90c8618ec1888321030a461a190c185000e492a14ec69d021502ae08a80aa82b7001c90f40ab83f202ac0ad863f22a1056e14e815a8547000c878429d87b6033c39d415b87b618fc8979197232a440c12c827b14221cec63f94c481570a7405541338c8618fc98c40ab800e528a012c27d289e0f0c09984eb07360094018844d0156056a14ec007053a0004003863f05450c563219020854707c47f7429da8ea18fc1ed925723fa0c649f140cf87f2181406781f31af2196c32e858903de1cda067c60503e608645bd803b019d093634e8be2844708c412641c1a93e06f40d1832703820a1414e82a3106e050c0f9822285ef00048994163800e058a0fccd6f03f10aae34e82f684ff12cc13f42a789660a9a0dac405036909861308cfc8487)) (q (ReplayFast.packedGroup 6 0x47c09f410b82163a749e6864128624f3a085d2230c7a4e1470f810a819b02ac010805500b6033401a9125000e04fa066c02100aa016c01a80cd022a028a066c0550d6203a49c18137014502ae08080a30042015402d80ab019a47d408fc0070c7a449470f92f8819b03343208e9d279a3a941e48eb7057e066c9e740cda446001c01191548157015401080ab00b600d406640ab81460154010805b015600d408ace9d22ee3a74003923e815717f405541018042015402d803b0042015402d80351bfd02ae09b93828147008402a805b003e4bdc05193390c7a4edc0178641277a02ac9dd83c91d6e0afc397813c8157007c85f93b9014a09ec91c40a3803e028c01b917080ab0bb4055802100aa040408a86431fd2004c08f8fe9286200ec109411f9fd2004c74e94310076009208ac643022a3fa40108013005e00ec96a909507e20cec14891ec8207317c081411580423fa4009803b006a3a740e84101804202ac7f480130202190c31f943100764ca2080c0550156190c07480211fd2004c080803b258d040601d932726424c94108920080f7131c2fb86cd00f501560558fe90042004c0808e1f00a904060108100815704540558021029200dc70f86430c76047c99181250c0a4b420a4c0210c86047c01d8139024a18148d141258c76190c1e48e9d269e3adc15f819b004902ae0928021015600d40094125822a190c01080e9023e04940a4803b01d235dc24e860525aa4b3c68391ec8293008408f803b01d2008408f81251d3a190c0e841258c86049401d8188824b00ec092412789422c2a092c643264a04949004115803e045470f80372689045601081150c86047c302801f00764b3208fc6050025045601081870203004c01d811e80ab007c01d934480430bb4080802100aa045401b9148822b008402a822c8203008402a810103e24b72080c02100aa061c986863d26da474c72d405580aa04040108115024e044c09f4137826e4e1a09fcfe923e904de1089222824f3fa497240d9a67e19049e740578886036202ac021020204540938d810226387c010810523ea015c02a4127822a04040108105003e360409381490359049e3028144822b040408a8e9d0226008491f4115822a387c0108126822b0404010813f004204dc08a4149806e00c4a4481bb07f205640ed8215034a035c776827904aa09ac12781b327f905167a392ca827f044c74e923e826f00dc093c16522a904560bd93848147007c05141018042045400f8e1f02010456010801f276e18f499c8037020345c4051c0072471008617680211c3e028c01081010c8600dc29a863b058504060108643006e0652051c0211c3e008401b801f2689015e1e48eb7057e007c7f4948903763a0410c81a500da010414080a302923bb41c8826b05fa053c2628205025e015c2c740878c0a0adc0ce81f3008100860f88021010e18fc0ad9150810f00840438101022a044c31f91fc822b044c74e863f24ad040600f81010c7e4612080c63f003e001c92440e9803e0972043c01f004214e4074816f010e040431f9160820318fc14e922b16f608640aa82790506040462a81f5064103a601080e9022a18fc9b04115803e14e408a800722be085c8b041158c7e48aa010c137022a0084082801f024e04fca18814f0232051432192c4828b044ca2e413f9b6a044ca5341198592046209bc1150042041400f8127026e50c40a78ae1023204fca429472827f044c32193e6826f051474e863b020a007c05d41278042041400f81272862053c57081190c8604e2093c1270c76456a093c63b033d04560108105003e0454a18814f15c2046408fc01f0c862e5a08cc2190479040e6528f4a819f04fc1bc4021803e00842638de30796047c2f685b105161132010c0cf0232049c01085350c86040c90e91ff280200c417a41038a6a2ceca0083f1000e253408140218c86044c29a802123f647b424e8369006221340ee907a80433a749068b7b043222240188279169e06a4845828505ce0fc43a6883b00420f8a093c01f024e007c09b91f7248e096432181eb240d04de00f8f97003e190c8c1827b044a09640038a1118fe44e208cc16f0232190c09b91f124520c64900413782da517c092c125042204da0b6c00722b9046600f92e7271e4e2c912938d285e09ec32187ef263e21d44508889035204620afc1a905cd033e06781458c760912067c0cf003e041408a8535022618ec05d925323f2492c24e82591a1d045600f863b1e41033e06782e301d218ec9ca9227272e08449c940e9803e30bc8ab40cf8c764baa049d03b0c724102043c63f0c764e6200fc115003d01be7ff800323d9008e31e864323a64e1200fc023006e007a033c6430c824dca012c093267d007e033801f0046110c685819104420a94342401f80ce007c012806f0c4a021a037c01f267a18941134067804601bc7cc8067004a48f40378067004a35bc0438a29038a447c03dc5fd02bd01be0118039004651f4012806f26264db2037c023006a008ca3e8025247a008ca3e802500de021c03d40ab837652240d283fd043a0a12043c643017d01ee113933c80df1a740378be3004651f400982b900f6190c9e4407b8d3a008ca3e827b290e1fbc45085fb010e132c32180e90d7d01be34e802328fa4d449a5934f00de2f8c968406f84f6) (q (ReplayFast.packedGroup 6 0x3d66858279044200d400980f5261a4c5498b853509a605242438739109e3e2c4508d67262103d60168e2b0352342c13c82210c864dc49b790a909a63c3c3e288a1000a359c07a936a81f3006414340d380324c4c00c803902b1006601c8019006a034c6858e2b04f206a407c813d827a190c1949332827b190c96440f99c5606a4685827900264bbc99582b904a61fb43e1876d274102de1108b4f1c56342c34c94d700ea1d2405b40d3803200e406987a9003200e432180d3a73e4caa00cc03900d203e40b280350026190c00c80d31a1638ac13c81a901b7002c1698a1081a71a64a0286430c764c8c9a794d106d1006603480130c8614d409e82211a1638ac5a78279035205bc09f81750936006440a834d0e9a0c7c13780d3005a036c6d6871e82eb121442b87f7253a4d5499294df269904fe32182211a1609e471581a90a6a04fc2698149090e1ce442788510d0a20ac41c8417072a0f8c1d083ef106105be7c58739029204fa09ec643027a18ec9a8934b269e0844a37413d8c8604f431d935126464d3c2698e92827b014409e40b78d2a01fc0c180b682db0b1c0c1806d153104f631d813c82d3002ca37416581f200e40b28d0b1c5609e40d4800b05d6284207acf8b192a1ce407a903e81df1cc40774165807234bc01c800b25e5052626983010d8104fe194935481f300e407c41378c8608ea07ac4d30d8101ce17f807301e904be9f6878f10a5049e9ca830921650456002901c81f3052467240e1a61e02ac99c406980d200dc07c40bf80165182034c06923a601be01c8037017d01a601b806f006a00e4097806904ea04dc33182211a16004c13c864101c22d8498540e18a6e0af43298c551826167c18b820f0fd21efc070816881d334bc995406f806e01bc5ae933680df00d40378039005a02fc6858e2b002609e40d481270572094c3f687c30c863c3c864406f81d200e401b802100de190409f40e9806a00dc08a80390026190407492c882673cc4987411f823e4b7a07cc0392691019e0998067261900a61178df3038600a407c851d0135049e093936682b352ac9b1414f9d3a3f6a074c0e925ae4b1468582790d1647b20a4c643128904fe32192fc827b001480d4137807202fe11380be824f002c90f4121801600147f7410f874e0ea481c40b38512480203ec663024e043c085810f024e008401c863d234501661158039078602cc1ce839b0bf216c41f3812100b209c40d3807d2971043e074810f007e03a457b41278c7604dc093813d007e400a09ec001007e449206ec0dd049235e209bc127026e18f47ff4137800239ca093c037007218f431d92ca824b044c877411f81564bda08ac03725ae190c01c92fc821f18ec977410b807e0082080d00300024492079c30f225d03ae000900681d303a401b8a5081d300242b140bd880a180c34e87f9054e177c13f40b5816a02f498440b58c8218e496840b1a9323f1a02ac0b5002a03ac07480b507b6015400f86430c7e18ec0798101052602c49ac410180024504066918e81e7079401b935081d703a405a83db00aa190c31f863b203e4144066904a81d302d407480eb003e1a7c9ec40e981d602d41ed80e90c7e03cc0f28037044d03ce00f873b01625312074c00101d103ae05a801501d202d407980eb04b2190c31d8001020200dc0f59186820344ec0f2934a81e703a405583db00aa06bc0758259051e207450882b110ae221444f827929061aac0d281a7022e0e8439281cd073a0e6c1a784cb1a7e3e4a075c0e9016a03ac01b83db00aa18ec09e80cd819a5012075c6430c764d3c0f2810a81d302d41ed8055003e03a4321863f0c7640848268015016103a605a80eb016a02ac07482570c760f6c02a801503d620740928127208d03a612b864307b60154074881d0942215c44f84831dd2132c9f0901881d703ac31d80ab07b6015400a86030bf60334092904704223faa075c63b0c860f6c02a8fcf2036180c05380e928b6028480c82590dc60e841df881d110a227c3098ee90d0e126c07582bb0711033610c8889165e0904079871903c102d6066860901560f6c02a80b51d3a040408781f9006e045400081d30355045630481f903a60492087c0ab1d3a0f6c02a863b021e000401b81d52319043e0ea81248203190c05580b51d3a18ec9a7810123a6042e000913e820302ac74e83db00aa03a205ac0b5020218ec01b811e816b0f6c02a80b50c7640a41ed80550215033605581151d3a0f6c02a80cd006e04dc087863b027b00048c641378156045474e80cd07b6015408781258c76412208ac0cd006e045431d811f8002456c0f5825922b904561ed8055019a18ec814810b83d6096481540cd8c8602ac0808e9d019a18ec000913f28fa4d3a080c643019a000c90040e98c864072066c0cd015502d61ed8055016903361ed80550c86404474e901c815703340e783db01550336321801f07b6015480b8003240d02ae01080ab003e0084074900500020332074c0e9020200dc00f800321f5040600f80371f8503a6000801f0c76410c0f582592089033601b91268157007c80b80012272474c9a24021819a008402d80350156033472d407b80f603a2066c1f10c8602ac066810100420be2080c0ab226202ac7ca40cd9c3e00dc98940ab83e2028e17680550146040405580cd0216) (ReplayFast.packedGroup 6 0x226009825703d6022404cc53503d9022631d93a880e3472c31d91cd013e07aa023c03b002602e4139804701be458a023c031012e52f40188047025200ec0f5844b00a2027430194310542053411b8a0d14be299c0aa80890dc601c2023d0df000e4662021c025008e010c01890bc812f07ac85b863b2175010e01f8043008e02e48e7937d27424eac24f880d05f1010e06d803f00761a740218047017209cc8e7937d274245ac406812907e2126c24b8543029a29745ff8a5f03d6107c9d8404784e600fc02390df22a6458c01890611e760be2023c259012e07ac2628047013200c485b4099889600c485c9073215a42ec24f841f18e5011e04b84c504b2011c0f5939b26f2112c2098c731ea63d3c12c881d0262215c41486b1000e371c1b1837907ea0262023c25903d6011c17c40978062025c03b85f2812f036c06c825903d6011e0698f3b0c764732012c097019203d401280a10266011c0538033214d029e02a90d7014d011e05f8033008d02fe05380010222000c14b40a780aa4052050c025226a058404b802501924ccc028932f265a480c10882e12669009607a80c9004a042c0538031007600fc05f827900aa028486240f58192025c02180f5025a04cc0888da1227d0446088813780020a8a088c0a700aa405400d803d01ba02fc13c8df703c60442099c02100b3006c02c412d841603d602180c9004a042c053803b007e015405f82791eba028605382590142284400081af22e502fe0d2811704860732050c0a704b2207444f888503d6037481c82e10c0640fc05086e30d560e8430c87250352196c0ed81a280ab0b8402a4025807e02fc012916b04b2037e0f58630804b52f412c81eb000e0092064c0970192037c07a812d0266011c0f48033005e004c089945882670084019803d213a4244089907c825b038401990a081eb025c064820b01bf03d40858031025a3ea40188e9d01be3eba096c03102a103d6096803f04d203d408982f881eb00c484140c98192051c064813901ea008404b803d01922e5c74e920d022649ea07ac20b0193025c07a80c9021604dc0b1810b026600f4003800302cd04ce0038132826f04dc185413d8392455209bc13721fe3a7487d41379eb23a747b44133a2e23a748bb4131a746096424e881d10ae227c6e38ee929021ab47c287250d6e32fa095c001205903d61ed80f5014603e40b1811580aa04540558e9d000e048631d918c81f3015408a80f90649045634c87490432222418682dc81f318ec87640f5812e03d2033c00100cd03d607a812b07b60be40898f3e81eb48841ed82f9245e14d4160923281d3007c06d932b007a49c206dc03b007e004a04bc097003e082c06cc01f019300fc05fd1630167001c9164097817e007c06483db0be602cc04b80d5843202de00f8815284a02dc55b40b38166007c0f582592465034e31d937a817f007c05f80c9a26a007c10140bf87b6007c2f980b30e9208641988075016f05e410d40b3803e009404bc01f000e18c2037c019004601bc059800b006e025c01c93da8167002c00c802300de025c01c92f2812f0884a1880750e921a1411a84e7055501be0378039006e02fa037c03716ba01bc1108121192a00640168e2b035200e401b8023012e1a6ca02800b2486423c92780b303ce0fc460e4097806e002c8f6864123f9019e31d902e804b18ec9184023806e008c00c801f004a3aec01280b716c1009600c80671c5606a46858279004a008c00f813c80cf009400c8023003e02dc3d440258032009401180670442342c71582790352025c01680c90c86036a064cc950be61a7432192d5259e42546bb9405258e0e9c0988d1a812f019c71581a91a1609e4011813714220964321811480cf05a40114025806e008c1ed802500cd01fea02867f01aa1a02012c037016e025c71581a91a1609e403f802307b60ca401240b78c86008a04bc227004501fe01b82130047006400f803902b200dc011406989ba0a32011c039003200d400980231ade01a434e801f00fe342c71585f3280a09e40d4809726564d0499d933f05b64c7204bc2b904a61fb43e18f0f005a01da03fc019007201a401a8013003e03a431e82b9278e00b40644069803200e400f894525dd008e01c8023006e019a011c03900de342c01b82791c5606a4011832901b1008e13192fc8033006401c8023006e03848e9807e8047006401b91d3007202dc0118069012e00e401b931300d1025e74e86431ddd01a67598e9d1d5d008e0348019006e474c011809705c20ba204bc023016e006401b91d300aa4c4a011c069003200e401b809705c2008c98e4097816e006401c8021006e034c9a0931d261a405499f860304b2207442b8885113e03d48d780a70142025c99d40f5894250cc77484cb27c24cea04bc3a1012d034e00c80390042474c31e8fa325e503269f581e7218502de05b8643003200dc8e98ebc816f006401b91d300720512048c0032409006601b8039003204cc00c80d3019202dc71581a91a1609e40488a1081a7032405b8e2b0352342c13c801906521f7a064c01928c502de00c8039016e4ea431d939a816f00645398019007201fe9a28f2e803300e4034801901a603e403f80f51d764d8a03fce2b1a16088434c94d700ea1d2405b869100fe1a1439884450e36156c2f280c90dbd)))) (q (q (ReplayFast.packedGroup 6 0x1904826404fa1d60b848744043a0de41b403b9430804300240028fcc802b00344e98006801b0024003c007297e001c00680150042006c01f80b4802b005431f800d000e03ca00ac007002a006c080401580fa03ac894401187de204a003c011001a001c8b780150c8244d200ad16f007e18fc8b140078022001c059863f0029001e0068011008619040034043802200fc101401580220034003c007246d004600a8011001a010c8a8801b229900560088015009e00040108306809f006c31c824a802b00340ad8011802a19040088015001a190c8bd801b0c7a4642008c015001a0044320800100c9004600a800d0c7a004403d86410036019a008c0110c82007c00d93d5007a4af408992548023190400d80dd00224e6200ac00d009e01b4051807100fe005418e873b0c7e02045ac917521c200ec5bd806b03d6004c13c87a71646095415e81070ca5005600a822880ff01b404080a300fe3a748ca863f226e00ec009811321f101fe03f863f226e45d4044c1eb04b245da03fd1612286464410c8b7b165e328c03f4081803e02ac8b840718c76097a036c01b00da44f40858fc700365272036c06d0c72450a036c63902160c72035c21916f6222413c815e809f003402780010146019431f80e680cb028c032406780024132027c01f007e2e5c027803f003600340339323007a0604089920a80cf04d431c803d24fe044c9084065800e3fba027c04f014600340328001202a18fc8104065801a028c000805500ca18fc8268319209d019602a903b03d609640038fec80ab18e431d9040809f0054006801b01ba004630184050fc6013a006c00d0022451a007c485097e14a4133400d801e0f6c01080110019003e008800f003600847b79148801f00440078e61001e004431e824a808b08ac00a8603080a013c41882010089011e0e3811d0bed00460088055001e011c321916280c30b1c0c24059913e05dc65f40558022003c0238007260d011e008800f00aa448c8b5804703ce4fac15c803d2219015600891f3002200cc007803d05de52f415c93eb000e079c841402f83ce1f243ed87f51e1e075c12981a90101007631e915a8023003c02a805901462c3c05180110c860222008c011005e0054009864305723f048bb828f22e500460e78643160e45dc831945b05c2096405280ad22f2207413c8885034a045c00e81a91f8245cc0e694830dc637cc15680111271016602a800f00b2007c00d863d22fd016602a800f00b2006c31e912880b301540078059003618f48ad8e9d2319016600d801f039e04cc019801500b209e431e918d014a41a202ac00f00aa0184051831b001e015403080a30002190c0384061803e01840e580610036007c019863d219a079c9e9803d01a24ac2030c061003618f48d440618066006c31e80611d3a049c15c803d2529018600d801f007a02ea02ac01f001e073c09980610636000402a801f039e04cc0734061803e073c09981cf0036005402c827900660184000863d200d0186000863d209202947d64059841a069a024c1f500d9003e0079147001e493401f804380420032013c04900d500960038fe4801f003c01292c9223a009c0518238804f01f40914025a97e0094013803120b2016401d9125003e449c89080130a6a010a02cc01f224e448401e81252209009e012801f004e047c05180310076004c00090031f4a400429a82c12011010e160912a804f01f400d91a8804b005401f80a3004a449431d80cd2251009601f80a3007e02a400a80cd0c7603aa007c043004a003c105801f01c2028c013806116b20bdc02c4061812e4362013c0a3014d003e0218025001e44d4032931b235a095c0138609266612a440e8829113e0ddc35683a10dc2000480981c71f0e18d2013d31b235a095c1ed932f00ce404c019909f01321fe465e80e9093614549f6878d0f8e20940c6837906ee06a41f783a101360184013885d1a4e068204cd1ad263600cc84f82571dfa038c1ed86fb265a127c429878f27da014a033c2570dda0bc424d87f9265901960218025001e00cc8d6803d24e2019405e932c80cb427c094825710a64ccc3c780c2801f007c007806700ca44e45ac913280cf007c8d88103235501960078135003e040c5cb4059803e40445ac9016801f006c00f8033045601641398ca5015a0054032803d0296019c883913921b2416c89f8fb9227604a425081af11f6003c0ae409780023f3a022c0450465019e00f80590625010e01f8043003e00940518067002a025c02a90e122ee45c47e0917312ae43e204bc055012e00047eb409784ae005400f8001207240f481b84a1103a227c77482fa80cf009402180a3003e019c04b90dd21c63a74873409784ae02240558b5910a6457487a878f094203047de4089803e45dc8aa8e9d22e1019e021802500ce028c000829480e3007c044902680cf028c03380710002007c04b80ab206d025e5ac81eb204e18ec10440718002007c7e9814f1fb1019e01d801300ce000400f8071027a022681b8e9d207901c60558ecf013240aa033c0011fa63f5c08a80f8808700fc021404780664182021c0250086011c03390df22c6095c06f406780ce095c7ea406783d6019c0954047806200ec023807104ae025c009807101124e6c9d08257094204ba044c07104ae022431d81eb2761) (ReplayFast.packedGroup 6 0x54302803301ee00e400780091f89003e302803301ee081c2f98039001e00247e5400f805205fc0048fc8801b002c0f88019001a011400882b4801b006400981bd03e2003410380b10c7a407c80e90111f72406400f9017004e003a00fc01f03b1006601c800a8027181403140118c7a07647dc400fa03e4064809901d202e05fc808400da29e18f4032400b801a18ec321800f0026002c80d900f1f9e00441269017002a4064103901d203e12846838fde802b032c34c802e8027011c0f8863b0c86001c00c92c926624c2c0cb91ac801f18ec321800f0026011c0f880070032342c9984013801e18ec321901b0022181472281a7034a087c0db81b11d21003e31d864304f2003c005901b0022093480b86051c8a081c2fd8e8103ee407480f8171203206a401594250d0e3f7c30a84d70551004600980192025003e31d8643008e07c40088007003200540168035266252b43a48299011a003c11082ab0cfd003602180410019011e00f81f1002101060f88014801b010c80a800b207e00340238011000e004c2f98d6f0d3a342c715902d008240f430182790352409c087808e808f003481f8047205a008c0738fc0804708840114047808e00247e0402f837a050c6a1802e808f0034126903709a6342c7158279037a40e481e90231ace22a401a87f727be016a021c04303e2081c00540438022001c00f869b0bf6006499594e1295a08d414c8d0b1c561d2427382ab0236054a020d42d2071003e07d85e5001d00c69f79204805f0dfc07e8142805706c40b5402980123f0a011c01f00ad007601b8006803301bc00340158046001a009d1d3000d004600c8006801f12d4045400d8c7a190c81d400b801618fc18a400ba082190480a4007801a002c2b180068017001c0068a87001a002c008873b0022002c006800f002a001c009802b00d1004e8b0863f22a9004601f8033007a002c00680110c82446c8378ccd232900460068066801700bc00880150016004c00e855504ca05b41af8042803b0054008800b00261d2400e80290be61a74003838b285a08d414c817d09ce13b40848449055611a423780751c120614398871d05e60aba014c7490be61a7401e8553197a1b542fb8094803b00fc02340138092004400585f30d3a00340038013003a50b402e8077005252d424d803103ce190c8bb917304b201c2018d137228244ec89f83f104b2033a014c00d00ba010200ec5f307161fe465e8515010a08fc27d40138022002c2f9803f01a9002e006800b007a00ec583400b8022003400e8d6f000e003c00985f300da017412c8077103a20a400590f90c760b948c3401d800e003c0068011002600fc0198d6f00a244fc3fc913b04b2126c1d3866e8027456c0b9801d007e44ca008c00d0022004c0068029007600f439d4029800e0054007800d0092004c018803d00522232021c2cb00c100a6021803b020a1bec0268783071600a402787490d3203bc5728184809f013c321917322f20e9c0729176809b095c24f941510a6387470c805280630034009803d160e00ec009c00d000e2a1c0068007111a001c00a800d0092013402c80130062044c4a54031800e003400a802b911201ac0e3882703d60964018802b20d60b948c44059807e01648889139057246049f5803301d90166019803f00b2441c82b81e70086445c8898259093a01c61d3818e80b300fc01981130086013c15c90ff04b212749f593e503ce1fb44439066809b0034026805900d306ac0414059807e077c89e864123210136024800d002a001c034804d22fe18ec8b8404d809a17dc2fe827900da096424e881d00b10136036804d15f501b6090917680d301240068015000e00fc034917f0c7a44e2034c03300d217dc2fe8279286201448a0913f09a60b5a034c051009f013c89d40518c7a44548c68ccd20d1013e89f804d84b2253c6494049800e003c006840c808f17cc444821916f604640df80b700920782021d42d038e17dc02386c7028500be0068010801f00340078011950e001a007c00f001a00bc1ed80110c06010a008c00d0022001c0f58259112500be00a800f001a00440038051071600ac0fd8603005e010e2f9873a805700fc04440118022001c0068015001e01440ab86030c7606ac8c3918f231a00ac87e806921c90046003800d002a0144007838b03f600448ba805122e6055c8bc917704be180c01590f900d24382017c26d0096101406380f1015d004605e826d0096101403980c70b0a1cdc0da83590609003e003800d111a001c007800d005e004401d83db161100461ed80130c86002c008806b21e1004629a883b10aa2e0c2428393093600441f1402f800e003c006800b0649003e007800d000e00f43b2400f801a001c00780330ec9003e006800f222245c4832803f22720ae40f393eb2301003e0068007009a1d94003803f0c061014409849b001e441c320911b2862445c88c82591aea5332007c015080a204c24d804b03f6001c03682b90c82010c027800f097e050442a8267005e1544837404fa0a6013c167802e8087190412b8ec7103a2f84021406d800e002c01f90f080cf22c4003404d801a001c3b2803f009a445431e9106809b005420288130936001c028800b03f601cc392803f00ce44f4026918c80cf00fc086400f880a204c24d800e80cb)) (q (ReplayFast.packedGroup 3 0x43da004c005000f00340048007003a07cc30282cd001600dc10c8b7b00761f7403c8086801b00fc003400b80120154049863f209900260038009001606e402f400b800e00241fc800b0fba001c1fc8215043207bc06b400b858a005a004c01d000f002c0048039000d00260058605001a17ec00d8009080a0e24025803d018a179c2ef82b30862099c33e848d0e2e1572004c00b001a006c302803301ee002400790130c8240d2007c605001600cc00680f7007207fc302800b0066003407b800900721904010400980160034302803301ee006c01c8009004a3efa004c00b001a181401980f70072003c0048fbc801f) (q (ReplayFast.packedGroup 2 0x3e0058001001e18f401c801b000e0034887400f807204dc00340058002002c002801b000e000c9f840058016001c0018030800300040038009129100060038005000e00e4000400b803a07cc302819d1a2a003c1fc800b0fba07bc09d400f803a0fe407f81fc801b000c003400b84321f72000c0030002) (ReplayFast.packedGroup 1 0x16003400480010c76190c1ed800728ea480c9058023285100060038003000200440078005000e4bcc01190da8023003c0058091000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35108 : (runProg 6 (evenMask 217) (s35108,get4 s35108 0) p35108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h69 h75 h83 h89 h115 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s35108 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3578,Z6796,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u118 Z1139 118),Z5050,(R Z7333 u75 75),(R u118 Z1139 118)⟩,⟨(R u118 Z1953 118),Z5510,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2552 113),Z6113,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u69 Z340 69),Z3797,(R Z6922 u75 75),(R u69 Z340 69)⟩,⟨(R u83 Z1395 83),Z5142,(R Z7435 u89 89),(R u83 Z1395 83)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5636,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6260 u75 75),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z616 u75 75),Z4759,(R Z7066 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1560 96),Z5253,Z7548,(R u96 Z1560 96)⟩,⟨(R u48 Z2243 48),Z5748,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,Z6461,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4930,(R Z7155 u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u97 97),Z5404,Z7741,(R Z1759 u97 97)⟩,⟨(R u112 Z2378 112),(R Z5943 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,Z6640,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z187,Z3633,Z6828,Z187⟩,⟨(R u83 Z1193 83),Z5070,(R Z7353 u75 75),(R u83 Z1193 83)⟩,⟨Z1994,Z5554,Z1994,Z1994⟩,⟨Z2668,Z6142,Z2668,Z2668⟩⟩,⟨⟨Z379,Z3852,Z6975,Z379⟩,⟨(R u96 Z1445 96),Z5167,(R Z7458 u122 122),(R u96 Z1445 96)⟩,⟨Z2146,Z5658,Z2146,Z2146⟩,⟨Z2958,Z6309,Z2958,Z2958⟩⟩,⟨⟨(R u69 Z659 69),Z4778,Z7085,(R u69 Z659 69)⟩,⟨(R u96 Z1600 96),Z5280,Z7646,(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z5782,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3156 u117 117),(R Z6508 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4969,(R Z7199 u122 122),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1818,Z5435,(R Z7773 u122 122),Z1818⟩,⟨(R u48 Z2409 48),Z5996,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3441,(R Z6708 u122 122),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z3675,Z6862,(R u69 Z244 69)⟩,⟨(R u96 Z1238 96),Z5098,(R Z7375 u75 75),(R u96 Z1238 96)⟩,⟨Z2021,Z5589,Z2021,Z2021⟩,⟨(R u53 (R u49 Z2699 49) 53),Z6180,(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3874,Z7010,(R (R Z483 u2 2) u9 9)⟩,⟨Z1489,Z5198,(R Z7487 u122 122),Z1489⟩,⟨(R Z2183 u122 122),Z5685,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6346,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z705,Z4848,Z7116,Z705⟩,⟨(R u32 Z1636 32),Z5320,Z7665,(R u32 Z1636 32)⟩,⟨Z2326,Z5826,Z2326,Z2326⟩,⟨Z3233,Z6556,Z3233,Z3233⟩⟩,⟨⟨(R u83 Z1022 83),Z4994,Z7251,(R u83 Z1022 83)⟩,⟨Z1847,Z5459,(R Z7805 u122 122),Z1847⟩,⟨(R u48 Z2458 48),Z6036,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3467,Z6740,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z288,Z3721,Z6892,Z288⟩,⟨Z1327,Z5120,Z7404,Z1327⟩,⟨(R u48 Z2045 48),Z5614,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6224 u122 122),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u3 Z530 3),Z4736,Z7045,(R u3 Z530 3)⟩,⟨(R u32 Z1522 32),Z5224,(R Z7518 u89 89),(R u32 Z1522 32)⟩,⟨Z2212,Z5715,Z2212,Z2212⟩,⟨Z3052,Z6380,Z3052,Z3052⟩⟩,⟨⟨Z741,Z4911,Z7136,Z741⟩,⟨(R u96 Z1653 96),Z5372,(R Z7696 u89 89),(R u96 Z1653 96)⟩,⟨Z2346,Z5859,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6588,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5020,(R Z7299 u75 75),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u53 Z1879 53),Z5484,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u112 Z2475 112),Z6076,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3531,(R (R Z6768 u75 75) u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3595,(R Z6803 u122 122),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1148,Z5058,(R Z7337 u75 75),Z1148⟩,⟨(R u118 Z1960 118),Z5515,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2628,Z6124,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u67 67),Z3823,(R Z6926 u75 75),(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),Z5146,(R Z7440 u89 89),(R u32 Z1414 32)⟩,⟨Z2110,Z5642,Z2110,Z2110⟩,⟨(R Z2861 u54 54),(R Z6268 u75 75),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z622,Z4763,(R Z7071 u89 89),Z622⟩,⟨(R u32 Z1573 32),Z5259,Z7563,(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),Z5752,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,Z6470,Z3121,Z3121⟩⟩,⟨⟨Z894,Z4935,(R Z7160 u122 122),Z894⟩,⟨(R (R Z1763 u66 66) u97 97),Z5411,Z7747,(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2388 112),Z5958,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,Z6649,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3641,Z6844,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z5077,(R (R Z7359 u75 75) u122 122),(R u32 Z1209 32)⟩,⟨Z1999,Z5570,Z1999,Z1999⟩,⟨Z2672,Z6153,Z2672,Z2672⟩⟩,⟨⟨Z392,Z3857,(R Z6984 u89 89),Z392⟩,⟨(R u96 Z1452 96),Z5177,Z7464,(R u96 Z1452 96)⟩,⟨Z2156,Z5665,Z2156,Z2156⟩,⟨(R (R Z2967 u50 50) u57 57),Z6317,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z676,Z4800,Z7091,Z676⟩,⟨(R u96 Z1604 96),Z5295,Z7651,(R u96 Z1604 96)⟩,⟨Z2295,Z5788,Z2295,Z2295⟩,⟨Z3181,(R (R Z6524 u89 89) u122 122),Z3181,Z3181⟩⟩,⟨⟨Z989,Z4977,(R Z7212 u122 122),Z989⟩,⟨Z1822,Z5439,Z7778,Z1822⟩,⟨(R u112 Z2428 112),Z6008,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,Z6721,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z263,Z3684,(R Z6878 u122 122),Z263⟩,⟨(R u96 Z1245 96),Z5104,(R Z7382 u75 75),(R u96 Z1245 96)⟩,⟨Z2025,Z5597,Z2025,Z2025⟩,⟨(R u118 Z2772 118),Z6193,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z501,Z3878,Z7015,Z501⟩,⟨Z1507,Z5203,Z7503,Z1507⟩,⟨(R Z2188 u122 122),Z5692,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3031,(R Z6357 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z717,Z4858,(R Z7120 u89 89),Z717⟩,⟨(R u32 Z1640 32),Z5342,Z7672,(R u32 Z1640 32)⟩,⟨Z2331,Z5837,Z2331,Z2331⟩,⟨Z3248,Z6561,Z3248,Z3248⟩⟩,⟨⟨Z1029,Z5000,Z7256,Z1029⟩,⟨Z1853,Z5466,Z7813,Z1853⟩,⟨(R u48 Z2462 48),Z6041,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,(R Z6745 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z300,Z3741,Z6897,Z300⟩,⟨Z1347,Z5126,Z7409,Z1347⟩,⟨(R u112 Z2058 112),Z5619,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,(R Z6234 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z565,Z4742,Z7051,Z565⟩,⟨(R u32 Z1532 32),Z5235,Z7525,(R u32 Z1532 32)⟩,⟨Z2223,Z5720,Z2223,Z2223⟩,⟨Z3075,(R Z6392 u122 122),Z3075,Z3075⟩⟩,⟨⟨Z749,Z4915,Z7141,Z749⟩,⟨(R u96 Z1657 96),Z5379,(R Z7705 u89 89),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),Z5866,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z6600,Z3328,Z3328⟩⟩,⟨⟨(R Z1119 u54 54),Z5028,(R Z7305 u75 75),(R Z1119 u54 54)⟩,⟨(R u69 Z1906 69),Z5491,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u112 Z2479 112),(R Z6090 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3542,(R Z6772 u75 75),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z3614,Z6819,(R u3 Z148 3)⟩,⟨(R u83 Z1175 83),Z5062,(R Z7342 u75 75),(R u83 Z1175 83)⟩,⟨(R u118 Z1969 118),Z5535,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2648,Z6132,Z2648,Z2648⟩⟩,⟨⟨Z357,Z3829,Z6934,Z357⟩,⟨(R u32 Z1424 32),Z5156,Z7444,(R u32 Z1424 32)⟩,⟨(R Z2130 u97 97),Z5647,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u118 Z2867 118),(R Z6288 u75 75),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4768,Z7075,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5263,(R Z7637 u89 89),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z5767,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3135,(R Z6482 u122 122),Z3135,Z3135⟩⟩,⟨⟨Z920,Z4951,Z7169,Z920⟩,⟨(R u3 Z1774 3),Z5423,Z7753,(R u3 Z1774 3)⟩,⟨Z2401,(R Z5968 u75 75),Z2401,Z2401⟩,⟨Z3420,(R Z6662 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3656,(R Z6853 u122 122),(R u69 (R u65 Z226 65) 69)⟩,⟨(R u32 Z1216 32),Z5090,(R Z7366 u75 75),(R u32 Z1216 32)⟩,⟨Z2006,Z5579,Z2006,Z2006⟩,⟨(R Z2676 u115 115),Z6162,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z404,Z3861,Z6994,Z404⟩,⟨Z1466,Z5184,Z7470,Z1466⟩,⟨Z2162,Z5671,Z2162,Z2162⟩,⟨Z2999,Z6324,Z2999,Z2999⟩⟩,⟨⟨Z680,Z4808,(R Z7107 u89 89),Z680⟩,⟨(R u96 Z1608 96),Z5301,Z7656,(R u96 Z1608 96)⟩,⟨Z2311,Z5800,Z2311,Z2311⟩,⟨(R u118 Z3193 118),Z6536,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z1010 u19 19),Z4982,Z7231,(R Z1010 u19 19)⟩,⟨Z1832,Z5444,(R Z7791 u122 122),Z1832⟩,⟨(R u112 Z2432 112),(R Z6020 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,Z6729,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3701,Z6883,(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5110,(R (R Z7392 u75 75) u122 122),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2029,Z5601,Z2029,Z2029⟩,⟨(R u118 Z2776 118),Z6205,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3882,Z7020,(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1514 u89 89),Z5211,Z7508,(R Z1514 u89 89)⟩,⟨Z2200,Z5697,Z2200,Z2200⟩,⟨Z3038,Z6365,Z3038,Z3038⟩⟩,⟨⟨Z721,Z4883,(R Z7127 u89 89),Z721⟩,⟨(R u96 Z1645 96),Z5351,Z7683,(R u96 Z1645 96)⟩,⟨Z2335,Z5842,Z2335,Z2335⟩,⟨Z3260,Z6570,Z3260,Z3260⟩⟩,⟨⟨Z1044,Z5006,(R Z7269 u122 122),Z1044⟩,⟨Z1860,Z5470,Z7822,Z1860⟩,⟨(R u48 Z2466 48),Z6054,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3512,(R Z6753 u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z309,Z3758,Z6907,Z309⟩,⟨(R (R Z1356 u89 89) u122 122),Z5131,Z7425,(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2067 112),Z5624,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2802 53),(R Z6246 u75 75),(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨Z587,Z4749,(R Z7056 u75 75),Z587⟩,⟨(R u96 Z1546 96),Z5239,Z7532,(R u96 Z1546 96)⟩,⟨Z2232,Z5733,Z2232,Z2232⟩,⟨(R Z3099 u122 122),(R Z6450 u89 89),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z774,Z4921,Z7145,Z774⟩,⟨(R (R Z1733 u33 33) u50 50),Z5384,(R Z7710 u89 89),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z5871,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z6608,Z3337,Z3337⟩⟩,⟨⟨Z1127,Z5035,(R Z7310 u75 75),Z1127⟩,⟨Z1931,Z5497,Z1931,Z1931⟩,⟨(R u112 Z2483 112),Z6098,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3557,Z6779,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3618,Z6823,Z161⟩,⟨(R u83 Z1187 83),Z5066,(R (R Z7346 u75 75) u89 89),(R u83 Z1187 83)⟩,⟨Z1989,Z5544,Z1989,Z1989⟩,⟨(R (R Z2652 u50 50) u51 51),Z6137,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z374,Z3842,Z6955,Z374⟩,⟨(R u32 Z1431 32),Z5162,Z7453,(R u32 Z1431 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5653,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),Z6302,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z648,Z4773,Z7080,Z648⟩,⟨(R u32 Z1581 32),Z5267,(R Z7642 u89 89),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),Z5775,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3144,Z6492,Z3144,Z3144⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4957,(R Z7179 u75 75),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5431,Z7765,(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2405 48),Z5982,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,Z6696,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3665,Z6857,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u96 Z1229 96),Z5094,(R Z7370 u75 75),(R u96 Z1229 96)⟩,⟨Z2016,Z5585,Z2016,Z2016⟩,⟨(R u53 (R u49 Z2692 49) 53),(R Z6170 u75 75),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨Z472,Z3866,Z7002,Z472⟩,⟨Z1483,Z5192,(R Z7483 u122 122),Z1483⟩,⟨Z2169,Z5679,Z2169,Z2169⟩,⟨Z3018,(R Z6338 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z695,Z4835,Z7111,Z695⟩,⟨(R u32 Z1630 32),Z5306,Z7660,(R u32 Z1630 32)⟩,⟨Z2315,Z5816,Z2315,Z2315⟩,⟨Z3211,Z6543,Z3211,Z3211⟩⟩,⟨⟨(R u83 Z1017 83),Z4990,(R Z7241 u89 89),(R u83 Z1017 83)⟩,⟨Z1843,Z5453,(R Z7800 u122 122),Z1843⟩,⟨(R u112 Z2436 112),Z6029,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,Z6736,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3708,Z6887,(R u69 Z281 69)⟩,⟨Z1316,Z5116,Z7399,Z1316⟩,⟨(R u48 Z2038 48),Z5607,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6210,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z518,Z3886,Z7041,Z518⟩,⟨(R Z1518 u89 89),Z5215,(R Z7512 u89 89),(R Z1518 u89 89)⟩,⟨Z2206,Z5706,Z2206,Z2206⟩,⟨(R Z3047 u115 115),Z6372,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z737,Z4904,Z7131,Z737⟩,⟨(R u96 Z1649 96),Z5362,Z7687,(R u96 Z1649 96)⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6576,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1070,Z5014,(R Z7295 u75 75),Z1070⟩,⟨Z1870,Z5476,Z1870,Z1870⟩,⟨(R u48 Z2471 48),Z6065,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3522,Z6757,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u69 Z330 69),Z3762,Z6915,(R u69 Z330 69)⟩,⟨Z1360,Z5138,Z7430,Z1360⟩,⟨(R u112 Z2074 112),Z5631,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2823,(R Z6254 u75 75),Z2823,Z2823⟩⟩,⟨⟨Z605,Z4754,(R Z7060 u75 75),Z605⟩,⟨(R u96 Z1556 96),Z5246,Z7542,(R u96 Z1556 96)⟩,⟨(R Z2239 u75 75),Z5743,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3104 u122 122),Z6457,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4926,Z7150,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5398,Z7733,(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z5882,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R Z6620 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z1133,Z5042,(R Z7316 u75 75),Z1133⟩,⟨Z1946,Z5503,Z1946,Z1946⟩,⟨(R u113 Z2508 113),(R Z6106 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,Z6786,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3579,Z6798,(R u3 (R u1 Z90 1) 3)⟩,⟨(R u118 Z1140 118),Z5053,(R Z7334 u75 75),(R u118 Z1140 118)⟩,⟨Z1955,Z5511,Z1955,Z1955⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6114,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u69 Z341 69),Z3799,(R Z6923 u75 75),(R u69 Z341 69)⟩,⟨(R u83 Z1404 83),Z5143,(R Z7436 u89 89),(R u83 Z1404 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5637,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2838 u115 115),(R Z6261 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z617,Z4760,(R Z7067 u75 75),Z617⟩,⟨(R u96 Z1561 96),Z5256,(R Z7549 u122 122),(R u96 Z1561 96)⟩,⟨(R u48 Z2247 48),Z5749,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u53 Z3114 53),Z6462,(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4931,Z7156,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5405,Z7742,(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2385 112),Z5951,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,(R Z6641 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3635,(R Z6831 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1198,Z5071,(R Z7354 u75 75),Z1198⟩,⟨Z1996,Z5557,Z1996,Z1996⟩,⟨Z2669,Z6144,Z2669,Z2669⟩⟩,⟨⟨Z380,Z3854,Z6976,Z380⟩,⟨(R u96 Z1446 96),Z5172,Z7460,(R u96 Z1446 96)⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨Z2959,Z6310,Z2959,Z2959⟩⟩,⟨⟨Z660,Z4779,Z7086,Z660⟩,⟨(R u96 Z1601 96),Z5287,Z7648,(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z5785,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3157 u117 117),(R Z6509 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4970,Z7205,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1819,Z5436,Z7774,Z1819⟩,⟨(R u48 Z2410 48),Z5998,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,Z6712,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z247,Z3677,Z6865,Z247⟩,⟨(R u96 Z1241 96),Z5100,(R Z7376 u75 75),(R u96 Z1241 96)⟩,⟨Z2022,Z5591,Z2022,Z2022⟩,⟨(R u53 (R u49 Z2700 49) 53),Z6186,(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3875,Z7012,(R (R Z484 u2 2) u9 9)⟩,⟨Z1490,Z5200,Z7488,Z1490⟩,⟨(R Z2185 u122 122),Z5687,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3026,Z6348,Z3026,Z3026⟩⟩,⟨⟨Z714,Z4850,Z7117,Z714⟩,⟨(R u32 Z1637 32),Z5321,Z7666,(R u32 Z1637 32)⟩,⟨Z2327,Z5827,Z2327,Z2327⟩,⟨Z3234,(R Z6557 u122 122),Z3234,Z3234⟩⟩,⟨⟨(R u83 Z1023 83),Z4995,Z7253,(R u83 Z1023 83)⟩,⟨Z1848,Z5460,Z7806,Z1848⟩,⟨(R u48 Z2459 48),(R Z6037 u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3488,Z6741,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z289,Z3733,Z6893,Z289⟩,⟨Z1328,Z5121,Z7405,Z1328⟩,⟨(R u48 Z2047 48),Z5615,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2787,Z6226,Z2787,Z2787⟩⟩,⟨⟨Z531,Z4737,Z7046,Z531⟩,⟨(R u32 Z1523 32),Z5228,(R (R Z7519 u89 89) u122 122),(R u32 Z1523 32)⟩,⟨Z2214,Z5716,Z2214,Z2214⟩,⟨Z3054,Z6385,Z3054,Z3054⟩⟩,⟨⟨Z742,Z4912,Z7137,Z742⟩,⟨(R u96 Z1654 96),Z5375,(R Z7697 u89 89),(R u96 Z1654 96)⟩,⟨Z2347,Z5862,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6589 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1095,Z5021,(R Z7300 u75 75),Z1095⟩,⟨(R (R Z1893 u5 5) u33 33),Z5487,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2476 112),Z6080,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3533,(R Z6769 u75 75),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3596,Z6804,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1164,Z5059,(R Z7339 u75 75),Z1164⟩,⟨(R u118 Z1962 118),Z5518,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2645,(R Z6126 u89 89),Z2645,Z2645⟩⟩,⟨⟨Z353,Z3826,(R (R Z6929 u75 75) u122 122),Z353⟩,⟨(R u32 Z1418 32),Z5147,(R (R Z7441 u89 89) u122 122),(R u32 Z1418 32)⟩,⟨Z2112,Z5644,Z2112,Z2112⟩,⟨(R Z2864 u54 54),(R Z6272 u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z628,Z4764,Z7072,Z628⟩,⟨(R u32 Z1574 32),Z5260,(R Z7634 u89 89),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),Z5760,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3128 u57 57),Z6472,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4936,Z7161,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5414,Z7748,Z1765⟩,⟨(R u112 Z2389 112),Z5962,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3412,Z6652,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3644,(R Z6845 u122 122),(R Z192 u67 67)⟩,⟨(R u32 Z1210 32),Z5078,(R Z7361 u75 75),(R u32 Z1210 32)⟩,⟨Z2001,Z5571,Z2001,Z2001⟩,⟨Z2673,Z6156,Z2673,Z2673⟩⟩,⟨⟨Z398,Z3858,(R (R Z6989 u89 89) u122 122),Z398⟩,⟨(R u96 Z1456 96),Z5178,(R Z7465 u122 122),(R u96 Z1456 96)⟩,⟨Z2157,Z5666,Z2157,Z2157⟩,⟨(R (R Z2968 u50 50) u57 57),Z6318,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z677,Z4802,(R Z7092 u122 122),Z677⟩,⟨(R u96 Z1605 96),Z5296,Z7652,(R u96 Z1605 96)⟩,⟨Z2300,Z5796,Z2300,Z2300⟩,⟨(R Z3182 u54 54),(R Z6525 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1002,Z4979,Z7228,Z1002⟩,⟨Z1824,Z5440,(R Z7779 u122 122),Z1824⟩,⟨(R u112 Z2429 112),Z6014,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z6724,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z267,Z3688,Z6879,Z267⟩,⟨(R u96 Z1247 96),Z5105,(R Z7384 u75 75),(R u96 Z1247 96)⟩,⟨Z2026,Z5598,Z2026,Z2026⟩,⟨(R u118 Z2773 118),Z6194,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z504,Z3879,Z7016,Z504⟩,⟨Z1508,Z5206,Z7504,Z1508⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨Z3032,(R Z6359 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z718,Z4863,(R Z7121 u89 89),Z718⟩,⟨(R u32 Z1642 32),Z5343,Z7674,(R u32 Z1642 32)⟩,⟨Z2332,Z5838,Z2332,Z2332⟩,⟨Z3251,Z6564,Z3251,Z3251⟩⟩,⟨⟨Z1031,Z5001,Z7257,Z1031⟩,⟨Z1854,Z5467,Z7814,Z1854⟩,⟨(R u48 Z2463 48),Z6042,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3496,Z6746,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3750,(R Z6898 u122 122),(R u3 Z305 3)⟩,⟨Z1350,Z5127,Z7410,Z1350⟩,⟨(R u112 Z2061 112),Z5620,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,(R Z6237 u75 75),Z2796,Z2796⟩⟩,⟨⟨Z567,Z4743,Z7052,Z567⟩,⟨(R u32 Z1533 32),Z5236,Z7527,(R u32 Z1533 32)⟩,⟨Z2226,Z5724,Z2226,Z2226⟩,⟨Z3077,Z6393,Z3077,Z3077⟩⟩,⟨⟨(R Z771 u75 75),Z4916,(R Z7142 u122 122),(R Z771 u75 75)⟩,⟨(R u96 Z1658 96),Z5381,(R Z7706 u89 89),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),Z5867,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z6602,Z3331,Z3331⟩⟩,⟨⟨(R Z1121 u54 54),Z5029,(R Z7306 u75 75),(R Z1121 u54 54)⟩,⟨(R u69 Z1912 69),Z5492,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R u112 Z2480 112),(R Z6092 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3543,(R Z6775 u75 75),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3615,Z6820,Z158⟩,⟨(R u83 Z1181 83),Z5063,(R (R Z7343 u75 75) u89 89),(R u83 Z1181 83)⟩,⟨(R u118 Z1970 118),Z5537,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6133,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3830,Z6937,Z359⟩,⟨(R u32 Z1425 32),Z5158,Z7445,(R u32 Z1425 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5649,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u118 Z2869 118),(R Z6290 u75 75),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4769,Z7076,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z5264,(R Z7639 u89 89),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z5768,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3137,(R Z6484 u122 122),Z3137,Z3137⟩⟩,⟨⟨Z927,Z4953,(R Z7170 u122 122),Z927⟩,⟨(R u3 Z1783 3),Z5427,Z7755,(R u3 Z1783 3)⟩,⟨(R u48 Z2402 48),Z5970,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,(R Z6664 u122 122),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3658,Z6854,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1218 32),Z5091,(R (R Z7367 u75 75) u122 122),(R u32 Z1218 32)⟩,⟨Z2009,Z5580,Z2009,Z2009⟩,⟨(R Z2677 u115 115),Z6164,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z405,Z3862,Z6997,Z405⟩,⟨Z1476,Z5185,(R Z7471 u122 122),Z1476⟩,⟨Z2164,Z5672,Z2164,Z2164⟩,⟨Z3005,Z6326,Z3005,Z3005⟩⟩,⟨⟨Z690,Z4809,Z7108,Z690⟩,⟨(R u32 Z1627 32),Z5303,(R Z7657 u122 122),(R u32 Z1627 32)⟩,⟨Z2312,Z5801,Z2312,Z2312⟩,⟨Z3194,Z6538,Z3194,Z3194⟩⟩,⟨⟨(R Z1014 u19 19),Z4984,(R Z7235 u122 122),(R Z1014 u19 19)⟩,⟨Z1834,Z5445,Z7793,Z1834⟩,⟨(R u112 Z2433 112),Z6022,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R Z6732 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3703,Z6884,(R u69 Z275 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5111,(R Z7393 u75 75),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,⟨(R u118 Z2777 118),Z6206,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3883,Z7021,(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1515 u89 89),Z5212,(R Z7509 u122 122),(R Z1515 u89 89)⟩,⟨Z2203,Z5700,Z2203,Z2203⟩,⟨Z3041,Z6368,Z3041,Z3041⟩⟩,⟨⟨Z723,Z4892,Z7128,Z723⟩,⟨(R u96 Z1646 96),Z5352,Z7684,(R u96 Z1646 96)⟩,⟨Z2338,Z5846,Z2338,Z2338⟩,⟨Z3261,Z6571,Z3261,Z3261⟩⟩,⟨⟨(R u53 Z1046 53),Z5007,(R Z7280 u122 122),(R u53 Z1046 53)⟩,⟨Z1865,Z5472,(R Z7827 u122 122),Z1865⟩,⟨(R u48 Z2467 48),Z6062,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3514,Z6754,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z310,Z3759,Z6908,Z310⟩,⟨(R (R Z1357 u89 89) u122 122),Z5132,Z7426,(R (R Z1357 u89 89) u122 122)⟩,⟨(R u112 Z2070 112),Z5625,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2807,(R Z6248 u75 75),Z2807,Z2807⟩⟩,⟨⟨Z588,Z4751,(R (R Z7057 u75 75) u89 89),Z588⟩,⟨(R u96 Z1547 96),Z5240,(R Z7536 u122 122),(R u96 Z1547 96)⟩,⟨Z2236,Z5737,Z2236,Z2236⟩,⟨(R Z3100 u122 122),(R Z6452 u89 89),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z775 u75 75),Z4922,Z7146,(R Z775 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5385,(R Z7711 u89 89),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2361 48),Z5872,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z6613,Z3339,Z3339⟩⟩,⟨⟨(R u118 Z1128 118),Z5036,(R Z7311 u75 75),(R u118 Z1128 118)⟩,⟨Z1937,Z5498,Z1937,Z1937⟩,⟨(R u112 Z2484 112),Z6100,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3559,Z6781,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3619,Z6825,Z184⟩,⟨Z1190,Z5067,(R (R Z7349 u75 75) u89 89),Z1190⟩,⟨Z1990,Z5547,Z1990,Z1990⟩,⟨(R Z2653 u51 51),Z6138,(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z375,Z3847,(R Z6971 u89 89),Z375⟩,⟨(R u32 Z1432 32),Z5163,Z7454,(R u32 Z1432 32)⟩,⟨Z2136,Z5654,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z6304,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u69 Z652 69),Z4774,Z7081,(R u69 Z652 69)⟩,⟨(R u32 Z1582 32),Z5270,Z7643,(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),Z5776,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3152 u117 117),(R Z6496 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4959,(R Z7180 u75 75),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5432,Z7769,(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2406 48),Z5984,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,Z6700,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z3668,Z6859,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u96 Z1232 96),Z5095,(R Z7371 u75 75),(R u96 Z1232 96)⟩,⟨Z2017,Z5586,Z2017,Z2017⟩,⟨(R u53 (R u49 Z2693 49) 53),Z6174,(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨Z475,Z3868,Z7005,Z475⟩,⟨Z1484,Z5193,Z7484,Z1484⟩,⟨Z2171,Z5680,Z2171,Z2171⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6340 u122 122),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z697,Z4837,Z7112,Z697⟩,⟨(R u32 Z1632 32),Z5309,Z7661,(R u32 Z1632 32)⟩,⟨Z2317,Z5817,Z2317,Z2317⟩,⟨Z3222,Z6544,Z3222,Z3222⟩⟩,⟨⟨(R u83 Z1018 83),Z4991,(R Z7242 u89 89),(R u83 Z1018 83)⟩,⟨Z1844,Z5454,Z7801,Z1844⟩,⟨(R u112 Z2437 112),Z6030,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3463,(R Z6737 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3710,Z6889,(R u69 Z282 69)⟩,⟨Z1317,Z5117,Z7401,Z1317⟩,⟨(R u48 Z2039 48),Z5610,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6212,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z519,Z4733,(R Z7042 u89 89),Z519⟩,⟨Z1519,Z5217,(R Z7513 u89 89),Z1519⟩,⟨Z2208,Z5707,Z2208,Z2208⟩,⟨(R Z3049 u115 115),Z6373,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z738,Z4906,Z7133,Z738⟩,⟨(R u96 Z1650 96),Z5363,(R Z7688 u89 89),(R u96 Z1650 96)⟩,⟨Z2343,Z5852,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6577,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u69 Z1071 69),Z5015,(R (R Z7296 u75 75) u89 89),(R u69 Z1071 69)⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨(R u112 Z2472 112),Z6068,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3524,(R Z6761 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z334,Z3763,(R Z6918 u75 75),Z334⟩,⟨Z1376,Z5139,(R Z7431 u122 122),Z1376⟩,⟨(R u112 Z2076 112),Z5632,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z6255 u75 75),Z2833,Z2833⟩⟩,⟨⟨Z606,Z4755,(R Z7061 u75 75),Z606⟩,⟨(R u96 Z1557 96),Z5247,(R Z7543 u122 122),(R u96 Z1557 96)⟩,⟨(R Z2240 u75 75),Z5744,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3105,Z6458,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4927,Z7151,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z5400,Z7737,Z1749⟩,⟨(R u112 Z2375 112),Z5895,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3376,Z6624,Z3376,Z3376⟩⟩,⟨⟨(R u118 Z1134 118),Z5045,(R (R Z7317 u75 75) u122 122),(R u118 Z1134 118)⟩,⟨(R Z1948 u54 54),Z5505,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6108 u75 75),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3566,(R Z6790 u122 122),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3589,Z6799,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u118 Z1141 118),Z5056,(R Z7335 u75 75),(R u118 Z1141 118)⟩,⟨(R u118 Z1956 118),Z5512,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6121,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u69 Z342 69),Z3800,(R Z6924 u75 75),(R u69 Z342 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5144,(R Z7437 u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5638,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6262 u75 75),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z618,Z4761,Z7068,Z618⟩,⟨Z1570,Z5257,Z7550,Z1570⟩,⟨(R u48 Z2248 48),Z5750,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z6464,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4932,Z7157,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5407,Z7744,(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2386 112),Z5954,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,(R Z6644 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3637,(R (R Z6836 u89 89) u122 122),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z5072,(R Z7355 u75 75),(R u32 Z1203 32)⟩,⟨Z1997,Z5566,Z1997,Z1997⟩,⟨Z2670,Z6146,Z2670,Z2670⟩⟩,⟨⟨Z385,Z3855,Z6978,Z385⟩,⟨(R u96 Z1450 96),Z5173,Z7461,(R u96 Z1450 96)⟩,⟨Z2153,Z5662,Z2153,Z2153⟩,⟨Z2962,Z6314,Z2962,Z2962⟩⟩,⟨⟨(R Z667 u73 73),Z4780,Z7087,(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z5292,(R Z7649 u122 122),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z5786,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,(R Z6512 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4972,Z7206,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1820,Z5437,Z7775,Z1820⟩,⟨(R u48 Z2411 48),Z6000,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,Z6717,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z261,Z3679,(R Z6866 u122 122),Z261⟩,⟨(R u96 Z1242 96),Z5101,(R Z7379 u75 75),(R u96 Z1242 96)⟩,⟨Z2023,Z5592,Z2023,Z2023⟩,⟨(R (R u53 Z2705 53) u54 54),Z6188,(R (R u53 Z2705 53) u54 54),(R (R u53 Z2705 53) u54 54)⟩⟩,⟨⟨Z497,Z3876,(R Z7013 u122 122),Z497⟩,⟨Z1501,Z5201,(R Z7501 u89 89),Z1501⟩,⟨(R Z2186 u122 122),Z5690,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3028,Z6354,Z3028,Z3028⟩⟩,⟨⟨Z715,Z4854,(R Z7118 u89 89),Z715⟩,⟨(R u32 Z1638 32),Z5323,Z7669,(R u32 Z1638 32)⟩,⟨Z2328,Z5834,Z2328,Z2328⟩,⟨Z3235,(R Z6558 u122 122),Z3235,Z3235⟩⟩,⟨⟨(R u83 Z1024 83),Z4996,(R Z7254 u122 122),(R u83 Z1024 83)⟩,⟨Z1851,Z5462,Z7807,Z1851⟩,⟨(R u48 Z2460 48),(R Z6038 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3489,Z6742,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z293,Z3735,Z6894,Z293⟩,⟨Z1330,Z5122,Z7407,Z1330⟩,⟨(R u48 Z2048 48),Z5616,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u53 Z2789 53),Z6228,(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨(R u3 Z532 3),Z4738,Z7049,(R u3 Z532 3)⟩,⟨(R u32 Z1530 32),Z5230,Z7523,(R u32 Z1530 32)⟩,⟨Z2217,Z5718,Z2217,Z2217⟩,⟨Z3055,Z6388,Z3055,Z3055⟩⟩,⟨⟨Z747,Z4913,Z7138,Z747⟩,⟨(R u96 Z1655 96),Z5376,(R (R Z7702 u89 89) u122 122),(R u96 Z1655 96)⟩,⟨Z2348,Z5864,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6592 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1100,Z5022,(R Z7303 u75 75),Z1100⟩,⟨Z1899,Z5488,Z1899,Z1899⟩,⟨(R u112 Z2477 112),Z6085,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3534,(R Z6770 u75 75),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3608,Z6805,Z141⟩,⟨(R Z1173 u19 19),Z5060,(R (R Z7340 u75 75) u122 122),(R Z1173 u19 19)⟩,⟨(R u118 Z1966 118),Z5519,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2646,Z6129,Z2646,Z2646⟩⟩,⟨⟨Z354,Z3827,(R Z6930 u75 75),Z354⟩,⟨(R u32 Z1419 32),Z5151,(R Z7442 u89 89),(R u32 Z1419 32)⟩,⟨Z2115,Z5645,Z2115,Z2115⟩,⟨Z2865,(R (R Z6282 u75 75) u122 122),Z2865,Z2865⟩⟩,⟨⟨Z634,Z4765,Z7073,Z634⟩,⟨(R u32 Z1575 32),Z5261,(R Z7635 u89 89),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z5762,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,Z6477,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4940,(R Z7167 u122 122),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5417,(R Z7751 u122 122),Z1770⟩,⟨(R u112 Z2390 112),Z5964,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3417,Z6660,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3653,Z6848,(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1212 32),Z5083,(R Z7362 u75 75),(R u32 Z1212 32)⟩,⟨Z2002,Z5575,Z2002,Z2002⟩,⟨Z2674,(R Z6158 u122 122),Z2674,Z2674⟩⟩,⟨⟨Z401,Z3859,Z6992,Z401⟩,⟨(R u96 Z1457 96),Z5181,Z7466,(R u96 Z1457 96)⟩,⟨Z2158,Z5667,Z2158,Z2158⟩,⟨(R (R Z2970 u50 50) u57 57),Z6319,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z678,Z4803,Z7093,Z678⟩,⟨(R u96 Z1606 96),Z5297,Z7653,(R u96 Z1606 96)⟩,⟨Z2308,Z5797,Z2308,Z2308⟩,⟨(R Z3184 u54 54),(R Z6530 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1004,Z4980,Z7229,Z1004⟩,⟨Z1828,Z5441,Z7781,Z1828⟩,⟨(R u112 Z2430 112),Z6016,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,Z6727,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3697,Z6880,(R (R Z268 u2 2) u5 5)⟩,⟨Z1255,Z5107,(R (R Z7385 u75 75) u122 122),Z1255⟩,⟨Z2027,Z5599,Z2027,Z2027⟩,⟨(R u118 Z2774 118),Z6196,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3880,Z7018,(R (R Z506 u66 66) u73 73)⟩,⟨Z1512,Z5208,Z7505,Z1512⟩,⟨Z2192,Z5695,Z2192,Z2192⟩,⟨Z3035,Z6362,Z3035,Z3035⟩⟩,⟨⟨Z719,Z4869,(R Z7124 u89 89),Z719⟩,⟨(R u96 Z1643 96),Z5347,(R Z7675 u122 122),(R u96 Z1643 96)⟩,⟨Z2333,Z5840,Z2333,Z2333⟩,⟨Z3252,Z6568,Z3252,Z3252⟩⟩,⟨⟨Z1041,Z5003,Z7261,Z1041⟩,⟨Z1856,Z5468,(R Z7815 u122 122),Z1856⟩,⟨(R u48 Z2464 48),Z6046,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3509,Z6747,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3752,Z6899,(R u3 Z307 3)⟩,⟨(R Z1354 u89 89),Z5128,(R Z7423 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2064 112),Z5622,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,(R Z6238 u75 75),Z2797,Z2797⟩⟩,⟨⟨Z581,Z4744,(R Z7053 u75 75),Z581⟩,⟨(R u32 Z1534 32),Z5237,(R Z7528 u122 122),(R u32 Z1534 32)⟩,⟨Z2227,Z5727,Z2227,Z2227⟩,⟨Z3078,Z6396,Z3078,Z3078⟩⟩,⟨⟨(R Z772 u75 75),Z4917,Z7143,(R Z772 u75 75)⟩,⟨Z1712,Z5382,(R Z7708 u89 89),Z1712⟩,⟨(R u48 Z2352 48),Z5868,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z6604,Z3333,Z3333⟩⟩,⟨⟨(R u118 Z1125 118),Z5030,(R Z7308 u75 75),(R u118 Z1125 118)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5493,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2481 112),Z6096,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3553,(R (R Z6776 u75 75) u122 122),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3616,Z6821,Z159⟩,⟨(R u83 Z1185 83),Z5064,(R (R Z7344 u75 75) u89 89),(R u83 Z1185 83)⟩,⟨Z1972,Z5540,Z1972,Z1972⟩,⟨(R (R Z2650 u50 50) u51 51),Z6134,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z365,Z3831,Z6947,Z365⟩,⟨(R u32 Z1426 32),Z5159,Z7449,(R u32 Z1426 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5651,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u118 Z2870 118),(R Z6292 u75 75),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u69 Z646 69),Z4770,Z7078,(R u69 Z646 69)⟩,⟨(R u32 Z1579 32),Z5265,(R (R Z7640 u89 89) u122 122),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z5771,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3138,Z6488,Z3138,Z3138⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4954,(R Z7171 u122 122),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5429,(R Z7763 u122 122),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z5974,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,Z6672,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3660,Z6855,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1219 32),Z5092,(R Z7368 u75 75),(R u32 Z1219 32)⟩,⟨Z2014,Z5583,Z2014,Z2014⟩,⟨(R Z2678 u115 115),Z6166,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z459,Z3863,(R Z6998 u122 122),Z459⟩,⟨Z1480,Z5186,Z7475,Z1480⟩,⟨Z2166,Z5673,Z2166,Z2166⟩,⟨Z3006,Z6328,Z3006,Z3006⟩⟩,⟨⟨Z692,Z4810,Z7109,Z692⟩,⟨(R u32 Z1628 32),Z5304,Z7658,(R u32 Z1628 32)⟩,⟨Z2313,Z5813,Z2313,Z2313⟩,⟨(R u118 Z3204 118),Z6540,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z1015,Z4985,(R Z7238 u89 89),Z1015⟩,⟨Z1839,Z5447,(R Z7795 u122 122),Z1839⟩,⟨(R u112 Z2434 112),Z6026,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,Z6733,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3704,(R Z6885 u75 75),(R u69 Z276 69)⟩,⟨Z1307,Z5113,(R Z7394 u75 75),Z1307⟩,⟨(R u48 Z2032 48),Z5603,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2778 118),Z6208,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z511 u66 66),Z3884,(R Z7031 u122 122),(R Z511 u66 66)⟩,⟨Z1516,Z5213,Z7510,Z1516⟩,⟨Z2204,Z5701,Z2204,Z2204⟩,⟨Z3044,Z6369,Z3044,Z3044⟩⟩,⟨⟨Z735,Z4900,Z7129,Z735⟩,⟨(R u96 Z1647 96),Z5353,(R Z7685 u122 122),(R u96 Z1647 96)⟩,⟨Z2340,Z5847,Z2340,Z2340⟩,⟨Z3262,Z6572,Z3262,Z3262⟩⟩,⟨⟨(R u53 Z1051 53),Z5011,Z7282,(R u53 Z1051 53)⟩,⟨Z1866,Z5474,Z7829,Z1866⟩,⟨(R u48 Z2468 48),Z6063,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3515,Z6755,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u69 Z328 69),Z3760,Z6910,(R u69 Z328 69)⟩,⟨(R (R Z1358 u89 89) u122 122),Z5133,Z7427,(R (R Z1358 u89 89) u122 122)⟩,⟨(R u112 Z2071 112),Z5626,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2821,(R (R Z6250 u75 75) u89 89),Z2821,Z2821⟩⟩,⟨⟨Z590,Z4752,(R Z7058 u75 75),Z590⟩,⟨(R u96 Z1548 96),Z5241,Z7538,(R u96 Z1548 96)⟩,⟨(R Z2237 u75 75),Z5738,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3101 u122 122),Z6454,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z777,Z4923,Z7148,Z777⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5389,(R Z7716 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z5875,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z6616,Z3372,Z3372⟩⟩,⟨⟨(R u118 Z1130 118),Z5040,(R Z7312 u75 75),(R u118 Z1130 118)⟩,⟨Z1942,Z5499,Z1942,Z1942⟩,⟨(R u112 Z2485 112),Z6102,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3560,Z6784,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3620,(R Z6826 u122 122),Z185⟩,⟨(R u83 Z1191 83),Z5068,(R (R (R Z7350 u75 75) u89 89) u122 122),(R u83 Z1191 83)⟩,⟨Z1992,Z5550,Z1992,Z1992⟩,⟨Z2665,Z6139,Z2665,Z2665⟩⟩,⟨⟨Z377,Z3848,Z6972,Z377⟩,⟨(R u96 Z1440 96),Z5164,Z7455,(R u96 Z1440 96)⟩,⟨Z2144,Z5656,Z2144,Z2144⟩,⟨(R u113 Z2936 113),(R Z6306 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u69 Z653 69),Z4775,Z7083,(R u69 Z653 69)⟩,⟨Z1598,Z5272,Z7644,Z1598⟩,⟨(R u112 Z2279 112),Z5777,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3153 u117 117),(R Z6501 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4960,Z7190,(R (R Z934 u66 66) u81 81)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5433,Z7770,(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2407 48),Z5992,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R Z6701 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3671,(R Z6860 u122 122),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u96 Z1235 96),Z5096,(R Z7373 u75 75),(R u96 Z1235 96)⟩,⟨Z2019,Z5587,Z2019,Z2019⟩,⟨(R u53 (R u49 Z2694 49) 53),Z6175,(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩⟩,⟨⟨Z478,Z3869,(R Z7006 u122 122),Z478⟩,⟨Z1485,Z5194,Z7485,Z1485⟩,⟨Z2177,Z5681,Z2177,Z2177⟩,⟨(R (R Z3021 u51 51) u57 57),Z6342,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z702,Z4840,Z7114,Z702⟩,⟨(R u32 Z1633 32),Z5312,Z7663,(R u32 Z1633 32)⟩,⟨Z2318,Z5822,Z2318,Z2318⟩,⟨Z3223,Z6545,Z3223,Z3223⟩⟩,⟨⟨(R u83 Z1019 83),Z4992,(R (R Z7245 u89 89) u122 122),(R u83 Z1019 83)⟩,⟨Z1845,Z5455,Z7802,Z1845⟩,⟨(R u48 Z2456 48),Z6032,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3464,Z6738,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3716,(R Z6890 u89 89),(R u69 Z283 69)⟩,⟨Z1324,Z5118,Z7402,Z1324⟩,⟨(R u48 Z2041 48),Z5611,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6221 u122 122),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z522,Z4734,Z7043,Z522⟩,⟨(R u32 Z1520 32),Z5219,(R Z7514 u89 89),(R u32 Z1520 32)⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨(R Z3050 u115 115),Z6376,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z739,Z4908,(R Z7134 u122 122),Z739⟩,⟨(R u96 Z1651 96),Z5368,(R Z7690 u89 89),(R u96 Z1651 96)⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6580,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u69 Z1076 69),Z5016,(R Z7297 u75 75),(R u69 Z1076 69)⟩,⟨Z1873,Z5480,Z1873,Z1873⟩,⟨(R u112 Z2473 112),Z6070,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3525,(R Z6765 u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z335,Z3764,(R Z6920 u75 75),Z335⟩,⟨Z1383,Z5140,Z7432,Z1383⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6257 u75 75),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z612 u75 75),Z4757,(R Z7064 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1558 96),Z5249,Z7545,(R u96 Z1558 96)⟩,⟨(R Z2241 u75 75),Z5745,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u53 Z3107 53),Z6459,(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4928,Z7152,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1750,Z5402,(R Z7738 u122 122),Z1750⟩,⟨(R u112 Z2376 112),Z5930,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3380,Z6625,Z3380,Z3380⟩⟩,⟨⟨(R u118 Z1137 118),Z5046,(R Z7319 u75 75),(R u118 Z1137 118)⟩,⟨(R Z1950 u54 54),Z5506,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6110,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3572,Z6792,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3591,Z6802,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1142,Z5057,(R Z7336 u75 75),Z1142⟩,⟨(R u118 Z1958 118),Z5514,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2558 113),Z6122,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z346,Z3808,(R Z6925 u75 75),Z346⟩,⟨Z1413,Z5145,(R Z7438 u89 89),Z1413⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5641,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2840,(R Z6264 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z621,Z4762,Z7070,Z621⟩,⟨Z1572,Z5258,Z7555,Z1572⟩,⟨(R u48 Z2249 48),Z5751,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u53 Z3120 53),Z6468,(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z883,Z4933,Z7159,Z883⟩,⟨(R (R Z1762 u66 66) u97 97),Z5410,(R Z7745 u122 122),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2387 112),Z5956,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,Z6648,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3639,Z6840,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z5074,(R Z7358 u75 75),(R u32 Z1206 32)⟩,⟨Z1998,Z5569,Z1998,Z1998⟩,⟨Z2671,Z6148,Z2671,Z2671⟩⟩,⟨⟨Z386,Z3856,(R Z6979 u122 122),Z386⟩,⟨(R u96 Z1451 96),Z5176,Z7462,(R u96 Z1451 96)⟩,⟨Z2154,Z5663,Z2154,Z2154⟩,⟨Z2965,Z6315,Z2965,Z2965⟩⟩,⟨⟨Z671,Z4782,Z7088,Z671⟩,⟨(R u96 Z1603 96),Z5293,Z7650,(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z5787,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3164,(R Z6520 u89 89),Z3164,Z3164⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4973,Z7208,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1821,Z5438,Z7776,Z1821⟩,⟨Z2427,Z6004,Z2427,Z2427⟩,⟨Z3447,Z6719,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z262,Z3680,Z6870,Z262⟩,⟨(R u96 Z1244 96),Z5102,(R (R Z7380 u75 75) u122 122),(R u96 Z1244 96)⟩,⟨Z2024,Z5596,Z2024,Z2024⟩,⟨(R u118 Z2771 118),(R Z6192 u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z498,Z3877,Z7014,Z498⟩,⟨Z1502,Z5202,Z7502,Z1502⟩,⟨(R Z2187 u122 122),Z5691,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3029,Z6356,Z3029,Z3029⟩⟩,⟨⟨Z716,Z4857,(R Z7119 u89 89),Z716⟩,⟨(R u32 Z1639 32),Z5331,(R Z7670 u122 122),(R u32 Z1639 32)⟩,⟨Z2329,Z5836,Z2329,Z2329⟩,⟨Z3236,(R Z6560 u122 122),Z3236,Z3236⟩⟩,⟨⟨(R u83 Z1025 83),Z4997,Z7255,(R u83 Z1025 83)⟩,⟨Z1852,Z5463,(R Z7812 u122 122),Z1852⟩,⟨(R u48 Z2461 48),(R Z6040 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3493,Z6744,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3739,Z6895,(R Z299 u66 66)⟩,⟨Z1333,Z5124,(R Z7408 u122 122),Z1333⟩,⟨(R u48 Z2050 48),Z5618,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u53 Z2790 53),Z6230,(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨(R Z535 u9 9),Z4740,(R Z7050 u122 122),(R Z535 u9 9)⟩,⟨(R u32 Z1531 32),Z5233,Z7524,(R u32 Z1531 32)⟩,⟨Z2218,Z5719,Z2218,Z2218⟩,⟨Z3067,(R Z6389 u122 122),Z3067,Z3067⟩⟩,⟨⟨Z748,Z4914,Z7139,Z748⟩,⟨(R u96 Z1656 96),Z5377,(R Z7704 u89 89),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),Z5865,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6596,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1101,Z5027,(R (R Z7304 u75 75) u122 122),Z1101⟩,⟨(R u69 Z1901 69),Z5489,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u112 Z2478 112),Z6088,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3536,(R Z6771 u75 75),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3613,(R Z6818 u89 89),(R u3 Z146 3)⟩,⟨(R Z1174 u19 19),Z5061,(R Z7341 u75 75),(R Z1174 u19 19)⟩,⟨(R u118 Z1967 118),Z5520,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2647,Z6130,Z2647,Z2647⟩⟩,⟨⟨Z356,Z3828,(R Z6931 u75 75),Z356⟩,⟨(R u32 Z1420 32),Z5152,(R Z7443 u89 89),(R u32 Z1420 32)⟩,⟨Z2121,Z5646,Z2121,Z2121⟩,⟨(R Z2866 u54 54),(R (R Z6284 u75 75) u122 122),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4767,Z7074,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5262,(R Z7636 u89 89),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z5764,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3134,Z6480,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4946,Z7168,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u3 Z1772 3),Z5418,Z7752,(R u3 Z1772 3)⟩,⟨Z2399,(R Z5966 u75 75),Z2399,Z2399⟩,⟨Z3418,(R Z6661 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3654,Z6852,(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1215 32),Z5089,(R Z7363 u75 75),(R u32 Z1215 32)⟩,⟨Z2004,Z5578,Z2004,Z2004⟩,⟨(R Z2675 u115 115),(R Z6160 u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z403,Z3860,Z6993,Z403⟩,⟨(R u96 Z1458 96),Z5183,Z7467,(R u96 Z1458 96)⟩,⟨Z2159,Z5670,Z2159,Z2159⟩,⟨(R (R Z2971 u50 50) u57 57),Z6322,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z679,Z4807,Z7094,Z679⟩,⟨(R u96 Z1607 96),Z5298,Z7654,(R u96 Z1607 96)⟩,⟨Z2310,Z5799,Z2310,Z2310⟩,⟨(R u118 Z3192 118),(R Z6532 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z1005,Z4981,Z7230,Z1005⟩,⟨Z1830,Z5442,Z7783,Z1830⟩,⟨(R u112 Z2431 112),(R Z6018 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R Z6728 u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3699,(R Z6882 u122 122),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5109,(R Z7387 u75 75),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2028,Z5600,Z2028,Z2028⟩,⟨(R u118 Z2775 118),Z6201,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3881,(R Z7019 u122 122),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1513 u89 89),Z5209,Z7506,(R Z1513 u89 89)⟩,⟨Z2199,Z5696,Z2199,Z2199⟩,⟨Z3037,Z6364,Z3037,Z3037⟩⟩,⟨⟨Z720,Z4873,(R (R Z7125 u89 89) u122 122),Z720⟩,⟨(R u96 Z1644 96),Z5349,(R Z7682 u122 122),(R u96 Z1644 96)⟩,⟨Z2334,Z5841,Z2334,Z2334⟩,⟨Z3255,Z6569,Z3255,Z3255⟩⟩,⟨⟨Z1042,Z5005,(R Z7262 u122 122),Z1042⟩,⟨Z1857,Z5469,(R Z7816 u122 122),Z1857⟩,⟨(R u48 Z2465 48),Z6048,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,Z6752,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z308,Z3756,Z6900,Z308⟩,⟨(R (R Z1355 u89 89) u122 122),Z5129,Z7424,(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2065 112),Z5623,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u53 Z2801 53),(R Z6245 u75 75),(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨Z586,Z4746,(R Z7054 u75 75),Z586⟩,⟨(R u32 Z1535 32),Z5238,Z7531,(R u32 Z1535 32)⟩,⟨Z2229,Z5732,Z2229,Z2229⟩,⟨Z3086,Z6400,Z3086,Z3086⟩⟩,⟨⟨(R Z773 u75 75),Z4920,Z7144,(R Z773 u75 75)⟩,⟨Z1723,Z5383,(R (R Z7709 u89 89) u122 122),Z1723⟩,⟨(R u48 Z2359 48),Z5870,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z6606,Z3335,Z3335⟩⟩,⟨⟨Z1126,Z5034,(R (R Z7309 u75 75) u89 89),Z1126⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨(R u112 Z2482 112),Z6097,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3555,(R Z6778 u75 75),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3617,Z6822,Z160⟩,⟨(R u83 Z1186 83),Z5065,(R (R Z7345 u75 75) u89 89),(R u83 Z1186 83)⟩,⟨Z1977,Z5543,Z1977,Z1977⟩,⟨(R (R Z2651 u50 50) u51 51),Z6136,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z366,Z3832,Z6950,Z366⟩,⟨(R u32 Z1430 32),Z5160,(R Z7450 u122 122),(R u32 Z1430 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5652,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2891,Z6293,Z2891,Z2891⟩⟩,⟨⟨Z647,Z4771,(R Z7079 u122 122),Z647⟩,⟨(R u32 Z1580 32),Z5266,(R Z7641 u89 89),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z5773,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3143,Z6490,Z3143,Z3143⟩⟩,⟨⟨(R Z931 u81 81),Z4956,Z7172,(R Z931 u81 81)⟩,⟨Z1796,Z5430,Z7764,Z1796⟩,⟨(R u48 Z2404 48),Z5976,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R Z6692 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3661,Z6856,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u32 Z1221 32),Z5093,(R Z7369 u75 75),(R u32 Z1221 32)⟩,⟨Z2015,Z5584,Z2015,Z2015⟩,⟨(R Z2679 u115 115),Z6168,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z471,Z3864,Z7001,Z471⟩,⟨Z1482,Z5189,Z7478,Z1482⟩,⟨Z2167,Z5674,Z2167,Z2167⟩,⟨Z3009,Z6334,Z3009,Z3009⟩⟩,⟨⟨Z694,Z4831,Z7110,Z694⟩,⟨(R u32 Z1629 32),Z5305,Z7659,(R u32 Z1629 32)⟩,⟨Z2314,Z5815,Z2314,Z2314⟩,⟨(R Z3207 u122 122),Z6541,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u83 Z1016 83),Z4989,(R Z7239 u89 89),(R u83 Z1016 83)⟩,⟨Z1840,Z5449,Z7799,Z1840⟩,⟨(R u112 Z2435 112),Z6028,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,Z6734,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3706,Z6886,(R u69 Z277 69)⟩,⟨Z1315,Z5114,(R (R Z7396 u75 75) u122 122),Z1315⟩,⟨(R u48 Z2035 48),Z5606,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2780 118),Z6209,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u3 Z517 3),Z3885,(R Z7037 u75 75),(R u3 Z517 3)⟩,⟨(R Z1517 u89 89),Z5214,Z7511,(R Z1517 u89 89)⟩,⟨Z2205,Z5704,Z2205,Z2205⟩,⟨(R Z3046 u115 115),Z6370,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z736,Z4903,Z7130,Z736⟩,⟨(R u96 Z1648 96),Z5357,(R Z7686 u122 122),(R u96 Z1648 96)⟩,⟨Z2341,Z5849,Z2341,Z2341⟩,⟨Z3264,Z6573,Z3264,Z3264⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5012,(R Z7293 u75 75),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1869,Z5475,Z7851,Z1869⟩,⟨(R u48 Z2469 48),Z6064,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3519,Z6756,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u69 Z329 69),Z3761,(R Z6914 u122 122),(R u69 Z329 69)⟩,⟨(R Z1359 u122 122),Z5137,Z7428,(R Z1359 u122 122)⟩,⟨(R u112 Z2073 112),Z5629,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2822,(R Z6253 u75 75),Z2822,Z2822⟩⟩,⟨⟨Z591,Z4753,(R Z7059 u75 75),Z591⟩,⟨(R u96 Z1549 96),Z5242,Z7539,(R u96 Z1549 96)⟩,⟨(R Z2238 u75 75),Z5742,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3103,Z6456,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4924,(R Z7149 u122 122),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5397,(R (R Z7727 u89 89) u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z5879,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3373,(R Z6618 u122 122),Z3373,Z3373⟩⟩,⟨⟨(R u118 Z1131 118),Z5041,(R Z7313 u75 75),(R u118 Z1131 118)⟩,⟨(R Z1945 u54 54),Z5502,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u112 Z2487 112),Z6104,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3561,Z6785,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3632,Z6827,Z186⟩,⟨(R u83 Z1192 83),Z5069,(R (R Z7352 u75 75) u89 89),(R u83 Z1192 83)⟩,⟨Z1993,Z5552,Z1993,Z1993⟩,⟨Z2667,Z6140,Z2667,Z2667⟩⟩,⟨⟨Z378,Z3849,Z6973,Z378⟩,⟨(R u96 Z1444 96),Z5165,Z7457,(R u96 Z1444 96)⟩,⟨Z2145,Z5657,Z2145,Z2145⟩,⟨(R (R Z2942 u89 89) u122 122),(R Z6308 u89 89),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨(R u69 Z658 69),Z4777,(R Z7084 u89 89),(R u69 Z658 69)⟩,⟨(R u96 Z1599 96),Z5278,Z7645,(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z5781,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3155 u117 117),(R Z6504 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u83 Z967 83),Z4966,Z7194,(R u83 Z967 83)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5434,Z7772,(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2408 48),Z5994,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R Z6705 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z3672,Z6861,(R u69 (R u65 Z239 65) 69)⟩,⟨(R u96 Z1236 96),Z5097,(R (R Z7374 u75 75) u122 122),(R u96 Z1236 96)⟩,⟨Z2020,Z5588,Z2020,Z2020⟩,⟨(R u53 (R u49 Z2698 49) 53),Z6177,(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3873,Z7009,(R (R Z481 u2 2) u9 9)⟩,⟨Z1486,Z5197,(R Z7486 u122 122),Z1486⟩,⟨Z2180,Z5684,Z2180,Z2180⟩,⟨(R (R Z3023 u51 51) u57 57),Z6344,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z703,Z4843,(R Z7115 u122 122),Z703⟩,⟨(R u32 Z1634 32),Z5314,(R Z7664 u122 122),(R u32 Z1634 32)⟩,⟨Z2319,Z5825,Z2319,Z2319⟩,⟨Z3225,Z6548,Z3225,Z3225⟩⟩,⟨⟨(R u83 Z1021 83),Z4993,Z7250,(R u83 Z1021 83)⟩,⟨Z1846,Z5458,Z7804,Z1846⟩,⟨(R u48 Z2457 48),Z6034,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,Z6739,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z287,Z3719,Z6891,Z287⟩,⟨Z1325,Z5119,Z7403,Z1325⟩,⟨(R u48 Z2044 48),Z5613,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6222 u122 122),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u3 Z529 3),Z4735,Z7044,(R u3 Z529 3)⟩,⟨(R u32 Z1521 32),Z5222,(R Z7515 u89 89),(R u32 Z1521 32)⟩,⟨Z2210,Z5712,Z2210,Z2210⟩,⟨(R Z3051 u115 115),Z6377,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z740,Z4910,Z7135,Z740⟩,⟨(R u96 Z1652 96),Z5371,(R Z7693 u89 89),(R u96 Z1652 96)⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6585,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u69 Z1082 69),Z5019,(R Z7298 u75 75),(R u69 Z1082 69)⟩,⟨(R u53 Z1874 53),Z5483,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u112 Z2474 112),Z6074,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R Z6767 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z336,Z3794,(R (R Z6921 u75 75) u89 89),Z336⟩,⟨(R Z1385 u19 19),Z5141,Z7433,(R Z1385 u19 19)⟩,⟨Z2084,Z5635,Z2084,Z2084⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6258 u75 75),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R Z614 u75 75),Z4758,(R (R Z7065 u75 75) u122 122),(R Z614 u75 75)⟩,⟨(R u96 Z1559 96),Z5251,Z7546,(R u96 Z1559 96)⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,⟨Z3108,Z6460,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4929,Z7154,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1752,Z5403,Z7740,Z1752⟩,⟨(R u112 Z2377 112),(R Z5942 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,Z6628,Z3392,Z3392⟩⟩,⟨⟨Z1138,Z5049,(R (R Z7332 u75 75) u89 89),Z1138⟩,⟨Z1951,Z5508,Z1951,Z1951⟩,⟨(R u113 Z2551 113),Z6112,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z6794,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35108 ok35108)

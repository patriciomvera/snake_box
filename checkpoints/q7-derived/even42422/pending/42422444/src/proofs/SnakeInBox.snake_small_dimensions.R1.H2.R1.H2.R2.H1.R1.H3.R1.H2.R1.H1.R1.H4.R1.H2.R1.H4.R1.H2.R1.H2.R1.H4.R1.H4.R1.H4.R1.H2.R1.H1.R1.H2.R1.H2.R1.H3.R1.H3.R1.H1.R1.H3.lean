import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s24585 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 7379535385880762466334) (lf 2113542) (lf 2113542)) (node (lf 16711622809) (lf 1107983372787269640) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 1107983372787417138) (lf 8389369947) (lf 8389369947)) (lf 2105597)) (node (node (lf 30238650343447) (lf 8043699252721969889338) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548465) (lf 909805195020763150) (lf 1548465) (lf 1548465)) (lf 16443613413) (lf 3506479)) (node (node (lf 8191210140627843104910) (lf 141303753916428) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 129756332400842) (lf 10335059994) (lf 129756332400842) (lf 129756332400842)) (lf 1657395039200477232) (lf 3441009)) (node (node (lf 11879686313) (lf 141303082745924) (lf 11879686313) (lf 11879686313)) (node (lf 65426780905495) (lf 97867675353126) (lf 65426780905495) (lf 65426780905495)) (lf 113643749955258445950812216) (lf 8043618169236979400728))) (node (node (node (lf 9740205152083120300038) (lf 8043744273325080887326) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1126003273486450842) (lf 1062927584632881164) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6376087639) (lf 1126015363751493700) (lf 6376087639) (lf 6376087639)) (lf 3383707)) (node (node (lf 117659959279767) (lf 9372081008709192351820) (lf 117659959279767) (lf 117659959279767)) (node (lf 1630279) (lf 891790796243107854) (lf 1630279) (lf 1630279)) (lf 136355549610152) (lf 3547567)) (node (node (lf 1368103) (lf 1157560354231730198) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 8707664928194223816730) (lf 13893198023) (lf 13893198023)) (lf 68727597867061) (lf 3187075)) (node (node (lf 31339638579237) (lf 97859890413576) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401685) (lf 8707755006783841157158) (lf 5973401685) (lf 5973401685)) (lf 140204713140459) (lf 9150296715071022415900))) (node (node (node (lf 9961593105864873598982) (lf 7527109346167288709164) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16980091061) (lf 14093533196) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 9224480056511715786868) (lf 17114587343) (lf 17114587343)) (lf 3211543)) (node (node (lf 120409073901723) (lf 17247076360) (lf 120409073901723) (lf 120409073901723)) (node (lf 1646665) (lf 9224480000436622770190) (lf 1646665) (lf 1646665)) (lf 139104127639725) (lf 3342667)) (node (node (lf 101166882300070) (lf 141303619682340) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027448465) (lf 11140382756) (lf 14027448465) (lf 14027448465)) (lf 134705544077493) (lf 3473791)) (node (node (lf 93696104730989123407757334) (lf 801723200399654920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 13288128580) (lf 14564368537) (lf 14564368537)) (lf 68727732019261) (lf 7379535384781250838556))) (node (node (node (lf 936845490254913678) (lf 9371783754641110941742) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819226783) (lf 1107994367903711244) (lf 12819226783) (lf 12819226783)) (lf 1810649) (lf 3473693)) (node (node (lf 1302559) (lf 137449758998536) (lf 1302559) (lf 1302559)) (node (lf 128656686547147) (lf 111060741341206) (lf 128656686547147) (lf 128656686547147)) (lf 17114734827) (lf 3359067)) (node (node (lf 1360121175480778766) (lf 13288611910) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1744981) (lf 945853783786012708) (lf 1744981) (lf 1744981)) (lf 136905775538359) (lf 6862963493724590800912)) (node (node (lf 9076653869361651826838) (lf 1098969576328445960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 135253487173706) (lf 138003542139035) (lf 138003542139035)) (lf 9445872510601273245884) (lf 9150566931048665137180)))) (node (node (node (node (lf 4764803079) (lf 7896044219945569435678) (lf 4764803079) (lf 4764803079)) (node (lf 67624193450011) (lf 135247849619464) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820701) (lf 8707773027779420438578) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 47830836371463) (lf 8855419042361449857082) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515681) (lf 97866064740366) (lf 1515681) (lf 1515681)) (lf 16175112393) (lf 3309875)) (node (node (lf 270365) (lf 17248141326) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 1125984577425539098) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 3539313)) (node (node (lf 1378133375436881971) (lf 1062958370958917665) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 135804250415303) (lf 115459861659686) (lf 135804250415303) (lf 135804250415303)) (lf 16712130777) (lf 6198817663272125448220))) (node (node (node (lf 42334217707533) (lf 9298140884738121613342) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124061) (lf 10334978060) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 9076707920249398837318) (lf 8523604055) (lf 8523604055)) (lf 3178765)) (node (node (lf 84628054252200188107210760) (lf 9372081013107238862932) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5839069255) (lf 1107963581578117134) (lf 5839069255) (lf 5839069255)) (lf 2056427) (lf 3260741)) (node (node (lf 10846928735012546469894) (lf 1157522971104264218) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14966972615) (lf 1125984577425801242) (lf 14966972615) (lf 14966972615)) (lf 1675407239156768820) (lf 3309947)) (node (node (lf 134702591025331) (lf 9529573384) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385289) (lf 9076743931454231822374) (lf 5973385289) (lf 5973385289)) (lf 140204578857179) (lf 8043537106642709839900))) (node (node (node (lf 113261375783055) (lf 8855274919476792344620) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228341807) (lf 16778215436) (lf 4228341807) (lf 4228341807)) (lf 778329) (lf 3424537)) (node (node (lf 119859250954395) (lf 91270269943816) (lf 119859250954395) (lf 119859250954395)) (node (lf 14027399367) (lf 9224065673668950442006) (lf 14027399367) (lf 14027399367)) (lf 139104396091597) (lf 3162451)) (node (node (lf 33538124849165) (lf 17248337958) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 1062940778772611108) (lf 1728595) (lf 1728595)) (lf 9150688575524852891828) (lf 5829873768000938803216)) (node (node (lf 135802102669479) (lf 10334978056) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978075) (lf 16375513156) (lf 67626206978075) (lf 67626206978075)) (lf 114852675792889672658419772) (lf 7896044218846057807900))) (node (node (node (lf 12147990681) (lf 9297996781644673400884) (lf 12147990681) (lf 12147990681)) (node (lf 516153) (lf 1099008059235991564) (lf 516153) (lf 516153)) (lf 1777873) (lf 3490079)) (node (node (lf 34636696870927) (lf 1318924) (lf 34636696870927) (lf 34636696870927)) (node (lf 59928551710789) (lf 135249997512726) (lf 59928551710789) (lf 59928551710789)) (lf 17114734767) (lf 3440993)) (node (node (lf 12819226791) (lf 14094180434) (lf 12819226791) (lf 12819226791)) (node (lf 134704738771155) (lf 909835981346619428) (lf 134704738771155) (lf 134704738771155)) (lf 140204310421719) (lf 9372026932528314974224)) (node (node (lf 3825639449) (lf 557064) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 135254024044626) (lf 138003407855819) (lf 138003407855819)) (lf 14093889002893577273406) (lf 9372080982320913285148)))) (node (node (node (node (lf 2617434119) (lf 9297996769550045495326) (lf 2617434119) (lf 2617434119)) (node (lf 138001394393243) (lf 1098989367538040840) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853205) (lf 8707809056576439468082) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 100615985504407) (lf 9372026955618059157562) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105505) (lf 115458251046926) (lf 2105505) (lf 2105505)) (lf 15369576617) (lf 3522871)) (node (node (lf 1319069) (lf 1098966829294845966) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 108861986488346) (lf 43435743043599) (lf 43435743043599)) (lf 16577880275) (lf 3252619)) (node (node (lf 102816619602099) (lf 1108000967859552338) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 137450094542886) (lf 135804116164807) (lf 135804116164807)) (lf 69827377979451) (lf 6862900449926877265948))) (node (node (node (lf 1207006484530167821) (lf 9372080983420424912926) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4094009373) (lf 11140382732) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 9224471024023693590598) (lf 8523603999) (lf 8523603999)) (lf 3211535)) (node (node (lf 32437673631771) (lf 9372063014101892137072) (lf 32437673631771) (lf 32437673631771)) (node (lf 5302181895) (lf 9076689875064563744782) (lf 5302181895) (lf 5302181895)) (lf 68727060930637) (lf 3211591)) (node (node (lf 12215189671) (lf 1062938033081122842) (lf 12215189671) (lf 12215189671)) (node (lf 5436465169) (lf 9224263834251578359834) (lf 5436465169) (lf 5436465169)) (lf 139104664576213) (lf 3416479)) (node (node (lf 16443220149) (lf 945833992576417800) (lf 16443220149) (lf 16443220149)) (node (lf 5973286937) (lf 11945934898) (lf 5973286937) (lf 5973286937)) (lf 9372081034555501134010) (lf 9297933718055750565916))) (node (node (node (lf 44531361898509) (lf 8043699245025388494892) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228243487) (lf 1107983372787269644) (lf 4228243487) (lf 4228243487)) (lf 729169) (lf 3195163)) (node (node (lf 51129237069837) (lf 97867339808776) (lf 51129237069837) (lf 51129237069837)) (node (lf 50033081294923) (lf 1098960780235407382) (lf 50033081294923) (lf 50033081294923)) (lf 139104127590573) (lf 3293523)) (node (node (lf 129754989985965) (lf 1125991177113255974) (lf 129754989985965) (lf 129754989985965)) (node (lf 185823505580115) (lf 557092) (lf 185823505580115) (lf 185823505580115)) (lf 8523817079) (lf 6198817656675055681552)) (node (node (lf 135801968418983) (lf 108856349065224) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 115462009143366) (lf 50033349713947) (lf 50033349713947)) (lf 139105067245805) (lf 9297996768450533867548))) (node (node (node (lf 14295670937) (lf 9372080995515052818484) (lf 14295670937) (lf 14295670937)) (node (lf 466993) (lf 82472901722126) (lf 466993) (lf 466993)) (lf 1712289) (lf 3309861)) (node (node (lf 86441664369572614550798358) (lf 17247535116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 44535388872717) (lf 909809593067536406) (lf 44535388872717) (lf 44535388872717)) (lf 17114456239) (lf 3539297)) (node (node (lf 7583703087) (lf 16375881844) (lf 7583703087) (lf 7583703087)) (node (lf 16443416787) (lf 1098989367538040868) (lf 16443416787) (lf 16443416787)) (lf 1144050661371822294) (lf 7526974227183351070744)) (node (node (lf 12416639157) (lf 15838576648) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 137454792163436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17114816703) (lf 7527046288075924013086)))) (node (node (node (node (lf 22541666230281) (lf 9298077834343338311710) (lf 22541666230281) (lf 22541666230281)) (node (lf 855787295844221082) (lf 9529573388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832804045) (lf 1126010965704917060) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 100066162573463) (lf 8855419052257054507084) (lf 100066162573463) (lf 100066162573463)) (node (lf 1459212463857270853) (lf 137448483930126) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16711753897) (lf 3440961)) (node (node (lf 1315079681447624741) (lf 10805755926) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912858300615) (lf 134150754304026) (lf 114912858300615) (lf 114912858300615)) (lf 16309182643) (lf 3449251)) (node (node (lf 133053122248883) (lf 1126029660020228204) (lf 133053122248883) (lf 133053122248883)) (node (lf 135804116066455) (lf 891803990382641190) (lf 135804116066455) (lf 135804116066455)) (lf 13946306041455445753914) (lf 7822131141761518780444))) (node (node (node (lf 43432789811215) (lf 6862972516317008347180) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107373) (lf 11945787404) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 9003074068540780544074) (lf 14967070879) (lf 14967070879)) (lf 3440913)) (node (node (lf 1270064576834289691) (lf 88520216551438) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 117661570236615) (lf 8707809036785230168078) (lf 117661570236615) (lf 117661570236615)) (lf 1639378441600868428) (lf 3162443)) (node (node (lf 31338833158153) (lf 111061479538724) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436416017) (lf 9224434971037418749978) (lf 5436416017) (lf 5436416017)) (lf 136905641074869) (lf 3539325)) (node (node (lf 65424633258023) (lf 693636807732150280) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 129754318340146) (lf 16711885015) (lf 16711885015)) (lf 2072701) (lf 8043591149838238384156))) (node (node (node (lf 82209907429036952849072140) (lf 9372026947921477763116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325103) (lf 909835981346619404) (lf 12819325103) (lf 12819325103)) (lf 1827037) (lf 3326235)) (node (node (lf 12684861595) (lf 134151224066056) (lf 12684861595) (lf 12684861595)) (node (lf 181425459019851) (lf 9076545764274534137878) (lf 181425459019851) (lf 181425459019851)) (lf 8855504637150434525356) (lf 3539285)) (node (node (lf 129754989985965) (lf 1318980) (lf 129754989985965) (lf 129754989985965)) (node (lf 119861130461395) (lf 15838576676) (lf 119861130461395) (lf 119861130461395)) (lf 8523800663) (lf 8043492064049366286352)) (node (node (lf 135801968320663) (lf 11140382728) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 137452242026566) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445872513900345131228) (lf 8043708243428550230044))) (node (node (node (lf 1745077) (lf 9372026953419035902006) (lf 1745077) (lf 1745077)) (node (lf 1564861) (lf 9002704740385986658318) (lf 1564861) (lf 1564861)) (lf 1990891) (lf 3391789)) (node (node (lf 105014031999119) (lf 141301337702412) (lf 105014031999119) (lf 105014031999119)) (node (lf 130306155323595) (lf 7748542320551616135190) (lf 130306155323595) (lf 130306155323595)) (lf 139654084542638) (lf 3342701)) (node (node (lf 7583703057) (lf 17249026170) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 1108015258624950308) (lf 65426781003847) (lf 65426781003847)) (lf 1144050111280234678) (lf 9297870665461944008728)) (node (node (lf 12416622761) (lf 97861098684424) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 891810587452407858) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1056893) (lf 6862999530218191224862))))) (node (node (node (node (node (lf 1006706695) (lf 7527109338470707314718) (lf 1006706695) (lf 1006706695)) (node (lf 1531963) (lf 1125997771565187080) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1125997771565334578) (lf 6241869853) (lf 6241869853)) (lf 2105593)) (node (node (lf 47830836387863) (lf 8043708259921224646714) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548449) (lf 91268994875406) (lf 1548449) (lf 1548449)) (lf 974919) (lf 3162419)) (node (node (lf 8191210140627843072142) (lf 141304022384652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1062970472298815690) (lf 909811792090529818) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 13577380161132188794928) (lf 3457393)) (node (node (lf 11879653521) (lf 141303619682372) (lf 11879653521) (lf 11879653521)) (node (lf 103367511432038939215151126) (lf 11140628518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872528070710259286072) (lf 9298077831044803428376))) (node (node (node (lf 9740205152083657170950) (lf 9298122870339612098590) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1126004372998078618) (lf 1098956382188716044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087631) (lf 1126035154961088580) (lf 6376087631) (lf 6376087631)) (lf 3178761)) (node (node (lf 1253401) (lf 9372026966613175435342) (lf 1253401) (lf 1253401)) (node (lf 47834058006599) (lf 945833992576860174) (lf 47834058006599) (lf 47834058006599)) (lf 1941739) (lf 3178821)) (node (node (lf 3691323431) (lf 1125988427595989014) (lf 3691323431) (lf 3691323431)) (node (lf 113813078204559) (lf 9224173762259030786074) (lf 113813078204559) (lf 113813078204559)) (lf 66528305913909) (lf 3219847)) (node (node (lf 64324987412517) (lf 675618010907656200) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401673) (lf 9002902911963730853926) (lf 5973401673) (lf 5973401673)) (lf 139105067163867) (lf 9297870667660967264284))) (node (node (node (lf 113811198828687) (lf 7822257251347178405932) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091053) (lf 15838576652) (lf 16980091053) (lf 16980091053)) (lf 14966972575) (lf 3277079)) (node (node (lf 102265185861787) (lf 88520215609352) (lf 102265185861787) (lf 102265185861787)) (node (lf 40136939708425) (lf 84672461881366) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 3490125)) (node (node (lf 1417261) (lf 137449758998564) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 91264028819492) (lf 14027432137) (lf 14027432137)) (lf 9298276040563618513108) (lf 3506559)) (node (node (lf 101717107957927) (lf 909809593067159560) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711884953) (lf 13556596804) (lf 16711884953) (lf 16711884953)) (lf 68727329366109) (lf 7527109337371195686940))) (node (node (node (lf 936845490254913678) (lf 9372080992216517935150) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 17114325167) (lf 945866977925742604) (lf 17114325167) (lf 17114325167)) (lf 1810641) (lf 3490077)) (node (node (lf 17044242358287) (lf 88521021014028) (lf 17044242358287) (lf 17044242358287)) (node (lf 128657491853515) (lf 115458787917846) (lf 128657491853515) (lf 128657491853515)) (lf 16175161551) (lf 3318163)) (node (node (lf 97318524477583) (lf 17248600134) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158341) (lf 108856349327396) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672215) (lf 8855247882485865283600)) (node (node (lf 3825655849) (lf 1107976775717404680) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066955) (lf 137452510462026) (lf 122610245066955) (lf 122610245066955)) (lf 2089087) (lf 9298140883638609985564)))) (node (node (node (node (lf 1543626759) (lf 8043618172535514284062) (lf 1543626759) (lf 1543626759)) (node (lf 67623924949019) (lf 909835981346619400) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369933) (lf 9002920932959310135346) (lf 8389369933) (lf 8389369933)) (lf 3227907)) (node (node (lf 47832447049751) (lf 9150566947541339553850) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105529) (lf 9530015758) (lf 2105529) (lf 2105529)) (lf 16175112361) (lf 3326259)) (node (node (lf 270361) (lf 891801246435426318) (lf 270361) (lf 270361)) (node (lf 44535523139655) (lf 91269800181786) (lf 44535523139655) (lf 44535523139655)) (lf 16443662547) (lf 3277173)) (node (node (lf 168228903354419) (lf 1107994370789785670) (lf 168228903354419) (lf 168228903354419)) (node (lf 119311441649815) (lf 129753513033766) (lf 119311441649815) (lf 119311441649815)) (lf 9445854497302812229816) (lf 6346391615862070296604))) (node (node (node (lf 42334217805837) (lf 9371927861033094037534) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107771) (lf 294924) (lf 8389107771) (lf 8389107771)) (node (lf 6376054815) (lf 9224281872839343685702) (lf 6376054815) (lf 6376054815)) (lf 3244301)) (node (node (lf 10330573028833030774792) (lf 9372026971011221946454) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4899528711) (lf 7453376396575170412558) (lf 4899528711) (lf 4899528711)) (lf 1925323) (lf 3293509)) (node (node (lf 100617059377319) (lf 891801247240732698) (lf 100617059377319) (lf 100617059377319)) (node (lf 122609439662223) (lf 7453376403172240179226) (lf 122609439662223) (lf 122609439662223)) (lf 1675405039931916340) (lf 3342715)) (node (node (lf 12685058227) (lf 78069889089544) (lf 12685058227) (lf 12685058227)) (node (lf 8120901717) (lf 9076861025044543668262) (lf 8120901717) (lf 8120901717)) (lf 140204578791643) (lf 6862963500321660567580))) (node (node (node (lf 927837191354318991) (lf 9150422824656682041388) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341791) (lf 97861098684428) (lf 4228341791) (lf 4228341791)) (lf 778321) (lf 3473689)) (node (node (lf 119859250970779) (lf 270344) (lf 119859250970779) (lf 119859250970779)) (node (lf 14564270279) (lf 10066624534) (lf 14564270279) (lf 14564270279)) (lf 139104396091565) (lf 3195219)) (node (node (lf 59926403915789) (lf 891803996489564198) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 1107976775717404708) (lf 50033618231379) (lf 50033618231379)) (lf 9298262528114529304756) (lf 6198808649475800924176)) (node (node (lf 105015642841255) (lf 1125984577425457160) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 16509747268) (lf 52232909905947) (lf 52232909905947)) (lf 114852675792889672658288700) (lf 8043618171436002656284))) (node (node (node (lf 14295474329) (lf 7896161325630509187124) (lf 14295474329) (lf 14295474329)) (node (lf 516145) (lf 1108019656671526924) (lf 516145) (lf 516145)) (lf 2105561) (lf 3178789)) (node (node (lf 52228882915343) (lf 2105356) (lf 52228882915343) (lf 52228882915343)) (node (lf 42336231399437) (lf 137449020801046) (lf 42336231399437) (lf 42336231399437)) (lf 16174932143) (lf 3473761)) (node (node (lf 11745419407) (lf 17248698450) (lf 11745419407) (lf 11745419407)) (node (lf 14564368595) (lf 1098987168514752548) (lf 14564368595) (lf 14564368595)) (lf 140204310421687) (lf 9372080975723843518480)) (node (node (lf 8120639541) (lf 13288128520) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 137453047332946) (lf 120410684874907) (lf 120410684874907)) (lf 14093889002893308837950) (lf 6862945487022662680606)))) (node (node (node (node (lf 4764917767) (lf 9371783745845017919518) (lf 4764917767) (lf 4764917767)) (node (lf 105015911276699) (lf 1099008059235991560) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 9076861031641613434930) (lf 14832853197) (lf 14832853197)) (lf 3326211)) (node (node (lf 118208171548823) (lf 9372080998813587701818) (lf 118208171548823) (lf 118208171548823)) (node (lf 9445588753034933305504) (lf 129751902421006) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16712081609) (lf 3350935)) (node (node (lf 1319065) (lf 1157559254183215118) (lf 1319065) (lf 1319065)) (node (lf 52232104534031) (lf 111061009776666) (lf 52232104534031) (lf 52232104534031)) (lf 16577880243) (lf 3375481)) (node (node (lf 133602945179827) (lf 1126015366369067090) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 801731997700866086) (lf 118211661586583) (lf 118211661586583)) (lf 68727731871803) (lf 7379409283991684235292))) (node (node (node (lf 1171471) (lf 8043618178033072422952) (lf 1171471) (lf 1171471)) (node (lf 8389107757) (lf 891803990382395404) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 8707809069770579001418) (lf 14967070935) (lf 14967070935)) (lf 3244303)) (node (node (lf 50029859676187) (lf 9372081028500401651824) (lf 50029859676187) (lf 50029859676187)) (node (lf 5839052807) (lf 7748542316153569624078) (lf 5839052807) (lf 5839052807)) (lf 68727060930605) (lf 3342663)) (node (node (lf 12215238823) (lf 1157559254988521498) (lf 12215238823) (lf 12215238823)) (node (lf 5436448841) (lf 9002920919765170602010) (lf 5436448841) (lf 5436448841)) (lf 139104664576181) (lf 3441021)) (node (node (lf 1098981675520925874) (lf 1062927584632881160) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120901657) (lf 108863597101106) (lf 8120901657) (lf 8120901657)) (lf 9372081034554964132026) (lf 6715398554930970476572))) (node (node (node (lf 44531361898505) (lf 9150503889449974857772) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341871) (lf 108856349327372) (lf 8523341871) (lf 8523341871)) (lf 1056857) (lf 3244315)) (node (node (lf 10478020867438799962124) (lf 17247535112) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1486237360290627659) (lf 1125982378402283542) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 139104127393965) (lf 3342675)) (node (node (lf 15839133869) (lf 11946696754) (lf 15839133869) (lf 15839133869)) (node (lf 185823505596499) (lf 13288128548) (lf 185823505596499) (lf 185823505596499)) (lf 8121147479) (lf 6346391609265000529936)) (node (node (lf 135801968418967) (lf 111055640756232) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694811) (lf 129755660517446) (lf 67626072694811) (lf 67626072694811)) (lf 139105067245757) (lf 9371783744745506291740))) (node (node (node (lf 1482909) (lf 8043618185729653817398) (lf 1482909) (lf 1482909)) (node (lf 1056825) (lf 675618013994729486) (lf 1056825) (lf 1056825)) (lf 9445732885817342951584) (lf 3326245)) (node (node (lf 86441664369572614550765582) (lf 108862456250380) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59929625468997) (lf 1107967979624628246) (lf 59929625468997) (lf 59929625468997)) (lf 139654084772046) (lf 3178861)) (node (node (lf 3288703017) (lf 17248977012) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269854716114) (lf 1107996566926999588) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144050661371822262) (lf 8043483061248158040088)) (node (node (lf 12416639145) (lf 16375513096) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 135256305746036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445881521099733975230) (lf 8043555122140730982430)))) (node (node (node (node (lf 40133852274697) (lf 8043708244528061857822) (lf 40133852274697) (lf 40133852274697)) (node (lf 1126004373065261234) (lf 78069889089548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353237) (lf 1062964968028782660) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 117658348617879) (lf 9298140910026889052236) (lf 117658348617879) (lf 117658348617879)) (node (lf 178125984563269) (lf 801718803561332750) (lf 178125984563269) (lf 178125984563269)) (lf 136355549839560) (lf 3473729)) (node (node (lf 160531650773029) (lf 17248206870) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448523) (lf 135250265948186) (lf 14027448523) (lf 14027448523)) (lf 9224480056519836713138) (lf 3473785)) (node (node (lf 133053390684339) (lf 1157562559026380908) (lf 133053390684339) (lf 133053390684339)) (node (lf 8191327264458147414166) (lf 1107976775717650470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1702428837122097210) (lf 7895918118056491204636))) (node (node (node (lf 43433863553039) (lf 6862999537914772619308) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107357) (lf 557068) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 9076897073632771997770) (lf 14967038159) (lf 14967038159)) (lf 3457297)) (node (node (lf 102815008792731) (lf 134151224172660) (lf 102815008792731) (lf 102815008792731)) (node (lf 13826064583) (lf 9003074035555431710734) (lf 13826064583) (lf 13826064583)) (lf 1639378441399271468) (lf 3244363)) (node (node (lf 10920724719606218145800) (lf 115459526115364) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965201) (lf 9076897047244492931098) (lf 7583965201) (lf 7583965201)) (lf 139104664461525) (lf 3359103)) (node (node (lf 65424633258007) (lf 82465788182536) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 134152364916786) (lf 14564384921) (lf 14564384921)) (lf 68727732084845) (lf 6863008536317934354460))) (node (node (node (lf 82209907429036952849072136) (lf 9372080991117006307372) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325087) (lf 945864778902454284) (lf 12819325087) (lf 12819325087)) (lf 1827025) (lf 3375389)) (node (node (lf 14832345243) (lf 141303619682312) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 97866601611286) (lf 120410416455883) (lf 120410416455883)) (lf 9298240007368015970476) (lf 3359063)) (node (node (lf 1433647) (lf 2105412) (lf 1433647) (lf 1433647)) (node (lf 133055269994707) (lf 16375513124) (lf 133055269994707) (lf 133055269994707)) (lf 8523800631) (lf 6346436645261274316816)) (node (node (lf 7010591510958326464662) (lf 801731996492808200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 115462277578826) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345131196) (lf 8043735265026314502172))) (node (node (node (lf 116560313417880) (lf 9372062982216054931510) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564849) (lf 747675606019506190) (lf 1564849) (lf 1564849)) (lf 16242262244) (lf 3522861)) (node (node (lf 7010483411371519295630) (lf 141303082745868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 130306960629963) (lf 9002920917566147346454) (lf 130306960629963) (lf 130306960629963)) (lf 139653681889454) (lf 3285391)) (node (node (lf 11879702701) (lf 1157533967831318578) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 1108019656671526948) (lf 47834326425623) (lf 47834326425623)) (lf 2039929) (lf 6862963498122637312024)) (node (node (lf 16711622837) (lf 945853783786012680) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 909824986230325298) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056889) (lf 8043591150937750011934))))) (node (node (node (node (node (lf 1543577607) (lf 7600896314765679738910) (lf 1543577607) (lf 1543577607)) (node (lf 67624059232283) (lf 108856349327368) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241820749) (lf 9076689894855773044786) (lf 6241820749) (lf 6241820749)) (lf 2105585)) (node (node (lf 47832447000599) (lf 8043735281518988918842) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105533) (lf 7305658328797149446158) (lf 2105533) (lf 2105533)) (lf 974887) (lf 3227955)) (node (node (lf 1318945) (lf 747686058359308302) (lf 1318945) (lf 1318945)) (node (lf 129757137707210) (lf 945840589646364698) (lf 129757137707210) (lf 129757137707210)) (lf 1974509) (lf 3482023)) (node (node (lf 16174686377) (lf 137449758998596) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 108862791794726) (lf 119311441748167) (lf 119311441748167)) (lf 13872528070710125068344) (lf 9372026936926361485336))) (node (node (node (lf 24740957921293) (lf 8855419026968287068190) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124085) (lf 10066509836) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 7748542346939895201862) (lf 8523604059) (lf 8523604059)) (lf 3211529)) (node (node (lf 10330428900450345598984) (lf 9372081009808703979598) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5302198343) (lf 1062927584633323534) (lf 5302198343) (lf 5302198343)) (lf 16846266603) (lf 3195205)) (node (node (lf 2751782919) (lf 10805788698) (lf 2751782919) (lf 2751782919)) (node (lf 14966972619) (lf 909811792090791962) (lf 14966972619) (lf 14966972619)) (lf 68727329169461) (lf 3244411)) (node (node (lf 11363716799950966136882) (lf 693632409685573640) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120901719) (lf 9002920926362240368678) (lf 8120901719) (lf 8120901719)) (lf 139105067163835) (lf 9371657643955939688476))) (node (node (node (lf 95668115996815) (lf 7896044227642150830124) (lf 95668115996815) (lf 95668115996815)) (node (lf 16980091037) (lf 16375513100) (lf 16980091037) (lf 16980091037)) (lf 17114587295) (lf 3375385)) (node (node (lf 119857371906203) (lf 141297310679048) (lf 119857371906203) (lf 119857371906203)) (node (lf 12101460473106039095304) (lf 8707556839604143472662) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 139104396091621) (lf 3457359)) (node (node (lf 26941055082509) (lf 141304022384676) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 891803990382395428) (lf 14027432081) (lf 14027432081)) (lf 9298276040563618513076) (lf 3539327)) (node (node (lf 135802102669491) (lf 1098960780235292680) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 14093533252) (lf 1794139) (lf 1794139)) (lf 68727329366077) (lf 7600896313666168111132))) (node (node (node (lf 114361021759633) (lf 9371765743541136310324) (lf 114361021759633) (lf 114361021759633)) (node (lf 17114325151) (lf 1098989367538040844) (lf 17114325151) (lf 17114325151)) (lf 2105565) (lf 3359007)) (node (node (lf 34636696870935) (lf 141297579147276) (lf 34636696870935) (lf 34636696870935)) (node (lf 128657491869899) (lf 129752439291926) (lf 128657491869899) (lf 128657491869899)) (lf 16175161519) (lf 3375457)) (node (node (lf 11879702695) (lf 13557309514) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262711230546) (lf 111055641018404) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204444672183) (lf 9371765723749927010320)) (node (node (lf 3825655833) (lf 1125991174495322120) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 129756465823826) (lf 138003676356819) (lf 138003676356819)) (lf 14093889002893577470014) (lf 9371927859933582409756)))) (node (node (node (node (lf 2617368583) (lf 8855274911780210950174) (lf 2617368583) (lf 2617368583)) (node (lf 103916399648923) (lf 1098987168514752520) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 9076707909254282559538) (lf 6241755165) (lf 6241755165)) (lf 3260675)) (node (node (lf 10256632915856673923078) (lf 9298140900131284402234) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1450145) (lf 108861181181966) (lf 1450145) (lf 1450145)) (lf 16711983305) (lf 3391797)) (node (node (lf 270353) (lf 945844441963970574) (lf 270353) (lf 270353)) (node (lf 44535523139599) (lf 97866870046746) (lf 44535523139599) (lf 44535523139599)) (lf 16443662515) (lf 3309941)) (node (node (lf 168229171789875) (lf 1157560357452955718) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609976631495) (lf 134151559610406) (lf 122609976631495) (lf 122609976631495)) (lf 2056315) (lf 6420178592157042720796))) (node (node (node (lf 1207006483456327693) (lf 9372026940224896368670) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 4094074909) (lf 129749620129804) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 9224317901636362715206) (lf 8523604047) (lf 8523604047)) (lf 3293453)) (node (node (lf 972878685320454294) (lf 9372081014206750490710) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 5839118407) (lf 8707754993589701623822) (lf 5839118407) (lf 5839118407)) (lf 16846250187) (lf 3342661)) (node (node (lf 100067236446375) (lf 945844442769276954) (lf 100067236446375) (lf 100067236446375)) (node (lf 13893165199) (lf 7748524308352129875994) (lf 13893165199) (lf 13893165199)) (lf 1675407238955171892) (lf 3375485)) (node (node (lf 134702859460787) (lf 891790796242665480) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385241) (lf 9224434977634488516646) (lf 5973385241) (lf 5973385241)) (lf 140204578660539) (lf 7527046286976412385308))) (node (node (node (lf 113261375897743) (lf 9297996777246626889772) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341883) (lf 909824986230177804) (lf 8523341883) (lf 8523341883)) (lf 761945) (lf 3490073)) (node (node (lf 1286173) (lf 1318920) (lf 1286173) (lf 1286173)) (node (lf 118761216090310) (lf 891795194289356822) (lf 118761216090310) (lf 118761216090310)) (lf 132507057627309) (lf 3227987)) (node (node (lf 11068532865974057410572) (lf 945847192018108454) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1522266157846528083) (lf 1125991174495322148) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9298276040562678857908) (lf 6862891436130552741904)) (node (node (lf 135802505322675) (lf 91262015537160) (lf 135802505322675) (lf 135802505322675)) (node (lf 67626341195803) (lf 16778215492) (lf 67626341195803) (lf 67626341195803)) (lf 114852675792889672121417788) (lf 8855274910680699322396))) (node (node (node (lf 1482905) (lf 9372026952319524274228) (lf 1482905) (lf 1482905)) (node (lf 499769) (lf 5682272792713718054926) (lf 499769) (lf 499769)) (lf 1777825) (lf 3227941)) (node (node (lf 52231030431771) (lf 97867339808780) (lf 52231030431771) (lf 52231030431771)) (node (lf 59928551710733) (lf 9002812831175090257942) (lf 59928551710733) (lf 59928551710733)) (lf 17114685647) (lf 3490145)) (node (node (lf 855780697969049742) (lf 15839010924) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134705007206611) (lf 1126008766681628708) (lf 134705007206611) (lf 134705007206611)) (lf 135805995245751) (lf 5829873772398985314328)) (node (node (lf 3825541145) (lf 13556596744) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855771) (lf 134156257230956) (lf 138003407855771) (lf 138003407855771)) (lf 17114816759) (lf 8043537107742221467678)))) (node (node (node (node (lf 4765048839) (lf 8043681222930297585694) (lf 4765048839) (lf 4765048839)) (node (lf 138001528610995) (lf 1108019656671526920) (lf 138001528610995) (lf 138001528610995)) (node (lf 16980353243) (lf 1107994367903711300) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 118209782161559) (lf 9372026963314640552008) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412161093) (lf 134149948997646) (lf 46734412161093) (lf 46734412161093)) (lf 16712081577) (lf 3375425)) (node (node (lf 1319057) (lf 1107974028549603342) (lf 1319057) (lf 1319057)) (node (lf 100948774286038799349235726) (lf 115459056353306) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846315731) (lf 3408249)) (node (node (lf 133603213631667) (lf 1157559260491448428) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 8707664934791293583398) (lf 135804116164759) (lf 135804116164759)) (lf 69827243499579) (lf 7526983236581629083676))) (node (node (node (lf 17043571204103) (lf 9372026945722454507560) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389107741) (lf 1098969576328445964) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 9002956974950468698186) (lf 14967070927) (lf 14967070927)) (lf 3375377)) (node (node (lf 50031738724379) (lf 9372081032898448162936) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664488512367419398) (lf 9002920913168100835342) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 62129722466349) (lf 3457353)) (node (node (lf 1384489) (lf 1318948) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 9002956948562189631514) (lf 5436448785) (lf 5436448785)) (lf 139104933028053) (lf 3473789)) (node (node (lf 1499191) (lf 1098956382188716040) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 111062620389426) (lf 14564384981) (lf 14564384981)) (lf 9298289549712696230074) (lf 6862972507520915324956))) (node (node (node (lf 44531361882121) (lf 9298077842039919706156) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341855) (lf 111055641018380) (lf 8523341855) (lf 8523341855)) (lf 1056849) (lf 3277083)) (node (node (lf 10478164998020239958042) (lf 115459526115336) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 181424653697099) (lf 91269531746326) (lf 181424653697099) (lf 181424653697099)) (lf 9298240007368016167116) (lf 3391829)) (node (node (lf 129754989985965) (lf 17248436274) (lf 129754989985965) (lf 129754989985965)) (node (lf 120410953392339) (lf 13556596772) (lf 120410953392339) (lf 120410953392339)) (lf 8121147447) (lf 6862900443329807499280)) (node (node (lf 105015642742935) (lf 134148203511816) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072629275) (lf 134153707094086) (lf 67626072629275) (lf 67626072629275)) (lf 139104664527037) (lf 8043681221830785957916))) (node (node (node (lf 1745053) (lf 9371864823832450269238) (lf 1745053) (lf 1745053)) (node (lf 1056817) (lf 8707538820807587446798) (lf 1056817) (lf 1056817)) (lf 1925349) (lf 3309863)) (node (node (lf 87421577519247) (lf 111061479538700) (lf 87421577519247) (lf 87421577519247)) (node (lf 59928551661581) (lf 7453376400973216923670) (lf 59928551661581) (lf 59928551661581)) (lf 139654084772014) (lf 3244397)) (node (node (lf 3288702993) (lf 17248993398) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1126010965704917028) (lf 1761367) (lf 1761367)) (lf 1117028513516011702) (lf 6862900447727854010392)) (node (node (lf 12416639129) (lf 16509747208) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 137455329034356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473) (lf 6862972508620426952734)))) (node (node (node (node (lf 9740061028098951421958) (lf 9298086841542593069086) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 9224227824150620029082) (lf 909805195020582924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 1098993765584617540) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 117659959230615) (lf 9372026965513663807564) (lf 117659959230615) (lf 117659959230615)) (node (lf 178126521434181) (lf 7453286324582622838798) (lf 178126521434181) (lf 178126521434181)) (lf 136355549839528) (lf 3506497)) (node (node (lf 160532187643941) (lf 1062938032812687382) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027448519) (lf 137449289236506) (lf 14027448519) (lf 14027448519)) (lf 2007157) (lf 3506553)) (node (node (lf 133053390700723) (lf 78066265194504) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798002144061571222) (lf 1125991174495567910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1702429936633724986) (lf 8043492070646436053020))) (node (node (node (lf 9961593097067841052678) (lf 9371765739143089799212) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16980091067) (lf 13288128524) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 9224471026222716846154) (lf 17114587351) (lf 17114587351)) (lf 3490065)) (node (node (lf 120407194837147) (lf 137449759055994) (lf 120407194837147) (lf 120407194837147)) (node (lf 14362935495) (lf 9076861011850404134926) (lf 14362935495) (lf 14362935495)) (lf 132507057873069) (lf 3260747)) (node (node (lf 11879653543) (lf 141303082745892) (lf 11879653543) (lf 11879653543)) (node (lf 14027448525) (lf 9224470999834437779482) (lf 14027448525) (lf 14027448525)) (lf 139104664461493) (lf 3383707)) (node (node (lf 93694038668630720082395158) (lf 747680004065902600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368585) (lf 135251876560946) (lf 14564368585) (lf 14564368585)) (lf 68727732084829) (lf 8043600157037493141532))) (node (node (node (lf 82209907429036952849055752) (lf 8043618181331607306286) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292319) (lf 1062958370958917644) (lf 12819292319) (lf 12819292319)) (lf 2105567) (lf 3391773)) (node (node (lf 14832607389) (lf 135250735710216) (lf 14832607389) (lf 14832607389)) (node (lf 1053962173398221003) (lf 10066886678) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9298226494919463764140) (lf 3424599)) (node (node (lf 34637770711055) (lf 13288128545) (lf 34637770711055) (lf 34637770711055)) (node (lf 133055538430163) (lf 16509747236) (lf 133055538430163) (lf 133055538430163)) (lf 140204444672243) (lf 6420223621556246741008)) (node (node (lf 9076653869361651925158) (lf 891803990382395400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 129755928952906) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345000124) (lf 8043744272225569259548))) (node (node (node (lf 1237015) (lf 9372080996614564446262) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 9529753614) (lf 1564833) (lf 1564833)) (lf 1941733) (lf 3359023)) (node (node (lf 8191075032088930599054) (lf 134151224066060) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1062970472298815690) (lf 9076707893861119770646) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1974385) (lf 3375473)) (node (node (lf 11879702697) (lf 1157554858552557618) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 1126034055449444388) (lf 65426781003799) (lf 65426781003799)) (lf 66528440393817) (lf 7527046284777389129752)) (node (node (lf 12416524441) (lf 1062947375842476040) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 945853783786160178) (lf 6241869909) (lf 6241869909)) (lf 1056881) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 2617319431) (lf 7822257243650597011486) (lf 2617319431) (lf 2617319431)) (node (lf 67624193450035) (lf 115454224400392) (lf 67624193450035) (lf 67624193450035)) (node (lf 8389369941) (lf 7748542335944778924082) (lf 8389369941) (lf 8389369941)) (lf 3162371)) (node (node (lf 30238650327047) (lf 8043744288718243676218) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515697) (lf 9002758783581515202574) (lf 1515697) (lf 1515697)) (lf 581671) (lf 3277107)) (node (node (lf 270367) (lf 10805690382) (lf 270367) (lf 270367)) (node (lf 129757137731789) (lf 1098962979258662938) (lf 129757137731789) (lf 129757137731789)) (lf 16577896691) (lf 3506545)) (node (node (lf 1466419) (lf 1157540566243360838) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 111061815083046) (lf 135804250415315) (lf 135804250415315)) (lf 16712130805) (lf 9372080980121890029592))) (node (node (node (lf 42333143965709) (lf 9150566932148176764958) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124077) (lf 801723200399654924) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 9002920943954426413126) (lf 6376087583) (lf 6376087583)) (lf 3326217)) (node (node (lf 10330573028833030774806) (lf 9372026969911710318676) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 43435608825863) (lf 1098956382189158414) (lf 43435608825863) (lf 43435608825863)) (lf 15906726091) (lf 3227973)) (node (node (lf 3691307015) (lf 17248239642) (lf 3691307015) (lf 3691307015)) (node (lf 13893197967) (lf 945840589646626842) (lf 13893197967) (lf 13893197967)) (lf 1675407239156768852) (lf 3277179)) (node (node (lf 12416622771) (lf 747675606019325960) (lf 12416622771) (lf 12416622771)) (node (lf 5973401625) (lf 9076707902657212792870) (lf 5973401625) (lf 5973401625)) (lf 139105067032763) (lf 6862945485923151052828))) (node (node (node (lf 113260302041231) (lf 8043618180232095678508) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341815) (lf 16509747212) (lf 4228341815) (lf 4228341815)) (lf 778333) (lf 3408153)) (node (node (lf 981886983952629915) (lf 10804822024) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12101460473106039078920) (lf 9002704744784033169430) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 132507057823917) (lf 3539279)) (node (node (lf 59926672416781) (lf 11141390374) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174948553) (lf 909818389160312868) (lf 16174948553) (lf 16174948553)) (lf 9298276040563618382004) (lf 7526956208386795044880)) (node (node (lf 101717107859607) (lf 1107967979624251400) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 15838576708) (lf 51133398278171) (lf 51133398278171)) (lf 114852675792889672658419804) (lf 7822257242551085383708))) (node (node (node (lf 1286297) (lf 8043618184630142189620) (lf 1286297) (lf 1286297)) (node (lf 516157) (lf 1062964968028782604) (lf 516157) (lf 516157)) (lf 1810593) (lf 3408159)) (node (node (lf 52228882915351) (lf 91270269943820) (lf 52228882915351) (lf 52228882915351)) (node (lf 1679437) (lf 134150485868566) (lf 1679437) (lf 1679437)) (lf 17114734799) (lf 3408225)) (node (node (lf 105015105872015) (lf 17248632906) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308438262711230532) (lf 137447141310500) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 136905775308983) (lf 8043618164838932889616)) (node (node (lf 8120639543) (lf 11945787400) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 134154512400466) (lf 122610245066907) (lf 122610245066907)) (lf 115457138711704186634616894) (lf 9372026939125384740892)))) (node (node (node (node (lf 4764852231) (lf 9150422816960100646942) (lf 4764852231) (lf 4764852231)) (node (lf 138001394393267) (lf 945866977925742600) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 9224281861844227407922) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 10256777044239291965446) (lf 9371927876426256826426) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2105521) (lf 111060204470286) (lf 2105521) (lf 2105521)) (lf 16711983273) (lf 3359031)) (node (node (lf 1319071) (lf 1062938032275816462) (lf 1319071) (lf 1319071)) (node (lf 44535523106831) (lf 10335322138) (lf 44535523106831) (lf 44535523106831)) (lf 16846348531) (lf 3342709)) (node (node (lf 168229171806259) (lf 1157554860700041298) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609976631447) (lf 135251071254566) (lf 122609976631447) (lf 122609976631447)) (lf 69827377979483) (lf 6641539521041959993372))) (node (node (node (lf 1207006484530069517) (lf 9298275992726942973982) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107765) (lf 137447141048332) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 9076897071433748742214) (lf 6375989279) (lf 6375989279)) (lf 3326221)) (node (node (lf 1269787) (lf 9372026973210245202010) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 9002902898769591320590) (lf 47834057990151) (lf 47834057990151)) (lf 1941613) (lf 3162439)) (node (node (lf 11678318759) (lf 1157540563290570778) (lf 11678318759) (lf 11678318759)) (node (lf 8191291231262545068174) (lf 9002902905366661087258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104933028083) (lf 3391869)) (node (node (lf 16443154611) (lf 909805195020582920) (lf 16443154611) (lf 16443154611)) (node (lf 8120901705) (lf 9224471006431507546150) (lf 8120901705) (lf 8120901705)) (lf 9372081034555501134042) (lf 8043555121041219354652))) (node (node (node (lf 9346855575561) (lf 7822338316140471222316) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309023) (lf 1098976173398310924) (lf 4228309023) (lf 4228309023)) (lf 761937) (lf 3522841)) (node (node (lf 33537051025421) (lf 1056776) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663051) (lf 909809593067274262) (lf 1663051) (lf 1663051)) (lf 139104127590605) (lf 3277139)) (node (node (lf 12617908397) (lf 1107976778603741222) (lf 12617908397) (lf 12617908397)) (node (lf 185823237144659) (lf 11945787428) (lf 185823237144659) (lf 185823237144659)) (lf 2023543) (lf 8043483056850111528976)) (node (node (lf 100617327796375) (lf 294920) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 111063962566726) (lf 67626072694859) (lf 67626072694859)) (lf 114852675792886373586534460) (lf 9150422815860589019164))) (node (node (node (lf 1745049) (lf 9372062981116543303732) (lf 1745049) (lf 1745049)) (node (lf 499761) (lf 6124994650483552600078) (lf 499761) (lf 499761)) (lf 2105553) (lf 3260709)) (node (node (lf 86441664234464075638292494) (lf 10805084172) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 59928820162629) (lf 9076599807470062682134) (lf 59928820162629) (lf 59928820162629)) (lf 17114685615) (lf 3514795)) (node (node (lf 3288719377) (lf 17248911468) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 945866977925742628) (lf 14832804051) (lf 14832804051)) (lf 140204310192311) (lf 6862891440528599253016)) (node (node (lf 8120639513) (lf 14093533192) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 135255768875116) (lf 138003407790235) (lf 138003407790235)) (lf 17114816735) (lf 6862963501421172195358)))) (node (node (node (node (lf 13745036271623) (lf 8043699237328807100446) (lf 13745036271623) (lf 13745036271623)) (node (lf 138001260109979) (lf 1126035154961088520) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853149) (lf 945866977925742660) (lf 14832853149) (lf 14832853149)) (lf 3416479)) (node (node (lf 118209782210711) (lf 9372081006510169096264) (lf 118209782210711) (lf 118209782210711)) (node (lf 1459212463857270853) (lf 135249460641806) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16174882985) (lf 3408193)) (node (node (lf 29140078370853) (lf 1125988427059118094) (lf 29140078370853) (lf 29140078370853)) (node (lf 12322848423588720590862) (lf 129752707727386) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16846315699) (lf 3424633)) (node (node (lf 102266796671155) (lf 1157560360003092588) (lf 102266796671155) (lf 102266796671155)) (node (lf 135804653068487) (lf 9076599816266155704358) (lf 135804653068487) (lf 135804653068487)) (lf 1702429936701104218) (lf 7600770212876601507868))) (node (node (node (lf 25840603766799) (lf 9372080988917983051816) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 1107976775717404684) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 9076743951245441122378) (lf 17114587355) (lf 17114587355)) (lf 3408145)) (node (node (lf 50031738740763) (lf 10805583884) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393167559) (lf 9076707889463073259534) (lf 118211393167559) (lf 118211393167559)) (lf 68726792233005) (lf 3490121)) (node (node (lf 22542605918217) (lf 2105380) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 9003074042152501477402) (lf 7583965257) (lf 7583965257)) (lf 139104933028021) (lf 3506557)) (node (node (lf 30239992635415) (lf 1107963581577674760) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 115460666966066) (lf 14564384969) (lf 14564384969)) (lf 9372076526007534436538) (lf 8043564128240474112028))) (node (node (node (lf 44533509398537) (lf 9371864818334892130348) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819325111) (lf 115454224400396) (lf 12819325111) (lf 12819325111)) (lf 106390194915959185433296928) (lf 3293467)) (node (node (lf 10478164998020239958028) (lf 141301337702408) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 181425459003467) (lf 7453232285785140805654) (lf 181425459003467) (lf 181425459003467)) (lf 9298240007368016167084) (lf 3424597)) (node (node (lf 15839232173) (lf 557089) (lf 15839232173) (lf 15839232173)) (node (lf 133605361377491) (lf 14093533220) (lf 133605361377491) (lf 133605361377491)) (lf 66528440148023) (lf 7526983229984559317008)) (node (node (lf 135802505322663) (lf 135247849357320) (lf 135802505322663) (lf 135802505322663)) (node (lf 104575551798932480008470554) (lf 135253218738246) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 139104127525053) (lf 8043699236229295472668))) (node (node (node (lf 14295670941) (lf 9371900852629469298742) (lf 14295670941) (lf 14295670941)) (node (lf 96718788214909369626001440) (lf 84671925010446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1990885) (lf 3424553)) (node (node (lf 122606218076303) (lf 115459526115340) (lf 122606218076303) (lf 122606218076303)) (node (lf 100344827939109294114947084) (lf 8707754997987748134934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 131957100495022) (lf 3309933)) (node (node (lf 3288670225) (lf 16778535034) (lf 3288670225) (lf 3288670225)) (node (lf 48934106587207) (lf 1126015363751493668) (lf 48934106587207) (lf 48934106587207)) (lf 1144050661371592886) (lf 8043492068447412797464)) (node (node (lf 16711622839) (lf 16778215432) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 137455463252086) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056895) (lf 8043564129339985739806)))) (node (node (node (node (lf 9740205143287027277830) (lf 8043735266125826129950) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1126004373065261210) (lf 945833992576417804) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353181) (lf 1108000964973576260) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 963870386419859607) (lf 9298276018015710412876) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 178126521466949) (lf 8707664921597154050062) (lf 178126521466949) (lf 178126521466949)) (lf 131956697792680) (lf 3522881)) (node (node (lf 160532187676709) (lf 1098966829831716886) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912858267791) (lf 7305712378589747757082) (lf 114912858267791) (lf 114912858267791)) (lf 68727597867093) (lf 3539321)) (node (node (lf 1482805) (lf 98312) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 7748524314949199642662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204713140467) (lf 8855148809891132719132))) (node (node (node (lf 9961593105863934074886) (lf 7379535393577343860780) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12685058221) (lf 13556596748) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 9224480052113669275756) (lf 14967038111) (lf 14967038111)) (lf 3522833)) (node (node (lf 120409073885339) (lf 10804625416) (lf 120409073885339) (lf 120409073885339)) (node (lf 14362984647) (lf 9076897040647423164430) (lf 14362984647) (lf 14362984647)) (lf 139104127639757) (lf 3293515)) (node (node (lf 12416524455) (lf 134151224066084) (lf 12416524455) (lf 12416524455)) (node (lf 14027448521) (lf 9224480007033692536858) (lf 14027448521) (lf 14027448521)) (lf 139104664330421) (lf 3441023)) (node (node (lf 93696104730989123407855638) (lf 10066509832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 137450899849266) (lf 16711885013) (lf 16711885013)) (lf 68727732019293) (lf 9371765730346996776988))) (node (node (node (lf 114359947894926) (lf 9297996778346138517550) (lf 114359947894926) (lf 114359947894926)) (node (lf 17114325175) (lf 1098987168514752524) (lf 17114325175) (lf 17114325175)) (lf 1826977) (lf 3440925)) (node (node (lf 990895282853224602) (lf 141303753916424) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 119860593524939) (lf 108861718052886) (lf 119860593524939) (lf 119860593524939)) (lf 9298240007367613317292) (lf 3539287)) (node (node (lf 11142112670088899641358) (lf 13288874054) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 133055538446547) (lf 16778215460) (lf 133055538446547) (lf 133055538446547)) (lf 136905775538391) (lf 8043537100045640073232)) (node (node (lf 9076653869361651925142) (lf 909818389160312840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 134153975529546) (lf 121510733439131) (lf 121510733439131)) (lf 9445872513899808129212) (lf 8855419025868775440412))) (node (node (node (lf 17044108140551) (lf 8043681238323460374586) (lf 17044108140551) (lf 17044108140551)) (node (lf 2105535) (lf 891790796242845710) (lf 2105535) (lf 2105535)) (lf 2007269) (lf 3457327)) (node (node (lf 8191210140627843104918) (lf 141303619682316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120960239378634) (lf 9076861016248450646038) (lf 120960239378634) (lf 120960239378634)) (lf 13577380161132188794928) (lf 3408241)) (node (node (lf 11879702673) (lf 115459526115396) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 1126035154961088548) (lf 52232641372183) (lf 52232641372183)) (lf 66528440393785) (lf 9371765728147973521432)) (node (node (lf 16711622825) (lf 1098976173398310920) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 1062947375842623538) (lf 6241869901) (lf 6241869901)) (lf 2105599) (lf 8043600158137004769310))))))
set_option maxRecDepth 524288 in
private def p24585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181430188b11a021e1468183ab00de229a681c5ff0c0a180c45881eb0c0222cc29087150bea1612030c6e70cce18042ff86051166103c0848603116217d42378291051e155c0348091105a10ac22b80ef0066014403087689a0307ac08483b3014d1d9630185ff03a21d9243dc10b10f533fe13b80a90d3233f638c864899f71a6413b4cf98c2e1c542c24cf78f7e136c43b896e99eb11fc2a2432f8c0a17fc237832f09f133ce08580ab00ba33c632487190c7133be453807710d91a46455808500d1187e30085ff0c0a22cc30188b10a3e1484453807110d9070638f81c10c3e1a42676c73d0d1d33ae257830699d31c74673c6ef0c99339625184d699c718142ff816b09e9338625184f299bf02546434cdd846a035a432c52110c9336e3028603026a1282380c6050c061c02660c4570c77192438c86e88c37186c31d46658e7a199243dc0ab0e62035a25ac47f198212d243bc6050c0217fc43b887b1165332623c8542896b1efc4b784b5199133460328768896b18042ff84b1096a140e281885a9993181430085ff1166140c43b4cc7873615c244ec6030c0217fc45a8557115921ee25a885a90f318042ff8605116611bc148828f050a01940ac876b10b600a425a88fa90ef18142ff84b1096e216243ac6050c0611bc23582cd0935215e0ec8576907b332408e463f8c3e18fa3dfc28f0bfe1c0c30088a10c0a2274142815910ae12cc4b7477f8536332408d47318cba1cc4323470388fa330226fc61b0e05136e26f847509b5153638286b48a8f153423b85468ecb144c2b9470188fa126a034c5ff00d221d42378291051e0194380876480d301a438bc46f08ca0c1a380c5ff0c0a21e4300887d096201a4147828511f600a40aa883c8a070a3c142815888a30eac2c2406988fa12bc2ff860310f6181443c860110fa17d42358465198e01a4226845107560ecc43b877f06e6147403587bf046a173c397861719a21bfc3b281790a0501a666386010bfe180c43d887d08d61194034851d0a3e0dcc43b4069895e17fc301887b0c0a21e4300887d0bea11bc148828f00d21efc207823519ae173c138872f0c2e1bfc281833b00ca1d92034c605095e17fc301887b10f217d403485850e2e18643808cd10eca33660bc833b0a05219611785ce80d307bc0f5877f00d2219266bc235081e16142e78cd58e2a334e398872e99a311bc148828f00c9333e665829e999b180c302849c99971ab430a811e999319c4355c6e30d55331e30286010946135c2ff860310f621f41458cc708f6146464888650a4225ca663c50b08f5193e30f864e8b6712a42d94cc58a2e085c0ce4cc388ee0672660c6050c02128c26a4cbf86a61b3e00086cf0df6183263ac6050bfe31d265ec217018532ee07a80c48e43000401186070c471c843114cb987260afa3d8c3cf06a108ce119822b044e1ec2119c7ab04661f4265bc2770b06328434c4cb586860b3264fcc9f01ad0cbe22e85ff065d327622b8c9d06cd32c622b8cb10bcd32ce22b85eb19631cec3724caf822208ec12b829291df23bc4788292995b106417f4cab8a1e31ea654c69704ed329e1ac835b0a2a0fda64dcc9b04ed0cbe19784ab09e9329609e81e09947187c37841db8256076a650c6190e2d327e22b865d0e621b9a33cc7310cf1327637386d58e621b52376c61d0dda115a361c6ef0d85326e34a873b8e7a1cea320c7230c812dde5bb83d116e93266398868c992f0d4405c86cd0ca71c4432944dd894a13724a2c2150396145c0ce423f830208fc0a74943928625141494c958226321c23582929927143c23d4c91847e06ca647c4a5191b11f423d4c8b92aa254c1494949928e252414946bb86a61aec3204c898a2e11ea643c113015903ee087825b01f532161a88c8385ae320633986cc98e708d463946338e2218ca63fc39106bd31f628b8c7b895211ea63cc5ed0af131de2f68c75895213ca2f5c5f70bd531ce2fc840f04ee035c34b8c718e62197262ec5fd0a02263613b87030e0a1a6a392c7110e4925ee289847a8db71cf436d46d186a21846368852d0c221c32379c7210de5190e37d86428ca3048430286010bfe0a3c13f84a90ca2145c2d783c512f613cc27a830902da0c9c4b3898798a20b62305c60b0001183e00086110c1d25ee00a84a90bfe0484302828f04fe13cc27a816d065a258a328c4a90242181430186010bfe119422e898d0a1e16bc2d88c5d09e615c42b983c504060fcc1ba81b5064219446308487130d1946243897a8083038c05c80410ca218c6391863098df11bc22e83e9065e31b61c980a0931b12a430285ff09e609fc25486010bfe0a144c682190b6526366368321090e12144c64c6d84fe12a430085ff08ca117414283f30a2a08642d846bb8e461b2a339c7110d75185630a867298d71a8c3644c458002311408f4c69831a317c1a84c678dc61b42632c02911f5318e37d86ce98c30d4c0c78c5f8da21b8c3444c5d8c0617fc145827f0ae215cc1ca81da98b706e40c74c598d0619ae390866a98af068c0c646298e4218a262ac6030c020dc42a146878df61a1a629c2d718a3000435d87110c153136626829a8d7f1b8c35f4c4f85d20b5a626c6b90d471c843514c4b8c0617fc1c8857098930474623c001188b19ac39086068d631c8c3584c4387260d7a0c4c2030311) (q (ReplayFast.packedGroup 6 0x22d402885f508d611741ce854f0b0609c428046638c3e0af41c9863c8cbb18042ff88970c3e01a4148846f08d61194147828b00c61dac027801b0f0e02b415e839306e622a447888ff06c623e230bc5110c2d18f6469806911b618042ff846b08ca235c1b98363115118862888c4a8c3f11bc30085ff08ca21d423e830710f2228230ec6ef0c7918660bc833b00b1185e30185ff0ae1151e2858c548a3f141c25ac47f08f5114637787070a0102562078cdd08a2173a034c069012a12d226dc39301350186302860100c21efa04ac46f08ca0bfc18384a701290eae30085ff113a0eac4564069851e01a2228c73707b31bbc33143d78a0e11ea1d5c08512410e96286847a80e301c43f287d3016e1e92038c071102602cc44743658a1a06bc0cd423f8a16310a077c92712f2082c4aa40958c0a180424084d680e302d4058882a80cf082c63040558c0a17fc279405180e2014402a88fe80a317fc30280510fce180c300807300ea151a02ac0550bfe1814237828f052201943b4807108ca0a1402887e701be11ac46d804f1226019c3c2801b112a0bfc18382cd094e0c8c17280bd008d019e2ff860500a2019c3f340718bfe181402887e70c0222cc30188b10a3e148467740558bfe1814237828f052201943b4805500d30a140a740558f7e181430085ff10b2136c43b8c6480a318042ff86051166180c458846f05220a3c145828504fe014403e8065192a1da43c280550f7e009c4608019106a12d447f852110da08fc030c4db10ee23ea02ac5ff0c061814458846f00aa180445980610a3e32b4453406188de01542328303095e17fc301860511620a3c13f82850516014403e8c950f0a07bc1d98601116617d466b40558c0a17fc02a80af00e2229c034860311620a3c13f82850516014403e8c950f0a07bc1d98061115e0fac1f78601116608d420781090bea11ac22e80d50cba185c38a85850b061474290854f10da146c1ce81930d2101c62ff86030c0a22c4147827f050a0a2c028807d192a1e140f783b30c0222cc2fa851f19f201c2034c5ff0c0a015403088af07d6180c300846b08ca0dcc03c8cf480c30154028807d0c0217fc30288b3046a033430188b10bea11ac22e8291051e0a2c142827f078a01842248423084e1084451882d1156040c191839b073e14442a780c900d2061c64a878503de160c2b987150322185c436868d0a420692034c6050bfe018421088ab00a201f4235845d0846228c13f8291084e20b4081832307360d2430088b3081e015405782cf00d2188437083d90b1a0f1406680c9050a086a034c6010bfe18144598235081e0424034406180aa02bc16786010bfe18144598235081e0424237846501aa196c33186210c3a1b8439b83d7069202541838060812b18042ff8605116608d42078603116217d42358465095e173c28e851f06e6229a034c65b01a90156028807d0c0a17fc22e829104fe03fc4168069115e02cc21388e5012a1e142ff86030c0a22c40f783b30c0222cc11a840f021217d42378291051e035432e86170c8e1b9c055845700aa334204ac5ff0c0a09fc22e805100fa0a4407f882d016618044598235081e04242fa846f08ca03ba034c6010bfe18144598235081e04242fa846f08ca0254034878501df187c06a89330cc612d430e873719d6173a034c0950bfe181413f845d00a201f414880ff105a18044598603116211ac2328083010222ac034836501de229c1aa83f5073a12b42b685b081df07bc1d98235081e042430186010bea0a2c13f83610a3e24cc06a8547035e197407781de86cb01442ff860504fe117403e829101fe20b404080830c0622c41d98095078a18044598235081e042410183a5114e147c49980d50a8e06bc32f89290c32318436b8364812b17fc302827f08ba014403e829101fe20b414280e7016222441d588a7012a163410f43ab8bfe18141d2806f0f090e962ff860504fe1174028807d052203fc41686011166180c45885f508d611941d981ef010622ac1aa839d07ea153c2c683a50a3a0dca1d2c235081e172c66a858081df185c2a787150b01025630085ff0c0a22cc11a840f0212180c45885f508de0a44147851f0756172c39787330e6e185c30c861d0dce1b5c331845706ce337417887bf05b6228c1988cd080c30a14147814f0c0a180467b40518c0217fc30288b3081e014430b85f50c0622c43978061095e219443682350b9e147c03c88a680c3014430b865d00c225bc2ff8605050a0a3c0ac8859029624da038c5ff0c0a11bc147829100ca1da4397865d0c0222cc11a840f0212180c45885f508ca147c2e784af19ba009c18387be80c317fc3028601116608d420780538212035a028c5ff0c0a042430188b10c8e01443c283b303de029a028c28f05160a1413f8c950bfe18142378291051e33442ff86030c0a22c403888ab074a1b9c33386011166103c08485f500c209a40f38069012220b4215845701e6014c02888c080c31c542ff86051a0221b430188b100e222ac1d280950dce1a5c3338601116608d420781090bea0a1413f82770c3e16042ab8069012220b4215824b08ae22440c88219015e018407780531181025613885ff0c06181445885f50c3e1612038c5ff0c0a340443687150c0622c42fa809500d2079c30f807108a2229a680c6470bfe) (ReplayFast.packedGroup 6 0x19cc16b4297852e0b0415e88a986ea22a2632c34f18c30b041ba82bc973f0e4c65c82bd067e2e7a62cc48b09ed3156002860a98970ba414f4b9f857a22bc16588b292ab0014499c60b114a19cc38c4929831e2486343860c922714541ae835b070a22ca480c5b70b5e08f42f044a18256128247cc3fd053d23c612085e091cb07dc2c548df863a236e16482ba91af06ec0c748d3878a0d74462c3611183219414f47198e320b5245ac483090a2e7a459c3dd07ca11ca458c36f06b922be28a835e915b04fc09748ab8d460a6a454c34f0d9a1b2433986a305aa1c6414b48a799060d4a452c8650535228e2548894914304fc0e38130913b0b646408350850f09ec1438165027a077c096489982ca225e09e812e80e701cc06448958a1212d23b5c3d10ed5224e0dd886c91231b3c1a7488f857e0af418482c110fb313416a487983de1a3243bc137023521c6334827683ff127c24d81ff0772162a436c1a303152196351800090c7000c117485b8006183a42cc1bb106f183c344818a906b08bc36082d4906307cc0ef482d89be05522a6c69b0a9a0b123f4c59f08f51f9e0b2812e8fcb0ba414d402f809e00ba3e9c1af0dd11e9636e878785b20dd418482be8f0b0f4415d82bd06120dd43b5c2d919021b72373c3d10dcd1da615d86cd061219cc16c473d800a183a397c16b025d1c9e15d82c105351c8e19682ba8e330b0418482ba8e2b000c027860b0c5600ba388c1a30e17062c62c811e8e0b073c09946fb8a2e073c0ce46f58d4e1a7425d46f186c60d3a377c6ed0e851bae2dc84fd09711ba628b821703351b9e64186dc8dcb0d3c635829e8dc70bb416a46e18d161b0236ec3d106a51b5e27f84df0d3504260848c9e87570ce41d540638216018a04ac10901291ade0848c72875f0eb41d740bb821602ea069c5f901a51a862fd886483b707cc0ed45858bf616122c1c5fb0b05035608480d48bcf17dc2f345e98bee17a22f2c5f70bc916062fd85808b9317e42e4405d821a017202cc10d00b102ae08580aa814f042c05340a582160292054c10b0151172e2fc85ca8b9f17e42e745c78bf2171a2e6c5f90b9913fe2fe84fe8cf71a8433d46938dde1ada334c6ef0cd108be349822e8d171a4c34546598d261962317c6930c5d189e34986268caf1b8c32b462d8dc618b2362c7050d8919fe382867e8d6b1c6436e469f8df61c2a32ac6fb0ca91a7638886f48c571c4431546258e46189222bc6f108ad1a6e37584568d331ba422b46138dce115a304c6e508ad09de34e82768c0f1a6c13b40018c0e0002117c6130001041e304800081e3041c078405b821a016a079c10701e5024611780908c33043430c46978bfa336234ac3bd19691a461a18cac8cef07e46484065822a019202fc11500bd037e08880de8207043c08140ff821e03fa2f0c6010bc1162e301858a81fb043c07e4101821e04022f9c5ff0be5177e30085de8bbb18042ee45db8c02176a2ecc6010bb104ee09d82770d321c6433b468f8b7216d2346c27708ae328c34f467d8d2a09da333c2770d421a7a331c32d057d197607a80ca8c9b1cf433e46498416167231ec57303b2331a306c60d000100fe027803e8c771814301846f08d60a3c1458141059a128230fc3eb05c9185e30085ff07d216ba2fac6fb0e4d14ee037809a8a630f5416c452581ea0282281c5950b260182280c03900761fda228c89b113212cc42843af821207b405543ab803605d40128cf2852314c429d847a837b0d0c209847282ab17f428040d78c0207ec29b858a81a708d42e640bb874e020c05340ad821a009c20680d681270424118802501ad02462fc84070a4a173a034c50b06e20d72031c1ef0766115c31d80a680c318042ff829108de0a3c14280650ed6018c030806902a901862ff86011142216c014806080d31c0c031c46f00c6119417f8307094e187c191805480c7242430085ff0c060a44237846b051e0a2c031876b017602b40348093012221f42bb889d11be013c4804069852217fc300846f051e018c3b5827f106200dc431816d0c0217fc41883af0c3e11bc147829100c61dac01c88a5056e0a2c23580bb015a028401b886300d20a140e7812b036620dc666887108fa01bc2ff860100d2180c45a88a90a46250408b8502817717fc300846f051e0a44031876b00d211ac232845d05160a1413f878708a218f41b980190c9a20dc0d981410eca02ec081839d10620eac01b887d0256218a05dc28b051e17fc300878708de0a44031876b08a218f400c883702820484034828508ca11ac1b9864d0366061c0278603116a0ecc0f7810d08ba09fc03e81cf014e21f404c86450c92040439e8719015e1a3c32f81bd04ce091c069889301761fa2228c6010bfe180c45a8787076607bc028846f051e0a44031876b067605e408685f50c2e01f422880a68c2f17fc300846f051e0a4430f83af00c61dac22e828b04fe040c41880370072218c45282b7115a185c04183ab118a21f400c81e1025620da326c5ff0c0221c4237828f0522018c3b580690c0622d4454852311b6013c47f445188a219321d7c65d0c06187c30085ff057a014444b8337116a0ebc15082c50d6a1c1432586b70dde1c1c38e8069052211ac22e828b04fe198c0818831020e199c1c888db015a237c3c3857f0155199e30085ff0c06))) (q (ReplayFast.packedGroup 6 0x20e626b84d90482204e20e85dc8fe70ed43f7c43b00cd1d862f685708e630fa417147018a2e066a365c2e905a9194628b81988c7723942b08c8e8c2f0e54288835a8c0b19e40a6443d887a097c2b785f28c07124423d46018bbe12a42ffc8950bc1140e1cc82be88e71cc4053445d8a66090423d84a90bbd0a4e1f4851506b90a3e28284f68517104c20c835c850b141426c427f827e0724098404180822e7a111c0411225088602088b2837b01040de40ef808232ba033c04108e50156020829280a3088413c82228083010407789628083014402084ad0c2e0a3c145828504fe0a842438483129225d428780668083014402086050c0625e422e847919ee015418483270c02140c4b18909001e18ec4ba851112d617fc1a986cb09361ac416082b48bff117431d89750a2225ac23c805119ee258c30285ff09ea33e41ba837b0ca2246a31dc05108ba11e467b848312c51806380896f00a2117423c8cf712f21804147828b050a09fc4b18483126e25d4283851312e606cc10d8c8b0b76068c434446f808620a2232c0b30fa11176028804108a312ac23d430390be21842c7885c82e320f414e40ef80a212ac67b405188a20144380846f08ca0c0a028c701051e0a140ac863b02e21174301885300a203bc3b047bf8862095465847ad84aa17a23bdc3630dc91d862a889748e071cec2f4463d8fae205c05888808c7711744b382ed11d5188631d87ac8aa71e2c3f980b50fdd1146228897888d71cdc1ec80d488bb1c04228899b00821174672898e88bb11743818701127a0d24228899b00821814301846b08ca0a2c1428c75095231ec682850912fa26540d981a309360adc4c0837306c621aa22ec70108a2266c020845d0a8f142463d445d8e0224f41a4845d132e11444cd86030bfe0a2c1428995095234144be81b3034615642a9886e88bb114438080ef1335014602887be88a3256c22889670c7a0ba42a3846f08ca1c0438182fd0b1a180422e89750c420fc43bd896a8a8f256c301863d08de119438082fd12ce180417487bf0ec21146020828f12ce18f417485bb12e611bc232870105fa1efc2c7858d08ba0a140a884510a8e0fc23bdc3cf11351d960f783b30b06055426f871a8ec3154444f4703808221d2328c6030bfe215a2adc1b7031503be0208caa8087223405887e28083010c4b3863d11d60bb413f84750bfe1814279830908ee03bc142828b051e18042d88041042e322c2d78203078a010c380846f08ca0c0c30187bf05a61af4343818f036a156c2b98974808317fc300847508ee16c410185af078a181427a815b09e60c24021846508ba0a3c145828504fe19441f9892704322524671810112120104637463d8e0225ba31dc0b30fe11146302860108a103be31d8701050a0a3c0ac804308de119418185ff08ea181427983090c061804145827f0c7a1c0c4cd89431206052c16a885510a603bc35c47038e021c0c2dd896e8e07010c380846f08ca0c0c142828f02b2180438188548c7b1c042ff84750c0a13cc184847f132a25044c188ff02960b5435c866b0d46046c14d82c119b518ee147828b050a09fc31d82ed11de0ba431dc70113020bac47d453b839e0262291c3d106a114866508698865f0d8c14e41eb8d0e062a021c04308ee11d430285ff19ee13d44b18cf900ce120c4ba40ef8a4219ac08f40678c0617fc235845d0c7901861e9806680a301442588060808707ac3b083c508ea18ec38b83090086185c23b846b08ba0a1413f85230066087c190832f02b61d94077853b03360e7c03c835a8ecb246c4938041801601023b0c4750c760b8a38bc3eb05c518ee23784650e020c1a29dc6050bfe03bc3b28d0a8a4707ac1938908866f20243fe80850ee90b362c7881283d711d402a404388ea0154021847519861c040f583550e2e0b8a0f5c28504fe11d430b821b08ee1c0430286030c020a3c145835d07d60b6c077847f036605440b88843107621244258841109a148c258899482e31c04381404388ee0d7c30182db07d60d6c23a86170e021814237846b08ba0a3c142827f00f214ec03780750202010c0ac8065013a0c8c31d82cd039e087c38180ef10761eac422877b1092212c4208761107e20e40f583a302e20cdc013801b19e5330e1c98cc29a1733e427a4cc388ea185c380846f08ca0a1413f863b039e330c10f83eb060e0b8a684c5c50d19341628b86010bfe119422e8d0499cb145463d477f8a9e179a381c96f126e052c47547018e060b0438047038e060b9c4ad86030c0a11f424e81350c021dfc0a18ce48eff1dfc49b4c6f9236073c6374d07890211ea682c5b10b5e085c1f94d03894611ea680c6a3053933ae67584fe99f318142ff828f04fe05b419384f28c2f145430b4ccb99960a6a67bc6050bfe0c842794cf58d12063a677ccd30c25229e1e788a699d7137c3a04cdd821a1a6c34c861b19fa016c13880aa81bf08ec06f4cd988220fda021ccd500860b8266bc13f02613356130810099a314541f6835c999b0134023817f82fe0192663c1f103bd18be31786c0996b334c6544cad85d20a7c16b8361078a0d72651c1b50261327e1f688ae993703fc0264c95800624ca497c5b70b621054478492d925e24b414948a98372062a14bc2970d4e19cc16a830911520afa648cca10b09320664d85e898e7) (q (ReplayFast.packedGroup 6 0x21408780b10eee04543ac8017045e1ab400d8815033e08a402b846d020a0444238846704ee0f64056863d0bca207c14c898505fa1244256847b112a14541b945e58222044c1b0807a8b8700640bb893d015502160888085062e1f8a2e0c5510bcd0c5e23382830c010c0e22f827d0b42147c4c74085821e04443ce824b022a1d3c3bb85b9045602143f081ef07660c0c2d9831702de05e43db84e90fbd0c5e2dc85b303de17e408881150e9e043c3ce81050cce19f436387090c9a32bc62e87df09ce13a43ec87b7085e00e418b848702bd0c0e088810f00ae117c13e8999060617cc038810f02221e7421885f9022a1d3c08285c10fbe05e419d86670d1a1c7c2e185848b83043c088879d086217e408a874f020a17a439f87430e8a3284333858502de170c3db86ed09d60cc43ec43038bf2044408a874f00ae043c082854f0b061c4c38f873b0cce05bc0bc87b70fbe13a42f28070810b16e43bb80850b660c0a1c1c5390fb50c0e02b8111022a1d3c470801b00321f5424c87a8837f006447040858b7211b422f828904fa02142f9858b095214242da4085821e04443ce877700ae044c2b285630f7a027c04085ed1245015e22f810f022209f4089858d060617cc0df85650ac6027c02b83830eee021405887dd0f7a022c48c4085821e044c04f87ff1042021448c4383821e044c04f8467050616342ef880b111a221c439808b123a16ec2c3891e80af163422f827d0be6153c23382830bbe043c082811307920f4c1e685bf0bd611942fc805701661dbc19b8809074e1a6435a838280af17e40878113013e045408281110f221d343dd87c90102079412783a70706247436f86db0b82193c33e860900ae02a22dfc10f0222330a0dfc30308ce0a0c2c685df021e04440df85bf198702dc05a85930f4516fe2c6845f04fa17cc2a7811502221ecc2df876f01661d3419d83310f9a139c3e245bf8b7e17aa658c115021e1d540bc880c8f67043c088880f01661f3a232c10f022211923b7c115021e1d5419d8331101a139c40245eb821e0444089876f01661dd22dfc3cd079204142904581822a041408881130f961f8c3f0874f0ee61f7c10282090bf207bc1d981790676199c38f87090b0216ec27f41bf8b1a117c13e83030be6153c23382830bbe043c08885eb0416081410485bf037e1c6e3f080b1104d06fe3bb854f022a041408885fb03de0ecc2c187130e361c7c67684df0cce32c42908cc3016210bc21580e70e9e1f643ee81bf02de13c42b787b299870454087875911fe05bc41284e90fed32c608a810f195e02c43ac88ff06622094273881a995f0454088874f11fe0cc43ef84e70fb116fe23382830b1a177c087811119161f8c2df896c991702c420788288eef043c08881130eee02c43b945218bf607bc1d985210b0517ae08a810f020a0444089880b0ece22343e58781111617e420781ef0766160c38d871d09be23fc44484e7110610bc19886ec8607119c141858d0bbe04540878111022601c42fb8c7518de202c3b3888d0f961e04218840f0bd605e40bb816f111220cc1818495092e13ac445887f11060ecc00d8339007233722f5c1110f96119c141858d0bbe22342078235021e202c218825502261e0408a87670bee041464586670e8a17ac65788890aa2222c249887f06720ec43464caf820a199c384811511fe1d9a645c10f101610c40898781022a1d9c2fb810503da07bc419888b092a222419d849902aa21fc38383b10dd931ee02d861b0c0d21c604081e510e203ca63ac10f022216542c8846e98df043c088858f08cb11944084c6b83a204c40e885130bda15cc254848f08f52e7e289819c93370aec15f899785820dd444f4995841a066a4c7c8a30be5262e00a822e930707644224981857a0cfc15f497d8a0e341a0bdc24302f6053a4bcc50f094a16da357c6af056925d6171833d05c925ce25285090ba216d24b7c6c105b122be23c84750a8607ec2a547f3867a14541458515115e1fcc1ae496b87220afa4b3c4ab05c9258e0a5811a92b70dd404d494f929e262c242894a929f121c241894e928711c4233847b08fa0c1a4a0c115021e0c8c02344db821e044c26d48f38b0e151232dc8f311cd035606a80f10cca196a49eccfd19f511ce133826908e6014a49bc2350b95249e1938046923714340cc46af9a021aba479c48711e5244e3128106921307e40f8813092070f4c1a9415780aa08340ef415382a60a040ab4835801e0c4441a48ff82f20cec0aa444583de0ecc0548cf100b50e3e0f7858081f7111408140978a32025c0ce80fb04b604041c788fe812f146412e8097020223fe21c835e91f70f4c1a848ef88f223ae09981310332067412c817d03f206b402a48b3877a0ed415e489f869e226e635829c89f30c8c17044f7857e13dc27c84a9087921d62568c9290df12ac19382e083ab0754099486b86f60d3a434c1f50261218620a85de90bf0d8c41f48578b6616dc28485e08883110412f85f2837b0aec15f84330379214e175829a909b10fc66a484b99de172a424c3b5073d21160b58132860b21140104301860a118c18048458c4e1ab2421c2c3053521060fe809884730fa445741bd876e06f204bc25d012e10fc0814181830208e402a453b821e044c29d483f853e31ac1a8483d8436030a41dc51906b5) (ReplayFast.packedGroup 6 0xc0e025810f0086108c402815189ce04a6025810f101a010c0888791080604543aa8057062e23fc23286ff19a6034c25981510aa502161d7810f0096010c08883030252021421084251012158c03843af821e012c02b81110506119c2fb85f9117a01c436388108253043c02580430bd60ec44008159092632c4087880d060604543aa84990fd6006402e861d0251056608781150eaa04443c8847108ce009c0ac4303821e04543aa824f86760ce4406849310010216021810f0222012c3c88403022a1d542f581050dda184c22b873718e21b543278085101a125424987eb100207b42f240858086043c088804b0f22100c2f58057050611c423380850a3a178423280d309620566183880282a30a0c1468158810b043c08a875502221e441418467126e20442f085350a6e201c3fc81e9045a179435a404b822a044402180b30e9a05443e6833b02f2043c0258071010a109c02b81bf8bd220b43a04151821e044402580710bee021408a804301661d3421385eb00ae0c5c2f484650b661cfc3a187450802266465081510f6612540df87a682a30454088874d020a07bc1d985850dda171419886670f8a05bc27587b48097021408a8111008602cc3a6842700ae11b4144810f020a05443e684e909ce138418b87b50f8a012c127846502de00dc198890f122e17e42f688a3122a162c48887b30afa15fc68441518222010c05985eb00ae11b422f8289021e09f408981510f6610b42b187bb013e020449185ed0b85054608a811101661d3419d81790bfa109c2f5810507660544088828308ce10043e885df0b42093e088828308ce10041fe87d10f8e0a442f041518dda04a63838154810b0454088804301661d342f58057021e09ac12a80e901ca094412780710f6a1eec274842d0f9a1ecc19d8445002e006430787a70cea1b64095812912a213bc2f686da8087043c088808510160c0c444804304aa094403884e910b9010e08880850f96043c405830311120c5c0218235081e044c3c0815111160ecc0f783af022a1d9c02b81050c3201c421885e90e861d143768667066205bc36fc88309d6217230cc1150ece043c405810509d2139c42e888302de10bc198868c8bff10c43d64303822602143c0815111160ecc0f783af02221f2c08a8767021e202c082828308ce0a342b580430bbe178418180ed04621f22181c10f1016044412a830300e103b6076833b02f21a3413b80d10c3a339c30c80e3014d03b60bc80ec8ad705e41d981ef046a15ac076c0ed01ce09dc67380a68ad708d4207833b02f20ecc0f7868d01ca018a0a8c3af010a044c3c081110f9604543b3810f1016015c2368289020a0a0c233856b02a207b40f281e9106621cc4338495085a2224038833b086217fc2f0858b0932010c2a7887f081e0ec43df45ff82261e0408887cb021e202c082851d0a7214dc442804308120eb442543af810a043c405805702220a0c23385f70bf222f403880430b4217fa0a8c0850ede15ac0a881130f0204443e581150ece043c4058057020a0a0c233828d04ee32a467386ef19a621fc389883300320ebc44286df0bc2010c249840f01a6222425987c982b2211a389c0850ede15ac0a887128edf043c405811104aa093c038842d10e515ae08880850f96043c405828308ce08b411a88670ad6010a389c1130f0204543b3810504ee1bbc24c887e8ddf339c1d885e48dbf147429a8043081e172a0a8c1150ece05dc0bc8833092a2222042c057022a043c08281110eee021405882290eb205442248453089a0eb41d383b10766207c4108815104e0bf42b180710a7e1934333817702f21fb424b88248c9b043c0f684990fd914fe2368289021e1d1439c85e70a9e162c28e85350a7d158e236845f051209f42b185c3931e162a17ec10f0222091c12687ff053310b40384151821e021405881150eb208a43bb811105321fb400c817703da0bf403885c3104a0cec679810f02220a0c146802502a1170e08a810f0eb2041427384e91036012c3fb83310a02092445c8c7a85fb1ddc0f68115021e02c43ac8229020a17dc12685c28533043c04280b1022a1d643bb8057020a0444141846705fa0a6413481e503de07a43ff88270ff61254412833b085a01c42b2854f0ace208421485e70e861bb4645856b8a6e17822b2c10f016204543ac822908da035c4728c8b105214742e5864d0e6910b6236845f04fa15944c788e485330214058810f0eee044414c8249048e09343fb87ff00e204ac27488250db213bc36d842d0ad6205236dc45f051209f42f981dd0a2e16d22b5c56b0c051b6614184670bbe1b1e18185e0885b04540878759085a192c326c4df11fd10b608a810f0bca1d6214cc08501620bf408a810f0eb2015c08281110506119c14c816f02f21fdc41284e5092e13ac2748815103601c442b8339085a177c2f48c8b0ddd14fe2e5882885330214058810f05321fec3bb81150eb2041417e822919f633f413b85e5102a125c41283d90cce1b6439c828308ce19342f0851d0a7e207c20486b48533041404280b105fa08a467d8cfd0eee0a6405546b5815602b41b380171149193604280b100ae043c0888283051a322c41480d3096605460a885528bcb006c05542fd821e17f42fd8825092a209a14cc10f010a02c41418467053217e430088288533)))) (q (q (ReplayFast.packedGroup 6 0x5bc423885d045a1334274846f110201c420785cf066a10c46774109812a014c06781150ece044c3c080c7007612bc082876f021222ec22e8889092a20cc00c88d88213031c3b7809500a6033c08a876702261e04087880b007612bc0828111090225cc33a80710bee0ebc444817901da199c22683ad0e7222142e785351119025602980cf022a1d9c0898781021e202c063803b095e0414088827303ca07bc0f485cb0bca219c21680710862042429b853908de221420783ad0b9e025439b8025004e1bb4423863d06761334444410982261e040f785e503ca172c0f6883304e200ec236828308ce125431d88890bba14cc237405382261e0401d846d0506119c28e8109111a177402981e503de172c31d85e480a704543b38053108e05d406781130f02031c08283ab08a611341d980930bca0f643b78276875700ec14184670a3a042444685dd094a04543b38053108e00940ba81130f0211b41d5887f08e6113c2048cf3110a006441983730a2a180a239c1150ece044c3c08053108e0eac43f802502ea033c087880b018e0414049887b0cbe0f6400c8cfd1066029c24c80e50bca17ec13b4109822a1d9c0298847004a05d40898781021e202c063840f021217941d981ef0d6e03942394109822a1d9c029884702ea14cc44485f9019e044c3c080c7020a1dbc24a8493106621fc0f686ef04ed014e06781150ece044c3c0810f1016031c01d822d08de17e4207866104e205dc0bc88331112125426685e511020ecc19a802700a6042432f80e719fa029a330c22d08de04543b3810f101600ec2998889099a220419a80270cc2186c02c803700721b7a330c1150ece00ec116846f0a6622242668881019e19840564533881e17e406781150ece044c3c0810f1016031c01d84af020a04442b5833b0bca1dbc34b87070e12137c30e86670d6a079441985cb093210b443f8071076210c434d422d819e04543b3803b0996134c4448881004e1034116866100a508b608a8767067605e401d84af0233137c27f40cf818e04543b381130f0200ec141846704de08c4067822d046a211c433888d0996130444485330032006c08c883310fe147433b85dd0a2e180a299c1150ece0cec01d84af00ba187438384fe8233211c01d84c110ce04543b381130f02006400d8017106621fc30786710232180c299893e8e27173c19a8cee8db7044408a874f0f96031c01d817502f21ebc26586c68ceb117c13e86750be51b5e2648c6e8b8f031c389803b12e61474257810f0222044c30c80710dae043c088879104aa109c2328c6f08021b6c2e34713807625cc28e80c7095e043c08880b5016e18640388595084a093436c87a30456172436dc7030e591b6608981110daf14d429b807a834b043c08880c7007625cc30c80710f3a092c3bb851d020a081463a820b0a6e1ee40f48ca919320692363c10f02221f7c05888248d6b00640f6805d019e199a33ac5071a05186622f827d0be61846251897c8bcb031c2f2888a88df031c087811108dd180612685e68bcb043c088871a8b97031c087811110e61ff405987ba8b8b068c308834e8b87043c089809a8b4311f4282849a8b2717b42db457f89e213ba2bec4a5099e1fa229ec321125513be23e84a50a0a3234270859f09a9031e0878111018e2492270c4a30a0a13d2259c51118fd11760bc833b131a05621d7c50500750c5e19389668607144c166c4a3191906fe2898c8c82b305e427f415582f20cec36b4085876621e201dc10f0222031c01d892480af11fc2c3849a809707bc1d98cb68087010c2c985911055010e166880a80770454087811100ae010c01d80b7016a1d24025879f02f20cec042815500e209340df4155810a0444021803b016e045408780b50e92012c3cf833b0bfa0414141846702a223fc38386ed08020ff43d187990bbe17842d0829082a3044408781130eda0e9c1d9879b0ac61e82042c111008600ec05a80b7021e0a0c2338085045608943d1878f0bc204a629e845c810b00ec02180b7016a043c088842500e2108c3cb84f10f1a0924089876d08421e6c2b187a103de04543a4804b0f3e0cec0bc810518b9012e021803b016a02dc087811100961094211807109ce1e5a025c043007602dc05a80850096043c08883170f4608ac20085f9022a1d24089876d00ae11b414481050dda115c39b864f0b9614740948793003605443d0858b11c217b42d94151821e044c088876d03de02aa094c085021e044408a874902261db424984970f421e240f7801901550216087811302221db41d883b30f26124c3d0404b8076043c02180b7016a044418b87a3045617e408a874902261db402b810508960cc419c87970f26139c275849300e21e343d0824d02de07bc640403b8086015c08a810f020a044414184670bd6012c3c88755075e02143d981ef0076112c19d8331101a201427384eb0c0201c43fa846504a605bc11a8c808077010c2f580850f660ecc0f783af021e04440258791080604543aa8105007601c421284570c9e04a42f284b11002006424b87ea80770ebc02185eb010a1ecc1d9810f0222012c3c88403020a0c0c22b863f022a1d540a8880502aa13a43fa816f0076056402c4155821e012c1d780430bd602143d983b302221e44201810506061bb4383880d19620552258c64f0155) (q (ReplayFast.packedGroup 6 0x35c076c59f0c05035e01d84a50222014c3e5810f0f3a092c0898773018e0a24082827d00e225e42db84310a2e03cc438807d03be1ef2068c1130222014c3b987a90faa12642f281ef07660a0c23385dd0a3a1612058c0850162044402987cb021e1e7412581150e9e00ec2368289020a016c30e80d101da17942c580cf01ae25cc3dc88bd044a09da076c111022a014c3a780b100b6187404287cb021e1e7412581130ee600ec144810504fa17ec0f7844504ee01f40408227044a1ef43d787b903be130426880e9832611ea068c111022a014c3a780b100b618d439d861d0f96043c3ce824b02261dcc063854f01a2179422280810106039c3de87dd0bce15bc03840d1810a044402987cb021e1e74125803b020a033c0688277044e08943d787b90982134404a855d08f5034608880530f96031c01d810f0bfa17dc45e86c700e212942cf84c508f5033e089811100a61dcc0f281e90f7a1ee42168094810b02c408880530f96031c087879d049604543a7846f010a111c20580cf01a201c42d980e902be016c31a80ed0e761dfa0afc11302221dcc08a874f0036005c084c8a5130903b604280cf0222014c3e5846f045617e4087879d0496044c3b9803b095e11b414481050c6e187466982770b9207bc28e858b0bc903a60298111021e1e7408a874f00721f6401b87b7018e03440388085019e02c43e5803b095e13ac2ff8ceb0d8d0346088810f00a61e7408a874f01a21f64074803709e21eda074c053022203443ec846f010a101c3ed810f018e102c31e84470f9608ac2fc80b10f3a092c0898773022a1d3c08288710f7a10b42f281ef0c0e09dc30d866900b603cc00d80830faa1f7415b869481a30444029846f010a101c3ed810f018e102c31e84470f9608ac2fc80b10f3a092c0898773022a1d3c082803910e21ef421685e503de181c30d86c500b6006c3ea86910d2a0b3c1508314819f11bc087811100a61f2c063803b08be09f42c685910b7a01c42f984a312fa25c2042c11100a61f2c237822b0bf202c4087879d0496044c3b981150e9e031c08280cf0b2201c404987d9007210bc43880850f7a10b42f240938b1a117c13e810f0222031c23780530f96164403885f30a9e00ec04984ed0b02157464640cf8222014c3e5822b0bf202c4087879d0496044c3b980c7007612bc2368289020a173439687370e721cec33381e503de07a43de85e50f7210b403884310bce1bb42a783ad0706162a058c11100a61f2c087879d0496044c3b981150e9e031c01d84af020a1154227833506760cc431e86c70fb21334264846f0466024c2e687390cce07b40f787a9015b12542f24093818e043c088859100b3139c0384053818e00ec257810f00a61ddc05880ad019e024c134820905fa17941d9805908de322c069873319fa02ac06380530162043c08a87590eee02b4067809304d200ec257820900b2322c23780d30e6e1bbc40a873509be00643f684970d2e1b1a02cc0c700a61ddc05880ad019e024c17e85e50766043c088824d00e209243fb81150eb208a401d84af020a13a4363833b01a2154c2698817004e103407487070c3a1b0c376805905ee0c4c278881a81d3045408786970eb1034619d8025029a19e437f84fe819f045408780c700a602c43ac803b0bfa17e436388290992205c01388b6815b045408780c700a602c43ac816f02f21fdc36384e9022a043c063805301621d640bc86c7007604440ba8553099a205c2658c8b08de08a4257804301a61cdc1ec80ac8127043c0638053016208a43bb810502220a0c2338093089211341d383ad07660ec4410881f0bca20542b1864d00e2199c29f858d18ea14d42ee4093821e031c02980b10eee00ec2578111012607940f781e90ffe17943fd842d00e202542378c8b18ea034c39b80cf085220842b383af0aca1b1a067c115021e031c02980b10eb20414376833b075e1b1a04ac03b08da0a0c23380d70a6e25e42ee4093822a043c063805301621d64114803b095e041408886070cce32a426f873918e2025406780930d1a322c206863d099211743634093818e014c058810f022a1d64114803b095e111c27f86c7012611bc2e6804309ce13a4280881a8127045408780c700a602c43ac803b0222132c0498552819f041402982291952025430384df0c36045408780c701621d6401d84af0222016401280270aa618f426681590d8d025608a810f018e014c0588759045200ec2578111066a0cec31e86c7099a154c012860480a7031c01d8289022a043c082811104fa044c40587810ece033c04a81090bca17ec1d980e9090225cc33a807104aa10c407688890946014c44184eb10ba25f423d816f006e143430388710cfe172c0af812103b9014e08280c7021e202c08a876702261e0408485e50bf60ecc04a80cf022200ec074848112e619d4038825501da22242188053095e0cc401c80d102ea211c265846f081e1bb439b85ce81a3181c346861b01a20162074c1130f0204242f283b30bf6025406781150ece043c40580c700760414088828308ce08b4444856b02f20cec076888d04aa03a407285dd00e21114252859f0032006c419860310fd08b602981150ece08b43308847004a23f2116c1130f0204242f283b30bf6014c06781150ece043c40580c7007612bc082811102ea) (ReplayFast.packedGroup 6 0x16400c80950f4d016601d80c7006e00e40598111022a1d3402c87cd067605e401a85eb03de0ecc257805b01c602a408c864a812b044408a874d0036005c3e088a50c0614544bf405b822a04443a6833b02f2016c30e87070d2d024e08a8111006e031c01c80b30e9a01643e68427006a17ac1d985fb007612bc082815480b3044401b80c7007202cc21380350bd60ecc2fd803b020a027c02c87a70126115c327811502221d342f581ef076602ac00d84970f81024e01b80c7007202cc08881150e9a00d42f581ef0bf600ec087833506621f0c3e284cd0f56139c0ba807104aa024c03140598076031c01b80b3013e0454088874d084e00d42f581ef076617ec0878105012a0cd419887c30f8a132423280a50b1e0162052c0b3022204543a681050bd6109c04f8095066a1f0c2648465099a08cc00c8177095e018c2e680e50e6633f4054409f822210041ff846509921f0a04ac01902ee021604284570c7e016a031c11502221d342578105089e0cd43e184cd099208cc23286670e72173201cc10f022a1d54063803b022200e4658817502de154c3fa84cd10060cd42748062807300dc08781110f22100c08a8755006a031c2f581ef0bf600ec2578105007201c40498063066a0cec1988803101a201426684c909d6154c23287f5046217341298cb480c7031c01b810f022201c404984250f22100c01a85eb076617ec01d84af08da117c14481050506119c13e81130dda1cdc06984650bba12944bc85b70a2e1454031807d03be0e7419b40938506119c2c685dd18dd010e08781150eaa041424b804280bb006c19c80538962115a01cc037021e04443c88403022a1d5401a80c70bd60ecc2fd803b095e041401c8505008705544064039818e00dc01d810f089612bc01c84ff0a0a203201cc10f084620141e681110f22100c257828308ce1bfc66980d308ca17742be857e806b00dc063803b095e045408781050222044c01a80b3080602d43aa8775101e00e424c84951002093c40683b10bfa1a5c38386ef0dda079421282990b9500e601b80c7006a02cc08780b5101e044c3ba81150eaa00ec08887eb003200e424089730cea1b640388c6f11c100e60638037006a02d4089810f01661dd408a8755003205dc407803b095e11b414481110b16093c01c805d004a009c2a9880309a6130c4a184650aba15842af850f00860cdc04f89228073043c08a8755049e044c3ba801902ee07b431c861d19fa1c1c27f880d0926014c4004035806e031c01d84af022a04440498035007217ac3a680a5012a0cec19c87cd09261f0204ac11502221d343d3801902ee025402d40a5822a04443a687a7003207b40878791095e038c28287cd0d2e1c1c67380a4815b0e6415e4095822a04443a687a7003205dc0f686390c3a33f438384ff0f9a124c3e08053876202aa01cc03700a6153c063803b021e044405b80950f1200e4282879e8073043c0898111018e00dc05b876d022a1d2400c803b095e1a5c37e87070e7600e40a880710b2a180201ccce703da02aa01ac0c7006e024c01d84af007212640568115021e041408885eb0e9a1e443e687c1084e17f40bc833b0d2e0ec400d87070c3a1a4c376805b058e0ffc1fe8035118102b601b80c7007612bc08a810f020a044408980b70e921db43cf87930bfa05e419d86970762006c38384df0c3a1a4c02d82c5058e003c11786ad012a1a6c1ff88f8812b00dc063810f0222109421080710ac61e6a049c10f02221ecc05b87a080a700dc23682890b8e162a01cc111007212543e74039806e031c0878111016e12543d04037818e045408880530f961d3c01b817702f21ea436380ad0076014c01b80c702221f2c08a874f02f21b1c01c86db08de05d43d784cd0fae102c19a84c7097a05dc3d4816f0f6e09c413a810f0f3a044c3b984af020a09f41d98093015201f404080e70f7a1bb40ed87370d4203a43dc409380a600dc36d846f022204543a781750f5e00ec06387cb02f21b1c26687d708160cd41378275021e1e7425781050c8e33f466986990b9a10bc04987d8810b038c0758cc1015100e608881150e9e05dc3d481130ee6006c24b87d4806f043c08880530f3a044c3b981150e9e1f2c06380850162038c01b80390f6e1f6427880cf04da08943dc80950bca0ecc053811100a602c4087879d022a1d3c01b87b700721f6427887cb018e01c406b80eb04961c0c32240cf821e04440638053010a02c43ce81150e9e00dc3db80390fb213c403885f701ae03ac07187cb0496044c3b9846d0512041406880ed0bca033c33e8cfb0e7633f42f380a90a9e0eb42c585350fb503b61d981ef19fd034606b811100a6043c3ce81150e9e02c406380eb010a1f2c12581130ee600ec082801900361ea43ea84990bca17ec0f7867d19f61cec65080d1094a17a4076807081af0444029810f0f3a031c04287cb0496044c3b9803b020a0a0c23380d68163021408880530f96031c087879d0496044c3b9803b020a0a0c23380b101af163410285dd0a3a120433a80710bee06942f283b303de324467d40b18222014c3e581130ee604543a780b10032005c307867101ae089c08d893481af044c08880530ee6021408a874f016200643d4801b0faa12642f281ef0bf61f2c087879d049600ec082827719f619a465080d1094a))) (q (ReplayFast.packedGroup 6 0xe0e338833b8d561afc38c829a86731aac633833798ca0a7219ac01118a10cc62428a96862b0ba449942fd85ca0b84219841307e90bde17488a4827f04fc0e1812c858f004c30742c58b76166a154c11f09761a74336429998be0d3a0b8c2c302e10a3e0b4813284ef04cc418812e84e3095c138427588ee0e14459835a84e70b944ba87ee838f071c420813084e30964099426f8bda16ba136c47708ea13cc26285ae80bb11d4081805d04c213ea07ec43901f909ae1c282cb057909a60da812c84cf04d40964265870e019a129ca8d049f120c54b41eb823a07ac3374249882a1762119c5e30ae508b630a868b03b508ae1e8878506a20b0444d42298346076a113c1d90262123c2ba42258bda15ca0f6c3d105ad07a6338868903b7076c08e41e58d52318c43541df83460d3c2e286c90cd61a8c08f84b7053d076e09a8ca3031506f60e88198834b11dc0ec85ed0262123c2b94193891a15d20bcc6d30d5a0d3c154829c82ef0b2c1c582bc82eb104420c82e282df08bc36986dc82cb237c033415f87a20b620abc47502ad05660d188a882af0b2c2448067086e13ca0aac0a3004505461f480850fe60b920a6c41100cd04a61e88c528233004411741098346156a082c3cf01f7312c17480ed98e61a9a075c92118ad03a634483c50d560b8c173829e81cf0fd400b40e58346035e10583d318d1034e11786d311f502d61e280b481a30c8417080cf837a0b92063c01306f6224205ac2e705c502c636783508097042c02540ab84ae055a054c12911e10296085852080330ecc00c409f881e24da04ac51906bd024e251828e810b12b439840718a1e31e2031c50f0ec1017613280fa80b714640ce40598a32066a029c3c506ea0d7a021c41b0bbd00ee282849c80730fec22c83f8806f0594099403583b204ca00dc51303a6066200cc1ef0b05005e0878111007612bc0638037002e02d405b801b00e200e400c84470896108c3cb80350f4608ac2e6873509be044408a810f0e92139c0ac879e806b043c08880c7003601c401b8017016e02d401d81150e9200d4252859f0afa11ec3ca84d10aa600a447440358506119c01a40398506119c2c685bf006b18642ee4019821e0444063801b00e200d401b8017016a044c05b876d076604543a485fb007612bc082803904ce09243c6804300321e8c2e687370dda0cec274879e803300ec01a85fb018e00dc00b80b5016e043c08981110eda0ecc01c8267003601c402180590cf609ac08a8749095e041400c869b09be016c3ca805d00a6154a02ec0290299016e00c84af021e044402d4043821e0444141846708020ffc1fe87a30f2a1e6425f857d0522177201cc10f0222031c01a8037002e02d408980b70eda0ecc08a87490bf600ec25780390e12010c2a9822702ea0164227840107fe1e8c3ca805b899213fc3cf40598e7212bc08781050222115c2e680190f45010e0888115021e1d24082804308ae0cd419d8795099a1e7a021c10f0222016201cc035018e00dc00b80b5021e044c08880b70eda07bc08a87490bf600ec08280430aa600e402cc40107fe1e8c26987948073031c088810f006e005c05b8105006a17ec05a81150e92044c3b681ef0086154c1d9803b095e00e43d18053899605543cf4043844e05d43334039806a031c01b8017016a043c0898111016e1db40f783b3022a1d242fd803b095e041411585cd0cce1cdc0bc81750dda1e7c2a98335099a1e5200dc035018e00dc00b80b5021e044c08880b70eda07bc1d981150e9217ec01d84af020a1654212824d00361e8c200822b0b9a1cdc39c86ed0cce0cd419d81750f2a1e7c26685528037005c1268037084a165401a80c7016a043c0898111016e1db40f781150e9217ec01d810500360ffc3ca84c909a61e7c2a98179044e320200dc03b018e00dc00b80b5016e006412684250b2a00d4087811302221db41d985fb020a182439d85c08033044408a810f0e920cd419d879509921e7a00bc0350bf600dc063803b022a043c08281110bd60ecc0f78039090225cc00b80b308061d5433a8071084a017401b810f0222031c01d8039090225cc00b80b30cea01c421281150eaa100c28e80350bd60ecc2fd810500320cd4376871d00c5006601b80c7002e02cc0878111007600e424089730cea01c421281150eaa100c01a85eb03de0ecc2fd84af1006006400d84cd0aa608c4012887a8037043c08a8755020a203419d80528033043c40081150eaa0ecc2fd801900861faa00bc03b007225cc06380370bd60454088874d00b2006c00b805b07fe0f24084405b806e031c08781110f2204543a685eb007600e424089730cea01c412a84270a3a00d40f783b30bf6041402d80850e3a1c7c3768667066a0cec3e187cd099a132411940858766018e2a8838e80b7044408a874d018e00dc2f5805900361f0400c87a702f2125c3e64059821e0444063803b007212044b9867500e200dc3c88427022a1d3428e80350bd607bc1d985fb095e041402c805b0f9a018c13781750f56133426587c30e261192031c111020a17ac08a874d021e1e44213805b0f9a0954042833500c61b5c3e1405b82f20cec0424059818e00ec01c8973006e0f241e38069132500e608a8111006e031c01c80b30e9a17ac01d828308ce024c20083ff078e11943e185dd097e) (q (ReplayFast.packedGroup 6 0xd841b18bdf0c02067c2ca8b86881304245c342fd82322e1a162c23301d22f3a05ac6d30d5a02d2074c0e910ea0c8463b8489057503a625688950bda143c5ea836317aa2d4c25681a301d2080c2db85b1078a16e436840e9834631a40748c56846708cc5f184ab0a3e2f64162836317e90b161a480af09560bf416286d309d22a62162c32106a20f144b3423387a6082c119847f058a1ccc2b4853506c61cb2162c47d08fe11d416283210e4e0aec15f849106ea1c7a162c20b07a6156c16288fb06c613ea119c20b07a610242b6872b01af161c283820b07a623ec06b86cd0da6067c392868b0ba2063c2dc81b504661662395c361076115b639985690a6a0d8c5ef4535841623ec29a86d30d16063c0da8845151d15a6105856906c616445d245698e6a0cb433189970575102625583d709561cc4190840908f60aec15f856d0ad204c424b84f288130d2405784ab08111c9e1a480af08130bf410583d30e6a1cac07180b90ca61c9c34284088e6b082c47d85350da61a2c0c781b714f6039454347318e62156e37e820b11f614d4369868b031e06d44228a7f01ca2aba162c07d0d9a1b4c392868b031e06dc2ad82c517451cc610585910e610bf619182fd0c7d1cce5b480e5184d1cae1b1872a8e632d140728ba28a6b082c1e985348e5b022c50843b18a0e1804362819f0b7206341d8859a8e57082c1e9808b13691c9e1b1808b13c11c7e65180608e3b082c04345d18a0e23ca26ec5d109b91c6e2418bbc8e330de444f471389062f82384c487168116a617285a909e51a6e284869a8ac312b42b04423895a108a383c013016d1c0e2418b5c8dff001405b46fd86c62f52377c4851851059e0eb816702651bb65e984a7179d1b7e2418bf68db705bc5f146d9890e2e02367c6cf12051b5e25583d68d97129c28f46c787a6101a362c5070b0e150a361c4851809156e2ad8af68d6f12ac28f464387a630aa2e7c2eb0b9d127e282849e85330df41b18299112502de1be81bb0c1a32fc3218687011e02dc46b46b5801619e22e3c5050b8d1a862848c8e8a5b0d8c29685228d3717442a5469986c62fca34bcbe10d2b12145c3469387e6005a2cac0110b2919ee251867a8d230bac499468f8d16148a346c3630ccd164600885908cff082c1e9808a8cfb082c5f8408b800a31543068cbf0ca61a1c04546678cce266a33dc32d0cc614142b484f2852f0bac14b4679879e19de1178cbf0d821e1a33ac363066d03961b180e481cf09f42338283043a039a337c5b909ad19b61608d008ccf0f3c184889c8cc304dc4e5465f890a2ef232bc4851875193e105864d91ae002c49045858d5a1b042c2464b890a2c2a323c68b021118fe19182be8c7b002c07186318c62183231dcbe30a122f7a31cc5b90b3518de1e9820b0a7f002c071853f0c1910860cf84208c6b0cb439785c7092e0aea318c643011d18b62c385728c3b15e430dc4ed057d16ce0da85b28c33002c304c37d197d181e1be829911ad181628386008c07082c0c746018b0e15222ffc19f106d17f62428c0c8bd712145f045e98a0e161c2b845e78d7e17961ea82d68b9f003449945cd80220c522e5c4ad1911021e05c8087031d172620e83068b8f0cb40b584f71089161636582e90b09034625580d08b8b0ba444745c184162d7a07dc3d101f516fe1cc86628b7b003418a41b38226119c1418111051211b41b981b28b67080c0c7459f801a08ba2cac1b7106d16460db89288b1f0b041b0829c8b0b0c243934581800a0c522bfc3910cc514b630a868b0451012e296852b0bf2012a2bec47d17a512c623e84b08aeb0ba419d456f85ce0a6a195c321057d0c7e195831f00cd0e5e1cb832b057d111e223818e81db03b414f456787a2159a2b5c3d1045e159e36986c10f49159603383970ac70ca415f456187de0b8a066c0cd00f5157e1b185328abb044c1418111051206ce0d9807a8ab706dc5d04553802223020f6c2e903d9154600588a4811702e4045818e8a7f195405c41ed83da1e1435c8539858222aa29bc00513c114d60718c96816b02d414f40cf9282033a299c22f0a471b4c3568336816b02d41a8452184162f62280c47f16d513fe23f8b8c81bb037403d44fb88fe2f52274c00b045d139e17a84de87130b2c1c482bc89bf052c38a40cf89f20c8c06744d387a2313a268c6cf089d133623e8c0889970ba423244c986220ffc4b744c788fe2eea262c37b0ef5130e18882d88983121c56a44bf890e2e2a25ec37b0db912de23f8ad0855f0abc36e44b188fe2fb2249c47d17c9123e1b180c688e711f423f8c3888df11fc5ad446587a2320c22ec3630a45115e316867088ab11fc5ef445382963112227c36310d5113617a88c088970acc155889e83d3068c0f444499716052c518403d8c6200f2223c0b90cae1a22222c00900262712217c487161510b600784258c1e07a2211c3ef05c910862dc82a887b300241ec440d878a1a3c296440b801e183a204c1b7031d101e1bd8401802632fa1ffc00f045d0ff61b188c087f7002416188a487f311d40b58c590e5d0f6600989c083bf0d8c0ef43cd86f632fa1e4c1d902610ec6345872a875f004c1bd816e83cb0b0c1b181e505390eb61b180b187a202c21d5c3d1130d0e9e15a822f0d65098613080fe871f0b9417083c505ce20fa1c5c43519b1) (ReplayFast.packedGroup 6 0x239c47188f7117e0f440038cbe81670fcc00b828304fa1ccc10c853b051a09f405982890506252438086cc8167241c37e83f300fa0a2408a810f02220a0c146827d0b8605b40a08949119a24d409b804f0ebe1d2c3a8875d0eb6100c11880b3084e057406a45c383ba14ec4a9419587e6005c2e1810f022602640ca827d02220a0c2388467018a087c25682e3059a0c1a1f9c115021e0fcc49385c30a761b9408785d109b6253a372c10f0226256c2e1853b0dca1c1c006800711851c1e2e1853b0dca170c383872b090a2642372c3c5129a24143728cbe87e7170c22f810f0222119c39383f3197a0fc2393c5c3021e174426d853b129d17fe1f583ef0e4d170e0ee8952869f0b9c45241dd83ba0d3c26d895e83bb0d3c39a81dd021e044c04c85c306aa160c0da81110e6217fc03d4735830e0a0c13e801704321cce0878111018907761a781870512043c13e81130b8602641ca81dc8e63002400788c28e5b04dc624417186c605c2349c0e710ea1a4a395c3c5197d0d4e252897c869f1cac4b48187021e04440898099013606d41ba835306c20d3c369868b031e080c061871f05fa039a1a9c187021e0444141827d022601ec0cf818b0d12319c1a983c5002e031410c472b830e06ca393c0e7021e0444141827d1079039e22f80e68e3f117c087811108ce005c06183f28e0f043c08987068e3b120c46e42d185a232fa383c1d301311bfe22f828308ce09f437f4701822a043c19680468d27117c141846704fa1a4a37fc21f07ee005a349c2190d25039600380e484df143c13746fd85060a340a746e58006003446446cd890e257a2c1c115021e05ac02241c18382160a363c2eb01d91b161e280688d7702542ca83b508760e7a35bc1d1006d1a6e2ed88610c6e177a1e0c23d043d0eee1dd83c106b506f628981bc8d33060c03241918322331a347c20f0e01190e3478b2b0c863092347c67f185a0f54596467f87a20f3c59845e18a16152a20fc41f0bc11966006860e80ef06442ca8077019118de1b6859683eb07d431b41c58a1a23aa0d3c1c5034e06620eac16903a9194e286819a8c6f0eec66f4633882210dc03346078c0e18cc1e883d3183118ce61083d5182d181e5948b27079e2c92300c60116122c141e78b028c032ddc1ea83d316dd165628c835c82eb05d42ca45d1872a074c050408f8d76023a2ccc5190331165e285835c848711f428284d909aa090c20d85dc8b2b0ed4139426f895209ba2b7c411076a10cc033456d8fca2e2a2b4c2eb05ad159e1e7859683ef07c40fb85448acb08945c2455b86c6227a01fc633007d0e9623f83a48a6f0d8c05a4535864e0e3a204c3890811054625681508a6711fc2e8450188fe1b1227cc511037900ee23e803a89231214530448f878a032a22ac19f0b290ec6160856e859700a40104233878a14fa05bc48316e5022e24189f4810f021c38383af01162f840458087016e0bf4383801306f608bc65f86b3078a0f4c50b82c3114a0ad41738298816f022c043870700260dec11780c7197e1acc1b183c507a6285462082c3095a0b2c452408b8466021c04585870a0e11fc16380c70d120d84300819f016d08ce0438233075e004c1bd8cbf07a62f8a045c233010e0ebc0454233810e08cc23f848f13e611d41d6c01306f60b0c1178cbf114a1acc1e282cb85ce0ad418482dc8467021c43a86b7091e08ca14cc30909560b72119c6c717e908962418b8e81af120c5a540b7831606d4112408b891e2f7a043c08701161bfc1be81bb00c2228c4fb408b810e022c05b86ff13e614b44e74087816e021c06b89f5000a15ac5f040d78532021c03e80b706920bf411980d70c6e2fda14cc0b7010e0a6427486990a450a660438299059600144fa42cb97e60eb45f04299810e01f405b834904662afc4db836308a908ce067863f0646129c15d82c905960e7422c8433060e0b7a06bcac10cfe26da05bc0d7016e08ae00289ea81af021c5eb408b8116021c14c822b06fa08cc06b8b8702de00144ec40d785fa08cc1be81bb00c2035c05b422b971e11fc008822b17c20ec411783610b2a1644360819f0416134c5fb869b17dd08ae1158bf705fb12b444a422b836e0f4c10580610a7e0dd431f8a9681cb311c43b408b8532022c1b180e5010e08ac17e869507622e9a17ec363095a0bf41be81bb0dca18f417384f904662a0a1d8c01101622f8217ecb5d171e0d8c34781088533021c5eb84851709022e043808a8467004405b408b97e6022c05b40e9802215aa072c08701ca03a41b185c10c0e2d72072c08701d2039414c8bf681d3021c5f9837d037601845fa408781d2228c04340e9810e03a411982fd000a15aa17ec50f191e0bf426589f085fb07b4509423381d208cc4f542c58a1e323a119c0050dfa02c2045c0110a6d021e074808b010e159c117800513ed021e1e8820b0ace19643458087045d035e00289e4811703a416283d105fa140404580d706c208cc5b640d781ae2db217ec3d106c6117405886cd0da6194c345871d16d90b1607483d1058a022c17e836117b208ce23f823285fb11fc06b8bd8858b03945ec408b9862082c0458a0c8467082c1d840e9846603a417e82c488ab001429942fd85fa2d52204c8df0ac90bf617e852d08aa32aa17ec2fd08fe2f7c1b1868f08110bf628782fd0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc1f5837f06bd029623b80a487530f7c458439d873a2bf41c98c28873b0e441ca8af487170dc4668437f88ee11d41f5817506b903f623b80fd06bd025e06080970ba1092e05d824b0856020c078c6450cca03c20c2c18503e601521b9c5ed095213d21abc2150b6e097c0ce426384c617ca0bdc4d502f613621a7c20b01d50d060dc8836867f08f402a43218a160dc41ad431f87520a5464e425b88ea3322081c25b020508061e182010b150bce5a98bd3029628f2177c23704b20152172c50519c10b6e46f826b00ce0e342b141ff88ea07fa169c3410d310a3623e849e8513278c24189dc85070c74033427d8592019a13ac38d00cd09ce5dc81a317d909965998b35079e2cf2124c3ed198a01dc374406f83b20e5430b806f013903062e8839501aa030404a42339972310c1c9804102ee10d4110898107be019a118c439087e0252113c1d907320afc15e81330262126427885768447143c254859284430d6c1c5835e843b1c0c5a94219867e0d1c63b41c5833a0664138823700a901765a8847d16b2017417a8a2a802f005c0e24175802e05d20d9c01704e5062600b856e8303005c2044165802e0c7a0a8c01702a1055e00b815681a3005c06840ab802e02aa0aec01711dd053e00b81808083005c0204115802e088a089c0170441019e00b806680ab005c02a405d96a201745aa811502262d4a0a6c3631909045602e8b55078a11dc5a8847d16b2273c08a8b5701fa0e4c2c08aca80bb005c1e2811516ae0f6c1f1805d16a609ac0b2405d822a2d5c23a805c8283121c5a9411596a2217c2374113878a044c184831114fa0fe4384411388fa2d6417482d30d721a8c42189ce822314441c8835f0722144407e410f802e10440338633086a15c424682b881fb005c15f843513020d6c13a814c80bb120c2438b5d1682144423d805d159602961ca822680bb121c2418b5d0a2211ec5a88b4100ba0c2415283f914fa0294173855080bb005c03e848709062d7428882cd16b211ec28f8b5b16820294145815116be17642dd80e705b60f8c1f583f900ba2c0453e80e31039039e00b851105ca25d41af832504c9029600b8717160221bc53e80e300fa120c5ae8511059a2d6428f8b5b16a20b8c170815107b60f8c07e831b16be092403385bb0b120e1c1dd8819105e208c3bc82ef05e60dfc05240d583a62e7a04dc0f71999021622b802e80ff1a2446b402786220b52012c3cf05ad005e0878111002e01fc65e8027004a1bf4141847108ce0c1c1d2847d0bba141426b4027804e009423884670103129c183407f804e057400bc027004a0a0c13e807f0102129c06a8943010a145428c821d002e0b6c1ab82b8810b009c04084a701362254042409b81aa020423e807f004e129c236846706e6026c4bd855c8137026c236845f073a0af206ac027004a01fc4a0895905ce0b0410c88a4810b0e940734081804a11c4233830680ff00942388467060e257c01384a700fe147c040895880ff11b406a801312b20094307868905ce026c22f88c106c202141cf807f0586237446c88c711261314468883b11a9021601384a708fa25ec01289430a221a4a040c07f05861c7203fc0d5002625641a7802480531454647402788ce11c417f802592b20354141828d11d200a401280e3029e009a012c02911d20504012856100fe1454149836101aa002c2268c8f126101fe0a080250ac200a425680d5001609f41418289051a24b417082e3078a01fc1bd853c80ff09f41418289051a32fc496402982820094042802910de2432014c025028212b41708321004a0354014837b10de242a014c025028212b417183c501aa10044af402591d208c449280d50dfa009c1fa802500fe0504014802b918a3342014c0d50dfa009c1fa802500fe183c344808102820444089802911820d8403d819f035e1c7c0c489528053043c0888cbd0365009e0148026804b04440898771022a044c3be80250e8d00a608a810f022200a43ca80250ead00a608a810f022200ac0148748846308c4474822f0d82050408781110dfa100c119896512da24d4175814b0c420b5a201c23111d208bc36081410806109c49c83cd127e15741b1893b0b2a24e41e28568884f044c088807b033e31142ae814b0a2e323c4b64403846223a411786ad06c20a7c1fac2eb12c90f3617588c08467120426e423181aa00444a3858304330354002800b118505060a088e8832b0f5429f4141828225944ac82eb04320f1416b86c1032a1c042c18231045d06560a0896512b20bac16b86c101aa13a4483414181aa043c0888195028225a406283c5095621bc17089070642002c1e6895e832b21bc492819501aa0a0c13e821f120e08cc00b43f3879e1822013c115021e04443f8878b004e1d4a10cc28304fa005c399821e832b0654101821900b2067c28c893501aa23a44668005188a052c166896c8463035400880131295086600b845f021e044423380c307e907761178536807f00fc3054195850609f410d810f0222030c141827d0436254c37f8017078a035408a810f12ee2494105853f124e241a0b6c4811a05057608781110bfe03120a0c10f02220fac06240d581362462059c1a303d5008648980208137077405988ed013614ec059865a81370654087811107e6031429d80b30226136c04d837511ea) (q (ReplayFast.packedGroup 6 0x154e0fc82c51626228c58b8b1905d231f420083630aa62b0a093c125024e07aa091cc49024620da364c1af06ca169429943bf872a0efa210c421162910061cc84010159108620c81f90222339213cc2e908420d8413c8ccf0b72067c29946b788fe339227ec47f19260dc403485a30a01126e27e849a8883024c22084e08ca714340b6464b826a050c1d8c28d07620a122c1c143023d0cae28c82cc85df0e4c11f42bd962a0cac561416582ca0af20fcc64b163502762c18c8881330264426809c82ab027409a815481ab0f2401a801b01aa04f40fc414f8356065c0a782ef09ad0f0e08d814305090ce61b181a306720f0a30bc0df0ca517de1b0853c8ba314f402185328b570d840d7853c883b107417f4437858617da052c5110c2e076405285770af211ec21b85ab19b10efe04a883b03a6174403883be8cfb0b0c14e442786e214f211fc50b084e08fa0b2c1650575172628c832b87260caa2d6c39105f514e609b81b703d513661e2848c893313640cc42e385c625d42e4433d867a1262290cca500a912361c9835882cb0e140b241ef8cd207ba20cc4871621104e1ae83b506bd05d6288835d02ea15da1f1cbb90cfa2c5a1edc3cf05d2229c16b83750d7214e415e43bf8462336213dc27b0e2d0e1e288838707c60d7216ec4ab05ba0c6c2464043847a010a1a3c5b909a90d16105818c85f7146421c42f9981e16ec60442df882610641ac418380ce0ee41df8ca680cb060c1a2806485172ecc2908b1084f711e41ae41b387b6019c14582de82ff0c7425485ad09e60d1c15d4047808e01940bf827b1935029e25382fb05f2029c0d946998a1605b2076c617072a0d840768576854b1b0435682d5054a0a6a19fc6c1067d1a4e4fb8b5f14922a642738bf08d1f002c336c005135119962428aa88cb7067411b81988c8b052c520443397d616ec5f343db87c60f6a183c067060e10cc16e4633890a29aa310c0030e41187609b811c884314f421085008c0b0ba425d415d88fe14340ae88990386072c02a80df033608f42a544918c0a121c2484605946e120c519405388ee18f4029853e8bff002c2fc45fb89e2226402a45f986c60df444840dd83560dbc06e45f786c61c622eec47d1485170e1b185c285030e341b6806684f3312c17486f4841f09e4140820f09520902039c2170dd20fbc039443d887a110415f45d98356265203bc05b00ee01622e1c3510d9219b43b441e78a56091c0e0c1e7038116de2fc85fb0a4d16c60d6829502f10a9e15382d48b53073c2c145a788ee164e305822f0ce60cfe3568cac8487090c0cc42ef84b20cfa0fcc1f905dd017e1a2805e850b128c23e82848b1311dc23a89008b0700dc23b81c5121206622c0c68f0ca2070c02a42418a2e06742da819b048207c402a448d864a019a20fc48d0022107a246c48d14de001c4d1448d801a002c24641fd83fa21a22aec0030849123600189bc883f002c00289a6881b11dc23a840d06a10e5e122841e84330e5c391821904460f840334401891a018a1edc3db00cd0d5e1748c4b05360d841608056848713640ce410f88ee043a073c4ab01cd026e22d809a846b128c121409f846a027a12ac51706ad07be12a81ee84af11fc200419184ae064229ec47f0c0914be11e855c88af144422b410b8216257227cc4ab0b51055e164815688d7161c283847f0a860904302443188f614bc26a439b8736062220bc4831735103e0a5887688130bb41fbc3cf18a50ece2438bc08427121c108c48517ad07be21880f283af068c0b841d18ba6084200cc1ef0031027e04f840f08d5029e209843300cd006600c83b319d2029a02bc5010dd6015a0e4c3910571071e27c81d10a7906f6219839f08c20fda096c1d30a26102423d40c387be0dbc1ac406d839e03d40e38099018601b41098055025a058c0c1804480db01b40cb40c381b2083406141ad845e1acc36081bd02f106a60eb81c900a9037e0d481ad00a902fe0d7865306420dc4034807b017e105c06f45778a220d7a2b8c2e90299112e1b1844b045e05e2130c2eb0299011e0238261009110a62888d02834b0694655402f82960bb4017433388520cca108c2110b610cce2fb8cb2863f0ccc202831e8adf2d5c5ad836316a115762d3886088d314640e7853d03310ede1db83b90b410e6e22d84690735155e00689a88a8b166429ec4d900b502061f1845b08b2187c04082de8a7726fc00589a889b308dc138803709b113c60d5868e89bb0bd40a586f5053d02fe1aa80bf00f5136e1748c4d05ad13664848054893f06d431e432b865608ca085c8cb0216255a194c2c300120ad416c8375078a0a741b0835885070ca414144998832019a086c2c1003d042e085810d00120b0c489801e88e306bc00d446d835e246a233c48317d1117e5e98bcf17a22c445ea84cb178100f6001804f007a041a1a5c0e106ea02820dec2b506960b620d3c513034e06f40e886b7033a0bbc0994457872210e61af842786b60afc4c08435082222cc033440988f218720a7c259029d100e1b1855b03460a7429186a90d161a7c0c585570a5510062c385070c0a106c2a243f9890e2f4a1fac2eb10f904b60b1812c870f14441ae835b07b60e1c03343ed85ea210a1e1c67102390aa617a814b0551040e0628103019103b61e280ec87770bd40a58cca86ff) (ReplayFast.packedGroup 6 0x306c1768085140d04a60948a5514a6286c006856a825304a4552814b01ca26aa094c00d17862f1c176812883730a3c2528303154600343508c1d07ba2ff40d1883703720f1c60f4303851e0c0c252847d19261992181c28f024a00345e0856b17850a3e1818125051e0cdc2398a1f14c616f45334473824a11cc50e8a210996228c5114473801a18341178c630d8228fc22e84d30bba151c53443379482049419b847309de02c4003899c89df0d8c3508a2288e712bc2ee800d0d421834631845d195618ca19bca63143a0034000860d0d46318c33a86a114c90a3e181833708e60a3c2778ab9029603944d844ef851e19643388be5081e27ba147c2eb051e04a226fc007135111ce17584730b9e24cc00389b088e70f4442f84730252001c35089b488e700340944337824a0cdc559800d08e630cc1ee8c070d4230d40d1872d141d11ce32c8671081e283a19bc125066e003400389ae866f0c0c092860f0ce20cdc20789ec866f2f743068c6300021a8c19b83630d42195c28784af094a11cc23d44cf845e140a181c303024a08bc36084cf09be296c2b48c2489bf183411786c118c6137c52c845d09a6297c3508a5c89bf08bc3608569179d133e0928bd107a22f3a092c151024912460db863c824b0494068848717a102160a58085081d0496243812482fb133c13741258796121c09280d1030e12b44f5817d0833228c5ea4125824a106403980d1176510660688b10824b121c09283cb81a22d4a1e3c47d19250b2e00a81070c4a04dc16180e505960fea1d1c483180105665e5815917910d460cf8192824b121c09242f1890a2f2a092c0d102490a3e003855683f7068c0c9417d800e064c11781a30a6e2fe2092c4ad112a07ec0be850f191e0bcc092417d895a22540fd817d05e60a3c5ea8bc106c614d2092c0e5140a039450685370c2a08bc092811a851f12b444a828f17820394090849106c6106436986ad0e1e1bc41a8829f065e16dc1e583c705e20bd41d189890a9910661178303801a2a320becc8f02fa141419384f882fb0f74256889503f610641738bc10d862f541b1830302f91066282847d02f613ba181c68b0b3e0564558428f890a30ba0fdc151033303445e8417d8d5a0a7a0a7c58b11ca07ec0cc40dd86f232fa056c1cf048502965878419014a053c056817d13060a3c00980dc82fb05f4181828f84fe226426f81a9051e01520bec3c9006a22840ea817d00aa137c004800f1349137e117817906c20d8c2358b1889ab0f3c4c342a585d20a9220ccb111626106405684df029d106605680a5029e13545808b13083219fc0d38b1f0516154c3088b2e8833069c30884188a071b042b444d5829e02b458984d51622137e1138ac30c6a29dc005893305d22c5a26ac2c5029f053c1edc4831635058e0b188968677003c0d642ff858606b20a7cb01029e2c42146c003130d053e0a78b0e84cb000c33b4191834615720a7c0a50322053c58e8b1307b62c5a0a7cb1b162606440a780a5015a171c1328b1d079e29dc30c8ac284cb2c4c23e83491142141446f889909460b340ea851b00aa175426a84d705ce050c19d82ff0ce2116408d85f3026a0b94146830905820fd451441c58356065a0a7c0a503222c4c0a78b3f0ca61a3459d414f962602b405281910ca6171c0a781c50d1a2b244e580050bf107161a4826514f21864563414f88fa22840e78705026200dc0e284790a0a07540a7805489330f3c22ac37d000a32fa210c2e909bd064605280ad16260644586852d11462c620c8c945057a228c58c84a9113202742c0819104820f142e14419961a14b458c43dd8a2e323a052cb15014a2c3a06ec0091371029606e80ad162602941ee85111586004c2c982cd162d10061ba83c50aed0f7622b8b108733068c21243038026003c53642c989160dca052c39501490af628b81cf09321bea140c3dd1161083e005859283f3068c21640dd81ba083c58d40dd962a2c6c58780ad03f22c04164828101ba2c3458e8b17163216ec0d182a91451037617d854511320b6c0e181cb03ea037402a42819626142c58b82bd05d225544e4415d91be0b7c13582fb0502057216fc50b09690b2658080ad0d320cac58c8b0d0346171c4e482db14ee000c0e68859158507e658d81f9041f120c58841f9962a045646f82db06de0452089c26b128a15140e188df1132044c1078054839b2264251850508fa22840ea839300aa0b7c2eb84d482cb019c1648164815b02b45854193800e1cb2056cb0f032610040fc81cd16022c4c1818421083211541e780ad0b9a15c41cc44218a0610841e78487163e0a2c597855383460d8c634450388aa0f3c05682cd0cf62c641b187b10da6107c11740ad8a0602b418482c10b7e0b6435c86c10d460cbc2cf8a7889db04dc19c445596462cf433083388607184420c8b13163a0c0c1cc810506c214f4586845515850e661f18b210b222b12181c507096a140c1cc84ed0bd107365898303039a0f3c58e41cd839a154c58b8b1906c604122a9cb390ae22cf20c9c553162904b628981d3073202b40c9812c8aa707e422b84188843121c59843c1833e160c41c41cd86ca06bc2368533039a0f02200cb0f08422c0420c81f9058a2c4c2a984008b9b2cdc2e68ac68803228c58b8b0d16320ba4655840106c60a7c56186470d59))) (q (ReplayFast.packedGroup 6 0x4dc1c5815880eb01d465d4159993e27ac5ea81a3090a14e45eb839515bd0426015806300a6327c1248cd1076a0a040848137871a059203cc4831401018e0158053024a01e40f08063000e02bc5e1858d147600c43078bc70d120562031c12500c604dc0f88bd1059629020f8ca41000e1a4209bc053026e121c0f84137826e001c19c8691114629120f8c007015e28f42c682eb0062060e0c188c080c72f6c0bf81370b1a0ce4031863b03e107864f481e1090e27ac4cf82eb090a24cc4fa80110b7e26fa0f0ca0f090e282c331872311460dd4160855b142101e603c805313d207845d8407980a600ac03c8487042101e610a8079090e014c00381e117661a4451c407980a6049403c42198bda138203ccbb507ba1ba403c8bdd0602054c51f81af02960bd45ef8363109d085610a805313ce0f7437489f1133e067c0d782e9029627cc1b18cce842b04944f6421197a22edc10b848517d20e2410c41f7833e1ba20f0c3510dd1060e1b1818280a7121c02940e9845e1ab4622864b1891014e0f0811503c203a40298bc50056014c4f780070e460b0411780e5114a16140a182e705d60a1453341e181d207845e08ce513d615f400385a683c3014c5e841b98b262f4a0cdc22f0d820bac469856881d304940298bcf17b6145407441278cc60e7457c85bf186d03a621c83910bd503765f981fb13e9014e24380528163068c09340538162014c09280a5005612a445180dd06062f2206ec3d101d2198c3918375058205bc2ad80dc81d30d245ea845f03460d8c42f847d0a0a1b44173834681bb001c4f940b1890e014c0928bc3179e228c031cbdf09da27b2029c125014a018c0f0805315b6004411786d30d822ec4269819a80a7078402980b1013e2f02058c0e915b9014e1e880b103720054029898b01ba0d841b182a503ee0ebc57341f7835e1a8429e8bee816304841ee80b103ee046457284cb15cd07de369858508ba2fb20dcc3d115be004411786090da61b045eb845d03720d4c5ea41e1976a2f0c570801102420f745ee80b117be0d8c2268a3e8163145c236836508fe12d410a85a50d9207dc0f0409f875e2b72031c125014a018c04f80b08337066c3508bb881632ec41e888a31776217c1758a38813f027c2438bc1025a0bc204fc487013e08441ee812d04be132c1b180b1000e27c212fc48517e508461e8817797aa217c1758a3c813f11fc63e4063976a05fc09685ea80a700544c589870da61ab41a682a3053900ae108809f1516049402980a500c6121c0bb801114322a44175802a82ef2a34548804114e1018e0318053090e2a3426f81770346097a0bbc58d02ee2a5401886a11525097e0c989a88423027c0928a8e83e312a425a41c981c2123a04fc125013e28ec51f800d0392290428a85930052290a0e4c00d02ee121c51e4177845e1ab436988a30cea291204fc00d00c6049402980a50b1a05dc018809e83072f543508bd2813f018c32c8689030605645e34031800218a411786f905da052c25d8c450062068c04f4159894a11f43508c9302b1060e0928053014a018c0bb800d000218a431182eb11820d840c18137009e1cb400e802d033e028c0664183824a014c05282eb11820d8466889ef09520d8c44a89f282ef1964344800d1786060c0bb8bda8307327c1c58bdf09de068c1ca834117c105de006817702ff121c5e74177845e1ab4369828e8213121c5d9408589620d8c2064063890e02145448085024a014c052806317662edc64f83910cbd018e084808500c62ee4451800d17762ec417483fc821311f42528c930cbe021624383dd0a2e12a40928053014a085c3748365125e17c42f785ed0dd233140f8821702420784108817711be019c1f080db0191018e2438063024a014c0528bb508fe11f423b8475024a04843748cc5042e07c4497825f0bde17b40f086ef02ee237c03383e10b6a0e5c0644063824a31f465585fc80a7121c042812500a607241408273000e1454014823300c605fc0c1822f0e7a19c4344848507ca2a6c554810909fa2a9a1f2c515067e187454f8abd034613f455d418394e6164c53a417f824a021402981c904e60a040318a9d032612140d18ab709fa2ad2031c515046600a400380af151e29c439e8a8b0b2619c430e8485033e2af402c83910966018c0bf83e5030509ce55580070a2a2a842c98aad090a129423e8c93156107260298085024a26b409089af0a2a00a411989ab1366107c2c9415782ae0722029c48700a60034042812508e6124401481870a2a228c0c981a304e6164c5e44491801a049423984850c1e19c430686870a2a12441198125114613ba248cc2909fa18740d18c2688e71454006860d0d0e140c505823313861244084837506422842029c487010a0494006851509f2151c029802908e5014e27c8515099200a4119800d0a2a33940c9819f0ca201640da820300a62b742c98ae48a8f145427c800d0a0700a44f4859313e113e65da89ed0a2a2f3c1198ce50326067c3288059036a080c0298ae089df2b840848bde89931454006822f099200a45e944c9867e2f02239cbb10b262ee2140c515050102162438084878f120c606433787a21322181c1a3032627a2147c8a30cea2f7a0dccbd309a62f020cdcbbb08ba2ec2094c92f03350216092828f037204a452b8c171546) (q (ReplayFast.packedGroup 6 0x14b44f9411581e204544f48635179a2a2c093c3cf04c904564f48115032218d4545411591462f22089cbc90d422f1a033c50500ce0a12078c00516ae00140788b8902262f9400289ef000a07ec2428be70c222fa2089c00501e22e2400289ef178a0ba45208383081d040e0c88be681e304840784101800a24cc1758a4081e303c40028b8913de290407e8635152103f61758c9481e300145e24093879e0bac06e8c61114d01fe2428b7e808f00145f54041836e055a002c0050726198c0204005808215fc0028519008210e41c68137065a118c28c80410752011a029c0d11785001602080f100a6001403f8aef172e303400880fd065a198c1c68c0101260c5460940fd800a01fc0298c0d15de03c45cb80110a2a00a46098593180101fe0788005090a2e02002c05300820d24150832d0e46198c160838d000a01fc07e812715e6271c003811501260bdc57f40fd80fe00140208663071a1c8c160832d00a6004408a809317c22f2c17b8bee80ff1214002c0410cc60e3439182c1065a014c078807f15b22e9c5cd89e3000a045411780930d5a1f945d5407f81e201fc56a40938126098c172407f81e2010439182c100a62e1c5c180fd19ca01fa07ec15909fd03c631a8040819f05ec40984d680a709ac0208323019e18fc0298479071a06ca06ec2eb189a15a206dc1fd190d019e20e84d68083034402040538632236a020c04100ce014c54080db0b5a2dca06dc0dd01b607c206ec5c9159e0374078821481bb09240ca80a480a7019c5478067008203f40808bc30226061c1a4805317c213a41c886ad01b904060808102822714641d48113107607cc0954113870a0732081c0670d290406033804101b603f6089802b170d037628c80dc8083019c02080c381a22ed2020c06701a22a3c068806701fa040c56780c300ce034422b8b7303e20344033804116ea02941058cb9020231b40da818f0d12183c00189d2820708d40338102846b03f406880670542029411a820b047e0904177845704aa2e9c61d800d01d5095612a8ba518ae1a2442d89de84ab00344908c5a84832b5c006860f0d12316c62b839d06422bea11fc0fd01a2019c57082ef17be06444f6423581fa019c0688ae100822f8a07ec06701fa040e11a80670206034422b86968207019c06889ed0322040c5ef423581a22d5207ec06701a22d5406880a501fa019c22b820b0016183c11a8cf481fb019c22b82350016183c34480d10c7a21b41ba80fd087233942858c3c846b03440dd8be08467068c2dd82a8842b2dcc0f8c485168d055e071811184160f5422340f199ca0e44259815710760c741b580f080cf115c033823281bb08840f8406781ba019c1788519001a164c2428519059a2fba06ec21501ba0e4408885e8842b0854119c33100cd085606e850b02da019c242800d0a160846305822f0ce61ab45f78cad1795083e23e8428822314441c881110c3611ea06ec45701b9055e259851107220d6c208815681bb019c2428bbd01ba2d720ffc5bb0c0907ce1b5828283e320ec2c782b88203110c0ea810083c316ec17684b8839b237c13a41b185d221f2033c11500cd065617d854506ea127a0c4c481086105a60f98520821f095412040f18312043a060c0c1077d02ee1aa839a810710ac04180f1017501fe5c88067059e05a4052820b065a25ac4ec8ad5171e1cf403f4137870a04da0b4c4570cc61c8c1c282c1026e059456a8b8f17062e340accb410376224c0d181eb0e161a2409a81430d560ec42b6414f87aa261a033c14f00ce2a0c0b48393057e0c2411f814f00ce06545c989db0006261c0ac84d8832b05a41c982bf061208fc0a78067059e030c0528195173a2d345d789e50b8a068c00180e9175906561ea820b0a62261c35e80030d0e273462b89e082d3053c0338a8308ae053c033816915aa2e3c5a08b83001606ec41b81a3171a142c0b68593171505a60a780671701056600086a306c2230462582e702b1019e1678067014a019c0b48393057e0c2416d81d50ac607340808c6d036a0dbc24683c505b21b040d88195151506c616c86bd0d0e17141f1818f1771065643189e882d3019c135819502d2144428581e103622a5c5448a71152a06ec0d1866d106d06c610781f10b4200ec160813503fe002c2a8860f05ce19c41e14195969e17045af8a7d032a2b2a0b4c45702d22a6454b8a8914e2082c46b86890e7a26a20b4c43906ea115c143806705b60b34107847f05be18dc1b683c5082a096c457854b036201540b4812f026612540da84f70c7a0c2414689be841f07c410789f7177e06445fa420f83fe13a40ca858507c5019e13580c300cd07fe56d89bf03222b9a0f8cbb113d206445e4415d8a32164a0a7c14f01b62a0c28c82cd059e08cc56a820f1715053e06d8b82825720ec04a82b9077a0f9c1ef827c81b7115c2a2843d05f60e1428c815d029e036c15b812b09d61282095c2b7025e04ac24584e308f504ae0ff84f481b70aec06d8489092e11ec272812e81b713dc279812b08ea1272033c2db11be116403383df01b507862c588e519ad040e0b282da81b7036c081416587be18da061ccb9072609ac061828282b308d45ca41298a2e04a2084cbe70d422f92031c19b1761014e5ed8bb517c20efc570402b80a600ac0318109090e334464f83b50502) (ReplayFast.packedGroup 6 0x3ee000822f0c1e19ac291868906c2076c0cf811101f627b2088c53d01f903de5ef813713e503d607a86a101ee089c07e89ed151e03ee2738bdc81ef2b8453889bf08422b9207acbdf15ce089c07e40f380c62f045468bd113d603cc5e782fd03222f52079c0030c1618ac175802f0305036e10181c90149018e0028a3d00c614540028bc1179e0a4c256836106e22f540d1847b045a1ab414f82f50af9018e0028bc10a2a339400280db00c62f4a06dc005067e1854345822909f5018e00284af0af901160228a39006602ec037804515b6004c0248bb50a22018a064c4cd0851011605d80c901ea00cc0378845036a1cbc09a80f302d6011407080330026036c156863081eb00cc05d80c90e5e04d442281b5009207ac0d18bdf06e2098a079c1eb033e068c2138ae681b708fc31840c9817600cc2888b5101920b345ac40c99306056406480330a22164a064c04916a902ee019800501762ecc38d80bb806603243978135108a06d405d800516a607ac0d18418817700cc0648ce50e5e04d442281b5095202ec38181eb0346145444a84b113e62f24004859281930324019800517661c6c064c033000a036c5ec872f026a21140b580c901760b3c2208bd305e628f407a811b05da02942f3867081b71cbc09a8845036a05ac06480bb059e110411b80a50dbe082c0c78683090619ac5f78963148d03260198005043903163898bce817701245f08483006600145e740338c6a00ca059cc1701e22ff2028c2c109b500ce0198051108a072c15e8c6b0e5e02ae278816880a301445db872f026a21140da805100662d5c5e88467017602cc5f340518066014406280ab0e362eca062c051009200cc5d98bb5177203145dd8bb105d213142418adb13062ef2062c71b01771424254872f108a05ac0b3898306e617b40c280bb0ba616ba032c13507910146019806500a2211439781b5026a1a845a980b317a90146032804900a200cc0528845036a2f3c397813502d622b45a98bd308be2f0428e8509010e03ec0f58adf06c2067c0ea84fb0a96058c2e9805480a300cc0b5872f00a208da055c16b0431027e2418bf280cb0124019816b0e5e014411b80a50e26120c4fa800902de018615683aa80a312a41648c92806718d40194039976e03c45ed403380ca018402480a50066069c2338bd0806700e40288845036a05ac019812117d62edc5e88bdb041604441ea818f10ba1a243428251058e1c940b0859d03de1a02030c63500c20194024809f034e211405281cf018a2f6456f8bcf17ae02ac51e40c5818a0f4c203823a818b2f8c1d78aea813f01940248061108a06d404f864305162f3c5d98a3d031e1b842b4409f809201940528845036a027c062898307a6101c56d820b031e1a2412f8ae0818b0314241825f0d12180c5de40c5976a096c5f0409f80c2012403280a50dbe260c5f1809f010e2baa04fc3af15b50226004860e80c318d403080650092029442286071782073c04f840715e1018631a8bcd00ca012401c8033024201440b58845014a06d40308bb3176a0ebc56d80350e3501861e9820b031e0184223885d0d1210ac12881610d0219a407980890c1d02ae1be82eb114d01b62418bca80cb01940b5804501ee21140e5816b027e1cbc03681a702c605a405581ab01b2036c06440bd84aa2d82032c635009201945e28a4117b62f444f782eb07f5019631a823700ca2ecc0b5804501c2260c1ec8845036a2b6c1bd86308137279c5dd81e515b501960628237078a026c4c1816b108a1cbc02281b5026a038405e80db033e062c34486830cd6019408e89d10e7a2b32032c06503d62b2a06dc04907e2118420880db00f508de0b580f584ba03d402240c584d203145a9816b108a1cbc45681b5026a07ac0cf81a317aa059c0b1853300aa08f412280c8818b09a41358167018a058c13f805501b203241018237047a14cc422872f036a04d40c781eb0d12068c222860e84d703140ac8845036a24840c78203019203640d4c899035109a6062816b04b9026e21a809a84bb04cc13b825d008902ee13180bb0bd10116026804505a604ba131c16702c609fc2358054811f2264047425f8d7e319c30782af0a61096e1bc80608477120c57440c581ea031432e40ef834e005e07780168257120c57e40ef8396070c047c0ab0c2d0126193816b009221ba032c01306f6023a024c04900ca04ba062c0c5047604aa065c0cb01de03120e4c37d0c620724304425581e22dba120c0070ced00fe001803e847f10044c3423587d605d210dc2c30c41085611781fd8d661b04356832883e71654424809481030fac1ae835f076a0e7c21d808083e3056c13440df81be246a0aac1d902aa0f220dfc4a7037d07361ca8576836702ec1cf843f018906560da834a82b3002400989ba825709c410d40fd81fa03c4242812b13ea001c33c8485000e00ac072893302860b9c1748285187d04ae07e8485005603c45048c23022b001c33c40fd822a03f409580f11722024c518412b822a03f40958b8f01e2228c39182c108062e320abc363052d04ae54189d901e2000c64a822f05d61b4c3568675114628d208acb8301fb04ac07881150c6a055c07e83cf0126099450c40fd949203f454c415781e227dc049899e825703c408a852d114618d40958137948a03f454a412b81e2)))) (q (q (ReplayFast.packedGroup 6 0x744f980af019a2f245f684a7148a007e161800f009e0084000822f07f604e431186b305ce007c1708309007a00fc15a82510105033625780e1001e033206dc01d005e036c2b082e708460c2425681a3001e03cc1fd80d9801e036451d40f393d207744f740f1834615744f840db803a00bc2b082e713e60fec5e440d9807e20dc07a8c48819b000433589f30346047c0a5899e817b0c4416181b080630b0c032401d803a2c3400e8a89003a00bc05e80cd001e2ed41888bb113ce0b0c0d68bb707fe1adc3608031177d033605e802f001e00745da89e717760c445d882c300ca2edc1ff81fc817b00bc00e80bd018f147424184ab177a131c1eb40bd803a279c0178bb1001e2eec1618065176e0ffc356867d06c20fec17384ab05c2120c18d838717790196432832e803b007453b801d005e019454789a9001218340008c630bea1a8c0448a95017a2a4454582c30fca1a6454940bd951e05bc25e83d106ea0de45388a970a0e076403885791532178c324406580ca007401780b98172120c23a851f152d02e624186d7152d0196017801d00ca26a454a8009034602e450c845300522a4a032ca9113522a540d18a8b010e10dc0b88a7100ca2a5a05cc34f15310076017801d014a02f405c800f045e1ab436080c70d6e033401889f705861f9434c8bf0819b003c11786b708161a2435682a113da2f8c33e834506c2067c29e80c4818f003c11786c10d6e2f0c0188bcc817302f4017801d001e0294306865508161a2411786c10da6031c06c80cd17b62f8c04380b915c1036605280c70a3a003c11786ad01b20cdc4f782c30fca042206cc509014a2f6c241808717c22b842f681d90c59033601880cc818f003c11786c117860c440af8bc4817b00bc00e80c7001e08bc05e81f917be27cc18881fc80f7003c5ef8be700f627ca063c02f003a031c05240cd866e2faa063c40b0d1219c41148bdf066e2f9a048c47f08a1007600e80cb012203344e44091805e007406380cb0122003c11786ad0cfa0d8414982c308161a24338822917ea082c0c781b5026204d40108a44818f00bc06580bd88161a243388229179102460658090803b007458a802f003a2c3c4e480bd158612ac2418b1b0792147c09a81d7163102f6161800f06f60fec20383a705ce0f1414c402d86c619f200ec02f01b202f420586890ce2003c11786ad02062f1433e84ab03b6067c52084e7003a00b45f240bd801e183432a840b0d1208bc36980bd01b6129c24083d7018e1a8424180b917ed031e216819f018e021c11d40db801e183432a840b0d1208bc36980db017203c417e869281e30bf45e640db885a067c063808707f62b9417a8a24818f2b7424180c70bee2f2a05ec00f0c1a19542058689045e1b4c07884af01b602e40c88483096202f2078c19101c32f245f684e71489036e0c88bc9010e2b9a06cc9ef005e102c3448671001e08bc369860d0caa27a404389bf017227dc11482fd13e503360c88b18817b2fd443a8bf28123003c21281a313e5022604481e880f70c4417f4031862214c2017c02f16a60014017803101a202f44e78a7d024e2d52018c02f00622d7a01dc265139d00be03d8bb300f62a3403d809100762f3c0668003000218a40178bd30d32128c5ea81a3188a15f40a185050cde03da017c07b005e28f2066c07b13d502ce371862f005d024603d8bd1016601ec01d8bcf13d6000c11786d30f620f3c36082d7080a32fc1d0898706260c3442d8729021625843098cd30daa0334202885b0d1219c40c881db063e0d9c26d8090819b0f3c2b3859b049a1564199403b80f628f401d807b059e27ac5e8819117aa0b7c37684e7178100ee03d82cf13d6000c1178bc109ce1bb45e9819117aa03a40cf802d003a02d2016c505026a045c01d871505ce062200ec3610006000431481070c4a013c010801d052a028c066802c819712ac16f40b380f600c45ec407b80f62a2403d8005016603444f38bb5024e2eda059c07b00622efa03dc03100f603440598a8b15322a3c0498a1881670014079407b806203440598111000601ec07880fd0322216c11786710d12148c0ed8361033e14f40938bf480f7001401c852d17c62f7c51f807b10b62f843388689030203840ed407b9132000c027885b045e183400086710d121b4c29186550c46076c1b0819f0342036c57088a103aa02e402a80a501b2032c03d83090146043415d40b984160f4c48180b9031d036e04381bb01b61932088c9f713da03c407e83cf044e14ec33b40b381a2001401880b313d22f340938bc281c3067c12b402180060082065c0af00060004311804f007e00f40ad80e1025e04cc4568135027a06d4065801d031e0f141258cbe8173065405c40fb8a12074207bc60f18921c3409a85290af600ea010c04f004103d609a81f081e703c4559406385d60ba4516403180622ecc0188bb1151203445da89e70006018c35083151771018e4f38003176200145db855f177500c60188b5314fa00145ab8b5107962d544e78003045e1b4c356867516b61a8418a8b588063018c01880f3148228ec50c899f0a5a29143508a4301ea034451f40f585d23252079ca3d0063018c0798031151627a400181910c162f24089862b005e0bf45e1403181a2163401c852d01ea021c34780f70d4203ec54780311525) (q (ReplayFast.packedGroup 6 0x4cc06f813501a22f541b18bd90956013c5888537071e1854275811d0236067c0a18197041a033c179404f81a6000c4f540358032069c0688bd701a212ac2ff83a517a900be011801918d600bc1278c6b057a08ec1ff84830da6113c17e8bf2805f034454680d100e631ac15e8bd716222b7c071800b06fa17fc3188bd5036a11b2011c019034e01b40114029839e0754450889900520152011c023151500b60d3801880472f045e28023179a014c1e7826513d100a610681c4804700644a284a9013a070c2fd401980322d3c00c8a7d0032008c014802f16a2003c5aa822f062207f44e74023805e00642558029004608d43814023803200a4011851108a212ac02e8174804700645a88b010032008c017840b0b821a240c781b5026604c409a802d0132028c10d89ce805b17040168ad30c9a2dfa016cb5d0c9e2b2a014c035003200bc0148b5700422d52014c02f003200d45ab800f00521c0c255851f159615bc05a838f139e189c18482c301720552014c4ab0e06147c255800f03ba0eb44ea4023805e0064011802d006a12a416f802919ca1454007822f0d82013c01e83c509862d52027c00f016e164c2418b78807b17b428a808906b900b6017801900462d4411c8293076a0d841f4800f11820b9c16e841b04de1c0a011c01916ae00d40178019004600f4052800f0042274c05b82c3045e00b4356832f16e100f601a802f0032008c0078087045e1b4c01e850f0bda013c2c385e90ae60dd40ec86dd159d013e007802113a600c45b8403d804202da01ac01916a100b62f6850f0952161c01e402396a22d5c17e84a9005a008c007848303ba2dea016c2fd005a112c583402d85fa003c0438035090600b201ac4a91926069422584b6805b275c0188b7a80470fbc254850f04de323c17140218622003c11785b11069007e2858450803b2f843088bde8033007c544801f005e006400e83110042008c01682c307ea083c2418a50805b11f4041402388fa10a41d14021803e2edc017801f004200744f3831105860cea010c02f003a0c4400c800f003e2ff401084d5180500860178483058a300200ec019095e00bc00f801d0042008c06483c70047128c11a871a8043007c0118bb500321b2c0104023805e007c00c802317622ed4017801d003e006402f8bb70586128c257800f009e17745278505005a07943528a270c4a00d2027c00f009e0b0c04d8bbb079200b409a830480bf017c28d82cc80bf0fbc2b08483177a05f4655402393f2008c3088078804727ec22589fe803300bc007801f003a0064188802300be02cc10a8bfe8167007400f802f0032008c02f80bd062202cc525405f93f227f417480270d721a8c3798c4b06c23344501848314020d5c4ff81ff02962682011c311001e008c02f8bff05fe304202fc0bd1761008e4fc89fd13f60ba4241802714021ae435186f318960d5c1b189fe8033007c5da8019003e031c0174019803e007401789e700322ed400784ab07d605d430f871706120c941d182c300be1a9435882b506ea0d641b5833c803300bc00e801f13ce033400c8c0b17f6302460382f906c61374526401989562ec45db8bb909060b0c0078bbf01b2036c5dd8363065e16ec35286a90c4a1a7c2938019004604d41e48bbc81b7003c0ee8aec81b307945dd40cd976a00bc00784230ac20c241738bb105860a6c35286b1056a120c066837b176d033656d81a5177902e61ba86ae810710a403c4021805e1c6c00fc083003e008400e802f019a0e2c241869901722a5a066c9a915162a4400482c3035a0fec15682d0817311fc1b880ae8107007c010802f01722a3a00fc021005e020c00f8311001e1b144c340af8b0e142c2a1846b0d35029e1bf8450810700bc0078021003e00043518083014e27bc2418be9084a067c29e83610cfa2f12053c00f0c1619cc1178311130e0b541e785b11799020e28e808313de2f1405e810881071424007860b0ce6183c344822f0622120c4c382d5078a16c45e585ed0446161c03dc5b30ae5007e017800f0042007c4f682a100021a8c0628425033e14f41b0867d1785007e017801d004212ac057848300f6007c28f8a46803f12ac00f851f179501ee28f89f4807b03ec0d48572804301ec01e8021005e2a3c0418483034626a40048a970a220b34549845314310226137841b0b11020e4da800909062afc28882cd1576164c553407b805e07e4017807b007a0c44007822f13e607f45e4407b805e07e40108bde807b00bc01e8a95011226a201ec02f0042003c1cc807b1791008600e802f004200f42418a97095608d202fc2c307d619f414d836105ce09ea01ec03f00be054404184ab007a1c5a041c1a3001e0a8409089f70216267c4678c45189220dc20581450292078c3448c57040e04ea02fc03f07d6068c4f480d90612259a01fc4ab046a027a01ec2e707f50086017802102422a444d48a9500be2a2a01ac03502aa05ec1db80a6804300bc06d8021007a00fc090805f0346003c52084e701d22f9202fc2c3034600b41b181e5086e156c35686a906ee1a2c34f8c5703ce21b201fc44b13dd00f601e803f094e03c201fc00f13d2068c1508bcd021628ec06c80f1009e3114184830f189203ac0a1814502920b8409c820708fa141402f8c5d10721d8a01ec1a3001e114c51d4021805e) (ReplayFast.packedGroup 6 0x2ce4368c57048e15540e040ad88662f92053c8b51751028e283853304ae265437485de814306fc23f8365035e172c2e840238046071c5418005090e2a32024c0490015002604c8b8480070024001409b8056049404d8b54813b00a45a0409b890e00ac2c68099139e001c04d8b59062a2d4204dc02b030e0b3c4e7800700721a845ad855f16a1000e0018a8481332d4c0158bd8811f0dc423f84fd015d0236288835c8113037415584ce810f105c5cc4083810605042438bcf037e121c179808581ca27aa041c1410056020c2438bc117b228f41e784cf04c200445ea847115bd020e16785130106121c5e08bd1059a06e2041c01500222f440608ade80cf128c033405186c6014203fc46d017e07d4190407d8cb60674050852501f2087a02fc3cf00bd00de25485ed006d01e6008840880e70014214821280db12142438c1480cb0ba419a85e480c7290c2428a470a26340a02fc3d316250176002817e80b71b5c109405981862eca028c4ab0a69013e1e786c680970bac1fb40458022001c4df403d800a084a01cc005007100ee00286ba80670114005402d8176002a014c0330015008653e802916ae00840058b40804300845a9802d114603445aa802d001a00ec33b83cf00fd00ee0068611045e1b0401d82d7079e2d7a01dc06316a100b6016812516aa00340148b510ade0f345154037842e04a2016c029005a003401d83cf006d00ee5be8b67145e0bac1fe40378ade2d443638a2a805b2d5401083ca801f14440074029800a2d4c010c00b0e11006665584a907d20a4c01e829104dd003e24380d68017002c0078b570032003c00b4019801e00b43814017800a2d4a005c019034e003c53e800f16ba120c010800f003200dc01d80290016005c5b38b650cf22d8a00bc029002e2da44e8849916d9005e005807d0bf2012c00b8b70809701f435a889901de2df2014c029159a26ec567812715a500ee0078349004200dc3008b5500762d4a01bc00f00320af45658b5118fa17fc237402189060f2c007c0190042071c007402f8a32029a007c00f0042008e0028252801f006401081c70032008c0108519014e00bc00780050906031416682108047008c00c802108d208ec0174023804600bc0108037014a003c00280c50622120c0a78bf6806f008c017800f0032008428c8451006e0dd41c0883b012a2c6c5fb8361078a038c274853f020e1c3c10182050412190402d8059036a067c2a0808d189231145f98173009500de00c8021004600bc007803707b5008e00c8021005e339400785190046120c1668bcb0b4e2fba011c023000a031201bc5190c7a06d42cc805b0cb6067c10f8c4904b2099a017c02f003200842348035800a2b7a017c019004200d4017800b0a3200140ae82cd17a500d600c8021000a00bc5e7851908a200142be800513d6139c51e402f804200145e0402389523394234800507d20a4c11c81f30d760ed422c845b0bde09b4183402180422a4400c81a700422fa42418021004600d400c402380422f4400c8021009e008c28680ad15c5008e00c802f004200dc0278bdb17d60144014802f014a0f5400c81cf0e0a02642a782010b520084011805d17ca168416080dd1481017617485750866136c37b84b90582126a028c02115c5013e0108bd1009e002c01081010045013e010802f17b500de0108019006e0af457140378032008c017802117b6002c5e884a90a2e11ec49982e9092500860278019004200dc2418064809f00845468019006e00840278a99004600bc547868d00be29c2027c0370042006415e8a70806f00640d38021152e008401b804f15320f3c22a89a8809f00dc0108023005e006454b837d07ba2a4c174877b0dce2a543e980a4806f00840178a8e8043008c01b802100b900de02e8051004600640278073034e01e45748bd7039e075401b80df0d1a01b2039c1a7009e2fdc35a8bd6809f31ac25482bd15d22f5c005860d0002318c3518675009d0176028802f0032069c5f0405189060064011802f00ba01cc0288adf179e2f640e781d5006e0f3c06f817680a30064011802f00ba01cc0418051014a02240438003010a27ca044c54f0a1a090c0e581c3039e023a043c0230abe19e45fa405187a215ac001808513e614343298243039e1e140288ae4810b1a344fb40838032008c017805d00e62b840e781d5006e037c5ef855f000627b2039c07300162f3c1f98bd880e7002c03980a501061ad42fc8bf50ca60c545f84083801601f42a785f917be005e44c801680e70df400586cf0db5017600c82bd00ba2b7c02e8019004600bc03980a5057a2b84374819f042e31f40418003137d020e306893318c61a7c174808480e7006415e802f00462b840f683dd15c9017600c802f06fa002c254809d036a18f405282170dd2067c254860918920f1409a87e7021d00be00c802f006a00bc2418198806b069c5f4402f803200d4017805c80cb29c406a8a9680bf073c0ea803701be2a5202ec483034e2a5a017c035005e008c00c805d00e6120c032805f0052069c574407995d603545fb406586c6003c03280d3058627da039c4ab09060e94036cae701aa2fca02fcac301aa2c6a02ec035001e008c2688035003212ac0d38483009f0e945f9403581a22a3401780d10046006401a8adf039e16a40ea80370262))) (q (q (ReplayFast.packedGroup 6 0x2f8c289805f059a2f7400482f5147d00260008bdb10be20fc2d58bde800b00040528005178a2e24243848516ae2f445f4802b0a2604b402382cd15c601945f24005814a0014004800b804a28c2004c3d1090a002409680450ced00261e8824113e9001605b80611709000600280010282000424380051782001451e80010132002c0048bd504660172004c005001201fc5d94009800a28f400582f5000200240658bcf01da084a005c001000a00441fc40018002001400a8b848003004c00b806f0012002c000800e8027004c00b4001802228e40008bb8802f00b4005c00b02c615140e18017039614642ec8054802f15140e58469038e02ec024800b02d600640268519002d0066005872f0a8a072c23481c7015500560088b8b170600045184013800a071c03780091765003e0e3806f00122ec2000c00f002600cc24383c500022c2c1f58089170d004e00783c500260fac2438089000a03140e38b868027000400a400f8002003c009801589062c6c0e3842e8027003c0008b0d001207341ed400f80260d7417a8483001d004e00c82f5002200141b0829f0d4e1aa4339869d0d3e120c00f82cf05aa009c180830b0026146404a82490046104c03a8077008600545fb81b30b7607fc0f0806b0a4e1e0c0a38764802b0bd41b0829f0d4e19cc00f80270026008c03a81c7002a0f32009c2f506c20a7c3538673003e009c241802101da004c01a4021977a2a5c03a8008803f0064241836f003e00bc5f08bbd02a22fdc1198020805f073400480e71769007e2418519003e00ec0e3802f00e100ee002808117c1007e0e6802f17c10066000803b1632006401f8bde80330bd400c8361053e1a9c339803b00022c6400f8027152a01d40098ae680770dc400c401380260f3200cc2f500320a6c35386730076165c1e280dd0d3a000401e847f02960eec25d819f0b72178201ec50b08de00f40488b12807b165c0088cd107d602bc3894019858627cc00c85b905860bd401e84bb0296273a01ec597078a004437b86bf0ad211fc01e80af0b46147a01ec50b000a010200cc00500321bdc35f803d0a16165c1e2856908fe1404020c47b0956031201ec6f70d7e00ee0008b19003e023404f401f878a0fac2b48bde80330b0c4f982c105860bd402b808a80030044243803b0002145401e8b8109062e3c00c801f018500f601e8469006500f600081510a2a00ec02081c700b6000428a848300790106008803500822ee202dc0010a2a00445ee80b515c9010605f8bb4807b2f8405f8ae8800300ec2438001177e2e440e386de807700240c38487000200440198b8b05ea00f4047400180020f54044401f81820102000c58d0002007c01d8487090601062348b8e8077146404b81d3072a01f200fc011003e00cc25f401f8076121c0198b41170e08cc5c684ff003d00ee01986d880030044004800117720bd41fd89e68003000401d82f5090e0fec4ec403b802212fa000c1c70076004c00086a3090600445f783ed13e900ee0e380490255005e01d822080230cac0088017000a01cc5c24017841e00b2008c48700660042007c511002d00260c380090066003a00bc3fb13e9003e0028bc1000a00240078041030e00b42888a3d179e08ac0cd400f809200260208009001e06dc0348017000a016c5ea871105e601ce23e807280b7001423f805a80d3121c007c009001e2d045188069095600445c582df171a08cc5c14011859a1444112400f800a2e12004c009000a2e145e7848517ae14440088bc0801300240208071090e004c054800f059a2d24117833f168502a62438b8d0026120c0d18c45171e14441668448811f2e1c034c151172101060c38035806a00cc260403d81da0892008c005170a2b7c51e80110335002628582cd001201a41f3832106e20594285800508fe023c1cf83b9016602a42a14009801200f4005850b017a121c16680c2801300f400580a5000a2a345c28bcf00122b7c020805d890a2ecc0418bd6807b142c002807f007a1a644228033036a1adc1458bc100660014063805d179d031e0028bb280bb00145e9818f0d160cfa01ec0bd007a18442858005018601741fc8005067e04644c58ade818700145c38b8515aa2e2c05fc0130b2500f6002803d0ac902f600283b3170500ee00281bd007502ee11880fe817328fc0a58bdc802b00540098ad480c30f44030876b056232fa030c2b300c102d6009819a8167142c1b4854907720d6a04ec2eb0d561afc30782a710a5000e003800280cf11f40334021862e0082038c487170d00de17483f6804b03445a08b83170e00145c48025170203f414b836106c62e3428385010a7a16e40cf82a902da2e2a012cb8705d600145c4803717220f3c0278025029a0d8435e8b8d09fe17d42868365035e152c1018638806f00145c483dd089200dc4518b8c806f0d8c2328ccf03ee2c2a00dcb89171a0d8c262829f09061ab4354809d0c2a1a2c631869f006e2e2c3788b8f15aa2e341b1837506ee02cc5c0801b03a601c405a40b3834602e201bcb89171a120c5c7809d095e00dc0598b80817306340f3818a81670d8c0ef81a3053e13141bb81790d521a2c34f80b30a5500de5c58b8317122e3405c8b87099615c458583cf006e2e4205ccb8301a22e145c4844b171902de0418212816b128c282847d0781) (ReplayFast.packedGroup 4 0x34242848717ae141c0a184870b0e0bcc04882850b420d0c033400f801a121c042400d80022e245c1800d14622e142b2844b171a11fc2c385070dae2e1c04e80890d120f141e78b910bda01ec111400d9702000e001800d001e2e1a006c003090e2f040028bce80070044001806d010d000e0088213002212ac1d2800d171a0a2400180311709000e02880028023020c5c280831706020c0508b8d089600040418b88801b00040534009859e0024008800e800b00340078009000a06bc3e984850a1a004c5fb82cd0145004e242850d02da06bc180801301462fba009c3cf06ca06bc08282e906c2054c286847f0146152c5ae8a470a5e052c428400d801e0024006801194762d440158bcd090e12145e08bcb0a2604b41668add00f22f1a006c01116b629140158bf5079e121c24280dd17aa2fcc16087230a262a54166800d006e2fb2008c363002228ac0158a49020a1774031401186c6013c24382970131003e000800f00522e0a007c009000a00040148a3105d600940078b850fa606bc5c8804f09060d8429e8b8e801f000400d8a31004a2e12004c001001200a45c4400980022f145ed800514820bac5ab802b090a2fa428982cd0bb22f940a983010c8a09e405685db10a900160008029000200145ed8b8716aa2f0c242802b17c2)) (q (ReplayFast.packedGroup 3 0xa400180d1001612140048007000a2f845aa8513059a02e407289ec800f002c004800300720034007809b000e27b404989f6800f001c008869116a90046242801103f6039400e80b88023001c04d80fd052e055c267819306c20f3c0cf853d17e9003e1508059169e279c015800700962efa006c00b000600e4150800d00b22d3c4f3802b000e19e45df400d8016000c01c84850012026c51f8a2b148e267c524819303f6199c0cf85f71489002e005800280132e0c0018053001a00245d8400d8006003404d8bcd022a27a2006c0011789000e0068141001a121c0078bd5000600342438bb30162068c091400f801e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24585 : (runProg 6 (evenMask 217) (s24585,get4 s24585 0) p24585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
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
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24585 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5258,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1458 96),(R Z6837 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),(R Z7695 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z518,Z5720,Z518,Z518⟩,⟨(R u96 Z1649 96),(R Z7087 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2553 113),Z3542⟩,⟨⟨Z774,(R Z6096 u70 70),Z774,Z774⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,(R (R Z2865 u52 52) u55 55),Z3828⟩,⟨⟨(R u96 Z1238 96),(R Z6552 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2209,(R (R Z7567 u21 21) u85 85),Z2209,Z2209⟩,Z3075,Z5007⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5298,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R Z1517 u85 85),(R Z6896 u70 70),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2402 48),(R Z7753 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3341⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5816,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1765,(R Z7128 u98 98),Z1765,Z1765⟩,(R u116 (R Z2679 u115 115) 116),Z3620⟩,⟨⟨Z936,Z6288,Z936,Z936⟩,⟨(R u119 Z2015 119),Z7439,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2959,Z3866⟩,⟨⟨Z1309,(R (R Z6720 u68 68) u70 70),Z1309,Z1309⟩,⟨(R u48 Z2243 48),Z7600,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3133,Z5070⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5455,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1558 96),(R (R (R Z6975 u21 21) u70 70) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),Z7852,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3424⟩,⟨⟨Z660,(R (R Z5956 u68 68) u70 70),Z660,Z660⟩,⟨Z1818,Z7172,Z1818,Z1818⟩,Z2769,Z3670⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6392 u82 82),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u112 Z2065 112),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2992,Z3884⟩,⟨⟨Z1385,(R Z6768 u68 68),Z1385,Z1385⟩,⟨(R u112 Z2281 112),(R (R (R Z7643 u21 21) u85 85) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3167,Z5138⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5541,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1606 96),(R Z7007 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2477 112),Z3455⟩,⟨⟨Z724,(R Z6026 u68 68),Z724,Z724⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7335 u21 21) u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u119 Z2815 119),Z3733⟩,⟨⟨(R (R Z1174 u21 21) u55 55),(R (R Z6459 u21 21) u85 85),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z2136,(R Z7515 u82 82),Z2136,Z2136⟩,Z3029,Z4802⟩,⟨⟨Z1411,(R Z6815 u68 68),Z1411,Z1411⟩,⟨Z2331,(R (R Z7665 u21 21) u85 85),Z2331,Z2331⟩,Z3210,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5262,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1482,(R (R Z6846 u68 68) u98 98),Z1482,Z1482⟩,⟨(R u48 Z2361 48),Z7707,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3319⟩,⟨⟨Z530,Z5743,Z530,Z530⟩,⟨(R u96 Z1653 96),(R (R Z7107 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 Z2666 116),Z3560⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6124 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1977,(R Z7410 u82 82),Z1977,Z1977⟩,(R u113 Z2924 113),Z3832⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6581,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2223,(R (R Z7571 u21 21) u85 85),Z2223,Z2223⟩,(R u116 Z3086 116),Z5057⟩⟩,⟨⟨⟨Z263,Z5305,Z263,Z263⟩,⟨(R u32 Z1522 32),(R (R (R Z6934 u21 21) u70 70) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),Z7774,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3372⟩,⟨⟨Z590,Z5852,Z590,Z590⟩,⟨(R u51 Z1773 51),(R Z7135 u98 98),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u119 (R u113 Z2718 113) 119),Z3637⟩,⟨⟨(R Z957 u17 17),Z6308,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u119 Z2020 119),(R Z7452 u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R (R Z2968 u50 50) u57 57),Z3871⟩,⟨⟨Z1337,(R (R (R Z6736 u21 21) u68 68) u85 85),Z1337,Z1337⟩,⟨(R u48 Z2253 48),Z7616,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3143,Z5083⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5460,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),(R (R (R Z6981 u21 21) u70 70) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2457 48),Z3434⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5978 u68 68),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u116 Z1850 116),Z7306,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2774,Z3697⟩,⟨⟨Z1112,(R (R Z6404 u21 21) u85 85),Z1112,Z1112⟩,⟨Z2083,(R Z7496 u82 82),Z2083,Z2083⟩,Z2996,Z4751⟩,⟨⟨Z1395,(R (R (R Z6781 u21 21) u68 68) u85 85),Z1395,Z1395⟩,⟨Z2305,(R (R (R Z7649 u21 21) u85 85) u98 98),Z2305,Z2305⟩,Z3180,Z5142⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5606,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1628 32),(R Z7028 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2481 112),Z3465⟩,⟨⟨Z738,(R (R (R Z6054 u21 21) u70 70) u85 85),Z738,Z738⟩,⟨Z1930,(R (R Z7341 u21 21) u85 85),Z1930,Z1930⟩,(R u119 Z2822 119),Z3760⟩,⟨⟨(R u119 Z1192 119),(R (R Z6466 u21 21) u85 85),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2165,(R Z7531 u82 82),Z2165,Z2165⟩,Z3037,Z4900⟩,⟨⟨(R u32 Z1425 32),(R (R (R (R Z6819 u21 21) u68 68) u85 85) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2338,(R (R Z7671 u21 21) u85 85),Z2338,Z2338⟩,(R Z3235 u55 55),Z5192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5266,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1502,(R Z6860 u68 68),Z1502,Z1502⟩,⟨(R u112 Z2375 112),Z7713,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨Z544,Z5749,Z544,Z544⟩,⟨(R u96 Z1657 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u116 Z2670 116),Z3579⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6158,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1990,(R (R Z7425 u21 21) u85 85),Z1990,Z1990⟩,(R u113 Z2933 113),Z3854⟩,⟨⟨Z1281,Z6646,Z1281,Z1281⟩,⟨Z2229,(R (R Z7577 u21 21) u85 85),Z2229,Z2229⟩,Z3109,Z5062⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5312,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1533 32),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),Z7795,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3384⟩,⟨⟨Z621,Z5870,Z621,Z621⟩,⟨(R u51 Z1784 51),Z7143,(R u51 Z1784 51),(R u51 Z1784 51)⟩,Z2748,Z3644⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6330,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2039 48),Z7460,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2978,Z3875⟩,⟨⟨(R u74 Z1352 74),(R Z6741 u68 68),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2260 48),(R (R (R Z7633 u21 21) u85 85) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3153,Z5100⟩⟩,⟨⟨⟨Z357,Z5476,Z357,Z357⟩,⟨(R u32 Z1580 32),(R Z6990 u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2465 48),Z3443⟩,⟨⟨Z680,(R Z5986 u68 68),Z680,Z680⟩,⟨Z1873,(R Z7317 u82 82),Z1873,Z1873⟩,Z2778,Z3704⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z6446,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u51 Z3004 51),Z4768⟩,⟨⟨Z1401,(R (R Z6797 u68 68) u82 82),Z1401,Z1401⟩,⟨Z2313,(R (R Z7653 u21 21) u85 85),Z2313,Z2313⟩,Z3189,Z5146⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5652,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1636 32),(R (R Z7056 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2485 112),Z3495⟩,⟨⟨Z747,(R (R Z6064 u70 70) u98 98),Z747,Z747⟩,⟨Z1937,(R Z7354 u98 98),Z1937,Z1937⟩,(R u119 Z2833 119),Z3764⟩,⟨⟨(R u32 Z1210 32),(R (R Z6482 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u74 Z2172 74),(R Z7543 u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3046 u115 115),Z4912⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z6824 u21 21) u68 68) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R (R Z7681 u21 21) u85 85),Z2342,Z2342⟩,(R u119 Z3252 119),Z5213⟩⟩⟩,⟨⟨⟨⟨Z158,Z5283,Z158,Z158⟩,⟨(R Z1513 u85 85),(R (R (R Z6889 u21 21) u70 70) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2385 112),(R Z7747 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5807,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7117 u21 21) u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u116 Z2674 116),Z3616⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6246 u21 21) u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2004,(R (R Z7431 u21 21) u85 85),Z2004,Z2004⟩,(R u113 Z2939 113),Z3861⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6686,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2235,(R Z7588 u98 98),Z2235,Z2235⟩,(R Z3128 u57 57),Z5066⟩⟩,⟨⟨⟨Z309,Z5420,Z309,Z309⟩,⟨(R u96 Z1547 96),(R (R (R Z6971 u21 21) u70 70) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),Z7809,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3394⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5883,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7153,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z2755 u50 50) u53 53),Z3661⟩,⟨⟨Z1003,(R Z6370 u82 82),Z1003,Z1003⟩,⟨(R u48 Z2048 48),Z7482,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2988,Z3879⟩,⟨⟨Z1375,(R Z6764 u68 68),Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R (R Z7638 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3158,Z5122⟩⟩,⟨⟨⟨Z377,Z5505,Z377,Z377⟩,⟨(R u96 Z1600 96),(R Z7001 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2472 112),Z3449⟩,⟨⟨(R u74 Z703 74),(R Z6018 u68 68),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7330,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2783,Z3715⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R (R Z6454 u21 21) u85 85) u98 98),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u51 Z3016 51),Z4779⟩,⟨⟨Z1406,(R (R (R Z6806 u21 21) u68 68) u85 85),Z1406,Z1406⟩,⟨Z2320,(R (R Z7659 u21 21) u85 85),Z2320,Z2320⟩,Z3205,Z5167⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z5704,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1643 96),Z7079,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2515 113),Z3528⟩,⟨⟨Z767,(R Z6076 u70 70),Z767,Z767⟩,⟨Z1953,Z7370,Z1953,Z1953⟩,(R u119 (R Z2838 u115 115) 119),Z3817⟩,⟨⟨(R u32 Z1221 32),(R (R Z6492 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,(R Z7559 u82 82),Z2203,Z2203⟩,(R Z3051 u115 115),Z4935⟩,⟨⟨(R u96 Z1450 96),(R (R Z6829 u68 68) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2346,(R Z7688 u98 98),Z2346,Z2346⟩,(R u48 (R u32 Z3280 32) 48),Z5236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5259,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1466,(R Z6838 u68 68),Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R Z7696 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z519,Z5727,Z519,Z519⟩,⟨(R u96 Z1650 96),(R (R Z7095 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u51 (R u49 Z2589 49) 51),Z3553⟩,⟨⟨Z775,(R Z6100 u70 70),Z775,Z775⟩,⟨(R Z1974 u70 70),(R Z7403 u82 82),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R Z2866 u52 52),Z3829⟩,⟨⟨(R u96 Z1244 96),(R Z6560 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2212,(R (R (R Z7568 u21 21) u85 85) u98 98),Z2212,Z2212⟩,(R Z3077 u52 52),Z5027⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5301,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1518 u85 85),(R Z6898 u70 70),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2403 48),(R Z7768 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3351⟩,⟨⟨Z565,Z5834,Z565,Z565⟩,⟨Z1770,(R Z7130 u98 98),Z1770,Z1770⟩,(R u119 (R u113 Z2708 113) 119),Z3632⟩,⟨⟨(R u51 Z945 51),Z6290,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z2016,Z7443,Z2016,Z2016⟩,Z2962,Z3868⟩,⟨⟨Z1316,(R Z6732 u68 68),Z1316,Z1316⟩,⟨(R u48 Z2247 48),Z7602,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3139,Z5071⟩⟩,⟨⟨⟨Z346,Z5457,Z346,Z346⟩,⟨(R u96 Z1560 96),(R (R (R Z6977 u21 21) u70 70) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2436 112),Z3427⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z5958 u68 68),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1822,(R (R Z7295 u21 21) u85 85),Z1822,Z1822⟩,Z2770,Z3677⟩,⟨⟨Z1095,(R Z6398 u82 82),Z1095,Z1095⟩,⟨(R u112 Z2067 112),(R (R Z7491 u82 82) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2993,Z3885⟩,⟨⟨Z1388,(R Z6771 u68 68),Z1388,Z1388⟩,⟨(R u112 Z2287 112),(R (R (R Z7644 u21 21) u85 85) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3175,Z5139⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5586,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1607 96),(R Z7009 u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2478 112),Z3456⟩,⟨⟨Z735,(R Z6042 u70 70),Z735,Z735⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7336 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u119 Z2816 119),Z3756⟩,⟨⟨Z1180,(R (R Z6460 u21 21) u85 85),Z1180,Z1180⟩,⟨Z2144,(R (R Z7522 u82 82) u98 98),Z2144,Z2144⟩,Z3031,Z4834⟩,⟨⟨(R u32 Z1418 32),(R Z6816 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2332,(R (R Z7666 u21 21) u85 85),Z2332,Z2332⟩,Z3211,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5263,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1485,(R Z6848 u68 68),Z1485,Z1485⟩,⟨(R u48 Z2362 48),Z7709,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3321⟩,⟨⟨Z531,Z5744,Z531,Z531⟩,⟨(R u96 Z1654 96),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u116 Z2667 116),Z3561⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6134,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1978,(R (R Z7411 u21 21) u85 85),Z1978,Z1978⟩,(R u113 Z2927 113),Z3847⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6594,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2224,(R (R Z7573 u21 21) u85 85),Z2224,Z2224⟩,Z3101,Z5058⟩⟩,⟨⟨⟨Z267,Z5306,Z267,Z267⟩,⟨(R u32 Z1523 32),(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2408 48),Z7775,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3375⟩,⟨⟨(R Z591 u10 10),Z5859,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u51 Z1775 51),Z7137,(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u119 (R u113 Z2719 113) 119),Z3639⟩,⟨⟨Z967,Z6314,Z967,Z967⟩,⟨Z2021,Z7453,Z2021,Z2021⟩,(R (R Z2970 u50 50) u57 57),Z3872⟩,⟨⟨(R u74 Z1339 74),(R (R Z6738 u68 68) u98 98),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2254 48),Z7625,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3145,Z5091⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5461,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z6982 u70 70) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2458 48),Z3436⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z5981 u21 21) u68 68) u85 85),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u116 Z1852 116),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2775,Z3699⟩,⟨⟨Z1114,Z6414,Z1114,Z1114⟩,⟨Z2084,(R Z7499 u82 82),Z2084,Z2084⟩,Z2997,Z4752⟩,⟨⟨Z1397,(R Z6792 u68 68),Z1397,Z1397⟩,⟨Z2308,(R (R (R Z7650 u21 21) u85 85) u98 98),Z2308,Z2308⟩,Z3181,Z5143⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5632,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1629 32),(R Z7034 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2482 112),Z3488⟩,⟨⟨Z739,(R (R (R Z6056 u21 21) u70 70) u85 85),Z739,Z739⟩,⟨Z1931,(R (R Z7342 u21 21) u85 85),Z1931,Z1931⟩,(R u119 Z2823 119),Z3761⟩,⟨⟨(R u119 Z1193 119),(R (R Z6468 u21 21) u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u74 Z2166 74),(R Z7536 u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3038,Z4903⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,(R (R Z7672 u21 21) u85 85),Z2339,Z2339⟩,(R Z3236 u55 55),Z5197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5267,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1504,(R Z6875 u68 68),Z1504,Z1504⟩,⟨(R u112 Z2376 112),Z7725,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3327⟩,⟨⟨Z545,Z5752,Z545,Z545⟩,⟨(R u96 Z1658 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u116 Z2671 116),Z3613⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6160,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1992,(R (R Z7426 u21 21) u85 85),Z1992,Z1992⟩,(R u113 Z2934 113),Z3858⟩,⟨⟨Z1284,Z6650,Z1284,Z1284⟩,⟨Z2230,(R Z7578 u98 98),Z2230,Z2230⟩,Z3115,Z5063⟩⟩,⟨⟨⟨Z300,Z5368,Z300,Z300⟩,⟨(R u32 Z1534 32),(R Z6962 u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),Z7798,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3385⟩,⟨⟨Z622,Z5871,Z622,Z622⟩,⟨(R u51 Z1785 51),Z7145,(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2749,Z3651⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6340,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2041 48),Z7465,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2979,Z3876⟩,⟨⟨(R Z1355 u82 82),(R Z6743 u68 68),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u48 Z2261 48),(R (R Z7634 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3155,Z5103⟩⟩,⟨⟨⟨Z360,Z5478,Z360,Z360⟩,⟨(R u32 Z1581 32),(R (R Z6992 u70 70) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2466 48),Z3445⟩,⟨⟨(R Z692 u10 10),(R (R Z5992 u68 68) u98 98),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7319 u82 82),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2780,Z3706⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R Z6450 u21 21) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u51 Z3007 51),Z4769⟩,⟨⟨Z1402,(R (R Z6798 u68 68) u82 82),Z1402,Z1402⟩,⟨Z2314,(R (R Z7655 u21 21) u85 85),Z2314,Z2314⟩,Z3191,Z5147⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5658,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u32 Z1638 32),(R Z7058 u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2487 112),Z3496⟩,⟨⟨Z749,(R Z6066 u70 70),Z749,Z749⟩,⟨Z1941,(R Z7360 u98 98),Z1941,Z1941⟩,(R u119 (R Z2834 u115 115) 119),Z3810⟩,⟨⟨(R u32 Z1212 32),(R (R Z6484 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2183 u98 98),(R Z7544 u82 82),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3047 u115 115),Z4916⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z6826 u21 21) u68 68) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,(R (R Z7685 u21 21) u85 85),Z2343,Z2343⟩,Z3260,Z5217⟩⟩⟩,⟨⟨⟨⟨Z159,Z5287,Z159,Z159⟩,⟨(R Z1514 u85 85),(R (R Z6891 u70 70) u98 98),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2386 112),(R Z7749 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5809,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7118 u98 98),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u116 (R Z2675 u115 115) 116),Z3617⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6248 u21 21) u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2006 119),(R (R Z7432 u21 21) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2942,Z3862⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6688,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2237,(R Z7595 u98 98),Z2237,Z2237⟩,(R (R Z3130 u53 53) u57 57),Z5067⟩⟩,⟨⟨⟨Z310,Z5432,Z310,Z310⟩,⟨(R u96 Z1548 96),(R (R (R (R Z6972 u21 21) u70 70) u85 85) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),Z7815,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3395⟩,⟨⟨Z647,Z5943,Z647,Z647⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7164,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z2759 u50 50) u53 53),Z3665⟩,⟨⟨(R Z1014 u52 52),(R Z6374 u82 82),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2050 48),Z7486,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2989,Z3880⟩,⟨⟨Z1376,(R (R Z6765 u68 68) u82 82),Z1376,Z1376⟩,⟨(R u112 Z2275 112),(R (R Z7640 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3163,Z5127⟩⟩,⟨⟨⟨Z378,Z5508,Z378,Z378⟩,⟨(R u96 Z1601 96),(R Z7002 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2474 112),Z3451⟩,⟨⟨(R u74 Z704 74),(R Z6020 u68 68),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1899,(R (R Z7332 u21 21) u85 85),Z1899,Z1899⟩,Z2784,Z3716⟩,⟨⟨Z1148,(R (R (R Z6456 u21 21) u85 85) u98 98),Z1148,Z1148⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u51 Z3017 51),Z4784⟩,⟨⟨Z1407,(R Z6807 u68 68),Z1407,Z1407⟩,⟨Z2326,(R (R Z7660 u21 21) u85 85),Z2326,Z2326⟩,Z3206,Z5173⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5706,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1645 96),(R Z7082 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3534⟩,⟨⟨Z771,(R Z6084 u70 70),Z771,Z771⟩,⟨Z1958,Z7374,Z1958,Z1958⟩,(R u119 (R Z2839 u115 115) 119),Z3823⟩,⟨⟨(R u96 Z1229 96),Z6500,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,(R Z7564 u82 82),Z2204,Z2204⟩,Z3052,Z4955⟩,⟨⟨(R u96 Z1452 96),(R Z6832 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2347,(R Z7689 u98 98),Z2347,Z2347⟩,(R u48 (R u32 Z3283 32) 48),Z5242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5260,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1476,(R (R Z6839 u68 68) u98 98),Z1476,Z1476⟩,⟨(R u48 Z2359 48),Z7703,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z522,Z5733,Z522,Z522⟩,⟨(R u96 Z1651 96),Z7098,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u51 (R u49 Z2590 49) 51),Z3557⟩,⟨⟨Z777,Z6118,Z777,Z777⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z7404 u82 82),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,(R u119 (R u116 Z2867 116) 119),Z3830⟩,⟨⟨(R u96 Z1245 96),(R Z6566 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2217,(R (R Z7569 u21 21) u85 85),Z2217,Z2217⟩,(R Z3078 u52 52),Z5053⟩⟩,⟨⟨⟨Z261,Z5303,Z261,Z261⟩,⟨(R u32 Z1520 32),(R (R (R Z6920 u21 21) u70 70) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),Z7769,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3352⟩,⟨⟨(R Z586 u10 10),Z5837,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u51 Z1771 51),(R Z7132 u98 98),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u113 Z2712 113),Z3633⟩,⟨⟨(R u51 Z946 51),(R (R Z6302 u21 21) u85 85),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u119 Z2017 119),(R Z7445 u98 98),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2965,Z3869⟩,⟨⟨(R Z1330 u10 10),(R Z6733 u68 68),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2248 48),Z7609,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3140,Z5072⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5458,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1561 96),(R (R (R Z6979 u21 21) u70 70) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2437 112),Z3432⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z5968 u68 68),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1843 u52 52),Z7302,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2771,Z3684⟩,⟨⟨Z1107,(R Z6400 u82 82),Z1107,Z1107⟩,⟨(R u112 Z2071 112),(R Z7492 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2994,Z3886⟩,⟨⟨Z1390,(R Z6776 u68 68),Z1390,Z1390⟩,⟨Z2295,(R (R (R Z7645 u21 21) u85 85) u98 98),Z2295,Z2295⟩,Z3176,Z5140⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5597,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1608 96),(R Z7013 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2479 112),Z3460⟩,⟨⟨Z736,(R Z6044 u70 70),Z736,Z736⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7338 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u119 Z2817 119),Z3758⟩,⟨⟨(R u119 Z1181 119),(R (R Z6462 u21 21) u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2159 u10 10),(R (R Z7523 u82 82) u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3032,Z4848⟩,⟨⟨(R u32 Z1419 32),(R Z6817 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,(R (R Z7668 u21 21) u85 85),Z2333,Z2333⟩,(R Z3233 u55 55),Z5186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5264,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1498,(R Z6853 u68 68),Z1498,Z1498⟩,⟨(R u48 Z2363 48),Z7710,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3323⟩,⟨⟨(R Z533 u9 9),Z5745,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1655 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u116 Z2668 116),Z3564⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6142,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1981,(R (R Z7423 u21 21) u85 85),Z1981,Z1981⟩,(R u113 Z2928 113),Z3848⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6596,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2226,(R (R Z7575 u21 21) u85 85),Z2226,Z2226⟩,Z3105,Z5059⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5309,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1531 32),(R (R Z6954 u70 70) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2409 48),Z7781,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3378⟩,⟨⟨(R Z616 u68 68),Z5862,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u51 Z1782 51),Z7140,(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u113 Z2724 113),Z3641⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6322,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u119 Z2022 119),Z7454,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z2971 u50 50) u57 57),Z3873⟩,⟨⟨Z1340,(R Z6739 u68 68),Z1340,Z1340⟩,⟨(R u48 Z2255 48),Z7626,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3147,Z5093⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5462,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z6984 u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2461 48),Z3437⟩,⟨⟨Z671,(R (R (R Z5982 u21 21) u68 68) u85 85),Z671,Z671⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7311 u82 82),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,Z2776,Z3701⟩,⟨⟨(R Z1119 u21 21),Z6422,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7500 u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2998,Z4757⟩,⟨⟨Z1399,(R (R Z6793 u68 68) u82 82),Z1399,Z1399⟩,⟨Z2311,(R (R (R Z7651 u21 21) u85 85) u98 98),Z2311,Z2311⟩,Z3182,Z5144⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z5649,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u32 Z1632 32),Z7053,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2483 112),Z3491⟩,⟨⟨Z740,(R Z6058 u70 70),Z740,Z740⟩,⟨Z1934,Z7350,Z1934,Z1934⟩,(R u119 Z2827 119),Z3762⟩,⟨⟨(R Z1195 u85 85),(R (R Z6474 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2168,(R Z7538 u82 82),Z2168,Z2168⟩,Z3041,Z4904⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z6821 u21 21) u68 68) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2340,(R (R Z7679 u21 21) u85 85),Z2340,Z2340⟩,(R u119 Z3248 119),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5272,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1505,(R Z6881 u68 68),Z1505,Z1505⟩,⟨(R u112 Z2377 112),(R Z7739 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3328⟩,⟨⟨Z548,Z5785,Z548,Z548⟩,⟨Z1723,(R (R Z7115 u21 21) u85 85),Z1723,Z1723⟩,(R u116 Z2672 116),Z3614⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6162,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1999,(R (R Z7427 u21 21) u85 85),Z1999,Z1999⟩,(R u113 Z2936 113),Z3859⟩,⟨⟨Z1293,Z6680,Z1293,Z1293⟩,⟨Z2231,Z7583,Z2231,Z2231⟩,Z3121,Z5064⟩⟩,⟨⟨⟨Z305,Z5414,Z305,Z305⟩,⟨(R u32 Z1535 32),(R Z6968 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),Z7800,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3392⟩,⟨⟨Z628,Z5872,Z628,Z628⟩,⟨(R Z1787 u33 33),Z7149,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2750,Z3656⟩,⟨⟨Z989,(R (R (R Z6354 u21 21) u82 82) u85 85),Z989,Z989⟩,⟨(R u48 Z2045 48),Z7471,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2984,Z3877⟩,⟨⟨Z1360,(R Z6745 u68 68),Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R (R Z7635 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3156,Z5104⟩⟩,⟨⟨⟨Z366,Z5479,Z366,Z366⟩,⟨(R u32 Z1582 32),(R (R Z6993 u70 70) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2468 48),Z3446⟩,⟨⟨(R Z694 u10 10),(R Z6002 u68 68),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7320 u21 21) u85 85),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2781,Z3708⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6452 u21 21) u85 85),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2110,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2110,Z2110⟩,(R u51 Z3008 51),Z4773⟩,⟨⟨Z1403,(R (R Z6803 u68 68) u82 82),Z1403,Z1403⟩,⟨Z2315,(R (R Z7657 u21 21) u85 85),Z2315,Z2315⟩,Z3202,Z5152⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z5679,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u32 Z1640 32),Z7063,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u113 Z2507 113),Z3505⟩,⟨⟨Z761,(R Z6070 u70 70),Z761,Z761⟩,⟨Z1943,Z7362,Z1943,Z1943⟩,(R u119 (R Z2835 u115 115) 119),Z3813⟩,⟨⟨(R u32 Z1215 32),(R (R Z6488 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R Z7545 u82 82),Z2189,Z2189⟩,(R Z3049 u115 115),Z4926⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z6827 u21 21) u68 68) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R (R Z7686 u21 21) u85 85),Z2344,Z2344⟩,Z3264,Z5224⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z5290,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1515,(R Z6893 u70 70),Z1515,Z1515⟩,⟨(R u112 Z2388 112),(R Z7751 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5813,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7120,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u116 (R Z2676 u115 115) 116),Z3618⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6274,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2009 119),(R (R Z7433 u21 21) u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2946,Z3863⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6713 u68 68) u70 70),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2238,(R Z7596 u98 98),Z2238,Z2238⟩,(R (R Z3131 u53 53) u57 57),Z5068⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5453,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1549 96),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),Z7816,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3397⟩,⟨⟨Z648,Z5951,Z648,Z648⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7165,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2764,Z3666⟩,⟨⟨(R u116 Z1022 116),(R Z6384 u82 82),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u112 Z2058 112),Z7487,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2990,Z3881⟩,⟨⟨Z1381,(R Z6766 u68 68),Z1381,Z1381⟩,⟨(R u112 Z2279 112),(R (R Z7641 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3164,Z5133⟩⟩,⟨⟨⟨Z379,Z5537,Z379,Z379⟩,⟨(R u96 Z1604 96),(R Z7004 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2475 112),Z3452⟩,⟨⟨(R u74 Z716 74),(R Z6022 u68 68),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1918 u97 97),(R (R (R Z7333 u21 21) u85 85) u98 98),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2785,Z3719⟩,⟨⟨Z1165,(R (R Z6457 u21 21) u85 85),Z1165,Z1165⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z7510 u21 21) u82 82) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3026,Z4785⟩,⟨⟨Z1408,(R Z6809 u68 68),Z1408,Z1408⟩,⟨Z2327,(R (R Z7662 u21 21) u85 85),Z2327,Z2327⟩,Z3207,Z5178⟩⟩,⟨⟨⟨Z512,Z5707,Z512,Z512⟩,⟨(R u96 Z1646 96),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 (R u113 Z2549 113) 116),Z3536⟩,⟨⟨Z772,(R Z6090 u70 70),Z772,Z772⟩,⟨(R Z1971 u98 98),Z7375,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2840,Z3826⟩,⟨⟨(R u96 Z1232 96),Z6516,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,(R Z7565 u82 82),Z2205,Z2205⟩,Z3055,Z4957⟩,⟨⟨(R u96 Z1456 96),(R Z6834 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),(R Z7690 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z5261,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1479,(R (R Z6841 u68 68) u98 98),Z1479,Z1479⟩,⟨(R u48 Z2360 48),Z7705,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3317⟩,⟨⟨Z529,Z5738,Z529,Z529⟩,⟨(R u96 Z1652 96),Z7104,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u51 (R u49 Z2591 49) 51),Z3559⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6122 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z7408 u82 82),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R u113 Z2921 113),Z3831⟩,⟨⟨Z1254,Z6576,Z1254,Z1254⟩,⟨Z2218,(R (R Z7570 u21 21) u85 85),Z2218,Z2218⟩,(R u116 Z3080 116),Z5056⟩⟩,⟨⟨⟨Z262,Z5304,Z262,Z262⟩,⟨(R u32 Z1521 32),(R Z6921 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2405 48),Z7773,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3359⟩,⟨⟨(R Z588 u10 10),Z5849,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1772,(R Z7134 u98 98),Z1772,Z1772⟩,(R u113 Z2713 113),Z3635⟩,⟨⟨(R u51 Z956 51),(R (R Z6304 u21 21) u85 85),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u119 Z2019 119),(R Z7446 u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R (R Z2967 u50 50) u57 57),Z3870⟩,⟨⟨(R u74 Z1336 74),(R Z6735 u68 68),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2249 48),Z7610,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3141,Z5077⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5459,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1573 32),(R (R (R Z6980 u21 21) u70 70) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2456 48),Z3433⟩,⟨⟨(R Z667 u73 73),(R (R Z5974 u68 68) u82 82),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1844 u52 52),Z7304,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2773,Z3688⟩,⟨⟨Z1111,(R (R Z6402 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u112 Z2073 112),(R Z7493 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2995,Z4742⟩,⟨⟨Z1394,(R Z6777 u68 68),Z1394,Z1394⟩,⟨Z2302,(R (R (R Z7647 u21 21) u85 85) u98 98),Z2302,Z2302⟩,Z3179,Z5141⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z5603,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1627 32),(R Z7017 u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2480 112),Z3462⟩,⟨⟨Z737,(R Z6050 u70 70),Z737,Z737⟩,⟨Z1924,(R (R Z7340 u21 21) u85 85),Z1924,Z1924⟩,(R u119 Z2821 119),Z3759⟩,⟨⟨Z1191,(R (R Z6464 u21 21) u85 85),Z1191,Z1191⟩,⟨(R Z2162 u10 10),(R (R Z7530 u82 82) u98 98),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3035,Z4854⟩,⟨⟨(R u32 Z1420 32),(R (R (R Z6818 u21 21) u68 68) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2334,(R (R Z7670 u21 21) u85 85),Z2334,Z2334⟩,Z3234,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5265,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1499,(R Z6856 u68 68),Z1499,Z1499⟩,⟨(R u48 Z2364 48),Z7711,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨(R Z538 u9 9),Z5746,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1656 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u116 Z2669 116),Z3572⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6150,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1984,(R (R (R Z7424 u21 21) u85 85) u98 98),Z1984,Z1984⟩,(R u113 Z2930 113),Z3849⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6636,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2228,(R (R Z7576 u21 21) u85 85),Z2228,Z2228⟩,Z3108,Z5060⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5310,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1532 32),(R (R Z6958 u70 70) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),Z7794,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3380⟩,⟨⟨Z618,Z5865,Z618,Z618⟩,⟨Z1783,Z7142,Z1783,Z1783⟩,Z2734,Z3642⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6324,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2025,Z7458,Z2025,Z2025⟩,Z2973,Z3874⟩,⟨⟨(R u74 Z1343 74),(R Z6740 u68 68),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2259 48),Z7631,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3152,Z5097⟩⟩,⟨⟨⟨Z354,Z5474,Z354,Z354⟩,⟨(R u32 Z1578 32),(R Z6989 u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2462 48),Z3439⟩,⟨⟨Z679,(R (R (R Z5983 u21 21) u68 68) u85 85),Z679,Z679⟩,⟨Z1871,(R Z7312 u82 82),Z1871,Z1871⟩,Z2777,Z3703⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z6442,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7501 u21 21) u82 82) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2999,Z4763⟩,⟨⟨Z1400,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),Z1400,Z1400⟩,⟨Z2312,(R (R Z7652 u21 21) u85 85),Z2312,Z2312⟩,Z3184,Z5145⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z5651,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u32 Z1633 32),Z7055,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2484 112),Z3493⟩,⟨⟨Z746,(R (R Z6062 u70 70) u98 98),Z746,Z746⟩,⟨Z1936,Z7351,Z1936,Z1936⟩,(R u119 Z2828 119),Z3763⟩,⟨⟨(R u32 Z1209 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2169 74),(R Z7539 u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3044,Z4910⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,(R (R Z7680 u21 21) u85 85),Z2341,Z2341⟩,(R u119 Z3251 119),Z5211⟩⟩⟩,⟨⟨⟨⟨Z146,Z5280,Z146,Z146⟩,⟨Z1511,(R Z6883 u68 68),Z1511,Z1511⟩,⟨(R u112 Z2378 112),(R Z7741 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩,⟨⟨Z557,Z5788,Z557,Z557⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7116 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u116 Z2673 116),Z3615⟩,⟨⟨Z894,Z6166,Z894,Z894⟩,⟨(R Z2002 u55 55),(R (R Z7429 u21 21) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u113 Z2937 113),Z3860⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6684,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2232,Z7586,Z2232,Z2232⟩,(R (R Z3126 u53 53) u57 57),Z5065⟩⟩,⟨⟨⟨Z308,Z5417,Z308,Z308⟩,⟨(R u96 Z1546 96),(R Z6969 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),Z7801,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3393⟩,⟨⟨Z634,(R Z5879 u70 70),Z634,Z634⟩,⟨Z1796,Z7150,Z1796,Z1796⟩,Z2754,Z3658⟩,⟨⟨Z992,(R (R (R Z6356 u21 21) u82 82) u85 85),Z992,Z992⟩,⟨(R u48 Z2047 48),Z7480,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2985,Z3878⟩,⟨⟨Z1374,(R Z6746 u68 68),Z1374,Z1374⟩,⟨(R u112 Z2273 112),(R (R Z7636 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3157,Z5110⟩⟩,⟨⟨⟨Z372,Z5480,Z372,Z372⟩,⟨(R u96 Z1599 96),(R (R Z6994 u70 70) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2471 48),Z3447⟩,⟨⟨(R Z697 u10 10),(R Z6004 u68 68),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7324,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2782,Z3710⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z6453 u21 21) u85 85) u98 98),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z2121,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2121,Z2121⟩,Z3009,Z4775⟩,⟨⟨Z1404,(R (R Z6804 u68 68) u82 82),Z1404,Z1404⟩,⟨Z2317,(R (R Z7658 u21 21) u85 85),Z2317,Z2317⟩,Z3204,Z5160⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5692,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1642 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2508 113),Z3510⟩,⟨⟨Z765,(R Z6074 u70 70),Z765,Z765⟩,⟨Z1948,Z7365,Z1948,Z1948⟩,(R u119 (R Z2836 u115 115) 119),Z3816⟩,⟨⟨(R u32 Z1218 32),(R (R Z6490 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2191,(R Z7551 u82 82),Z2191,Z2191⟩,(R Z3050 u115 115),Z4932⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z6828 u21 21) u68 68) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R (R Z7687 u21 21) u85 85),Z2345,Z2345⟩,(R u48 (R u32 Z3274 32) 48),Z5230⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),Z5293,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1516 u85 85),(R Z6894 u70 70),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2390 112),(R Z7752 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3339⟩,⟨⟨(R Z563 u67 67),Z5814,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7123,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u116 (R Z2677 u115 115) 116),Z3619⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6282,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2010,Z7435,Z2010,Z2010⟩,Z2958,Z3864⟩,⟨⟨Z1307,(R (R (R (R Z6719 u21 21) u68 68) u70 70) u85 85),Z1307,Z1307⟩,⟨Z2240,Z7598,Z2240,Z2240⟩,Z3132,Z5069⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5454,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1556 96),(R (R (R Z6974 u21 21) u70 70) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),Z7848,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3399⟩,⟨⟨Z654,(R (R Z5954 u68 68) u70 70),Z654,Z654⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7170,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2768,Z3668⟩,⟨⟨(R u116 Z1024 116),(R Z6390 u82 82),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u112 Z2061 112),Z7488,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2991,Z3883⟩,⟨⟨Z1383,(R (R (R Z6767 u21 21) u68 68) u85 85),Z1383,Z1383⟩,⟨(R u112 Z2280 112),(R (R Z7642 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3166,Z5137⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5540,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u96 Z1605 96),(R Z7006 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2476 112),Z3454⟩,⟨⟨(R Z721 u70 70),(R Z6024 u68 68),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7334 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2786,Z3724⟩,⟨⟨(R Z1173 u55 55),(R (R Z6458 u21 21) u85 85),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3028,Z4794⟩,⟨⟨Z1409,(R Z6810 u68 68),Z1409,Z1409⟩,⟨Z2328,(R (R Z7664 u21 21) u85 85),Z2328,Z2328⟩,Z3208,Z5183⟩⟩,⟨⟨⟨Z517,Z5712,Z517,Z517⟩,⟨(R u96 Z1647 96),(R Z7086 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u116 (R u113 Z2550 113) 116),Z3540⟩,⟨⟨Z773,(R Z6092 u70 70),Z773,Z773⟩,⟨(R (R Z1972 u70 70) u98 98),Z7390,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R Z2864 u55 55),Z3827⟩,⟨⟨(R u96 Z1235 96),(R Z6542 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2207,(R Z7566 u82 82),Z2207,Z2207⟩,Z3056,Z5001⟩,⟨⟨(R u96 Z1457 96),(R Z6836 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),(R Z7692 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5253⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24585 ok24585)

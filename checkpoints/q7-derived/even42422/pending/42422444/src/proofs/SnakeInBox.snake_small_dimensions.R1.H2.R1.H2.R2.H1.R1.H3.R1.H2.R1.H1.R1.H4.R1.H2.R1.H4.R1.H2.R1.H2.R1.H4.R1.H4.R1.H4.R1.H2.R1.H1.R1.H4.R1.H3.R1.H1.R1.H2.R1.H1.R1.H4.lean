import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s16405 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 17248239642) (lf 1155209) (lf 1155209)) (lf 1396149973103861782) (lf 1712289) (lf 7822194192156302082076)) (node (node (lf 82209907429036952849055752) (lf 108860778528776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2105505) (lf 140203773255855) (lf 9372026940224896368670)) (node (node (lf 51129237069837) (lf 107763145932836) (lf 51129237069837) (lf 51129237069837)) (lf 8707854109071898132676) (lf 3408145) (lf 9372080995515052818484)) (node (lf 92919941079177) (lf 5973385289) (lf 3383707) (lf 1157502079175065608))) (node (node (node (lf 39584029343753) (lf 1318954) (lf 39584029343753) (lf 39584029343753)) (lf 1531963) (lf 66528037642281) (lf 7896044218846057807900)) (node (node (lf 117110136348821) (lf 108861046964236) (lf 117110136348821) (lf 117110136348821)) (lf 5772001351) (lf 16711852213) (lf 9150512894450206359592)) (node (node (lf 52231030431771) (lf 8707908129171172032550) (lf 52231030431771) (lf 52231030431771)) (lf 131405532684431) (lf 3408169) (lf 8043744288718243676218)) (node (lf 24741897609229) (lf 6107521051) (lf 8043492064049366286352) (lf 725160913262510092))) (node (node (node (lf 42333143965709) (lf 17248911468) (lf 42333143965709) (lf 42333143965709)) (lf 4094009373) (lf 68727060930637) (lf 6862945487022662680606)) (node (node (lf 117659959230615) (lf 84672327663636) (lf 117659959230615) (lf 117659959230615)) (lf 7969930299079227113608) (lf 13872528070709319761976) (lf 9371864818334892130348)) (node (node (lf 1319071) (lf 129755660517446) (lf 1319071) (lf 1319071)) (lf 14027432137) (lf 3457357) (lf 9298086864632337252424)) (node (lf 25841409253391) (lf 16980353243) (lf 6346382606463792283672) (lf 738678859104550926))) (node (node (node (lf 42882966880271) (lf 1157554860163170378) (lf 42882966880271) (lf 42882966880271)) (lf 499761) (lf 1135039063399416012) (lf 7896044219945569435678)) (node (node (lf 50031738724379) (lf 90170288537626) (lf 50031738724379) (lf 50031738724379)) (lf 1679437) (lf 1153060608667254972) (lf 9371864819434403758126)) (node (lf 3087335463) (lf 1810645) (lf 3441009) (lf 9372081009808703979598)) (node (lf 7583703087) (lf 17114587351) (lf 8855337958876459368472) (lf 88520618491924)))) (node (node (node (node (lf 1220749) (lf 141298250367012) (lf 1220749) (lf 1220749)) (lf 855785096552431766) (lf 16040927463) (lf 6862972507520915324956)) (node (node (lf 7674566190327676371080) (lf 130851011411976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 46184589230149) (lf 62129856946281) (lf 9150368779262130241576)) (node (node (lf 85837127663781805736230924) (lf 129753378816036) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1695823) (lf 3522833) (lf 9371873831031705026614)) (node (lf 128104447402121) (lf 5973286937) (lf 5829873768000938803216) (lf 725164211529007112))) (node (node (node (lf 11342585993) (lf 111061479538730) (lf 11342585993) (lf 11342585993)) (lf 104466222637210) (lf 128108608430249) (lf 9297996768450533867548)) (node (node (lf 47830836387863) (lf 130851279847436) (lf 47830836387863) (lf 47830836387863)) (lf 126458200178887) (lf 16644735156) (lf 9372062974519473537064)) (node (node (lf 86441664369572614550798350) (lf 15570108458) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8781650092566125297806) (lf 3506477) (lf 9298140900131284402234)) (node (lf 59926403915789) (lf 14967070875) (lf 9371720687753653223440) (lf 738678858970333196))) (node (node (node (lf 10537279629) (lf 1157536168062566468) (lf 10537279629) (lf 10537279629)) (lf 12685058221) (lf 68177238007884) (lf 6862972508620426952734)) (node (node (lf 84628054252200188107210772) (lf 107762072190996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8560262142083443753096) (lf 8523849787) (lf 9372080991117006307372)) (node (node (lf 1351717) (lf 130855440597066) (lf 1351717) (lf 1351717)) (lf 14027399313) (lf 3539285) (lf 9372026963314640552008)) (node (lf 61026049777679) (lf 14832803997) (lf 6198817661073102192664) (lf 10805690382))) (node (node (node (lf 113261375783055) (lf 76974940848136) (lf 113261375783055) (lf 113261375783055)) (lf 1564857) (lf 1957999) (lf 9297996769550045495326)) (node (node (lf 49481915793435) (lf 1071941381091835930) (lf 49481915793435) (lf 49481915793435)) (lf 59928551661581) (lf 1056893) (lf 9371873826633658515502)) (node (lf 127005338443943) (lf 1761367) (lf 3539313) (lf 9298239996915272777818)) (node (lf 7583703081) (lf 761945) (lf 9372080980121890029592) (lf 909815645347594260)))) (node (node (node (node (lf 1613973) (lf 91270269976614) (lf 1613973) (lf 1613973)) (lf 8120639541) (lf 1958119) (lf 6862999529118679597084)) (node (node (lf 29139004497941) (lf 8781289767206029213708) (lf 29139004497941) (lf 29139004497941)) (lf 117111747322053) (lf 111225898279994892218925104) (lf 9297996775047603634216)) (node (node (lf 8117414157133615939724) (lf 108862791794726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 61028197523471) (lf 3522841) (lf 9372080996614564446262)) (node (lf 8560118009301034123400) (lf 14564384921) (lf 7600761199080276983824) (lf 1157532865501102088))) (node (node (node (lf 13490266249) (lf 129753177489450) (lf 13490266249) (lf 13490266249)) (lf 12617998490) (lf 1080992019110232232) (lf 8043708243428550230044)) (node (node (lf 47282624069655) (lf 9529802766) (lf 47282624069655) (lf 47282624069655)) (lf 57729259986953) (lf 17114800311) (lf 7822230229749414133804)) (node (node (lf 8191210140627843104918) (lf 1071984262045827114) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7583965261) (lf 3408193) (lf 9298276008120105762874)) (node (lf 846773498580074636) (lf 6241869853) (lf 7822320286348798918672) (lf 882794047046451212))) (node (node (node (lf 13758734477) (lf 909835987185123398) (lf 13758734477) (lf 13758734477)) (lf 8523341855) (lf 132507057873069) (lf 8043591150937750011934)) (node (node (lf 6789122479188201341064) (lf 7453376399873705295892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 6040436811) (lf 1040475) (lf 9150422825756193669166)) (node (node (lf 3489988645) (lf 8560199086184591867974) (lf 3489988645) (lf 3489988645)) (lf 1786068) (lf 3375457) (lf 9371927886321861476428)) (node (lf 131403384938639) (lf 6376054815) (lf 6641602569237720039448) (lf 1044923633766301710))) (node (node (node (lf 26939175854093) (lf 84671522357256) (lf 26939175854093) (lf 26939175854093)) (lf 1548465) (lf 69826438094895) (lf 8043699237328807100446)) (node (node (lf 981886983952629915) (lf 127553684439066) (lf 981886983952629915) (lf 981886983952629915)) (lf 130306155323595) (lf 2105597) (lf 9372026949020989390894)) (node (lf 1384489) (lf 1827031) (lf 3449251) (lf 9372063014101892137072)) (node (lf 11879653521) (lf 1826977) (lf 7600770212876601507868) (lf 1157509776696098838)))) (node (node (node (node (lf 22541666230281) (lf 1157532867514368038) (lf 22541666230281) (lf 22541666230281)) (lf 12416639145) (lf 1892519) (lf 7379535384781250838556)) (node (node (lf 12147957909) (lf 91268860657676) (lf 12147957909) (lf 12147957909)) (lf 1630279) (lf 9445818464106941382832) (lf 9298059825442386935848)) (node (node (lf 34636696870935) (lf 130853024677926) (lf 34636696870935) (lf 34636696870935)) (lf 131405666967695) (lf 3473693) (lf 8043708259921224646714)) (node (lf 3087368235) (lf 16711884953) (lf 6346391609265000529936) (lf 1044923633363648520))) (node (node (node (lf 110512261243017) (lf 13288874054) (lf 110512261243017) (lf 110512261243017)) (lf 8389107771) (lf 15906726091) (lf 9298140883638609985564)) (node (node (lf 118209782161559) (lf 129751902421006) (lf 118209782161559) (lf 118209782161559)) (lf 128107132035269) (lf 136354878636214) (lf 9371783753541599313964)) (node (node (lf 270367) (lf 129755526299716) (lf 270367) (lf 270367)) (lf 7583965201) (lf 3522881) (lf 9298077857433082495048)) (node (lf 1062952877763625100) (lf 6241755165) (lf 9371864802941729341456) (lf 1157552656979132428))) (node (node (node (lf 25840603766799) (lf 1157554859894734918) (lf 25840603766799) (lf 25840603766799)) (lf 516157) (lf 139104396091597) (lf 7379535385880762466334)) (node (node (lf 7969822190145161560200) (lf 107762206408726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 119860593524939) (lf 8389501021) (lf 8855337970971087274030)) (node (lf 12148088997) (lf 1531274456747122708) (lf 3490145) (lf 9150666037728258162766)) (node (lf 1071961176731410574) (lf 14967070927) (lf 9371765728147973521432) (lf 738678859507204116))) (node (node (node (lf 44531361882121) (lf 91268592222216) (lf 44531361882121) (lf 44531361882121)) (lf 1515681) (lf 132507192058063) (lf 8855419026968287068190)) (node (node (lf 15944730714125) (lf 8781695098869074690074) (lf 15944730714125) (lf 15944730714125)) (lf 130306960629963) (lf 3449251) (lf 8043618184630142189620)) (node (lf 26940786647049) (lf 1761431) (lf 3391869) (lf 88520619204628)) (node (lf 11363464596172608667668) (lf 1777873) (lf 6862945485923151052828) (lf 1062938032812687382))))) (node (node (node (node (node (lf 1220745) (lf 882794047985975322) (lf 1220745) (lf 1220745)) (lf 12416639143) (lf 9445732885817342951584) (lf 9297933718055750565916)) (node (node (lf 79724190736521) (lf 111059801817096) (lf 79724190736521) (lf 79724190736521)) (lf 9445588753034933305504) (lf 9372026984762366017742) (lf 6862972514117985091624)) (node (node (lf 85837127537679366701088780) (lf 108862657576996) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8117504253868195217548) (lf 3440913) (lf 8043618185729653817398)) (node (lf 128104447402149) (lf 8120901717) (lf 5756068777307456864272) (lf 725157614459142152))) (node (node (node (lf 39585103085577) (lf 2105386) (lf 39585103085577) (lf 39585103085577)) (lf 4094124059) (lf 62129453998121) (lf 8043618171436002656284)) (node (node (lf 954862087519273109) (lf 111060070252556) (lf 954862087519273109) (lf 954862087519273109)) (lf 118211393167559) (lf 16913465556) (lf 9298140890235679752232)) (node (node (lf 34636696838159) (lf 13153894442) (lf 34636696838159) (lf 34636696838159)) (lf 131406606491791) (lf 3424553) (lf 9371909862027747311674)) (node (lf 59926403964965) (lf 14832853195) (lf 6420241635954756255760) (lf 1157506477490077708))) (node (node (node (lf 42334217707533) (lf 17248927854) (lf 42334217707533) (lf 42334217707533)) (lf 8389107757) (lf 68727060930605) (lf 8043537107742221467678)) (node (node (lf 117659959279767) (lf 90169885884436) (lf 117659959279767) (lf 117659959279767)) (lf 8560226109437932765320) (lf 2040041) (lf 8855364991469339918380)) (node (node (lf 1319069) (lf 130855172161606) (lf 1319069) (lf 1319069)) (lf 16174948557) (lf 3490125) (lf 9371873840927309676616)) (node (lf 61026049810471) (lf 14832853149) (lf 6862891440528599253016) (lf 1157516373229092878))) (node (node (node (lf 42884040736783) (lf 1157555959674814538) (lf 42884040736783) (lf 42884040736783)) (lf 1056825) (lf 1135039063399415980) (lf 8043618172535514284062)) (node (node (lf 50031738740763) (lf 91269800181786) (lf 50031738740763) (lf 50031738740763)) (lf 59928551710789) (lf 1153061708313116862) (lf 8855364992568851546158)) (node (lf 3624206375) (lf 1745093) (lf 3457393) (lf 9372026969911710318676)) (node (lf 3288702993) (lf 14966972575) (lf 9371864807339775852568) (lf 10805739540)))) (node (node (node (node (lf 1351821) (lf 11007172644) (lf 1351821) (lf 1351821)) (lf 3825655833) (lf 1908967) (lf 7379481341585722294300)) (node (node (lf 7674638256168252850316) (lf 7453376393276635529224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 5100863557) (lf 111225898279995991999184944) (lf 7379508369780556333096)) (node (node (lf 121506572230797) (lf 130852890460196) (lf 121506572230797) (lf 121506572230797)) (lf 61028197556295) (lf 3408153) (lf 9371900852629469298742)) (node (lf 128104447385737) (lf 8120901657) (lf 6420169578360718196752) (lf 738678858701897736))) (node (node (node (lf 13490069641) (lf 141300800765994) (lf 13490069641) (lf 13490069641)) (lf 12752224443) (lf 132506789159081) (lf 9371783744745506291740)) (node (node (lf 47832447000599) (lf 84671925010446) (lf 47832447000599) (lf 47832447000599)) (lf 1646665) (lf 138555109834932) (lf 9372080988917983051816)) (node (node (lf 86441664369572614550765582) (lf 15838576682) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8781650092566125265038) (lf 3424565) (lf 9371927876426256826426)) (node (lf 90673421238059478307651596) (lf 14698504347) (lf 7527055287578597376016) (lf 1157515273583230988))) (node (node (node (lf 13758505101) (lf 1157552660737228868) (lf 13758505101) (lf 13758505101)) (lf 16980091061) (lf 61579966644268) (lf 8043564129339985739806)) (node (node (lf 84628054252200188107210760) (lf 108861583835156) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1663051) (lf 1024091) (lf 7379508373079091216430)) (node (node (lf 29140078370853) (lf 129757942218856) (lf 29140078370853) (lf 29140078370853)) (lf 14698602709) (lf 3359063) (lf 9298276015816687157320)) (node (lf 61027123585039) (lf 8523604059) (lf 6862900447727854010392) (lf 882794047180668942))) (node (node (node (lf 113261375897743) (lf 78074452492296) (lf 113261375897743) (lf 113261375897743)) (lf 1564849) (lf 69826572574799) (lf 9371783745845017919518)) (node (node (lf 49481915809819) (lf 107762474844186) (lf 49481915809819) (lf 49481915809819)) (lf 100344237589254090412032012) (lf 1056889) (lf 9298140893534214635566)) (node (lf 126455515512999) (lf 1540282755513507862) (lf 3375481) (lf 9372026973210245202010)) (node (lf 7583703057) (lf 729169) (lf 6346391615862070296604) (lf 1044923634168954900)))) (node (node (node (node (lf 1613989) (lf 141298384584742) (lf 1613989) (lf 1613989)) (lf 3825541145) (lf 16040911047) (lf 6863008536317934354460)) (node (node (lf 46731190542357) (lf 82472767504396) (lf 46731190542357) (lf 46731190542357)) (lf 14295834821) (lf 132507192107241) (lf 9371783751342576058408)) (node (node (lf 8117414157133615890572) (lf 111061815083046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 61029271330831) (lf 3375389) (lf 8043681238323460374586)) (node (lf 8560118009301034107016) (lf 14564368585) (lf 8043483056850111528976) (lf 891801246032773128))) (node (node (node (lf 92919001391241) (lf 141303082745898) (lf 92919001391241) (lf 92919001391241)) (lf 12752216218) (lf 1117020816129196200) (lf 8043744272225569259548)) (node (node (lf 47282624118807) (lf 107761669537806) (lf 47282624118807) (lf 47282624118807)) (lf 57729259970569) (lf 17114521783) (lf 9371765739143089799212)) (node (node (lf 8191210140627843104910) (lf 108864805060676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448785) (lf 3440961) (lf 9372062984415078187066)) (node (lf 1062952877965025444) (lf 8389369941) (lf 7896107262643771342864) (lf 1157532865769537548))) (node (node (node (lf 112711552966797) (lf 1157536168196784198) (lf 112711552966797) (lf 112711552966797)) (lf 12819292335) (lf 139104127639757) (lf 6863008537417445982238)) (node (node (lf 7969714099905612644488) (lf 8560199058696801173524) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 120410416455883) (lf 1040443) (lf 9297996778346138517550)) (node (lf 3490021413) (lf 1786070) (lf 3408225) (lf 9372026965513663807564)) (node (lf 855780697969049742) (lf 6375989279) (lf 7822194189957278826520) (lf 1157552657113350158))) (node (node (node (lf 44531361898509) (lf 738665108498317320) (lf 44531361898509) (lf 44531361898509)) (lf 1548449) (lf 61580100878382) (lf 8043708244528061857822)) (node (node (lf 119859250954395) (lf 129752707727386) (lf 119859250954395) (lf 119859250954395)) (lf 114912724082829) (lf 2105593) (lf 9372062977818008420398)) (node (lf 22542605918217) (lf 14967038103) (lf 3473785) (lf 9372081028500401651824)) (node (lf 16174686377) (lf 1810641) (lf 9150296715071022415900) (lf 738678859641421846)))) (node (node (node (node (lf 40133852274697) (lf 1157533967026012198) (lf 40133852274697) (lf 40133852274697)) (lf 12416639129) (lf 15503777959) (lf 7527109337371195686940)) (node (node (lf 14295441557) (lf 7231871351402665394188) (lf 14295441557) (lf 14295441557)) (lf 47834058006599) (lf 9445818463007429755056) (lf 9371846801737359360040)) (node (node (lf 52228882915351) (lf 7305793449980110340134) (lf 52228882915351) (lf 52228882915351)) (lf 113813078204559) (lf 3490077) (lf 8855364999165921312826)) (node (lf 3892674603) (lf 1794139) (lf 6862900443329807499280) (lf 1157552656710696968))) (node (node (node (lf 900812294652559497) (lf 17248600134) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094074925) (lf 16040943819) (lf 9371927859933582409756)) (node (node (lf 100066162573463) (lf 130851414065166) (lf 100066162573463) (lf 100066162573463)) (lf 128106595131529) (lf 139653413519542) (lf 7527172396562072010796)) (node (node (lf 270365) (lf 130855037943876) (lf 270365) (lf 270365)) (lf 14027448525) (lf 3547567) (lf 9371864833728054919240)) (node (lf 8707709976289488437388) (lf 8389369885) (lf 9372026932528314974224) (lf 1157554856002420748))) (node (node (node (lf 43432789811215) (lf 1157555959406379078) (lf 43432789811215) (lf 43432789811215)) (lf 516153) (lf 139104396091565) (lf 7527109338470707314718)) (node (node (lf 1269787) (lf 108861718052886) (lf 1269787) (lf 1269787)) (lf 128656686547147) (lf 8389500989) (lf 9150485876150976970798)) (node (lf 12148121765) (lf 12544200349672429617172) (lf 3514795) (lf 9298239990318203011150)) (node (lf 8781505959783715618958) (lf 17114587355) (lf 7379535382582227583000) (lf 1157515274120101908))) (node (node (node (lf 44533509398537) (lf 9127149576) (lf 44533509398537) (lf 44533509398537)) (lf 2105529) (lf 132507192058031) (lf 9150566932148176764958)) (node (node (lf 33537051025429) (lf 91270471270436) (lf 33537051025429) (lf 33537051025429)) (lf 121509793849485) (lf 3482023) (lf 9371864822732938641460)) (node (lf 57727112224777) (lf 14430036119) (lf 3416479) (lf 88521021857818)) (node (lf 12148056213) (lf 2105561) (lf 7379454319987958022172) (lf 1157554856673509398))))) (node (node (node (node (node (lf 1351817) (lf 1044923634571608090) (lf 1351817) (lf 1351817)) (lf 12819292327) (lf 1925351) (lf 9371720694350722990108)) (node (node (lf 114908697059469) (lf 127552476479496) (lf 114908697059469) (lf 114908697059469)) (lf 1613893) (lf 9372026984762366017710) (lf 7379481348182792060968)) (node (node (lf 85837127663781805736280084) (lf 111061680865316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8707854109071898132620) (lf 3457297) (lf 9371846809433940754486)) (node (lf 128104984289447) (lf 5973385241) (lf 5829855753602429288464) (lf 725160912994074632))) (node (node (node (lf 39585103151113) (lf 141300398063658) (lf 39585103151113) (lf 39585103151113)) (lf 4228341787) (lf 66527500509225) (lf 8855274910680699322396)) (node (node (lf 1237015) (lf 127552744914956) (lf 1237015) (lf 1237015)) (lf 126457663258823) (lf 16913465524) (lf 9371927866530652176424)) (node (node (lf 52228882882575) (lf 13288128554) (lf 52228882882575) (lf 52228882882575)) (lf 8781650092566125297862) (lf 3457321) (lf 8855419042361449857082)) (node (lf 59926403964941) (lf 14832853147) (lf 6862963493724590800912) (lf 1157507577001721868))) (node (node (node (lf 42334217805837) (lf 1157533969039278148) (lf 42334217805837) (lf 42334217805837)) (lf 8389107741) (lf 62129722466349) (lf 6862963501421172195358)) (node (node (lf 13745439023113) (lf 91269397528596) (lf 13745439023113) (lf 13745439023113)) (lf 8560262138234951729288) (lf 1040509) (lf 9371873825534146887724)) (node (node (lf 1319065) (lf 127556905664586) (lf 1319065) (lf 1319065)) (lf 14027432081) (lf 3391829) (lf 9371900862525073948744)) (node (lf 61027123585067) (lf 14832804045) (lf 7379400274593406222360) (lf 88520215838734))) (node (node (node (lf 95668115996815) (lf 1157554862176436328) (lf 95668115996815) (lf 95668115996815)) (lf 96718788214909369626001440) (lf 1080994218401956012) (lf 8855274911780210950174)) (node (node (lf 31887850700827) (lf 10335109146) (lf 31887850700827) (lf 31887850700827)) (lf 42336231399437) (lf 2105473) (lf 9150512897748741242926)) (node (lf 3624255527) (lf 1745045) (lf 3482023) (lf 9372026971011221946454)) (node (lf 7583703085) (lf 778333) (lf 9371873814539030609944) (lf 882794047583322132)))) (node (node (node (node (lf 1613965) (lf 1157552658589745188) (lf 1613965) (lf 1613965)) (lf 8120639543) (lf 15638257863) (lf 7527055294175667142684)) (node (node (lf 7674638256168252833928) (lf 8560199052099731406856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 5637734469) (lf 111225898279995991998988336) (lf 9371765736944066543656)) (node (node (lf 8117288054694580748428) (lf 8781541981979301953572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 43435743043599) (lf 3424537) (lf 9372026953419035902006)) (node (lf 6789194545579406164104) (lf 14564384981) (lf 6862891436130552741904) (lf 88519813185544))) (node (node (node (lf 11342651529) (lf 127554154201130) (lf 11342651529) (lf 11342651529)) (lf 104466222637210) (lf 1117024664621465800) (lf 8043699236229295472668)) (node (node (lf 47832447049751) (lf 90169483231246) (lf 47832447049751) (lf 47832447049751)) (lf 57729259987013) (lf 17114800359) (lf 6862972516317008347180)) (node (node (lf 87421577519247) (lf 15972810794) (lf 87421577519247) (lf 87421577519247)) (lf 7583965263) (lf 3359031) (lf 9298239979323086733370)) (node (lf 90673421238059478307602444) (lf 999920078253801626) (lf 9371765723749927010320) (lf 141296639754252))) (node (node (node (lf 95118293082253) (lf 1157554859760517188) (lf 95118293082253) (lf 95118293082253)) (lf 4228341791) (lf 68177036410924) (lf 6862999530218191224862)) (node (node (lf 84628054252200188107194376) (lf 111060607123476) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5235114059) (lf 1024059) (lf 8043618181331607306286)) (node (node (lf 28590255439909) (lf 130857453863016) (lf 28590255439909) (lf 28590255439909)) (lf 14631485652) (lf 3424599) (lf 9372062992111659581512)) (node (lf 97318524477583) (lf 6376087583) (lf 7379409281792660979736) (lf 1157532865903755278))) (node (node (node (lf 1187857) (lf 82472499068936) (lf 1187857) (lf 1187857)) (lf 1564833) (lf 69826572574767) (lf 8043681222930297585694)) (node (node (lf 102265185861787) (lf 108861986488346) (lf 102265185861787) (lf 102265185861787)) (lf 100344827939109294114897932) (lf 1056881) (lf 9150666020136072118318)) (node (lf 126456052383911) (lf 1777879) (lf 3408249) (lf 9298276025712291807322)) (node (lf 16174686383) (lf 106390194915959185433296928) (lf 6862900449926877265948) (lf 1157552657516003348)))) (node (node (node (node (lf 882795696851353736) (lf 17248337958) (lf 882795696851353736) (lf 882795696851353736)) (lf 8120639529) (lf 16040911015) (lf 8043600157037493141532)) (node (node (lf 46732801155093) (lf 84671790792716) (lf 46732801155093) (lf 46732801155093)) (lf 14295867589) (lf 9445818464107210014896) (lf 7527172394363048755240)) (node (node (lf 1302559) (lf 127554489745446) (lf 1302559) (lf 1302559)) (lf 131405666967755) (lf 3391773) (lf 8043699252721969889338)) (node (lf 32438747504683) (lf 16711885013) (lf 9371648630159615164432) (lf 1157533965012746248))) (node (node (node (lf 110511187435657) (lf 141303216980010) (lf 110511187435657) (lf 110511187435657)) (lf 4094124077) (lf 1117024664621220008) (lf 8855419025868775440412)) (node (node (lf 100615985504407) (lf 108861181181966) (lf 100615985504407) (lf 100615985504407)) (lf 99135754527527676485861384) (lf 139654621610198) (lf 7379535393577343860780)) (node (node (lf 8191210140627843072142) (lf 111063828348996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7583965257) (lf 3473729) (lf 9372080998813587701818)) (node (lf 1062946280693858444) (lf 6241820701) (lf 8043681215233716191248) (lf 1157533965281181708))) (node (node (node (lf 918828892453732493) (lf 1044943976006484038) (lf 918828892453732493) (lf 918828892453732493)) (lf 17114325175) (lf 139104127639725) (lf 8043600158137004769310)) (node (node (lf 7969822190145161576596) (lf 84672461881366) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 129207314784459) (lf 8523571259) (lf 9371783754641110941742)) (node (lf 99517413531813) (lf 1744981) (lf 3440993) (lf 9372062994310682837068)) (node (lf 1071961176731410598) (lf 8523603999) (lf 9371720692151699734552) (lf 725162013311025172))) (node (node (node (lf 26939175854089) (lf 90169080578056) (lf 26939175854089) (lf 26939175854089)) (lf 2105533) (lf 69276682272814) (lf 8043735266125826129950)) (node (node (lf 119859250970779) (lf 130852219371546) (lf 119859250970779) (lf 119859250970779)) (lf 121509793849541) (lf 2105585) (lf 9372080992216517935150)) (node (lf 57727112241189) (lf 1761479) (lf 3506553) (lf 9372081032898448162936)) (node (lf 1482805) (lf 2105565) (lf 9297870667660967264284) (lf 10805755926)))) (node (node (node (node (lf 40134926016521) (lf 1157552658723962918) (lf 40134926016521) (lf 40134926016521)) (lf 12416524441) (lf 1908841) (lf 7600896313666168111132)) (node (node (lf 117110136316053) (lf 9395585036) (lf 117110136316053) (lf 117110136316053)) (lf 5235081287) (lf 16980582613) (lf 9371864816135868874792)) (node (node (lf 34636696870927) (lf 8707745999584586399782) (lf 34636696870927) (lf 34636696870927)) (lf 122609439694991) (lf 3359007) (lf 9371873833230728282170)) (node (lf 3892690987) (lf 6241869851) (lf 7379409277394614468624) (lf 1157554855733985288))) (node (node (node (lf 1155085) (lf 17248632906) (lf 1155085) (lf 1155085)) (lf 4094074909) (lf 130857723322570) (lf 9372026939125384740892)) (node (node (lf 117658348617879) (lf 8781532962685419290638) (lf 117658348617879) (lf 117658348617879)) (lf 128107132035209) (lf 1693423836756377656) (lf 9298059827641410191404)) (node (node (lf 270361) (lf 111063962566726) (lf 270361) (lf 270361)) (lf 14027448521) (lf 3490121) (lf 8855365006862502707272)) (node (lf 1433647) (lf 14832853205) (lf 9372080975723843518480) (lf 725160913396727822))) (node (node (node (lf 43433863553039) (lf 1044946175029739594) (lf 43433863553039) (lf 43433863553039)) (lf 516145) (lf 132507057627309) (lf 7600896314765679738910)) (node (node (lf 32437673631771) (lf 111060741341206) (lf 32437673631771) (lf 32437673631771)) (lf 128657491853515) (lf 14020102025498287898684) (lf 9371846805035894243374)) (node (lf 98967590600869) (lf 1777877) (lf 3539297) (lf 9298276019115222040654)) (node (lf 1071961176664227982) (lf 14967070879) (lf 8043618169236979400728) (lf 747686058761961492))) (node (node (node (lf 82209907429036952849072140) (lf 1044909887320309768) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1450145) (lf 140203907735759) (lf 9298140884738121613342)) (node (node (lf 51129237069845) (lf 11006197796) (lf 51129237069845) (lf 51129237069845)) (lf 130305886871693) (lf 3514795) (lf 9371873829932193398836)) (node (lf 89464347826477860678565896) (lf 8120901719) (lf 3506557) (lf 141302814277665)) (node (lf 846777897163456660) (lf 1777825) (lf 6641602571436743295004) (lf 738678859909857306))))) (node (node (node (node (node (lf 1613961) (lf 1157552657918656538) (lf 1613961) (lf 1613961)) (lf 12282290327) (lf 1917158) (lf 6715398554930970476572)) (node (node (lf 114908697059465) (lf 129751499767816) (lf 114908697059465) (lf 114908697059465)) (lf 46184589230149) (lf 1974385) (lf 8855220874082240544808)) (node (node (lf 85837127663781805736280076) (lf 127554355527716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8707854109071898083468) (lf 3490065) (lf 9371864823832450269238)) (node (lf 128105521160359) (lf 8120901705) (lf 7379382255796850196496) (lf 1157506477221642248))) (node (node (node (lf 10268844169) (lf 141300532297770) (lf 10268844169) (lf 10268844169)) (lf 3959775259) (lf 61579698176040) (lf 9150422815860589019164)) (node (node (lf 30238650343447) (lf 129751768203276) (lf 30238650343447) (lf 30238650343447)) (lf 126458200129735) (lf 138555109834932) (lf 9372026945722454507560)) (node (node (lf 86440483642843358226989070) (lf 13556596778) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 8191291231262545068174) (lf 3391789) (lf 9150566947541339553850)) (node (lf 26941055082509) (lf 14967070923) (lf 7600833256674315042832) (lf 725164211797442572))) (node (node (node (lf 41784394776589) (lf 909834887673495620) (lf 41784394776589) (lf 41784394776589)) (lf 12685107357) (lf 68726792233005) (lf 8043555122140730982430)) (node (node (lf 31337759301641) (lf 9932455956) (lf 31337759301641) (lf 31337759301641)) (lf 8560262142083443769480) (lf 8523849819) (lf 9372026947921477763116)) (node (node (lf 1319057) (lf 129755928952906) (lf 1319057) (lf 1319057)) (lf 16174948553) (lf 3424597) (lf 9298239987019668127816)) (node (lf 61026049810447) (lf 16980353237) (lf 8043483061248158040088) (lf 141296773971982))) (node (node (node (lf 113260302041231) (lf 1157555961688080488) (lf 113260302041231) (lf 113260302041231)) (lf 1564861) (lf 1135039063399170220) (lf 9150422816960100646942)) (node (node (lf 49480036745243) (lf 1044919782924959770) (lf 49480036745243) (lf 49480036745243)) (lf 59928551710733) (lf 1056895) (lf 9298086850338686091310)) (node (lf 100617059377319) (lf 14295802005) (lf 3506545) (lf 9372081014206750490710)) (node (lf 3288670225) (lf 778329) (lf 9372026936926361485336) (lf 1157532866306408468)))) (node (node (node (node (lf 1351829) (lf 1157554857613033508) (lf 1351829) (lf 1351829)) (lf 3825639449) (lf 15638257831) (lf 7600842270470639566876)) (node (node (lf 1220629) (lf 78074720927756) (lf 1220629) (lf 1220629)) (lf 5637767237) (lf 111225898279995991730552880) (lf 8043618178033072422952)) (node (node (lf 8117414157133615939732) (lf 107763280150566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 61028197556239) (lf 3490073) (lf 9372062982216054931510)) (node (lf 8560118009301034123428) (lf 14564384969) (lf 7379400270195359711248) (lf 882794046778015752))) (node (node (node (lf 13490135177) (lf 141302814277674) (lf 13490135177) (lf 13490135177)) (lf 104466222637210) (lf 1117024664621465768) (lf 9371864809538799108124)) (node (node (lf 47281013456919) (lf 91268994875406) (lf 47281013456919) (lf 47281013456919)) (lf 40136939708425) (lf 17114800343) (lf 7527055302971760164908)) (node (node (lf 122606218043535) (lf 1044946171204288554) (lf 122606218043535) (lf 122606218043535)) (lf 5436465169) (lf 3375425) (lf 9372026955618059157562)) (node (lf 130303739076749) (lf 6241869909) (lf 8043618164838932889616) (lf 10805673996))) (node (node (node (lf 112711552868493) (lf 1157555959272161348) (lf 112711552868493) (lf 112711552868493)) (lf 4228309023) (lf 132507057873101) (lf 7379508364282998194206)) (node (node (lf 84122774184073) (lf 129752305074196) (lf 84122774184073) (lf 84122774184073)) (lf 6040420427) (lf 8389353531) (lf 8855274920576303972398)) (node (node (lf 2953117733) (lf 130857722298476) (lf 2953117733) (lf 2953117733)) (lf 1753300) (lf 3539287) (lf 9372081006510169096264)) (node (lf 105015105872015) (lf 8523604055) (lf 8043492068447412797464) (lf 1157533965415399438))) (node (node (node (lf 9346855575561) (lf 693629112224530440) (lf 9346855575561) (lf 9346855575561)) (lf 2105535) (lf 62129856700463) (lf 7600977379558972555294)) (node (node (lf 119857371906203) (lf 111061009776666) (lf 119857371906203) (lf 119857371906203)) (lf 114912724082885) (lf 2105599) (lf 9298239972726016966702)) (node (lf 126456052433063) (lf 14564384919) (lf 3424633) (lf 9372063002007264231514)) (node (lf 11879686313) (lf 2105567) (lf 7379409283991684235292) (lf 1157554856539291668)))) (node (node (node (node (lf 1122313) (lf 882796797234806822) (lf 1122313) (lf 1122313)) (lf 8120639513) (lf 1892551) (lf 9371765730346996776988)) (node (node (lf 46732801187861) (lf 90169349013516) (lf 46732801187861) (lf 46732801187861)) (lf 116561924391109) (lf 9445818464107209818288) (lf 7600959370658021179432)) (node (node (lf 17044242358287) (lf 129753513033766) (lf 17044242358287) (lf 17044242358287)) (lf 114912858300559) (lf 3440925) (lf 9371864826031473524794)) (node (lf 31888924573739) (lf 14564368537) (lf 6198817656675055681552) (lf 909815644542287880))) (node (node (node (lf 110512261177481) (lf 13154656324) (lf 110512261177481) (lf 110512261177481)) (lf 4094124061) (lf 16040960235) (lf 9150566931048665137180)) (node (node (lf 118208171548823) (lf 111060204470286) (lf 118208171548823) (lf 118208171548823)) (lf 128106595147913) (lf 139654621610166) (lf 8043618180232095678508)) (node (node (lf 1318945) (lf 127556503011396) (lf 1318945) (lf 1318945)) (lf 5436416017) (lf 3506497) (lf 8855355999663247949896)) (node (lf 1062952877965025420) (lf 8389369933) (lf 7600977371862391160848) (lf 1044923633632083980))) (node (node (node (lf 1171471) (lf 1157552660871446598) (lf 1171471) (lf 1171471)) (lf 12819226783) (lf 130307900154029) (lf 9371765731446508404766)) (node (node (lf 7969822190145161576584) (lf 10066673686) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 129207314800843) (lf 2072701) (lf 7600959373956556062766)) (node (lf 11611218085) (lf 51132995510293) (lf 3473761) (lf 9372081008709192351820)) (node (lf 1071953480082833550) (lf 14967070935) (lf 7379508360984463310872) (lf 725164212334313492))) (node (node (node (lf 44531361898505) (lf 747672307753074696) (lf 44531361898505) (lf 44531361898505)) (lf 1515697) (lf 140203907735787) (lf 8043744273325080887326)) (node (node (lf 1286173) (lf 8560181047596826542106) (lf 1286173) (lf 1286173)) (lf 130305886871749) (lf 3416479) (lf 9371765743541136310324)) (node (lf 57727112241161) (lf 14430036119) (lf 3539321) (lf 88520082333708)) (node (lf 31339638464533) (lf 1810593) (lf 9371657643955939688476) (lf 882794047717539862)))) (node (node (node (node (lf 40134926082057) (lf 1157554857747251238) (lf 40134926082057) (lf 40134926082057)) (lf 16711622809) (lf 66528037642313) (lf 7822257242551085383708)) (node (node (lf 14295474325) (lf 107761535320076) (lf 14295474325) (lf 14295474325)) (lf 5771952199) (lf 16980582581) (lf 8855364989270316662824)) (node (node (lf 52228882915343) (lf 8707755006783841157158) (lf 52228882915343) (lf 52228882915343)) (lf 131405532717199) (lf 3408159) (lf 8043735281518988918842)) (node (lf 1417261) (lf 6376087579) (lf 7526983229984559317008) (lf 725157614727577612))) (node (node (node (lf 24740957921293) (lf 17248878696) (lf 24740957921293) (lf 24740957921293)) (lf 8389107765) (lf 1941613) (lf 9372080982320913285148)) (node (node (lf 963870386419859607) (lf 8781713106670514438158) (lf 963870386419859607) (lf 963870386419859607)) (lf 8560262142083443769540) (lf 13872528070709319761976) (lf 9371846803936382615596)) (node (node (lf 270353) (lf 127556637229126) (lf 270353) (lf 270353)) (lf 16174948559) (lf 3391821) (lf 9150512912042392404040)) (node (lf 61026184060971) (lf 14832853197) (lf 5829873772398985314328) (lf 725164211931660302))) (node (node (node (lf 43433863667727) (lf 1157552661139882058) (lf 43433863667727) (lf 43433863667727)) (lf 499769) (lf 139104127393965) (lf 7822257243650597011486)) (node (node (lf 50029859676187) (lf 129752439291926) (lf 50029859676187) (lf 50029859676187)) (lf 128657491869899) (lf 16980484317) (lf 8855355985369596788782)) (node (lf 1368103) (lf 14832804037) (lf 3408241) (lf 9372062995410194464846)) (node (lf 3288719377) (lf 14967038159) (lf 9371783742546483036184) (lf 1157516373631746068))) (node (node (node (lf 82209907429036952849072136) (lf 107761266884616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 2105521) (lf 140203907735727) (lf 9371927861033094037534)) (node (node (lf 33537051025421) (lf 1044925280483098660) (lf 33537051025421) (lf 33537051025421)) (lf 130305886822541) (lf 3547567) (lf 9372026952319524274228)) (node (lf 97318121824421) (lf 5973401625) (lf 3539325) (lf 725156514947497992)) (node (lf 1499191) (lf 2105553) (lf 6862963500321660567580) (lf 10805788698))))))
set_option maxRecDepth 524288 in
private def p16405 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13bc13f827b04ea07bc0aa8017037601342ec809d03f9013601e84ef09ea1c34279870f00621c1420f8387066a139410b84c10ade13e4027813d0a06185c02685ad03d60202027c03d09de13d438684f30e1e00c4382841f070e13c438884e51332043c22085ad009e1c1a028c4ef09ea1c34279870f00621c1420f8387050e13c438883ff07ea219422184410d661c1c0288307007a013c02985ad0c2e043c10a82110d1a1bdc0aa814c80a313bc27a870d09e21c4414384f30e1e00c4382841f10ca110438384430d661c241c3827b04ea0d9c028803d009e014c2d68617021e129410a87b30d19014627784f50e1a13cc38780310e0a107c2788711050e219422186b304fe09d40db403189e613c4251829309de01443838031002e0ffc140827f0132023419685ac81330024018801707f60ffc16084ef09ea1c34278871100a21c1c2208287050209ec3f780d90bb203143fd837701810146018801709ea13cc1ff83fb00a21c24148896b05910146384828700a20b84155835505220a244264051850e13bc27a870d09e21c441ff83f508861acc04c8051060d043e27884ef0e2209141dd84f50e1a0ce40f5813f09e61c3c2728281098215b42b784f709f214542818555020e01f41f680db023e015c4c68656813313bc27a870d09e21c4422186b3013200c400b84f30e1e13941fd83f5050209ec13a828505221c2c1c183b3021e1074260856d09ee15141ad808f01b21764049899a821f13c42778711052213cc27a870d0062005c22186b304fe09ec15b819280630a1c27784f30e1e13d438684f10e220ffc1fd827f04f6043c20e84210d1a00c43ce82c90326110c22086b30e0e055414884aa865b13bc27a870d09e21c44220828704fe09d43dd8043036e1aca018c4ef09ea1c34279870f021e1084018868c856f0554255410f850e13bc279870f09ea1c34278871107fe0fd415b844308821acc38380990e122684183803d009e014c2d68617027e07ac1dd8245065a140427b8515020e0424087838b0bb225dc4d1409989de13cc38783fb050209ec10b82110662176437b809901b11c26279848b89e2128a196c03d009e16b409f899e856f13bc279870f050e1e741988865056e2164155832d06fa0a7a198c215042e1a3401c85d8865b0a1c3ce8865056e0aec27784f50e1a2694196856109f215bc279870f09ca1302196c28709de13d438684e507fe0fd41f7849109160cc4196833908d21c1c38485ad060e020c19549a583d207ac34680370b59268e1fd828104f6026c06c49a1850e13bc27a870d09e21c44148870708821e7415d8864821f036c14384ef09e61c3c27a870d09e21c4427283ff07ea0a0413a808f021e185c260899901f215bc221844109f21acc3838503060e013c2d681eb133f0ce4040499d83d60ce4248423f847e13724cdc61700a6044a4ccc2450776130426e856d101b15ec2bc4287850e05244b34287850e023c27784f50e1a203434681e909e61c3c10a899b087e13941fd828104f6266426083eb071612442ec856101b213e400b852302f925ae4b5842e850f139427884ef0e2213cc387899b101a1a3410a899d050d266627784f50e1a07a4279870f042a13c44cc846108c6266c21f84e507fe0a0413f856f0ae613e427d85610a4a12440be8339002e16b4027808c933b0e0c1d984c106b2150c2b64287901a13d4278899908c2266c277870b050e0d943f6428789de1c2c27982e109ea10d41558291050d1f9e0fa84a4850f0a1c4b287e6901b13d4278899908c6067c4cd84f302e2129420381f502aa102c0a6c14d1019266e4cc84ef09e61c3c27a870d09e20ffc1fd841d0842107c346870508c61184251899b05220afa288c4ff0a21266e27984f104fe09ec20384a5083605540c7499989e610144cbc4ef096d26560fd84a493270d9c25148338522128a407c8330f760684407499189ea13c421b8460931f04b4077460387fe0fec0068001059108e6062802483df07bc0aa818c846b263c11c82350c05263e2ff82430c511f6e1a087da931b09bc1f781328fb70a4416047b382aa07f23d8c7b10f660a0a214c429080d126e27a849a8fb31f6c3ec8282931714c41324989891211ca1c8c391072e0d3a4c3c1550325261627f855c8ab313e42b745278af6149a2a1c57b0a8914a627e855907d906b61db8447035a0bb4294855b0a85260e27b856d09791eae20c84068f531eac3d48282849307bc1248155036126060a280d707f60a0a4bfc40f080d03460a280d08fbf0c3414e47dd8fba1f7c14145c9828205142e448139046208414148119022204c141497d882a25224bdc36306a1035e0a280d68827104c20349798822101a3e3c57b0a291d8613285630aca14d22a5c5810a951bd60e081608de313d427884ef0ec211b43ad41c9838607243e346e189ea13c427786f50de21104370497787fe0fd40038001060d25d627a84f3085a25ce155829c81d303e40744971838606624b7c2ad053925b627984ef04f609bc25a84b706f208224b5c4f509e60ffc1fd840d058210d24b4c3630945259e27984f104f609d425281fd12cb13cc27883650945258e041806892c30c2c168495f89e613bc1ba84b492bb13cc27884a492b709d4137822892b30ddc1a94957838606724aac82f0386219a4a9c419096d) (q (ReplayFast.packedGroup 6 0x1c2039c4ef09ea0ffc13f82810d3602342dd84f10ee609141dd813b07f609ec0848781011e006c038c0d90bcd00ce27784f507fe09fc140869b011a16ec01884f70a7e14542788773048a0eec09d83f507de00cc142829100a60104199810705d6036c16583ad0bb100ce14384ef09ea0ffc13f82810d3602342dd803109ee15e428a84f10ee609141dd84f309ca0fec1fa82c1081a10bc019803f00821b1c1448155060e1bfc21f823e806704ec1fd828104f61e94084808f01b20ddc1bd80c0806313c427784f50ee6091409d869b09e61dc427283ff07f60a0413f850b0ada01c437f80310bce0e2c10b80cb0192005c049808d0ec616ec00c801b0d4e1d24019814902aa1b1c01f80730c2e0b22039c1e3050a0a440298333035900ce272827f04f6185c0c9403189de13d403886ff09e613c41fd828104f600c406a809d094500c62b6869b09de13cc27a877109ca0ffc140827f00ea1d941be80310b76023437080330d4e085425f403189de13cc27a877100ea1d941be85530a3e13c43b983bb02761a6c27280b904b6085410686a7006202dc05a80cf0d020f441f6812b00ee01cc3c040b989de13d403a87650ada13bc27984f50ee20df437b40b7850209ec1fd802d01b101d627784f500e21bfc2b6853109e21dcc122813b0d3613cc3b884e507fe0a0413f80b701721a04018820d049e099403a80cf013a02343b185bb0706079c0f184c10d4e1b1c20e852080eb13bc27a80710dfe147c09d869b09e61dc41ff83fb050209fc13d80d900ea09242dd803301161b8421a80570fda1ee407c812684931a6c27a84ef03ce078c35382490d8d01d627a84ef006a00e42dd81e70d4d01c6298851f0a1613c427784f50ee6091409d869b09e61dc427283ff050209fc10886c10bce1bec1f3837d070e1d943a48705016e02e43408031049e09940958057011616ec03880748e0b0fec140827b01af259406a407189ea13bc1fd827b04ba079c03886a7025600e434080b701ad01d627784f509e61dc437d83870e920df43b283e70a161b042f382110a62147c2788773048a04ec34d84e50f4a02dc05c86810062093c132812b03ce01d435380390f011bee27784f509e61dc4108856d0def139425e46e1806600d425546c1842204ec1c5809101911ace27989968d3b13cc27889688a1b15c4286469b84f609d400580090d1b07f44ae45338a66099232bc40d085d18be205842c83cb07940404617883a12fa2f1c13d019a020428685710a0517661d0876a8b730eb43b5458184521cba296c5810a5916b621f84dc8a1f156c28741e183c212422b1c5630af60ab44aa881c8af7206c41381c310b5158e412884f03862062291c4f509de10540e8848489ff215c42f830b10cd122e108823f07d213021d9c24502110cc627984f113260ecc24580518662014442282b11095122e24584ef07f60ffc16083650e8912ae27a84ef0956107c27f44ab89ea13bc25587488a4309fc13d898688c713d427884628a0b0fb428685710aa913ee27d8504891713cc1aa848a8a3b160428e437b89e613bc13d826f0412105c1bd84b486630144159833087670fec1ff82c109ea13cc2788435132a02820e5c4f509e213bc0e583b30ee51426384850186aa0a3227fc4250d4d12ae210869a876f0fb426085590aa90ece22286c8839713d427781ca86630abc42b432d89ea13cc21a84ef0ee2179c3538749084a007c3cd41cb8882111c36340a189ea13cc1ff83fb04fe09ec0c682c1081e10b2029c1cb014213bc27a875309e21d5c196844300a61b02196c0a110810ade27a84f3081e0624217429389fe1422144c27f039613bc05084f10eae13d43a9827503761b04221880e83cb079428141cb8016072a0fdc2650a66079627c856f0979072e050827f04ea06dc27784f30eaa13d43a981cb083e1cec210869d03ca16e405084f10eae0fd414082750d82110c3dd803f0c5e003c08941e587fe0a0413f80370119072e0f2828709de07bc37d814909e61d5427a81fb05121a7421a842f0812085427784f10eae09d41fa8281022618bc12283bb02760fec13d82930b72072c00b801901b2178a0e5c4f509de1d4c19c81e909e21d5c272827f04de05f4290852309ee13e42bc85030a66158426e807f04ca123c02b81cb03b61b82149c4f509de1d4c0f484f30eaa13941ff828104fe023400b803502fa178c292838b09f615cc260428989de07bc0ac86fa850f13d4279840f030610ba0f7c4f309e21f9a0f2c275014209fc27784f50ea613c43ab8865088606dc360414d86fa1302050c4f309de1d5427a875309e2119c050895d08c21014124842f0d3a108441f40a192ba00f427884f508ce06bc21f84ef09e609ec13a84610872128c0a6862f014207f20c7c5150af6142a0a6c4ef09e21d5c27283f507de09d4137813b0776091426e857d09fa146c08380db045e0eb438b80e10ea1043e27d8562813309fc13a815b000206ea029c27f04ea06ca028c7950f220ab43cd404f84fe09ec026c18f000a0642018c70909de13d438684f30e1e00c4382841f070e0cd414384f10e2213941fd828104f6129402686b303ca110c12184910abe158427b84f90af215bc26e84c107760edc10b86170e0e1764050897701b1013602884f309e213d4018842d094a103c21a8709050e) (ReplayFast.packedGroup 6 0x13c13d896504ea009c005868c809f1a74160404989e600d427a862e806b259427884ef09e61dd4018828107f60fd413d8275006a044c02780d90bd2022c3a7841f0f36006c02485bc81170a044b2827507ea00d43018112809f09d44b283f5050200d4000811280730ffc1fd80378d3a0afa01ac4ef09e207bc380896509e61dd4018828107fe0fec13f827b0d3a00d406c82c90bd21d3c20f879b003e1aac0ac8192806b1a7427784f10c7e04ec2798775006213941ff83fb002e00d410b838b0072107c210874f0d560afc01b80270b7a00f40f5833903c900e601c84f109de25940f7870104f609d4027818103f900e627884ef09e61dd401a82170716139426085730aca14944b2801703de1c04018827b04ea1aac0f4817d029207f201ac0170d3a13c4277863f0276259427987750062139414083ff07f609ec2f480d501160afc01a8039004e16f4355803d03d60ce421082150102141c1bb855b0ece15d40a6408b89de13c40f7870109e61dd401884e50e9e0cd420f838701161aac0f48215098215bc2b88561092210fc04c81cb12ee1d5a045c4ef09e200b42f4407389e613c4419403387760ecc07b84dc804f2594052803309de0ffc1fa828104fe09d408981050222014c04e80730116023409684ef00e6009c1bb80bc8223049c088409d89ea13c404e8052824f13cc278827b04ea0a5400981fd094d041613a83f50502044c052803309ea13c41f7828104de1a74088805308ce072c3dd884d05ca21841d580ef020a04d2088c3ff07ea0c0c183843908c5029613a827f014a06c207bc57d01af156c28d40b789ea13cc32b40a582b62572019c95b006501de03b863b0c56038c2fb4077816e19ac06f872a80670fd413a8281022213cc27883ff07de09fc06b83ad01e601dc252800502b600cc04680a480670ffc1fa82d508c600ca03bc27504fe06c401884f109de1cd435c844300ee203c16a846281af13bc07983f504ea0a0408880d707f60fbc13d826f01ee25944ac80d502621fc42ef866b01520dd4391410589e613c41ff83f506360b6416f840508720a942518291060d03de277872b07de0a0413780df0cd6256409840f39002089c41140d789de13c431f863b099e18aa052c4f509e2014c23381cb0149033e3b08490817300c427984ef0e66108434940b781c2037433f40b5844e066a052c4ef04fe09d43dd81b700e701cc2ca80450b5101ce02080430c0901c619482a4806313bc27a82810d360fd413a80310c7a259408940318d3613bc27a83ff050209fc13d827504de00c40528071011a26042dd85e700e6014c0208781018a25943d1409d88ce072c3dd407387fe1a6c05b83f5060a10fc27784f309ea1dc413f826f04ea09ec01880a500e226042f38217071613c43b982450776139404e4071816e13c427784f50ee609141dd869b09e61dc427283ff07ea005c06b876300e2179c1c5821700e60a2405a830480e704ec27884ef09ea1dcc1dd8245002e035c3b180b900e6041c34d827f04ea011436381b709de13d427887730776091400b80d70ec601c42f384f30ee20e2c10b84e5016b10fc04ec0b509b901ce28a84f70ada13bc27a801701ae1d8c03885e709e61dc41c582170ded01c605c80b70062029427884ef09ea1dcc12283bb02761a6c279877109ca0ffc1fd83f5050209fc13d827501aa027404786ff020a145c28d84f909fa14ac2be807109ba052421f81bb00e502e601880a509ea13bc1fd83ef050209ec13780db02621a0406f876b0172033a06bc0b70062029427784f507ea0fbc140826f01ae036c098868101be16e206bc4ef09e613d43b884f10ee600c4052824507760fec140827b019e0e0c09d8217012603340c78104816f13bc27a80b701ae0eac3b540d784de02dc1cd80f701e609d411540b789ea13bc05b876b09e213bc27a877304ea09bc2678580816f00c405284ef09ea0fec140827b016e033e06b85e6816f13bc27a84f30ee20e2c05b84f10ee609141dd813b01721d8c04981050a2e13e42a38358817313bc27a826f07de00c4052828102621a04054834b0ec902de27784f504de0fbc01880a5050204c434080dd0e5e09d411640b5930615e203bc27504fe06c427a84f100a6119c0e5880e80eb102c20340338d3a0c1a018c4f109de13d43b982450776139401884f70af216b4019869b09ea13bc13f827b04ea09bc0dd86c700ea01dc3d481a30f5901de03a84ef09ea1a6c13a827f006606ec36381a50352202203ac4ef09ea00c427b857909e21dcc12283bb09ca1372019c005006501ce18281cb00a501c610881f8806713d4277803109ee01c43b183ff04fe0a0434d808d0b7615e428a84f10ee609141dd84e507f609ec26e843f00ea023c06c85e701221bfc039803305920a44029804103961e040aa80190d4d01ce27784f5050209ec1fd808f01b2179c04886ff07fe09fc34d808d0b761d24196807302aa00fc363407589de13d41ff827f05021a6c04685bb09e21dcc1dd813b07ea0ecc0208289060e0a443a4836709de13d41ff827f05021a6c04685bb07f609ec06c87870036179a038c4ef09ea0ffc13f82810d3602342dd85790a8a14542788773048a0eec09d84f30ee213941fa838309ba10fc03883b306b601041428307051101c627a84ef07f60a0413d808f0126))) (q (q (ReplayFast.packedGroup 6 0x109421f84f309de13941fd827b066a11b40f0875f0ace15a42af8561070e129c4068559056a122c00b86fd0662148406c86c50bca090c10b82b683f30ffc24283ef0aba0c9421280f306160aac262832881e70aac1ff848507de1574192885701e614220c0c27504de08ac18240f389ea13c409a803181e6107c01884c50ddd03ce09a84f509e613bc376846b0de5014e1ff848507de157419283fb057e132c089805310be214c156884880a7132c0298551061603cc0fc884a81e70fec1ff82bf090a0fbc2ae83250996044c02880f303de158c0c082148aa30fec1ff82bf090a0fbc2ae83250996044c0288857108a16040f782e5061e15c44b187ce842b0fec1ff82bf090a0fbc2ae83250996044c10a83f5038e16042a882ad0fa5014e1fd83ff057e12141f7855d064a132c089805109ea0fd42bc81f90b0208fc18787cf12c60c0c029846b0dbd16061fd83ff057e12141f7855d064a132c42b80f30226085402881c70ac61f3c0c0c1810b0107e61fd83ff057e12141f7855d064a132c089821500a20c2c156823f011607e40e381810fa616064b180488af30fec1ff82bf108a212c185850983de0ca42628424899712142848866804f132c26880268a131214427885b055a1422024c4f509e20ffc1fa827f04ea01222b8c27f04f609d413787b90f6a0ab43d8456f826a13d427786c308da1b122b2c43905fa0b6a0fcc03902d6158a079c0f3026a07e2089c4f509de044c09a86d908d61b722aec43905d5121601c84f509de10dc242455b886e120a2abc43905b515562be84aa8aa70ef41d6425783da0eca099c257026515463e587cd0805153615584308a8f0c2c166454585c60a3c167854186aa0e6c1a8453f86aa0d3a29ec409080d14ee1aa834c8a730694023453786aa0d4229ac0e300c514c61aa828e8a5f0e6c295c36906a514961b1834e830b06140b5410b81de050c08584028a3f05cc0a7451b838e06620b2c1c102c914560e081988a0f0ac414f40b1818a02c20bfc17f02d5140e171828a89fb068c27cc17b029d13de0e8816a89c705bc0de819889c301bc02344dd833205c4260c1bd02d5112626b84870891124617382cc8277043c2484033827600ca25fc4e91331122e275848a897b00e44ba41e189da078209fc4eb097d041e09d8106820704ec08141098276042209ec4eb0979020609f808080fb04fc03e40cd827a0332064c13d0191032e09e80ca895713a426e448d89da1232253c55b0a7912662b28540892f15c42a644958ae2151a1f6c55d07d912462ab83ec891f15541f644718aa60fb2231c55107d9099629b8264827314d41324129827204a203fc13f00fd00ae09f802a88c313b44ce443587261f6a212c1350de102360a3808c8113051c044410d82860432098c1410261108e27a8498876713d424b438389ea125206cc14501b1034e0a280d281ab051406a4133828204ca1bec4ef09c50dee27884e086ef00e4359436784ca0fb44c28538865b14bc13242b784ca14ec29c41dd825a03d20ebc1d704d60772050c287007213d4279842f056e0282194c4f309de00c43af841f0e850c1601884f509e21c6c264875a85d700e420342c5807225b210ac827105e0ab441241f989ea07e410a842508421cf210ac4f509e61d64211873e81e713cc07941f989ea13cc10a40f381e607e4344841f0d090b0e27984ef00621dbc21086a4850313d427880310ed21324392411389ea13bc089420d87420b42079c4f509e603ca01cc0390419084627984ef006212ac10884230e9907e621084230db503ce3768687084a1b6201cc417083200e420880f304ea09bc115827f03aa210c205883f09e213bc0fc82c3080a13d427881ad0502132437786eb08d61224373884105a61182140c40509ea13cc27884ef07fe0fec01886f30912107c140884085871b5436984c707561b32140c2810db903ce20c80f285030b0c23040f388220a0413f826f03aa107413a822f09ea13cc13d80f303f21b443678421009a1a0a0fcc41103f10b0e17b82be851304d427a84ef0e3611b438e428188321044205880701160926113819c807300e4106c27f04f609d41378812807320f4208820d007108fe27884ef0dd21b9c116c4c705a100e613f826f082210640ea83ff07de105c192840b0072210c41f81ef061620ea10ac69f0d42107c34b421189e613bc25586a8841b10640fcc843038620520f7c4f509e61b94371841f0dad07a615f81e5800e0b1a0e5c46103770b8416641ad89aa133c013417d898a1ca20adc1a503350536156828a826b11c42378030825716ac2db805f0b3d049e02d805d0c95044e36b874308da1cf2088c11700c5041616183f9058903de276848e814b050c089409d871e0f7c19e8402813304ec120803f0211022e43381c3103901260d8830308cd00d620b895e805f156c283402b83d60ce403e4027804e005c01a841d12ca13c427784f30eea00c427a84e505020fd413a800112ba044c31f813b00561d3c21a8335070e00b401485e90b7a085c0f584c10ade15c428185610102267401f843f01321b22015c4f109de09d44b283f505020004089863f0276001400b8035083a13cc3ba803109ca09fc017802b0bd216f410b838b03d60ce4260856f0ae2140c2b08081133a00fc21f81bb0d91009e02483ff07f6) (ReplayFast.packedGroup 6 0x58c3f2422f84e609e413e826d0fb2058e0a3814305160b840b1814e820705140a185c50282173408180db01ba176c139826d045d04a6170828a820705140a185c50f5e002405d827502520ed40814129851a1f92081c0bb028a050c2e281030a3213ec28b84950a2614743d780090fae05042e6835907ce0fac141812904ba01f2141c141028603bc1d587e9073605142e6805b05a102ee3d782750176002c0048837028a050c2e28283012e0a32141c27904e605140fe85d682cf051c0a1828b02a60b840b1c19f00a902ee3d7800104ea05040a281670f1e031400c87f7017607fc1418163102d059e3d7800b001200040b3814702860a2c170828d00aa02540cf815282cf09e40a38141028609f40a2878b018a00643f980bb050e17bc2fd818d02ce0194144860a850f05140a0878b018a1fcc05d801904f2051c13e8091050e1a2c327818d02ce0194365828980b21f02143c27904e607f2141c1450282081c05d428181260a3213fc40b04f7130c2194275801a1eba137c2b3055a1e4a0dcc21b02d906d60da82710371099e188896e81ef07ac19c80f68487085c09e423f87260e3415342338872101a118c41509ed08b62078430843f10ec18f82da842b103c0b641ef83de0846108830f062224f2108c949061a250a0fcc3c106f505660ac816a83df22ec45a830b116d0786244844a83a710540e8816e839724fc15789368393106c0b741c5831205aa0dfc30f05a106ee18481b380da01a20d8c22b01d906be20d82a4835b0e340d5c3df016d06561bc834e820f0eec3e38527020e089c0d5418f85ee155a0c5c399043e03620c3c18f0191055e1e183c906a104d61df83c506a1044e24984648217061c101816c804f009c085409d804e027205bc027080502860138282807308c41338232806f02dc33e403581be18a2018c2d5080d009e01b8031007213cc27884ef04ea09bc01384b5108200d416282eb0d3a128c050843b069608ac41f884309120a02079c62d0ce2037438a404f8bd6191c0708644806f00d401b815f058900de0278037107d013e41e803909ea13cc1ff83fb085e10b407981130316013a089c031103e13d401c84f3085a0aac217827f04f6063415d8503103103ce34e80a0816f1ca406e863880a714a42ba813c80a3198432980ab0b950126263866a806f1a74018803700a213cc278884d0a02128a01bc051083a00c427a84f107fe0fec1fa80370d3a0c0415f8049088a111c3a3404989ea13c439b84430e7100de20e83ff07f600dc02884f309e2129402984f5016e012426287468093014427984f1094a00c413f8275084203cc35e80490d3103ce27984f1094a00c413f8275088203cc35d80490d2903ce01883ff07ea1a7418040b789e613c4262874a80a700c4277827f04ea084402486be80a300d420e869d12ce0014028404982aa06ca018c55d01e600c405b885e806300d409a8157022603cc2ae8031016e13fa018c053026a055c08980f300920aac01881bd09e613c44178329106a11cc20f84c50eb9055e2ae83ff07de0c9419384370a4504d6018827f04de07540898991061206ea079c049055600e427a84f30859012634e803901e604d40ab830900920a920abc55d016e03cc42f882f00a700c40de84f509e2066402982cc826b02dc07981350aba0c2408984fe826b02dc079855d10be13d427881cb07f60ffc07982bf016e157442f84f109de0fbc21b83250e8608b43a040f3806209fc13780f301420754089899106120b8414584bd108903ce27984f5007210bc01880f302ce265a05bc031007213cc27884ef04fe09d41378377096a128c175843703aa059c115834b016d044e01c84f509de156a05cc437080d02de05b80b881e700c401c84f509de09fc13781d503a610dc190848280930fec1ff82bf0aba180c02440b9817206b416140b789ea13cc27880b7035a131c396873108421a4205bc4f1050202dc21086a309921a3a05bc4f309e21db42648726811705c40a74053833e06fa024c4f509e20ffc1fd83f506060124029846680e720342384031806a00c2029c157000a02dc164403181e600c427a803909e610b42ae84f104fe09d4039808b0576014c14381b108ce10d43844053806213d401c84f3085a014c2178171055604d414e8485006213d401c84f3085e05c4029855d026a0ffc1f78325022504d609a830b02c2206a089c57b047d022e27984f5007210bc21683ff07f60b040c5804880e713cc27a8039006210bc0b8842d0aba0ffc24283ef064a01cc0458963022607240b04113806213d401c84f3085a10bc039808b07fe12141f7855d064a258c029827f04f609d4137881b10220c2c3e181c7047d022e27a84f107fe0fec13f827b0582063417f81af08cd01ce018800d0141014e2ae883c806300e4203808b0aba1214431882b07fe0fbc192827504de071422b80310ade0654115828880631574045848510c6217c1ff83ef064a13d42788053022600c40f7405380a601cc0e2c053038a13d4278827f04ea119c00981b0838b003402941bf85c2119a0c0c20702dd022e04580f3890a210a045c05307fe0fec24283ef0aba0c9404581e50225022e2ae83ff090a0fbc19280f3061608fc079830b00a60a141ff848507de1574192803903f220bc045816b030220bc0df81c50efa)) (q (ReplayFast.packedGroup 6 0x16c08081e30d6e116c01b83bb0a521552080c13906ce13ec080807c81ff13ac21f84bf027e1ca42bb845b056e078c35b40ab81e202ac01980fb028e16bc0a285dd0282198c028843f026e050c12c807709ce03fc39281eb00560adc1f483850afe1c7c255849d0e5103fe1218050806703ec0a385af028a17740a0866301e2014421f81370286098c1058217041e084c10086f9096201dc1ea849f094200dc38f83bb070a024c25580330afa00fc02085290d6e03cc19c845d0e4903ee078805104be098412080ff047a03ec12286b70df21ca422d872502aa051c2d78339028a17742f1838507161c7c250820082ab1adc02884550df2051c2d781450bba09e413e80170032006c347871302aa10a40c9407389560ccc03940cf83d60ce4067425987e209b408e837c84471164117413b867204ec23040798282050c078805104b2096c06f822300ee0f2c27381470b360ec408c8137028a127424f80a30cbe19341c28093041e01e212dc0f104b204640288147028204dc0a181450b1a17b411183cd00ee139c117849d093e028c30f8611075e0e14107809500f30e843f48359087203dc2a485430f42144423880790199096602880f10282050c11184d500ed093e0a081430c6a037433c4243880209f4261811d0845088e1f8826d06fa12b405c420181e20804393403781e205040a18036840305040a18200842703c40a081430e06194c06f861283cf0dd41a9417d886e14f20b1c31f02c5052e200827d04da11ec211840f03a904860f5848c823b10dc4bc411b887203de17e82dc80a30144078c141028603c43ff40a9858202a2064c4c3085902fe261842e8093012426784c90cfd01260248662814f14a42ba8242805f144414980a6805702fc19c81eb06ce099407e8101005e143c0158117019102fe0f58121023e046c132802f0a1e088a055c1410cc6050c128824f00ee12c438140818a1e00bc1c480aa80f7084c0f3801904ca01ec01780808157006c19b80a7819a020607c808080f700640f3814b0199014e1c5824280a305040a1814502fa014c25884af017e014403d825d014e03743198615015a1fd2053c141028a02fc32a867701561fd203dc141028a0fdc139837b028e04dc0a1840104fa198c2d787290c461774390870309d20eec122837f07a2082c12784c309361c940f5833906cd01461f8826d06fa0fdc139837b028204dc0a2839d073e03dc08c803509d201ec06f811d00a219841bf848f092e0daa03dc4e90282051405f8147026e050c2f6858d0c261884053820b049e0dfc1b587f90a9e152c26d8511065a118c03d80ca81ef05040a1825880a705f41fb827306f605040a180f700a6096607180e1099e17d2029c3f104da0df40a38143027a014c08e80df0b1a0ce4197862508fa1872029c1190716085c1fb827306f600d4274839f073a04dc02941fb828e05042cd81eb0cc904f60a081430cce037c31340358282050c01a411d828e05042cd8339065e199423e865c823305040a181450b86037c2e540f787ee09cc1bd8147028204dc200827d028a03dc24d825903f6198c2d787290bba1c9c39284e9048a085c1c581eb027a0a4c28882b7023a0464111c02b01f203220fdc147028204dc111822504ba037433d867d0b4207ec33c4259828e04dc0a181450c4618e431b85930b8e18d4111822503f713a410b838b03d607ea09ec577027903de1f8826d02fa0df41fb827306f605040a1841d04b2088c112828301ee080631b80dd0cf503de12e8147026e050c2758217071604fc2b585730aee14b408782b7050e096c07b80dd07a60f4408d85930c6218cc10081df090212cc30340f788d2051c0a085a101ee077c33c847f0c950a1e234814702820a1c06e85a101ee0cbc33c847d0ce50a1e23481470286164c07b832f0c6a11f43184283844e0fdc139837b0282050c13a863909b220c213ac0dd077619f212ec141028605142e780dd0b8d096e275821707160eda12cc469028e050409b8143028a198c2d787290c46177439384e90776085c1c5813f0ae615d408780f70e4a11f438c83d3065e14a20bec141028601dc1fb827306f60934117817c849b05040a184d5099200da117c1410286131c01ac0350cd106b604b828e832f06840a74187854e0cf4154417985ba0cec16f416788f20cfc2114135867604d41a981ad06a1058e21d82de821306a40a74103828e050403340d7828e050418d8066818f0abc05440bb89861292054c1470282050c0a282750176163c2c3859d018e024c2d880a9069603bc2da80df0502200a054c147028216740a285870286163c05e85b301520a043fb40c7828e02ec0a285870286163c3d780010012002c13a827904e609f413687850ef21f943ec810301ae0d2c06385b1076a0e140848147028a161c0a1858f026e058c0b3821302f208f4064814b8a1a14ca084c25904b6061c08440d7828e05042ce81430b1e03bc2da80df0fad031e13c87af001209cc136827d00161f640008785017609d43f2822f02e61f740b8817b0fd6103c0b581bd02f2051c0a0859d028a161c06381030ef2050c2c78137069616c41da8167047a052c08480d704ca09340cb87e08207051c0a0859d028a161c05e85b301521f5205dc7af0012000405d8785020600641398279001609f413687d904ea) (ReplayFast.packedGroup 6 0x162c02f8588808305040a1804300b601042f54243849a0104121424d828e050c2d380450b21091620a80b8848705040a1860f00b217c20d8c141028609cc13681b0847b0fc41fb83ad0479022e0a3814505160aac045803a848309e40a0827304fa09b43de87dd0faa1f5c0e08227022e192211ec01904e609b4115423784de1e641578854846b0e6c110801881ab0e4406a41f983f2085c1bd41e9867a0a8c0f4422f844e2382112c38d078e02da104c209083205aa111c369069d085e1b08350842b070c0b0417f883207340bf4213840e05b2107c3bd07b602da05fc37106a5026604c80be84170efc1d6410780ca041c034407b880a01ec16e40bf871a02fa102c2e5059d080610c818c83f7068428a41cf8832073a071c41901c501fe21d807e83d7018c1cd8221022a03d20bcc40f031205b20b4c169053a05e40b041e3830608520e7c205039e05ba0efc4c305b207260398433068607cc1d941ab8986128a0c9c43b12f106460b8827a83030684454417982e215320b4c48708e5059e29d828c82ab045c05940eb822e03aa0a5c1f502a504fe26184a8827b130c25a413b818a0acc012413986ea00aa09ac1a30a35049e0de81ff039104860d18198823f03142f04119838e0672087c30d05a1042e0d08152820f0f8c098410182ea065a07fc2e1051d03f6174828e81f70ba40a640f7834613740a740f383461452078c3110541038e101816e81c305ac0b782190325037e159828a81bb0abc14e40cf856203360bd8238819705c411840c9855a053417082db06120a7203cc2f300f102fe16f8179035502ae1138956814f0abc1464099877a0f1416e4081855a0a7a03fc31505e60b6a03ec36f069d01ee09a82de80f30bec05b407785c20aac14540738816032202bc40b017d014e205810a80a306940cc404f88360a9a024c2b3051900de1358277041100d620c8180806709dc13881fc805f0f6c1be402b882e0aa200cc141028603c400c807704b2014200cc02b09aa00dc275802b01e2014421f8147028204dc0a181190716085c01980df0762166c12c80770796006400d833700ae00bc294826103c615f4255804f08b600d200cc02b0282050c07880510066037c12c80770796051c2cd83b1006e04641c584eb026e006419980a6803300ac078803301be050432c814300a2096403b83cb076200dc08c8217071613ac21f83fd080209f432d801900920a14017844f08b200d425f841d057e104c211402f8282051c2cd81370cca07ec19c802e809305040a180f100a200ac01980df04b201dc0a3859b076200dc08c8217071609e4139827d04da012432f8291074208bc423845308be03dc027803f0f61012604980cd06b6150c28540198282196c32c81470b360e2c27583fd0802005c00c86410516012402982c90ada0a442a1865f01260d6a019c0f100560e7401580f10282050c2f681470b1a0464028825900ee09441e68037042e0e2c27581370066014c2ba85770a520adc19983390c36189422e8459046900ce0a181470b1a03c401581190066006c30c80190bf201440f581e303be18942ff86090856114403c40338282050c078805104b201dc01585ed079a051c2c680370232085c1c584eb087e04dc03d807d0c4a00cc13081e30bfe117422d861b00e600d2019c143026e04640a3858d028217b41e6807d0c4a00cc19982230c3501f60f58339006501ee078839d005501e613c827d002e06440b48406806700cc1f6829300fd01260a081470b3604dc20e842b0091015e00d8337005f00bc1f640498276199201bc02b01e200dc06f814101c2199c028814304b201e41178076806f00ac078825b0282050c09e80e30be500ce08b811f0a0a032a015c1430056188c078814100a209642698076805703c40158037009208940194049828e0504078802b01ba1684028814309da13a4127867d08b2116c338805500821dda01bc147028203c401580dd0b4207ac12780510286078c027845103be192c0a5840680670504078802b01ba09740a1803306fe0e141c586770cea08042578077093a0932019c14101e200ac06e825d028600cc1058217041e19541008651096201dc24f824c8067051c0a080f1005603742d0823704ba014421f83fd026e050c20081391316099424c810f0f8e143c040866d006601ec03e803706ce09d41dc80fd076a03cc066867508b2005c148824f05921074067403781e200ac06e81410c8619b40a385a100a210fc200827d07ca015c246824f0856108c04c8037009211f423f81270ce502660a3814101e200ac06e85a104ba014421f814308b611640278671007e026414082ec80af015c0a080f1005603741f88143080209b423483130ce60cac1518677079e0df403b407d826e00ac11b898b006604e408784fb028e050407880dd0b42014421f83f1028609b403e803f0082013c079845f08ba00dc1278121009211a41be4033828e0504078802b01ba168411b8051087e050c199833901e6093c22c845d006e013c01f8106805703c40288147028204dc0a1840104fa051433185dd0b5e03ec01980ab040213ac1c5825900ee0944015872501fe1074211843702021c640b38406820304dc07881410cc6051c2d781450bba02ac10084eb071600cc07d814300a2096403b825100561c941ea843f065e)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc21982690432048c25b804306f9076e20c8195040e0d4c25d83db0aa5072e02981ca83ab00140c1801300f1072e09281fd027d07161ba852480af05ac12b805683730da42924111855a1f7a048c3d7012103d60e181c10221016602c80f4836f06840cd41b186ba02720d7c1a30342229a02ac35100aa0d4a0d6c92b044e23ca069c39101a5027604e83a706a100ee1b1852500760a5a0a2c317028904be1b9812f003d02561d18094811b223406288d2809707c41a2804b005202320d3c925044e23b2063c38d018d040e17a810283330a5c19e82da805710640f3837500560d3a0c8c3ab0099062e174828a826f0e9c09b418785f20bc401841579246089c475415582ee109a0a5c87b10d6070443c40a9829604fa022c34f06a6102c03a80a9005e130c1ae8477008a0af4216410f92f60e6c08741518342147a0a3c1570219044e21b8112828b0c74018414386ba0db41a6413d82ee0852068c13d01a1050611a816a827b08740dc4137874600c2099c355055601ca017c4c3015212e412a802e8253017444e40c3840e030a015c3bd047e00aa03cc4c30816015c2198347058101c6038807880f70e4c03d4127881e0712092c4c30946092c09f412389720f8425b4117818a0082044c3490111042e1c783490061019e03383230215044645f889105d222f2085c319006101ce0d5844900e5041e1878535037d037e0e380de81b30abc06c40838106041a04bc4d108e9022e045809682070bbc018409b840e12e4060809b031503be261840500e610cc0f9818c818f0d7c01840978952062c0634081855a025c04040ed86c6016c14b40a5931e077412380a481cf102c0c840df8622262206cc30b0539035e1ee8132817b105c05bc37506a60d3c154818707b20ef411f80308153102c09e40a3856208e2050c2e9034a113204ec351069e0e8c1b68030813301bc1738538812f0da429f828c812b0d7c1a8409383ca0a5a048c38f0061022e04585d101261ac2045c0970122174a03dc3c5068200c203cc87f055a220203bc1cb00e30ac4159893280c306840cc405f92720b944a3405d844e2252015c41b0056061c1ec8030803f02f40618397003d016607782470455006600c822480ab006404c404d803201ea022c019041d00fe00c80788077006404e4031803202da013c0190141007e10d80d8803306c400c401d861a0b3200cc23d0326006200dc43b080d0066136801904fa006c0ea824c8037006c006827d04da076c022801104e608a43e487af0ffe039c07c82410fc1006600d8419080e09cc13e826d0452006411e800d08720b5421d82d7036e040c0ec87af007e1f2200dc02700ba009c02c801b087200742068406803b0074013805500360bf402c80d700621edc3e880e701f21fac00180a9003a009c02c80d700621f4402a801b05fa1edc08b83fd028e0504200814505921e64037859d0b0a018400f83090b2e06bc0264031803a20dc02a82e101be009c00d82fd00b2035c0a1814500621dfc3c1828f01ce0d5407c8785001e028c3c581f502161e32018c05f055602a400e8059028e051401d800502e201340d7804f06120da40188111024e0552018c055004e006c17e805901ae1e7c3e081970f89007641b802700aa006c17e87a70152016406b87bf0ef60b840a38141026e050c0a2801d0f1200c401d8171000a000c3fe87d705160a3c0a8808b07020d5c11d81f7012a06b40d385bf0b060494091833706cd00c641b807700a9007602c883700aa0b8406f8805081a009c119801b804e016402a883705c210041fb830700020a3c1aa801b0f12037c4028351081a00c200dc837004e0fdc2008055060e002402c80d705c20a2c155828f015201c406f80ed0fd61ef42068117054a0074184801b00c103b615580a9018a007408b80ec803b0aac054814702820514057858506d20074153804f0b92103402640ed86aa009c06b80550fa20d4420682d3054901c602a82e1004e20dc20083f7060e0024000805901ae0a3c1aa80a90f0a1e0c08b80e70126088c057405980aa20dc20083f700e20c1c0008059046e20dc013805505c20a3c1aa835105aa01d2038c839004e1ffc03880eb887201d2038c055106e0b840a6883700aa0b841478355004e0154054835107360b4c08187d101d6089c416405f906e04a402a4027847a0fdc200805506060c040a0814301da08840a38837049e00f417083f1004e1e5c414805f01be0a2c0ce885110ba0aac0de8070804f08f4013839b00aa0b84167407180ca01c2127c3f7080201540008302849b051c0a08064804f01541fe83f1028210041fb80270605039e07380a8846b05c40cb40e7822e039411a80e684870e840754071881a05f403840e7822e039a095c39b059d0156139826d045605040a180ed0256051c0a188210f5e1ffc02a819f016904ae139826d045600641cd88210ffe089c07487e3016a003c0d0880a815301143fa405d8282050c1d580ee809b09e413e804c80b300f41fe8401001a02a2020c37906a500fe0a381410286010409580590d5e00fc306405980b20174337405f87fa100414c805e818f17f42e080950c01017e16080c6808b05040a2804480b70a541a8404586f202f2021c411096e11dc2164041828e05041218041008601142cc805f0b45010e0a381410286) (ReplayFast.packedGroup 6 0x21ec157818a811700f4010807d12560164045801480fb10640e7807d124d022e21f841912460ba402b814d12510166010805900cb07f44964059801a0084032892b0022016444e40658076249a02cc021118e23f40d4843f001a00b420c815303ea04240b8816d124e06d4101800704760d8c06a81470115011e01688d6804300b420c8021008e016405381d103a608c40ff81710166000400480bf01ee0504063817d01c6038418481f102de0192063c8cf110e03161578238817f23642a2824511bd02ce059889f0a8a047445340b383f6106407b8140814f011c01080a7000207f449d81cd1111029e05381fd1151029e0fe81fb127501660238021120200a42a282451211011e0108419001a01640e88231017205c402380f7032e229a023c89712120b9c0d28491061206cc023405980420164014408381d222a202cc00d000e07f4444818109f20d8c013894c80430084025890500b224d402580a680b3012c482823102e2106400680b9114604244a340218052008402c8227036e228c00680b280b3036c014802d0832073c03e8059049202d40de81af0346020c49c81cd110d016600681af01690086014802d00b2237401080b3926a029e20c81cd11060004451805b81f20182010c00d000e00444518883119a031403081bd0042043202cc0290832073c03e805b014e016409888f280b3073c1d58059022a0d441aa8353083201f41b480b3127200d61508035051d02ce1b484190346138c0ff80b2814f073c20c807d005a237c46a88d907560d441aa828f014e0ba443680011125016e0e7841900fa00a4016800d000e00440da81af01a205dc02d83ab074e2254460887106fa03140db84d30ba9016e05f835306a2016c063831705b105de11d88d482df04540f380b282d7009c07280ae813b0eac057407d887201541d183a702ee0df41fc836d00fa02720a0c245127101de03b829c8187030c4864131883203da07cc1bd0281014e21c87aa809f10640154027839e013c0298125004d03a60d080b4809f103c027404b882a0c7c0e8804b043d03961a5802e80af062402b827e81c7073c071816f041203840f8806881af0ab4157888c809701a4025816a818711a4014808f817a240a03ec395096901b61d580548053242c01488fc805b0de4103808f005a026a035c35d00f900a60fe89050052061c1d588ad009b14ac078403585c208f2014c03500da030c03580010006238444b88c3031e08bc07c80e9033a03941cd81bd022a0134032802902d501ae43a88e1055e08bc4ab8249053e0a7447d81bd06d20c240358353039e0e9c09840c380da06441d580c30002225c203835108720d5407e890881870eac036887501830abc057c23f06a500d648280af0362063c0d88379006a010406b80c2815f08dc00080af031e0de4103808f005b00b40604237846e241211fc369053d08de04d818f03630eac020418f91c202ac47d4187845e0464456409b86f2026c0ca40af8756027e04f8350807f02fc01f406d80da240204ac2af02c101b648580a9012a2412010c30900d601a408a806d015e0a6c010410d83720a8204ac09508721eac0c340958022003448481b511fa225c0d28897118623f411d8095007208bc470810d01f217fa0c3c90b11f6063c07588fd1212070c0288186831f0b2c024413783fe02c201dc2f7012a00ea024c0490326241203fc43b00fe01540d88136807700ec0c74049920a08dc47d8907121623f41d5897b1202070c02488750002225c028890908720152024c537009108f618482d884770eac4bd419986c6066404e423791f6238448580ab11f9061e006889682ef10e40a2818705b50586188829c82ab05dc158829d02c211bc0aa41eb828a0b620dfc1bf061e071c0f58118846b068428d422b834602d2109c2270231025e1878097037d00be205802e83ab02f40ea419985de06620f4c38f03d1023e20c82128117023c045409b8832026a10bc3a5042d08a61138242844b227c000887e8447047444340a5823a24aa04fc09f01490886450800111010876453811d1151086e4a0820f823a250a04fc09f131d02964c783c90149082e0d1851f10fd07ee17282050a820a3a0eec1fb11410736157829f06d214fc05341c5803e0d3a0c2c545128105a64b8893a82cf25c445d40638382018a05bc075114902a6054897a805702dc015816903b902de0e2802a81530e6c4b0404f839a0612015c8eb005602dc477804f11e215144b788f3061602e447a404f91de013c4764057857a015a015c0b70056238447688e511de02a40b381fd861604e20b3c8f302fa23d209cc1e70541013e1ba813902ce013a0f3c52f05a1076e1bc81da816f238c10581e7016e077600381dd12f607f4292420b838a02da0fec37106da0b1c0fbc3f30759079e05b816986c607740d582b90a4a0d441e08090816f23ac0f388ef02d223cc05b82e311da0a2c15688f083cf05a447788e111ca02a4479416982d202dc47780b903ce23b40f988f483cf239c47c80ef11ed059e18482ab02cd05a60f3811d11de2394476816911e9059e168839b02cd079e0be8375005e079a0f9c30b12dd02a60d182e30a6202a20f2c379008905a618581c302d107761b180ed0a4a0a5c1eb820a81df070c185895709a611d200ec2e30039010e20584c300ea)) (q (ReplayFast.packedGroup 6 0xd8c08780b3032a0c4446e8165054202b4031405b821e03cc4a34043802e010c027801b007600340c981af02cd010e00b88b5116e013c00d80ef1176047445c81a30a3e001c435402b882200aa020c217008100c60008217025a07141b9836f006202140334041813e04b41d4806b0062021c033401780860104027890100b6005c11281a1032605a202dc04f120221fc0b9805b00fe031a02dc04f120221fc0a8889e80830d8c01d800d0a4a001c020404380b6010c49a893301de24ea021c05b000e0034021852506d2013c02680d502e608544a185071299010e4bd852506c60254027815f008606ac15c84df0121016e05c811d01b6000449c893500b6227a06dc0b901b60474105893881b7013c48040b98822003400380b90a4a0d8c020c09506d201040d7851f01ab21a408088848083013c48188750a0e241a00fc19506f20104097801f025a154a063c215127500fe10b83ab007e050c0f5403f8756050c01f40c3823a24ea027c00b000a013a059c11d129102a605e81931285029e37a88b281332204077888880a30c34248404f809e0144009887e80a3013c0098051010702f44994051913e248c041893b038605540778051126e24d407589388107248c0c9811d126a24e402d8082811f0dc4081408986f20712041c923013222ca02dc05105ce12440de81bb0a71013e02d80bd124a22840fd893d0326250c0e18051128203ac027407d86f200ba02dc1cd10d2073402d887b11060b940778889023a0a3c443828b029a0d5415580731109016e43d81931112070c02888870102016a017c02f06a501de21c843b129d016e075888480b323c407588f280af02d4455404f927e220409e894280430084011401b915a023c014804f0876066400d404f8036043c482401b91fa02f400d804d8052030a00dc0bd1206008c208804d00362412026c8fb009a1f7c15580e70de901364808111120d008e011804d120a013c45680a70052091400e8908809f008c45680a7009a2414186890100fa0b42026c0a70046031401440238046013402788b300ae22dc00081fb111d015e4588077083222ac00083ab111e101c1a8843906aa03f445c404f80ae091402c80a70046015c027806d053207bc02d840f031205e4093825303b207b44b9843080b7000414e82ad128a07ec4524059814e013402b804f00da022449a404f80ae091402c8057014e008c14c805303de013c02d818902f2049c12981d903da08b415581610166252202dc083053a0ab44a6805b12890166026893b009a23ac02c893500b6248a02cc05300af029c026802300ae01644a3830d059a017c00088a680b7071c083811880b3016400e8927034603dc28d897c80af015c49580a9129e000420a892b00b6229a054c51b000206ba02bc05900ae105421d800101ee227407d897f1251015e02c813100ae020e49682671251016649181a3029e01640908171082a130202bc40f00ad013600380238046105405c804d11720134011841501ee22c2011c0230596029c026886b053207bc04180dd1165020e011804d117602a40534023809a22dc01180a7009a21ac11d8083116501360538089018e0914026406d887201b2063c0a70112031c053804d018a220c49a8947055e249c27e89450a020252026c0c7014e008c14c804d01aa24d410880dc81ab0eac1a9836905420a7c18882af12750136441888907560132063c0a7021e029c011852506c6004411d83691106141c0e58944812b130c251812503f10226186813881070eac060402381aa008c053804f10e2020c0e688ea810722ac04180c511e9020e08c823501c1008e06a80a70046020c45b80db082a02e411588b88107008c06a8077816a068c02988b88047035405380770532008c0418095045603e41228211041a2522011c3630022020c0e580f1001a008a041c0b3110501de05380d50106031c20c82330456022404a8077129e10ec4bf40c790fe02d40d180e3110d020e00680c7018a020a07cc0b3128d03c6059894480470ac401187df1145022601c8939035e229c0da81ad055e01bc35a80890b4901de14c80f10aca0c2403b40f19272253c4a5843b0191025608c809502ad038e21c819f034221a417e80c9110a044c109888881c3003409440d591ca035445840db83fa22ea06ac0a701aa02cc49340d5814e21ec06a8923055e0584062892c81ab0314063892c80470ac401140d1887601d2063c1b901e1008e0bd802281670c3410640a7811e02cc05e80c7127a22d449280a7037e250c00680cf926609140c240a7927a24944768229014d02ce05e892511420684063893d116a02cc067888109c20b9c06840cf800e07ec49940c7817a22d449280c7019e250c21d80d5016a01b447640d5834603461228940819f24940e38119034e04841d5811b1281031e05e88a10166031620a801a817f249445081a7036d02ce49288b5046a250a053c1db11b5022e1b6807880fb0e6c4bd406580c2228202cc93b026a24e2011c06f0045011e05e8924804300b401080470462235c0b88059113a0004004800d10f6231c062892280b323f41188171083202e4084892a808f011c0108064808f008403e804700122272023c07d0042016447e8047118e2274491800110f60abc0b580cf125101f6010807d1256016404580031246) (ReplayFast.packedGroup 6 0x245c001800d003224aa001c2e90a620ba4145801509ae0ab415782ab007e0ba41a8834f07ae11340d4802b0596000c43e800511fd000e1e0800d005210f41d6801d004a000c439402b85d20d44008802a8053101c4bf84090052013c0028876805701cc0204015855a00fc008801506a20e6c0d589610081005601f82ad055e00441a8802b0756005449881950049005615582e900e5000e0018005002900ae43788e9000a064c0154041925e0eac473403f814213340ad4011801a004449582e9010203f41458133125100461138019001a092405a81b7010206f40cf81a51296242448b840f030605640ae400d801a01a40068007017a057c01f8023039e106401680111266010449f807502fa10e449e81fb010a08840048055098600bc0308369026d010600680bd007e00b448180070022057c020803d000200241108071019a0152020c00d017a001c4998419010a08cc49e403f801a02f4003893300a624f40fd800b1141003601f80bd001a010447d8007121e047448c8051009a016c005889880a3001c0758058808300840208051048a014c059800b03f622a2028c021000a014402981fd1105014602084690042001c05e80d900a2014c031894480a30204020c007048a24ec0fe8053126900fe01f8019000e248c02882af10f60104494811d125a000444e805b01d6249a028c03f00320104494811d125a001c49180af01d60e6c02482050616227406e8043800221ea020c03f003204744968007124607cc4938439019100fe01f8149004205f4075805d123100fe00381490042243c0a48021007724540408068806b01fc01240338326244a00ac029002a006a018c06b000e02f41bc84c300f200d425c8219031a09c401981f909490076012806b003a07540278007121e0074026817d0a8a013c48b401d809e001c02c801d03b6009200ec025007e002c08e804f004a001c05e804d003a010445780310a8a247c0888920806302f448d889b00a2247200ec04f001e009400e88af025a022200ec11d009a013c003890f017a244400e8916802b001c01880410029009600380250086019c02b8005048a01bc036800f017a232446c893710fe01c405180cb0075015e012804300ce013c003890f0a8a245c0be805680cf013c05e8911000e02f40674043804a01dc03380bd0086020c0338245017a0612041c0070106019e010800700ce151408e8019122d021605e81fb114101de0038923004a1514052406f848a01160c181d5012a0e4c13f4025924e009400c8912804b009405e802112790096003802511ba24d400788cd000a02f449e8883116e011400588a2804b001c007804d046205c40c1893511ba001405e802511a2222c09d8950804b001406b8081011a0094446406d8a8a02044a54069817a010c49240678032243a032c0e50129018e0c1803880c3048c1be895280bb07f4489405b85ca151a02cc0bd1222243c02bc081122901360278912808b0abc0378116804f001c4874017800e248a008c0bd11b50036027801711f9001e0098059000e00340248912801b009c170812b12f5001e292836906c6004405e815f004201544818925032a106446d800d11420684271800703fe02c444040278a4a0d8c05e897b00260a5c00683d700ae00840118045004e085c0f4810b00d206f40e8804d00ca249202bc52506c60a5c155897b000e0da405e8045042e024415c80570032249443d8507125101162928363052e0e3c4bd83d700b20eb402283c103550166292836906c602f411d800d033210ec02c8013052e0134155829f017d01660cc852505aa03b41c7808e80af0a7c4884055918a008446540498032249a022c363017a25ec0fb809280870064488403f800a026a01dc8b30fbe24d201ac3650129006605e8017803200d401d88b5002e24f40e080190a2a06740d181a700da250200bc017003200ec45a81c10a8a025c10d403b806a00ec00c8043114200fc0d389570151010e0d08971015100ee00b8019006a24f401d82210a8a05cc4a08215041d00ee0fd8016806b006402789028033005c00c8045007600d40af81cd0002010a01ac3ab06a20d4c1aa8369006900ee00c80010076005a022c019002e011401f807f0002073443880ab11110116000803b839a220c04c85450445006601d8017008a015400c80490342145402b40558076005c00c804500920eac036805506a210ec1aa828500c203d41474049911e070402481290339012603681af0a29011601d8017008a006402480e9036e040426680a100b1012610b83ab06a2050c1aa814501fe0b62022c019008a04a40ce80810336070c05b81a300ed011603682170756064404e816302860aac156814503be229200cc019039a012200cc05b0342065c080815302e207d40fd894504fe011405d813f057a0dc400c405b914603bc2a2821c8093220c0fd88688087052c12488708077013c014815f0076005c0278905009e00a42a2811d121100ee16580d1009100e6045802e802f013c00b801b007222cc01d80f31272013c00d80eb126e05d4053403b802e00e4459804f003624cc49a80f3127203bc0614039809e005c00d8039008600340ee40398086005c02d803b0382013c00d815f00c2066411d800d087600e402e81af036a075c356405b8086013c00b801b00b6))) (q (q (ReplayFast.packedGroup 4 0x72002c011000a004c005800f02f2003448b8007121e000c017400f801e004c00580050022005c43c400f8042004c007402180220abc0578005001a019200bc1e30041004e00280110032001c491800d002621ec03280c08027006400380010051002e00580130032005a009c00b001f00ac013400b800a0044009802b001a245c001800b050a02f4017800f007200dc100402f80022262009c285000a004400c8029001a025407280c10085002e0158011009e003448b800b00262264001890e805700440108005001a0112014c011002b0034495892300062272008c00500d2103c00680bd1282001c49984c30a8a24f4022802f012a008c1b8836d06c200441a581ea802301ec0e4400f80fa00160038005001a02f40078011007a250449f800b120613f41104011801e001400680bd128224cc4508943127e069417481e0801f011c002c005005200540088007001a22cc49c80df126d00160038011001a24e40158021000a004443f89370052122401580210562003c05e810500560084008800d119200b40bf88d901a60e0c08f402b8022009c00c801480530044003893a802b005c008c0811252020400c89150042002c00880811149004600a802100060044006894b11e600a41d580050182221a014c28500be053200ac003001a) (ReplayFast.packedGroup 2 0x12001c0030016009a001c00b0075000600280010036013c00580330002002400d4001801e001c00180010029003e05e892500070064006800b122e001c000800b0006243a004c00505960072001c00b1132000c0344001800a01fc0008009003e00d4002400b805a0014005804b0049002e0118005018a)) (q (ReplayFast.packedGroup 1 0x52000c0030002001c00480490a8a248a005c00b00d10026006892b00070064000c009000a000c20480010292002c006802503ca00c2004c00301a2) (ReplayFast.packedGroup 0 0x300160014000800700fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16405 : (runProg 6 (evenMask 217) (s16405,get4 s16405 0) p16405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h66 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u25 := (R u61 (R u57 (R u49 Z2911 49) 57) 61)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s16405 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z6308 u25 25) u89 89),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R (R Z1383 u25 25) u59 59),(R u112 Z2485 112),Z5095⟩,⟨⟨Z379,(R (R Z6830 u25 25) u89 89),Z379,Z379⟩,(R u96 Z1657 96),Z2833,Z5309⟩,⟨⟨Z680,(R (R Z7512 u25 25) u89 89),Z680,Z680⟩,Z1971,Z3393,Z5652⟩,⟨Z1018,(R u48 Z2253 48),Z3881,Z5956⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z6450 u25 25) u85 85) u89 89),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,Z1466,Z2646,Z5142⟩,⟨⟨Z504,(R (R Z6983 u25 25) u89 89),Z504,Z504⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R u122 Z2988 122),Z5394⟩,⟨⟨Z740,Z7618,Z740,Z740⟩,Z2022,Z3509,Z5738⟩,⟨Z1101,(R u61 Z2315 61),Z4779,Z6034⟩⟩,⟨⟨⟨Z262,(R (R Z6516 u25 25) u89 89),Z262,Z262⟩,(R u32 Z1533 32),Z2748,Z5197⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7191 u25 25) u89 89),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1866,(R Z3078 u58 58),Z5480⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7700 u25 25) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2067 112),Z3675,Z5766⟩,⟨Z1160,(R u112 Z2377 112),Z4906,Z6114⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z6612,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,(R u32 Z1633 32),(R Z2781 u114 114),Z5262⟩,⟨⟨Z628,(R (R Z7400 u25 25) u89 89),Z628,Z628⟩,Z1924,(R Z3208 u125 125),Z5558⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R u122 (R u105 Z2168 105) 122),Z3828,Z5837⟩,⟨(R u32 Z1210 32),(R u112 Z2433 112),Z5017,(R Z6186 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z6356 u85 85),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R Z1407 u89 89),(R u113 Z2602 113),Z5104⟩,⟨⟨Z401,(R (R Z6835 u25 25) u89 89),Z401,Z401⟩,(R (R (R Z1734 u2 2) u33 33) u162 162),Z2841,Z5337⟩,⟨⟨Z697,(R (R Z7517 u25 25) u89 89),Z697,Z697⟩,Z1977,Z3399,Z5686⟩,⟨Z1025,(R u48 Z2260 48),Z4751,Z5970⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z6462 u85 85),(R u66 Z179 66),(R u66 Z179 66)⟩,(R (R Z1513 u85 85) u89 89),Z2664,Z5146⟩,⟨⟨Z519,(R (R Z6988 u25 25) u89 89),Z519,Z519⟩,(R (R Z1817 u67 67) u97 97),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5416⟩,⟨⟨Z748,(R (R (R Z7637 u25 25) u85 85) u89 89),Z748,Z748⟩,Z2027,Z3533,Z5745⟩,⟨Z1114,(R u105 Z2334 105),Z4812,Z6046⟩⟩,⟨⟨⟨(R u66 Z284 66),Z6540,(R u66 Z284 66),(R u66 Z284 66)⟩,(R u96 Z1556 96),(R (R (R Z2755 u50 50) u53 53) u182 182),Z5224⟩,⟨⟨Z588,(R (R Z7238 u25 25) u89 89),Z588,Z588⟩,Z1870,(R u61 Z3109 61),Z5508⟩,⟨⟨Z883,(R (R Z7708 u25 25) u89 89),Z883,Z883⟩,(R u112 Z2074 112),Z3715,Z5785⟩,⟨Z1167,(R u112 Z2387 112),Z4921,(R (R Z6126 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6720 u25 25) u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1644 96),Z2787,Z5266⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z7430 u85 85),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,Z1943,(R u48 (R u32 Z3280 32) 48),Z5565⟩,⟨Z969,Z2189,Z3832,Z5864⟩,⟨(R u32 Z1219 32),(R u48 Z2461 48),Z5056,Z6202⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z6402 u85 85),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u32 Z1426 32),(R u123 (R u113 Z2612 113) 123),Z5116⟩,⟨⟨Z471,Z6897,Z471,Z471⟩,Z1749,Z2866,Z5371⟩,⟨⟨Z721,(R (R Z7579 u25 25) u89 89),Z721,Z721⟩,Z1996,Z3439,Z5707⟩,⟨Z1040,(R u112 Z2275 112),Z4760,Z5992⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z6474 u85 85),(R u66 Z183 66),(R u66 Z183 66)⟩,(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z2677 u114 114),Z5167⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z7107 u25 25) u85 85) u89 89),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,Z1828,(R u123 Z3032 123),Z5436⟩,⟨⟨Z773,(R Z7674 u85 85),Z773,Z773⟩,(R u48 Z2044 48),Z3615,Z5750⟩,⟨(R Z1142 u85 85),(R u48 Z2352 48),Z4861,Z6062⟩⟩,⟨⟨⟨(R u66 Z292 66),Z6570,(R u66 Z292 66),(R u66 Z292 66)⟩,(R u32 Z1582 32),Z2764,Z5242⟩,⟨⟨Z612,Z7257,Z612,Z612⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R u61 (R u57 Z3117 57) 61),Z5539⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z7770,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3758,Z5810⟩,⟨Z1193,(R u48 Z2408 48),Z4953,Z6146⟩⟩,⟨⟨⟨Z356,(R (R Z6782 u25 25) u89 89),Z356,Z356⟩,(R u96 Z1649 96),Z2807,Z5280⟩,⟨⟨(R Z668 u69 69),(R (R Z7438 u25 25) u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1953,(R u112 (R u96 Z3306 96) 112),Z5583⟩,⟨Z989,(R u123 (R u105 Z2227 105) 123),Z3861,Z5870⟩,⟨(R u96 Z1244 96),(R u112 Z2476 112),Z5065,Z6236⟩⟩⟩,⟨⟨⟨⟨Z158,Z6412,Z158,Z158⟩,(R u96 Z1444 96),(R u123 (R u113 Z2616 113) 123),Z5138⟩,⟨⟨(R u66 Z499 66),(R (R Z6960 u25 25) u89 89),(R u66 Z499 66),(R u66 Z499 66)⟩,Z1765,Z2891,Z5380⟩,⟨⟨Z736,(R (R Z7584 u25 25) u89 89),Z736,Z736⟩,Z2013,Z3455,Z5727⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R u112 Z2287 112),Z4769,Z6006⟩⟩,⟨⟨⟨Z187,(R (R Z6498 u25 25) u89 89),Z187,Z187⟩,(R u32 Z1523 32),(R u113 Z2713 113),Z5185⟩,⟨⟨Z548,(R (R Z7123 u25 25) u89 89),Z548,Z548⟩,Z1856,(R u123 (R Z3049 u121 121) 123),Z5463⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7692 u25 25) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2050 48),Z3619,Z5759⟩,⟨(R Z1146 u85 85),(R u48 Z2363 48),Z4875,Z6080⟩⟩,⟨⟨⟨Z308,Z6584,Z308,Z308⟩,(R u32 Z1627 32),Z2774,Z5258⟩,⟨⟨Z617,(R (R Z7343 u25 25) u89 89),Z617,Z617⟩,(R (R Z1919 u69 69) u97 97),(R u61 Z3166 61),Z5547⟩,⟨(R u66 Z923 66),(R (R Z2159 u41 41) u58 58),Z3762,Z5832⟩,⟨(R Z1198 u85 85),(R u112 Z2429 112),Z5001,Z6178⟩⟩,⟨⟨⟨Z366,(R (R Z6807 u25 25) u89 89),Z366,Z366⟩,(R u96 Z1653 96),Z2819,Z5303⟩,⟨⟨Z676,Z7475,Z676,Z676⟩,Z1958,Z3333,Z5603⟩,⟨Z1001,(R u123 (R u105 Z2231 105) 123),Z3874,Z5887⟩,⟨(R Z1333 u58 58),(R u112 Z2481 112),Z5077,Z6274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z6310,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u123 Z1395 123),(R u112 Z2487 112),Z5100⟩,⟨⟨Z380,(R (R Z6831 u25 25) u89 89),Z380,Z380⟩,(R u96 Z1658 96),Z2834,Z5329⟩,⟨⟨Z693,(R (R Z7513 u25 25) u89 89),Z693,Z693⟩,Z1972,Z3394,Z5658⟩,⟨Z1019,(R u48 Z2254 48),Z4733,Z5958⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z6452 u25 25) u85 85) u89 89),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,(R u61 Z1476 61),Z2647,Z5143⟩,⟨⟨(R Z508 u73 73),(R (R Z6984 u25 25) u89 89),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1796,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5410⟩,⟨⟨Z741,(R (R (R Z7633 u25 25) u85 85) u89 89),Z741,Z741⟩,Z2023,Z3510,Z5742⟩,⟨Z1102,(R u105 Z2326 105),Z4799,Z6036⟩⟩,⟨⟨⟨Z263,(R (R Z6520 u25 25) u89 89),Z263,Z263⟩,(R u32 Z1534 32),Z2749,Z5203⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7204 u25 25) u89 89),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1867,(R u123 (R u122 Z3080 122) 123),Z5484⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7701 u25 25) u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2070 112),Z3677,Z5767⟩,⟨Z1161,(R u112 Z2378 112),Z4910,Z6120⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z6616,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,(R u32 Z1638 32),(R Z2782 u114 114),Z5263⟩,⟨⟨Z634,(R (R Z7412 u25 25) u89 89),Z634,Z634⟩,Z1930,(R Z3261 u125 125),Z5562⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R u122 (R u105 Z2170 105) 122),Z3829,Z5849⟩,⟨(R u32 Z1215 32),(R u112 Z2436 112),Z5028,(R (R Z6190 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z6358 u25 25) u89 89),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u32 Z1419 32),(R u123 (R u113 Z2603 113) 123),Z5105⟩,⟨⟨Z403,Z6848,Z403,Z403⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z2862,Z5342⟩,⟨⟨Z706,(R (R Z7518 u25 25) u89 89),Z706,Z706⟩,Z1989,Z3433,Z5692⟩,⟨Z1031,(R u48 Z2261 48),Z4754,Z5974⟩⟩,⟨⟨⟨(R u66 Z180 66),(R Z6464 u85 85),(R u66 Z180 66),(R u66 Z180 66)⟩,(R (R (R Z1514 u85 85) u89 89) u125 125),Z2673,Z5147⟩,⟨⟨Z522,(R (R Z7071 u25 25) u89 89),Z522,Z522⟩,Z1818,(R u122 (R Z2998 u114 114) 122),Z5417⟩,⟨⟨Z749,(R (R (R Z7638 u25 25) u85 85) u89 89),Z749,Z749⟩,Z2028,Z3566,Z5746⟩,⟨Z1119,(R u105 Z2339 105),Z4817,Z6048⟩⟩,⟨⟨⟨(R u66 Z286 66),Z6548,(R u66 Z286 66),(R u66 Z286 66)⟩,(R u96 Z1558 96),(R (R (R Z2757 u50 50) u53 53) u182 182),Z5230⟩,⟨⟨Z590,(R (R Z7239 u25 25) u89 89),Z590,Z590⟩,Z1871,(R u61 (R u57 Z3111 57) 61),Z5511⟩,⟨⟨Z894,(R (R Z7718 u25 25) u89 89),Z894,Z894⟩,(R u105 Z2110 105),Z3716,Z5786⟩,⟨Z1168,(R u48 Z2404 48),Z4926,Z6130⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6737 u25 25) u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1645 96),Z2795,Z5267⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z7434 u25 25) u89 89),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1946,(R u48 (R u32 Z3283 32) 48),Z5579⟩,⟨(R (R Z985 u67 67) u81 81),(R (R Z2212 u41 41) u59 59),Z3858,Z5865⟩,⟨(R u32 Z1221 32),(R u48 Z2465 48),Z5058,Z6210⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z6404 u85 85),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u32 Z1430 32),(R u113 Z2613 113),Z5127⟩,⟨⟨Z472,(R (R Z6921 u25 25) u89 89),Z472,Z472⟩,(R u66 Z1753 66),Z2867,Z5372⟩,⟨⟨Z723,(R (R Z7580 u25 25) u89 89),Z723,Z723⟩,Z1997,Z3451,Z5712⟩,⟨Z1041,(R u112 Z2279 112),Z4763,Z5994⟩⟩,⟨⟨⟨Z184,(R Z6476 u85 85),Z184,Z184⟩,(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z2678 u114 114),Z5178⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R (R Z7118 u25 25) u89 89),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,Z1834,(R u123 Z3044 123),Z5453⟩,⟨⟨Z774,(R (R Z7688 u25 25) u89 89),Z774,Z774⟩,(R u48 Z2045 48),Z3616,Z5751⟩,⟨(R Z1143 u85 85),(R u48 Z2360 48),Z4862,Z6064⟩⟩,⟨⟨⟨Z293,Z6572,Z293,Z293⟩,(R u96 Z1603 96),Z2768,Z5247⟩,⟨⟨Z613,Z7266,Z613,Z613⟩,Z1899,(R u61 (R u57 Z3118 57) 61),Z5540⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3759,Z5813⟩,⟨(R Z1195 u85 85),(R u48 Z2410 48),Z4959,Z6148⟩⟩,⟨⟨⟨Z357,(R Z6794 u85 85),Z357,Z357⟩,(R u96 Z1650 96),(R (R (R Z2810 u51 51) u53 53) u183 183),Z5287⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7439 u25 25) u89 89),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1954,(R u112 (R u96 Z3309 96) 112),Z5585⟩,⟨Z992,(R u105 Z2228 105),Z3862,Z5871⟩,⟨(R u96 Z1245 96),(R u112 Z2478 112),Z5070,Z6238⟩⟩⟩,⟨⟨⟨⟨Z159,Z6416,Z159,Z159⟩,(R u96 Z1445 96),(R u113 Z2617 113),Z5139⟩,⟨⟨(R u66 Z500 66),Z6961,(R u66 Z500 66),(R u66 Z500 66)⟩,Z1770,Z2892,Z5381⟩,⟨⟨Z737,Z7588,Z737,Z737⟩,Z2016,Z3456,Z5728⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z2295,Z4773,Z6008⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6500 u25 25) u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1530 32),(R u113 Z2719 113),Z5186⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7124 u25 25) u89 89),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1860,(R u123 (R Z3051 u121 121) 123),Z5464⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7693 u25 25) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2058 112),Z3620,Z5760⟩,⟨Z1147,(R u48 Z2364 48),Z4900,Z6084⟩⟩,⟨⟨⟨Z309,Z6588,Z309,Z309⟩,(R u32 Z1628 32),Z2775,Z5259⟩,⟨⟨Z618,(R (R Z7344 u25 25) u89 89),Z618,Z618⟩,(R (R Z1920 u69 69) u97 97),(R u61 Z3167 61),Z5548⟩,⟨(R u66 Z926 66),(R Z2162 u58 58),Z3763,Z5833⟩,⟨Z1199,(R u112 Z2430 112),Z5002,Z6180⟩⟩,⟨⟨⟨Z372,(R (R (R Z6818 u25 25) u85 85) u89 89),Z372,Z372⟩,(R u96 Z1654 96),Z2820,Z5304⟩,⟨⟨Z677,(R (R Z7490 u25 25) u89 89),Z677,Z677⟩,Z1959,Z3335,Z5624⟩,⟨Z1005,(R u123 Z2235 123),Z3875,Z5895⟩,⟨(R u122 Z1353 122),(R u112 Z2482 112),Z5078,Z6276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z6326,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u123 Z1404 123),(R u113 Z2511 113),Z5101⟩,⟨⟨Z383,(R (R Z6833 u25 25) u89 89),Z383,Z383⟩,Z1712,Z2835,Z5330⟩,⟨⟨Z694,(R (R Z7514 u25 25) u89 89),Z694,Z694⟩,Z1974,Z3395,Z5671⟩,⟨Z1022,(R u48 Z2255 48),Z4734,Z5962⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z6456 u85 85),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,(R u61 Z1482 61),Z2648,Z5144⟩,⟨⟨Z512,(R (R Z6986 u25 25) u89 89),Z512,Z512⟩,(R (R Z1814 u67 67) u97 97),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5411⟩,⟨⟨Z742,(R (R (R Z7634 u25 25) u85 85) u89 89),Z742,Z742⟩,Z2024,Z3512,Z5743⟩,⟨Z1105,(R u105 Z2328 105),Z4802,Z6040⟩⟩,⟨⟨⟨Z267,Z6536,Z267,Z267⟩,(R u32 Z1535 32),Z2750,Z5211⟩,⟨⟨Z567,(R (R Z7216 u25 25) u89 89),Z567,Z567⟩,Z1868,(R u61 (R u57 Z3106 57) 61),Z5487⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7706 u25 25) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2071 112),Z3708,Z5773⟩,⟨Z1163,(R u112 Z2385 112),Z4911,(R Z6122 u85 85)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6656,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1642 32),(R Z2783 u114 114),Z5264⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z7423 u25 25) u85 85) u89 89),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,Z1931,Z3264,Z5563⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R u122 (R u105 Z2172 105) 122),Z3830,Z5859⟩,⟨(R u32 Z1216 32),(R u48 Z2456 48),Z5035,Z6194⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z6380,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u32 Z1420 32),(R u113 Z2604 113),Z5106⟩,⟨⟨Z405,Z6857,Z405,Z405⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z2864,Z5362⟩,⟨⟨Z719,Z7535,Z719,Z719⟩,Z1990,Z3434,Z5704⟩,⟨Z1036,(R u112 Z2269 112),Z4757,(R Z5982 u85 85)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z6470 u85 85),(R u66 Z181 66),(R u66 Z181 66)⟩,(R (R Z1515 u89 89) u125 125),(R Z2675 u114 114),Z5160⟩,⟨⟨Z531,(R (R Z7084 u25 25) u89 89),Z531,Z531⟩,Z1821,(R u123 Z3030 123),Z5420⟩,⟨⟨Z761,(R (R (R Z7639 u25 25) u85 85) u89 89),Z761,Z761⟩,(R u48 Z2038 48),Z3572,Z5748⟩,⟨Z1121,(R Z2345 u125 125),Z4848,(R Z6056 u85 85)⟩⟩,⟨⟨⟨Z287,Z6552,Z287,Z287⟩,(R u32 Z1575 32),(R (R (R Z2759 u50 50) u53 53) u182 182),Z5236⟩,⟨⟨Z591,(R (R Z7240 u25 25) u89 89),Z591,Z591⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R u61 (R u57 Z3112 57) 61),Z5537⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R (R Z7719 u25 25) u89 89),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3719,Z5787⟩,⟨Z1180,(R u48 Z2405 48),Z4927,Z6132⟩⟩,⟨⟨⟨Z353,(R (R Z6768 u25 25) u89 89),Z353,Z353⟩,(R u96 Z1646 96),Z2796,Z5272⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7435 u25 25) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1950,(R u48 (R u32 Z3284 32) 48),Z5581⟩,⟨(R (R Z986 u67 67) u81 81),(R u123 (R u105 Z2218 105) 123),Z3859,Z5866⟩,⟨(R u96 Z1236 96),(R u48 Z2471 48),Z5062,Z6212⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R Z6408 u25 25) u89 89),(R u66 Z87 66),(R u66 Z87 66)⟩,(R u32 Z1431 32),(R u113 Z2614 113),Z5133⟩,⟨⟨Z475,(R (R Z6935 u25 25) u89 89),Z475,Z475⟩,(R u66 Z1756 66),Z2888,Z5373⟩,⟨⟨Z724,(R (R Z7582 u25 25) u89 89),Z724,Z724⟩,Z2006,Z3452,Z5720⟩,⟨Z1044,(R u112 Z2280 112),Z4767,Z5996⟩⟩,⟨⟨⟨Z185,(R Z6480 u85 85),Z185,Z185⟩,(R u32 Z1521 32),(R Z2680 u114 114),Z5183⟩,⟨⟨Z544,(R (R Z7119 u25 25) u89 89),Z544,Z544⟩,Z1844,(R u123 (R Z3046 u121 121) 123),Z5454⟩,⟨⟨Z775,(R (R Z7689 u25 25) u89 89),Z775,Z775⟩,(R u48 Z2047 48),Z3617,Z5752⟩,⟨(R Z1144 u85 85),(R u48 Z2361 48),Z4863,Z6068⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6578,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1605 96),Z2769,Z5253⟩,⟨⟨Z614,(R (R Z7296 u25 25) u89 89),Z614,Z614⟩,Z1905,(R u61 Z3121 61),Z5541⟩,⟨Z920,Z2136,Z3760,Z5815⟩,⟨(R Z1196 u85 85),(R u48 Z2411 48),Z4965,Z6170⟩⟩,⟨⟨⟨Z359,(R (R Z6795 u25 25) u89 89),Z359,Z359⟩,(R u96 Z1651 96),(R (R (R Z2813 u51 51) u53 53) u183 183),Z5293⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7440 u25 25) u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1955,(R u112 (R u96 Z3310 96) 112),Z5586⟩,⟨Z993,(R u123 (R u105 Z2229 105) 123),Z3863,Z5872⟩,⟨Z1307,(R u112 Z2479 112),Z5071,(R (R Z6250 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6428,Z160,Z160⟩,(R u96 Z1456 96),Z2628,Z5140⟩,⟨⟨Z501,(R (R (R Z6971 u25 25) u85 85) u89 89),Z501,Z501⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R u122 Z2984 122),Z5389⟩,⟨⟨Z738,Z7592,Z738,Z738⟩,Z2018,Z3460,Z5731⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R u61 Z2305 61),Z4774,Z6012⟩⟩,⟨⟨⟨Z247,(R (R Z6504 u25 25) u89 89),Z247,Z247⟩,(R u32 Z1531 32),(R (R Z2731 u85 85) u125 125),Z5189⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7133,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1863,(R (R Z3075 u58 58) u59 59),Z5471⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7697 u25 25) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2061 112),Z3658,Z5764⟩,⟨Z1148,(R u112 Z2375 112),Z4903,Z6102⟩⟩,⟨⟨⟨Z310,Z6606,Z310,Z310⟩,(R u32 Z1629 32),Z2776,Z5260⟩,⟨⟨Z621,(R (R Z7345 u25 25) u89 89),Z621,Z621⟩,(R (R Z1922 u69 69) u97 97),(R Z3184 u58 58),Z5550⟩,⟨(R (R Z931 u81 81) u114 114),(R u122 (R u105 Z2165 105) 122),Z3764,Z5835⟩,⟨(R Z1200 u85 85),(R u112 Z2431 112),Z5007,Z6182⟩⟩,⟨⟨⟨Z377,(R Z6823 u85 85),Z377,Z377⟩,(R u96 Z1655 96),Z2821,Z5305⟩,⟨⟨Z678,(R (R (R Z7501 u25 25) u85 85) u89 89),Z678,Z678⟩,Z1960,Z3337,Z5631⟩,⟨Z1015,(R u48 Z2248 48),Z3878,Z5930⟩,⟨(R Z1354 u89 89),(R u112 Z2483 112),Z5089,Z6294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z6328,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u123 Z1406 123),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z5103⟩,⟨⟨Z386,(R (R Z6834 u25 25) u89 89),Z386,Z386⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),Z2840,Z5336⟩,⟨⟨Z695,(R (R Z7516 u25 25) u89 89),Z695,Z695⟩,Z1976,Z3397,Z5679⟩,⟨Z1024,(R u48 Z2259 48),Z4741,Z5964⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z6460 u85 85),(R u66 Z178 66),(R u66 Z178 66)⟩,(R u61 Z1486 61),(R (R (R Z2651 u50 50) u51 51) u180 180),Z5145⟩,⟨⟨Z518,(R (R Z6987 u25 25) u89 89),Z518,Z518⟩,(R (R Z1815 u67 67) u97 97),(R u122 (R Z2995 u121 121) 122),Z5414⟩,⟨⟨Z745,(R (R (R Z7635 u25 25) u85 85) u89 89),Z745,Z745⟩,Z2025,Z3528,Z5744⟩,⟨Z1107,(R u105 Z2332 105),Z4805,Z6042⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z6538,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,(R u96 Z1548 96),Z2754,Z5217⟩,⟨⟨Z573,(R (R (R Z7227 u25 25) u85 85) u89 89),Z573,Z573⟩,Z1869,(R u61 Z3108 61),Z5505⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7707 u25 25) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2073 112),Z3710,Z5784⟩,⟨Z1164,(R u112 Z2386 112),Z4916,(R Z6124 u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6660,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1643 96),(R Z2786 u114 114),Z5265⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z7428 u85 85),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,Z1934,(R u48 (R u32 Z3274 32) 48),Z5564⟩,⟨Z967,(R u122 Z2182 122),Z3831,Z5862⟩,⟨(R u32 Z1218 32),(R u48 Z2457 48),Z5053,Z6196⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z6384,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u32 Z1425 32),(R u113 Z2605 113),Z5107⟩,⟨⟨Z459,(R (R Z6890 u25 25) u89 89),Z459,Z459⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z2865,Z5368⟩,⟨⟨Z720,(R (R Z7578 u25 25) u89 89),Z720,Z720⟩,Z1993,Z3437,Z5706⟩,⟨Z1037,(R u112 Z2273 112),Z4758,Z5990⟩⟩,⟨⟨⟨(R u66 Z182 66),(R Z6472 u85 85),(R u66 Z182 66),(R u66 Z182 66)⟩,(R (R Z1516 u85 85) u125 125),(R Z2676 u114 114),Z5164⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R (R Z7096 u25 25) u89 89),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,Z1822,(R u123 Z3031 123),Z5422⟩,⟨⟨Z768,(R Z7661 u85 85),Z768,Z768⟩,(R u48 Z2039 48),Z3614,Z5749⟩,⟨Z1140,(R u48 Z2349 48),Z4854,(R (R Z6058 u25 25) u89 89)⟩⟩,⟨⟨⟨Z289,Z6556,Z289,Z289⟩,(R u32 Z1578 32),Z2763,Z5237⟩,⟨⟨Z593,(R (R Z7243 u25 25) u89 89),Z593,Z593⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R u61 Z3115 61),Z5538⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z7723 u25 25) u89 89),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3724,Z5788⟩,⟨Z1191,(R u48 Z2407 48),Z4932,Z6136⟩⟩,⟨⟨⟨Z354,(R Z6781 u85 85),Z354,Z354⟩,(R u96 Z1647 96),Z2797,Z5277⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7436 u25 25) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1951,(R u112 (R u96 Z3300 96) 112),Z5582⟩,⟨(R (R Z988 u67 67) u81 81),(R u105 Z2219 105),Z3860,Z5867⟩,⟨(R u96 Z1238 96),(R u112 Z2475 112),Z5063,Z6216⟩⟩⟩,⟨⟨⟨⟨Z141,Z6410,Z141,Z141⟩,(R u32 Z1432 32),(R u123 (R u113 Z2615 113) 123),Z5137⟩,⟨⟨Z478,(R (R Z6948 u25 25) u89 89),Z478,Z478⟩,(R (R Z1759 u97 97) u114 114),Z2890,Z5374⟩,⟨⟨Z735,(R (R Z7583 u25 25) u89 89),Z735,Z735⟩,Z2007,Z3454,Z5724⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R u112 Z2281 112),Z4768,Z5998⟩⟩,⟨⟨⟨Z186,(R (R Z6494 u25 25) u89 89),Z186,Z186⟩,(R u32 Z1522 32),(R u113 Z2708 113),Z5184⟩,⟨⟨Z545,(R (R Z7120 u25 25) u89 89),Z545,Z545⟩,Z1854,(R u123 (R Z3047 u121 121) 123),Z5459⟩,⟨⟨Z777,(R (R Z7691 u25 25) u89 89),Z777,Z777⟩,(R u48 Z2048 48),Z3618,Z5757⟩,⟨(R Z1145 u85 85),(R u48 Z2362 48),Z4868,Z6078⟩⟩,⟨⟨⟨Z300,Z6580,Z300,Z300⟩,(R u96 Z1606 96),Z2770,Z5257⟩,⟨⟨Z616,(R (R (R Z7332 u25 25) u85 85) u89 89),Z616,Z616⟩,Z1911,Z3158,Z5543⟩,⟨(R u66 Z921 66),Z2154,Z3761,Z5816⟩,⟨(R Z1197 u85 85),(R u112 Z2428 112),Z4981,Z6174⟩⟩,⟨⟨⟨Z360,(R Z6806 u85 85),Z360,Z360⟩,(R u96 Z1652 96),Z2815,Z5298⟩,⟨⟨Z671,Z7455,Z671,Z671⟩,Z1956,Z3331,Z5597⟩,⟨Z999,(R u105 Z2230 105),Z3864,Z5879⟩,⟨Z1321,(R u112 Z2480 112),Z5072,Z6254⟩⟩⟩,⟨⟨⟨⟨Z161,Z6432,Z161,Z161⟩,(R u96 Z1458 96),Z2645,Z5141⟩,⟨⟨(R u66 Z503 66),(R (R Z6982 u25 25) u89 89),(R u66 Z503 66),(R u66 Z503 66)⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R u122 Z2985 122),Z5393⟩,⟨⟨Z739,Z7600,Z739,Z739⟩,Z2019,Z3462,Z5733⟩,⟨Z1095,(R u61 Z2311 61),Z4775,Z6030⟩⟩,⟨⟨⟨Z261,(R (R Z6512 u25 25) u89 89),Z261,Z261⟩,(R u32 Z1532 32),Z2734,Z5192⟩,⟨⟨(R Z561 u73 73),Z7163,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1865,(R Z3077 u59 59),Z5472⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7699 u25 25) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2064 112),Z3672,Z5765⟩,⟨Z1152,(R u112 Z2376 112),Z4904,Z6110⟩⟩,⟨⟨⟨Z320,Z6608,Z320,Z320⟩,(R u32 Z1632 32),Z2780,Z5261⟩,⟨⟨Z622,(R (R Z7348 u25 25) u89 89),Z622,Z622⟩,(R (R Z1923 u69 69) u97 97),(R u122 Z3201 122),Z5555⟩,⟨Z936,(R u105 Z2167 105),Z3827,Z5836⟩,⟨(R u32 Z1209 32),(R u112 Z2432 112),Z5011,Z6184⟩⟩,⟨⟨⟨Z378,(R (R Z6829 u25 25) u89 89),Z378,Z378⟩,(R u96 Z1656 96),Z2822,Z5306⟩,⟨⟨Z679,(R Z7506 u85 85),Z679,Z679⟩,Z1969,Z3339,Z5649⟩,⟨Z1016,(R u48 Z2249 48),Z3879,Z5954⟩,⟨Z1360,(R u112 Z2484 112),Z5091,(R (R Z6306 u25 25) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16405 ok16405)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s19800 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 7453367392674450538516) (lf 1204363) (lf 1204363)) (node (lf 67623924883483) (lf 9224443987032766529578) (lf 67623924883483) (lf 67623924883483)) (lf 8389369885) (lf 3309943)) (node (node (lf 1220755) (lf 891820483057057814) (lf 1220755) (lf 1220755)) (node (lf 1026937276696404162) (lf 9224416987425234813010) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8255266859) (lf 9224038646573628030988)) (node (node (lf 270365) (lf 7453376403172240179226) (lf 270365) (lf 270365)) (lf 61028197523471) (lf 69827243499579) (lf 7453151216593801478158)) (node (node (lf 131403519221903) (lf 1044942872669356070) (lf 131403519221903) (lf 131403519221903)) (lf 121510330671253) (lf 3260709) (lf 9224263827654508593166))) (node (node (node (lf 13423149200) (lf 111060607123476) (lf 13423149200) (lf 13423149200)) (node (lf 8389107757) (lf 9002956971651933814852) (lf 8389107757) (lf 8389107757)) (lf 14967070927) (lf 981891932425502760)) (node (node (lf 954862087519248530) (lf 945866977925742614) (lf 954862087519248530) (lf 954862087519248530)) (lf 114912455614661) (lf 1974385) (lf 8781343810401557757964)) (node (node (lf 3154452519) (lf 765702099425345572) (lf 3154452519) (lf 3154452519)) (lf 8781650092566125297862) (lf 139105067245757) (lf 1107963581577740302)) (node (node (lf 11879686313) (lf 13556596774) (lf 11879686313) (lf 11879686313)) (lf 135804250415303) (lf 3375425) (lf 9224470993237368012814))) (node (node (node (lf 1207006484530167821) (lf 891797393312530454) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819325111) (lf 9224281872839343685702) (lf 12819325111) (lf 12819325111)) (lf 1777873) (lf 1125988427461771284)) (node (node (lf 87421711769747) (lf 16778215446) (lf 87421711769747) (lf 87421711769747)) (lf 1486246157188956235) (lf 66528305913909) (lf 93467883945996)) (node (node (lf 1342130966160048171) (lf 7305793448880598712356) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 16174948553) (lf 1056889) (lf 9224110705267177717774)) (node (node (lf 12416622741) (lf 1126035154961088550) (lf 12416622741) (lf 12416622741)) (lf 14564384921) (lf 3457357) (lf 7453178241490100633620))) (node (node (node (lf 113809185431691) (lf 108856349081622) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515697) (lf 8781596046065551425610) (lf 1515697) (lf 1515697)) (lf 15369543845) (lf 1098993766457311314)) (node (node (lf 121506572230797) (lf 7231889373497756303386) (lf 121506572230797) (lf 121506572230797)) (lf 114912724082885) (lf 1684415537855774774) (lf 8781559983183671934988)) (node (node (lf 103915460059277) (lf 8781596025174830497828) (lf 103915460059277) (lf 103915460059277)) (lf 48933972369429) (lf 3178773) (lf 9076563774274997141518)) (node (node (lf 16577454263) (lf 7748542331546732412970) (lf 16577454263) (lf 16577454263)) (lf 121510733439179) (lf 3195235) (lf 1044916484390043668)))) (node (node (node (node (lf 188431) (lf 9002893894868871446548) (lf 188431) (lf 188431)) (node (lf 138001394393259) (lf 108864805060676) (lf 138001394393259) (lf 138001394393259)) (lf 14832853149) (lf 3244411)) (node (node (lf 1728659) (lf 13153894422) (lf 1728659) (lf 1728659)) (node (lf 5839069255) (lf 9224444009022999085138) (lf 5839069255) (lf 5839069255)) (lf 16040943787) (lf 882782497342144524)) (node (node (lf 1319069) (lf 9002902905366661087258) (lf 1319069) (lf 1319069)) (lf 114912858267791) (lf 139105067163835) (lf 9002677718788222386190)) (node (node (lf 131404458745999) (lf 1107993268392067110) (lf 131404458745999) (lf 131404458745999)) (lf 9003002018649834406036) (lf 3211559) (lf 9224281842053018107918))) (node (node (node (lf 10403029131) (lf 8560235087493820203028) (lf 10403029131) (lf 10403029131)) (node (lf 12685107357) (lf 134153572876356) (lf 12685107357) (lf 12685107357)) (lf 17114587351) (lf 963880284506996808)) (node (node (lf 1253401) (lf 1098989367538040854) (lf 1253401) (lf 1253401)) (lf 14027399367) (lf 1153054011731607728) (lf 6272631652368769122316)) (node (node (lf 57727112241189) (lf 945846087204519972) (lf 57727112241189) (lf 57727112241189)) (lf 8781650092566125265038) (lf 2089087) (lf 7231817309306648477710)) (node (node (lf 16174686377) (lf 1044950569250865190) (lf 16174686377) (lf 16174686377)) (lf 135804653068487) (lf 3227973) (lf 765693303332192276))) (node (node (node (lf 112711552868493) (lf 1125984577425457174) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292335) (lf 9224317901636362715206) (lf 12819292335) (lf 12819292335)) (lf 1925349) (lf 108856349081633)) (node (node (lf 102815008776339) (lf 7453223280784909303834) (lf 102815008776339) (lf 102815008776339)) (lf 8634058124478226456770) (lf 1675407238955171892) (lf 7305793435686459179020)) (node (node (lf 1053944579064430763) (lf 8781532974780047196196) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1522266157846528083) (lf 2105585) (lf 909805195020779534)) (node (node (lf 16443220149) (lf 8560172049193664806954) (lf 16443220149) (lf 16443220149)) (lf 16711885001) (lf 3277139) (lf 9076491719979493965844))) (node (node (node (lf 927837191354318991) (lf 130849265991702) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1663171) (lf 8781695125257353756746) (lf 1663171) (lf 1663171)) (lf 136904835899593) (lf 6272532573176966791180)) (node (node (lf 8117288054694580748428) (lf 8781415875692177211418) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 121509793849485) (lf 1144050661371822294) (lf 115458116829196)) (node (node (lf 846773498580123812) (lf 135250937036836) (lf 846773498580123812) (lf 846773498580123812)) (lf 64327135158293) (lf 3326229) (lf 7748515294555805351950)) (node (node (lf 8120639513) (lf 9002920928561263624234) (lf 8120639513) (lf 8120639513)) (lf 138003676356819) (lf 3342691) (lf 1107966880112754708)))) (node (node (node (node (lf 581655) (lf 7748524305053594992660) (lf 581655) (lf 581655)) (node (lf 138001528610987) (lf 8560199085085080240196) (lf 138001528610987) (lf 138001528610987)) (lf 16980353229) (lf 3416479)) (node (node (lf 1243039680132513813) (lf 1126007667169984534) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 963883583378350274) (lf 137454523727976) (lf 963883583378350274) (lf 963883583378350274)) (lf 1957999) (lf 1044912086343401484)) (node (node (lf 160531650773029) (lf 115459056353306) (lf 160531650773029) (lf 160531650773029)) (lf 113813078204559) (lf 9372081034555501002938) (lf 78067875889166)) (node (node (lf 1071961176731410574) (lf 1044943972181000230) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1761367) (lf 3162411) (lf 9002956941965119864846))) (node (node (node (lf 11476787339) (lf 130851816718356) (lf 11476787339) (lf 11476787339)) (node (lf 16980091061) (lf 9224471022924181962820) (lf 16980091061) (lf 16980091061)) (lf 17114587295) (lf 981901280086278228)) (node (node (lf 14564139161) (lf 1071972167417741334) (lf 14564139161) (lf 14564139161)) (lf 14027399365) (lf 16443662547) (lf 909804095509151756)) (node (node (lf 10920940896786848227366) (lf 7231889378995314442276) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 5436448841) (lf 140204578889967) (lf 9002704740385986658318)) (node (node (lf 102266796671122) (lf 1108000964973576230) (lf 102266796671122) (lf 102266796671122)) (lf 1108007568621101254) (lf 3293511) (lf 945837291111366676))) (node (node (node (lf 918828892453707914) (lf 891802890870751254) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 17114325167) (lf 135253218738246) (lf 17114325167) (lf 17114325167)) (lf 1925315) (lf 1056806)) (node (node (lf 8043618172539877081226) (lf 882790193923670042) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8634058124478159274122) (lf 9298276040563618513108) (lf 8560181039900245147660)) (node (node (lf 1417261) (lf 108862657576996) (lf 1417261) (lf 1417261)) (lf 120410953392339) (lf 3350935) (lf 1098956382188912654)) (node (node (lf 101716973625493) (lf 9076680883258471776298) (lf 101716973625493) (lf 101716973625493)) (lf 67626206978131) (lf 3391835) (lf 7231862348601457147924))) (node (node (node (lf 9731956877) (lf 891806189405683734) (lf 9731956877) (lf 9731956877)) (node (lf 178125984563269) (lf 135253487173706) (lf 178125984563269) (lf 178125984563269)) (lf 1117024664621449384) (lf 78074720927756)) (node (node (lf 17044242358287) (lf 7305793443383040573466) (lf 17044242358287) (lf 17044242358287)) (lf 990906280989720716) (lf 136905775554793) (lf 130851279847436)) (node (node (lf 26941189349415) (lf 891806189405683750) (lf 26941189349415) (lf 26941189349415)) (lf 121510330785989) (lf 3277083) (lf 9002893891570336563214)) (node (node (lf 16711622839) (lf 9002956957358282653738) (lf 16711622839) (lf 16711622839)) (lf 120410684874907) (lf 3285391) (lf 7453250299084138692628)))) (node (node (node (node (lf 13490266257) (lf 9076689878363098628116) (lf 13490266257) (lf 13490266257)) (node (lf 138001260044443) (lf 9224281871739832057924) (lf 138001260044443) (lf 138001260044443)) (lf 6376054863) (lf 954870333587488792)) (node (node (lf 117110136316053) (lf 13288128534) (lf 117110136316053) (lf 117110136316053)) (lf 1646665) (lf 1144046262788374734) (lf 1125976880844029964)) (node (node (lf 98967590600869) (lf 130852219371546) (lf 98967590600869) (lf 98967590600869)) (lf 131406606491847) (lf 2072701) (lf 945833992576483342)) (node (node (lf 11879702701) (lf 1107994367903711270) (lf 11879702701) (lf 11879702701)) (lf 65426781003799) (lf 3326251) (lf 134149948997646))) (node (node (node (lf 13624500363) (lf 9224443974938138624020) (lf 13624500363) (lf 13624500363)) (node (lf 4228341807) (lf 111063962566726) (lf 4228341807) (lf 4228341807)) (lf 1827025) (lf 9150503880653881835548)) (node (node (lf 1270046982769180699) (lf 1071984262045827094) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1663051) (lf 2023667) (lf 1107962482066243596)) (node (node (lf 128105521160357) (lf 93469494558756) (lf 128105521160357) (lf 128105521160357)) (lf 14027448465) (lf 9445881521099733975230) (lf 7231862345302922264590)) (node (node (lf 133053390700690) (lf 15972810790) (lf 133053390700690) (lf 133053390700690)) (lf 8120901657) (lf 3244363) (lf 1107966880112623636))) (node (node (node (lf 43432789811215) (lf 1071946878649925654) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564857) (lf 9224471024023693590598) (lf 1564857) (lf 1564857)) (lf 15638241477) (lf 135247849373729)) (node (node (lf 85837127663781805736230924) (lf 1044919782924927002) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 51132458688525) (lf 2023543) (lf 9076689873965052117004)) (node (node (lf 97318390292645) (lf 9002920925262728740900) (lf 97318390292645) (lf 97318390292645)) (lf 8929206032956583854226) (lf 3244301) (lf 7453250295785603809294)) (node (node (lf 9002857885867424645268) (lf 108863060230186) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 50033349713947) (lf 3473761) (lf 882786895388786708))) (node (node (node (lf 11879456909) (lf 11408850966) (lf 11879456909) (lf 11879456909)) (node (lf 125908377247941) (lf 9224480033421971603530) (lf 125908377247941) (lf 125908377247941)) (lf 8255299691) (lf 7748299120674179547148)) (node (node (lf 122608365592719) (lf 8781532969282489057306) (lf 122608365592719) (lf 122608365592719)) (lf 52232104534087) (lf 9445854497302812360888) (lf 5682263785514463297550)) (node (node (lf 61026049777679) (lf 1125993373518610470) (lf 61026049777679) (lf 61026049777679)) (lf 117112149942421) (lf 3359007) (lf 7748524301755060109326)) (node (node (lf 12416524441) (lf 130853293113386) (lf 12416524441) (lf 12416524441)) (lf 9224371956933029609626) (lf 3342709) (lf 8781415872393642328084))))) (node (node (node (node (node (lf 1597579) (lf 7748515297854340235284) (lf 1597579) (lf 1597579)) (node (lf 12685107371) (lf 9224471008630530801706) (lf 12685107371) (lf 12685107371)) (lf 14832853205) (lf 3449251)) (node (node (lf 14161191059) (lf 909834881834975254) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276964839618) (lf 130855977467986) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7181262891) (lf 738667307118805004)) (node (node (lf 270361) (lf 7748524308352129875994) (lf 270361) (lf 270361)) (lf 114912858300615) (lf 13946306041455445885018) (lf 7748299121773691174926)) (node (node (lf 105015105904783) (lf 13153894438) (lf 105015105904783) (lf 105015105904783)) (lf 134704470204565) (lf 3309861) (lf 7748542316153569624078))) (node (node (node (lf 13423149208) (lf 8781559987581718446100) (lf 13423149208) (lf 13423149208)) (node (lf 8389107741) (lf 9224317900536851087428) (lf 8389107741) (lf 8389107741)) (lf 17114587355) (lf 954870335063883822)) (node (node (lf 30238650343447) (lf 1044946171204288534) (lf 30238650343447) (lf 30238650343447)) (lf 119310502125765) (lf 132507192074417) (lf 9076491715581447454732)) (node (node (lf 3691372583) (lf 882795691481808932) (lf 3691372583) (lf 3691372583)) (lf 8191291231262545068174) (lf 1153060609606975676) (lf 1125977980355657742)) (node (node (lf 11879686289) (lf 1071967769371164710) (lf 11879686289) (lf 11879686289)) (lf 122609976631495) (lf 3440961) (lf 693635708220522516))) (node (node (node (lf 95117487743115) (lf 945840589646282774) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819325103) (lf 115462009143366) (lf 12819325103) (lf 12819325103)) (lf 1777825) (lf 107760797122582)) (node (node (lf 102815008792731) (lf 1126030756914511894) (lf 102815008792731) (lf 102815008792731)) (lf 1486246157188972619) (lf 68727329169461) (lf 8781415867995595816972)) (node (node (lf 1342130966965354539) (lf 7453367401470543560740) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 14027399313) (lf 2105599) (lf 765690004797440014)) (node (node (lf 16443187381) (lf 7305793452179133595690) (lf 16443187381) (lf 16443187381)) (lf 14564368585) (lf 3490125) (lf 7748326146669990330388))) (node (node (node (lf 783713206245908618) (lf 111055640772630) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9445588753034933305504) (lf 9002956974950468698186) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1908841) (lf 639588114377064460)) (node (node (lf 103914386137229) (lf 7305676349792728727578) (lf 103914386137229) (lf 103914386137229)) (lf 114912724082829) (lf 140204444672183) (lf 9002920912068589207564)) (node (node (lf 97318390243469) (lf 9002956954059747770404) (lf 97318390243469) (lf 97318390243469)) (lf 64327672045651) (lf 3227925) (lf 9224137726864941989902)) (node (node (lf 135252682408119) (lf 8560199070791429079082) (lf 135252682408119) (lf 135252682408119)) (lf 138003542139091) (lf 3228003) (lf 9932423188)))) (node (node (node (node (lf 319503) (lf 9076680871163843870740) (lf 319503) (lf 319503)) (node (lf 12819325099) (lf 9002902928456405270596) (lf 12819325099) (lf 12819325099)) (lf 14832804045) (lf 3277179)) (node (node (lf 1220629) (lf 1071964470836232214) (lf 1220629) (lf 1220629)) (node (lf 5839118407) (lf 9224471030620763357266) (lf 5839118407) (lf 5839118407)) (lf 16846250187) (lf 891789696731103244)) (node (node (lf 1319065) (lf 9224263834251578359834) (lf 1319065) (lf 1319065)) (lf 131405666967695) (lf 139105067032763) (lf 9224038647673139658766)) (node (node (lf 855780697969082510) (lf 1126007667169984550) (lf 855780697969082510) (lf 855780697969082510)) (lf 9002984002601856041108) (lf 3227943) (lf 8560235084195285319694))) (node (node (node (lf 11476770955) (lf 115458653700116) (lf 11476770955) (lf 11476770955)) (node (lf 16980091067) (lf 137452107808836) (lf 16980091067) (lf 16980091067)) (lf 14967038111) (lf 963882483530252364)) (node (node (lf 10330573028833030774806) (lf 1107996566926999574) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 14564270279) (lf 1153054011328954544) (lf 90169349013516)) (node (node (lf 57727649128485) (lf 11006165028) (lf 57727649128485) (lf 57727649128485)) (lf 8781650092016033906830) (lf 69827243729007) (lf 7305604285601620901902)) (node (node (lf 16174686353) (lf 14093533222) (lf 16174686353) (lf 16174686353)) (lf 999917878962176198) (lf 3260741) (lf 882786895388655636))) (node (node (node (lf 774704907479523466) (lf 90162503909398) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819292319) (lf 127556637229126) (lf 12819292319) (lf 12819292319)) (lf 1990885) (lf 108860308766758)) (node (node (lf 120409073901723) (lf 7748371185964799000602) (lf 120409073901723) (lf 120409073901723)) (lf 8043708269824413548682) (lf 139104664576181) (lf 7748515293456293724172)) (node (node (lf 1053937981860438154) (lf 9002893903664964468772) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 185823237144659) (lf 3187075) (lf 945833992576614414)) (node (node (lf 12148056213) (lf 107763548586026) (lf 12148056213) (lf 12148056213)) (lf 14564270233) (lf 3293523) (lf 9224065672569438814228))) (node (node (node (lf 927837191354310794) (lf 135247849373718) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1728707) (lf 9224416983027188301898) (lf 1728707) (lf 1728707)) (lf 136904835899561) (lf 7305550241306580729868)) (node (node (lf 8117414157133615939732) (lf 9002776804577094483994) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 121509793800333) (lf 1144050661371822262) (lf 8781596011980690964492)) (node (node (lf 846773498580123788) (lf 137449960325156) (lf 846773498580123788) (lf 846773498580123788)) (lf 48933972254741) (lf 3424537) (lf 8560172033800502018062)) (node (node (lf 12416639157) (lf 9224281857446180896810) (lf 12416639157) (lf 12416639157)) (lf 122610245066907) (lf 3211625) (lf 1125981278890672148)))) (node (node (node (node (lf 581671) (lf 108861583835156) (lf 581671) (lf 581671)) (node (lf 12550758555) (lf 111063828348996) (lf 12550758555) (lf 12550758555)) (lf 14832738461) (lf 3506557)) (node (node (lf 99516071190675) (lf 909835981346619414) (lf 99516071190675) (lf 99516071190675)) (node (lf 113263121064130) (lf 137454926381166) (lf 113263121064130) (lf 113263121064130)) (lf 69826438094895) (lf 9395421196)) (node (node (lf 160532187643941) (lf 9002956948562189631514) (lf 160532187643941) (lf 160532187643941)) (lf 131406606491851) (lf 9372081034554964132026) (lf 882783596853772302)) (node (node (lf 1071961176664260750) (lf 13288128550) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 65426915254355) (lf 3195179) (lf 9224317870850037137422))) (node (node (node (lf 13624270987) (lf 134150351650836) (lf 13624270987) (lf 13624270987)) (node (lf 12684992669) (lf 9224480030123436720196) (lf 12684992669) (lf 12684992669)) (lf 106390194915959185433296928) (lf 1117009268907638868)) (node (node (lf 972878685320454292) (lf 1098993765584617494) (lf 972878685320454292) (lf 972878685320454292)) (lf 14564270277) (lf 2007283) (lf 945832893064986636)) (node (node (lf 11879653541) (lf 7305676355290286866468) (lf 11879653541) (lf 11879653541)) (lf 14027448525) (lf 140204578889951) (lf 9224065669270903930894)) (node (node (lf 133053390700724) (lf 1126015363751493670) (lf 133053390700724) (lf 133053390700724)) (lf 1108007568553951430) (lf 3457353) (lf 9932292116))) (node (node (node (lf 918828892453732493) (lf 909817289648668694) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325151) (lf 137452242026566) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 2105382)) (node (node (lf 1286173) (lf 891797393312628762) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 9298276040563618513076) (lf 108861046964236)) (node (node (lf 26941055131661) (lf 7748542328248197529636) (lf 26941055131661) (lf 26941055131661)) (lf 8929206034056162730178) (lf 3514795) (lf 1125977980355788814)) (node (node (lf 134702591025317) (lf 9224254835848416624682) (lf 134702591025317) (lf 134702591025317)) (lf 51133398278171) (lf 3318163) (lf 7453223277486374420500))) (node (node (node (lf 97316511015053) (lf 909820588183601174) (lf 97316511015053) (lf 97316511015053)) (node (lf 178126521434181) (lf 137452510462026) (lf 178126521434181) (lf 178126521434181)) (lf 1080992018976014504) (lf 9224011624975863758860)) (node (node (lf 86441664369572614550765582) (lf 7453367395972985421850) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1695823) (lf 136905775554777) (lf 137448349712396)) (node (node (lf 25841409253391) (lf 909820588183601190) (lf 25841409253391) (lf 25841409253391)) (lf 134705007206611) (lf 3293467) (lf 9076680867865308987406)) (node (node (lf 12416622761) (lf 9224317886243199926314) (lf 12416622761) (lf 12416622761)) (lf 138003407855771) (lf 3482023) (lf 7748398204264028389396)))) (node (node (node (node (lf 13490266265) (lf 9224263830953043476500) (lf 13490266265) (lf 13490266265)) (node (lf 9224227824150619963546) (lf 8560235113882099269700) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8523604055) (lf 963877532842246168)) (node (node (lf 810733705035423890) (lf 1071965570347876374) (lf 810733705035423890) (lf 810733705035423890)) (lf 57729259987013) (lf 1144046262788374702) (lf 693631310979350540)) (node (node (lf 125355869667493) (lf 134150754304026) (lf 125355869667493) (lf 125355869667493)) (lf 122609439662223) (lf 14020102025499227422780) (lf 1044913185855029262)) (node (node (lf 11879702697) (lf 1126008766681628710) (lf 11879702697) (lf 11879702697)) (lf 65426780905495) (lf 3506477) (lf 137448483930126))) (node (node (node (lf 7453250302387237781643) (lf 84664945688598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228309039) (lf 8781560015069509140550) (lf 4228309039) (lf 4228309039)) (lf 1826977) (lf 9150539909450900865052)) (node (node (lf 1270064574955225115) (lf 15972810774) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 50033081294923) (lf 16846315731) (lf 1125976880844161036)) (node (node (lf 15637749925) (lf 8781415881189735350308) (lf 15637749925) (lf 15637749925)) (lf 14027432137) (lf 9445881518900173848766) (lf 7453223274187839537166)) (node (node (lf 1482805) (lf 16375513126) (lf 1482805) (lf 1482805)) (lf 14564384981) (lf 3293515) (lf 6272586620770541846548))) (node (node (node (lf 5301854223) (lf 1098968476816801814) (lf 5301854223) (lf 5301854223)) (node (lf 1564849) (lf 9224480031222948347974) (lf 1564849) (lf 1564849)) (lf 15638241445) (lf 135248588226598)) (node (node (lf 86322065875085) (lf 10335076378) (lf 86322065875085) (lf 86322065875085)) (lf 44535388872717) (lf 1684415537923154006) (lf 9224263826554996965388)) (node (node (lf 97318390292621) (lf 9076707901557701165092) (lf 97318390292621) (lf 97318390292621)) (lf 8929206034056095482002) (lf 3293453) (lf 7748398200965493506062)) (node (node (lf 1499191) (lf 8781541985277836836906) (lf 1499191) (lf 1499191)) (lf 67626072694811) (lf 3514795) (lf 891794094777745428))) (node (node (node (lf 14026940557) (lf 1071950177184858134) (lf 14026940557) (lf 14026940557)) (node (lf 8412670172896167502018) (lf 127557442535506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449960523) (lf 8559955859918876213260)) (node (node (lf 999903581619609754) (lf 9002893898167406329882) (lf 999903581619609754) (lf 999903581619609754)) (lf 61028197556295) (lf 9445854497302812229816) (lf 6051198666989325418510)) (node (node (lf 91277957943850287122137102) (lf 891820483057057830) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 134704738771141) (lf 3178789) (lf 108861181181966)) (node (node (lf 16711622825) (lf 134151828045866) (lf 16711622825) (lf 16711622825)) (lf 6241869901) (lf 3211639) (lf 9002776801278559600660))))) (node (node (node (node (node (lf 1597587) (lf 107762072190996) (lf 1597587) (lf 1597587)) (node (lf 12685107355) (lf 7453376426261984362564) (lf 12685107355) (lf 12685107355)) (lf 14832853197) (lf 3187075)) (node (node (lf 1269907) (lf 945863679390810134) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 134154512400466) (lf 1630279) (lf 1630279)) (lf 16846282987) (lf 76968364261388)) (node (node (lf 270353) (lf 8560181047596826542106) (lf 270353) (lf 270353)) (lf 114912858300559) (lf 13946297033705294348346) (lf 81373390077966)) (node (node (lf 131404458746027) (lf 1071964470836232230) (lf 131404458746027) (lf 131404458746027)) (lf 9003002018649834406084) (lf 3326245) (lf 111060204470286))) (node (node (node (lf 109962438312080) (lf 9002920916466635718676) (lf 109962438312080) (lf 109962438312080)) (node (lf 12685107381) (lf 127556503011396) (lf 12685107381) (lf 12685107381)) (lf 14967070879) (lf 963877534318641198)) (node (node (lf 5838675991) (lf 13556596758) (lf 5838675991) (lf 5838675991)) (lf 128106595147973) (lf 132507191877809) (lf 9224065668171392303116)) (node (node (lf 1324087980348211239) (lf 891802890870767652) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8781587041621250719886) (lf 1153060609606779068) (lf 6051225688587089690638)) (node (node (lf 16174686381) (lf 1098989367538040870) (lf 16174686381) (lf 16174686381)) (lf 135804653068499) (lf 3522881) (lf 738671705165316116))) (node (node (node (lf 95118293049483) (lf 10334978070) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819325087) (lf 8781596043866528170054) (lf 12819325087) (lf 12819325087)) (lf 9445732885817342951584) (lf 1318934)) (node (node (lf 102814874558611) (lf 738675003834531866) (lf 102814874558611) (lf 102814874558611)) (lf 113813212455051) (lf 1675407239156768852) (lf 9002776796880513089548)) (node (node (lf 1342130966965370923) (lf 7748515306650433257508) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 16174948497) (lf 2105597) (lf 882783596853903374)) (node (node (lf 12685058213) (lf 7453367404769078444074) (lf 12685058213) (lf 12685058213)) (lf 16711885013) (lf 3162451) (lf 84672327663636))) (node (node (node (lf 927828394321764490) (lf 115454224154646) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1614019) (lf 9224317903835385970762) (lf 1614019) (lf 1614019)) (lf 1621361844068098120) (lf 6051171644292049518604)) (node (node (lf 121506572181645) (lf 8560054946807259938842) (lf 121506572181645) (lf 121506572181645)) (lf 121509793849541) (lf 136905775308983) (lf 9224281840953506480140)) (node (node (lf 103915460010125) (lf 9224317882944665042980) (lf 103915460010125) (lf 103915460010125)) (lf 64327135158341) (lf 3277077) (lf 7305793436785970806798)) (node (node (lf 1515577) (lf 111062083518506) (lf 1515577) (lf 1515577)) (lf 138003542139083) (lf 3260771) (lf 1071938082556919828)))) (node (node (node (node (lf 581647) (lf 9224254823753788719124) (lf 581647) (lf 581647)) (node (lf 12819325083) (lf 9224263857341322543172) (lf 12819325083) (lf 12819325083)) (lf 16980353237) (lf 3342715)) (node (node (lf 1243039678521868309) (lf 1098986069003108374) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1468220762757857351) (lf 130857453863016) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16846250155) (lf 909804095509020684)) (node (node (lf 1319057) (lf 111061009776666) (lf 1319057) (lf 1319057)) (lf 122609439695047) (lf 9372081034555501134042) (lf 693632409685639182)) (node (node (lf 1071961176731410602) (lf 909835981346619430) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 9003002017000365523092) (lf 3424553) (lf 115458251046926))) (node (node (node (lf 13624254603) (lf 9224317874148572020756) (lf 13624254603) (lf 13624254603)) (node (lf 12685058221) (lf 9224444001326417690692) (lf 12685058221) (lf 12685058221)) (lf 17114587343) (lf 963883583041880142)) (node (node (lf 12416393365) (lf 1126010965704917014) (lf 12416393365) (lf 12416393365)) (lf 15638012103) (lf 16577896691) (lf 765688905285812236)) (node (node (lf 57728185999397) (lf 1107975676205776932) (lf 57728185999397) (lf 57728185999397)) (lf 5436465229) (lf 69827243663455) (lf 7453178238191565750286)) (node (node (lf 12550856885) (lf 1071972167417741350) (lf 12550856885) (lf 12550856885)) (lf 1108007568621101266) (lf 3293509) (lf 891794094777614356))) (node (node (node (lf 918820095555379338) (lf 765702099425329174) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 17114325175) (lf 130855172161606) (lf 17114325175) (lf 17114325175)) (lf 1876163) (lf 311329)) (node (node (lf 6862900449933387776138) (lf 90170288537626) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8634004080183119200394) (lf 139104664461493) (lf 9002893890470824935436)) (node (node (lf 1053944578930204810) (lf 9076680879959936892964) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 185823505580115) (lf 3219847) (lf 9529769998)) (node (node (lf 16443154597) (lf 8781532978078582079530) (lf 16443154597) (lf 16443154597)) (lf 16711884953) (lf 3342675) (lf 738671705299648532))) (node (node (node (lf 10035244966473436872716) (lf 137447141064726) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1613893) (lf 130855440597066) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 7748272099076415275020)) (node (node (lf 8117414157133615939724) (lf 9076563780872066908186) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 990906280989769924) (lf 1144050111280234678) (lf 9002956940865608237068)) (node (node (lf 846773498580074636) (lf 9224443983734231646244) (lf 846773498580074636) (lf 846773498580074636)) (lf 64327135043605) (lf 3490073) (lf 107761669537806)) (node (node (lf 12416639145) (lf 115460130095146) (lf 12416639145) (lf 12416639145)) (lf 138003676356811) (lf 3211631) (lf 7231889370199221420052)))) (node (node (node (node (lf 11342651537) (lf 8781541973183208931348) (lf 11342651537) (lf 11342651537)) (node (lf 16845856939) (lf 9002920942854914785348) (lf 16845856939) (lf 16845856939)) (lf 16980353181) (lf 3383707)) (node (node (lf 99516339626131) (lf 945864778902454294) (lf 99516339626131) (lf 99516339626131)) (node (lf 117661167575234) (lf 135256305746036) (lf 117661167575234) (lf 117661167575234)) (lf 13503584176538449985582) (lf 1071933684510277644)) (node (node (lf 160532187676709) (lf 127553684439066) (lf 160532187676709) (lf 160532187676709)) (lf 122609439694991) (lf 9298289549712696230074) (lf 891790796242731022)) (node (node (lf 3288719401) (lf 1071965570347876390) (lf 3288719401) (lf 3288719401)) (lf 65426781003847) (lf 3244331) (lf 127552879132686))) (node (node (node (lf 11476885643) (lf 135249863294996) (lf 11476885643) (lf 11476885643)) (node (lf 16980091053) (lf 7748542346939895201862) (lf 16980091053) (lf 16980091053)) (lf 1827037) (lf 981902379597906006)) (node (node (lf 1269787) (lf 1126015363751493654) (lf 1269787) (lf 1269787)) (lf 15638012101) (lf 16846348531) (lf 9395552268)) (node (node (lf 128104984289445) (lf 7453250307880231714852) (lf 128104984289445) (lf 128104984289445)) (lf 14027448521) (lf 140204578889919) (lf 738668406764765198)) (node (node (lf 133053122248850) (lf 15570108454) (lf 133053122248850) (lf 133053122248850)) (lf 5973401685) (lf 3162443) (lf 1071938082556788756))) (node (node (node (lf 1171471) (lf 945846087204503574) (lf 1171471) (lf 1171471)) (node (lf 96718788214909369626001440) (lf 9003083073541012045894) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 133056612303042) (lf 130849265991713)) (node (node (lf 15944730714125) (lf 909811792090546202) (lf 15944730714125) (lf 15944730714125)) (lf 51132458688581) (lf 9150688575524852891828) (lf 8781541968785162420236)) (node (node (lf 24741897609229) (lf 111061680865316) (lf 24741897609229) (lf 24741897609229)) (lf 8043744303020015894674) (lf 3547567) (lf 7231889366900686536718)) (node (node (lf 103915996881045) (lf 7453376411968333201450) (lf 103915996881045) (lf 103915996881045)) (lf 52232909905947) (lf 3375457) (lf 7748371182666264117268))) (node (node (node (lf 11879456911) (lf 945849385739436054) (lf 11879456911) (lf 11879456911)) (node (lf 178126521466949) (lf 9224444004624952574026) (lf 178126521466949) (lf 178126521466949)) (lf 1117020815994978472) (lf 666609712141336588)) (node (node (lf 105014032031887) (lf 7748515301152875118618) (lf 105014032031887) (lf 105014032031887)) (lf 61028331806795) (lf 136905775554745) (lf 9224470992137856385036)) (node (node (lf 61026049810471) (lf 11408850982) (lf 61026049810471) (lf 61026049810471)) (lf 121510330785941) (lf 3326235) (lf 9224254820455253835790)) (node (node (lf 12416622745) (lf 127554758180906) (lf 12416622745) (lf 12416622745)) (lf 8191345281055680184474) (lf 3178869) (lf 8560054943508725055508)))) (node (node (node (node (lf 11275534480) (lf 7748542319452104507412) (lf 11275534480) (lf 11275534480)) (node (lf 4094124085) (lf 115461874925636) (lf 4094124085) (lf 4094124085)) (lf 6375989279) (lf 963877533244899358)) (node (node (lf 954848893111279762) (lf 1098987168514752534) (lf 954848893111279762) (lf 954848893111279762)) (lf 57730333745221) (lf 1080995317913600174) (lf 7305604284502109274124)) (node (node (lf 125356406538405) (lf 135250265948186) (lf 125356406538405) (lf 125356406538405)) (lf 131405532684431) (lf 14020102025498824769596) (lf 9529638926)) (node (node (lf 11879702673) (lf 945866977925742630) (lf 11879702673) (lf 11879702673)) (lf 103367511432038939215052822) (lf 3359023) (lf 9003083042754686468110))) (node (node (node (lf 1155085) (lf 765696601867108374) (lf 1155085) (lf 1155085)) (node (lf 4228243487) (lf 9002920943954426413126) (lf 4228243487) (lf 4228243487)) (lf 1810649) (lf 882786895388745748)) (node (node (lf 1270064576834273307) (lf 16375513110) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1486237360290627659) (lf 2056435) (lf 7305676342096147333132)) (node (node (lf 1044936280432255140) (lf 9002776810074652622884) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 16174948557) (lf 1056895) (lf 90169483231246)) (node (node (lf 64324987297813) (lf 16509747238) (lf 64324987297813) (lf 64324987297813)) (lf 14564384969) (lf 3342667) (lf 7231817312605183361044))) (node (node (node (lf 43433863667727) (lf 1125990074983677974) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548473) (lf 8560235117180634153034) (lf 1548473) (lf 1548473)) (lf 16443547845) (lf 909835981346619425)) (node (node (lf 121506572230805) (lf 1107970178647638042) (lf 121506572230805) (lf 121506572230805)) (lf 12249052440094493458444) (lf 1684415537923153974) (lf 8560199054298754662412)) (node (node (lf 103915460059301) (lf 9224281854147646013476) (lf 103915460059301) (lf 103915460059301)) (lf 1744981) (lf 3375377) (lf 93468018163726)) (node (node (lf 65424633159703) (lf 9002902914162754109482) (lf 65424633159703) (lf 65424633159703)) (lf 67626072629275) (lf 3539297) (lf 909808493555662868))) (node (node (node (lf 7674638256168252850316) (lf 1098971775351734294) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 954875284611965122) (lf 8781695129655400267858) (lf 954875284611965122) (lf 954875284611965122)) (lf 7449960491) (lf 8781316788803793485836)) (node (node (lf 999903581619609742) (lf 9076680874462378754074) (lf 999903581619609742) (lf 999903581619609742)) (lf 43435743043599) (lf 9445854497302006923448) (lf 7231790287708884205582)) (node (node (lf 97318524510351) (lf 909834881834975270) (lf 97318524510351) (lf 97318524510351)) (lf 119311307415701) (lf 3195173) (lf 8781541969884674048014)) (node (node (lf 16711622809) (lf 135251339690026) (lf 16711622809) (lf 16711622809)) (lf 6241820749) (lf 3252619) (lf 9076563777573532024852))))) (node (node (node (node (node (lf 13020315786) (lf 8781532965983954173972) (lf 13020315786) (lf 13020315786)) (node (lf 16845873339) (lf 7748524331441874059332) (lf 16845873339) (lf 16845873339)) (lf 16980353243) (lf 3219847)) (node (node (lf 14161240211) (lf 1044942872669356054) (lf 14161240211) (lf 14161240211)) (node (lf 5302198343) (lf 137453047332946) (lf 5302198343) (lf 5302198343)) (lf 16040943819) (lf 765688905285681164)) (node (node (lf 1319071) (lf 108861986488346) (lf 1319071) (lf 1319071)) (lf 131405666967751) (lf 13946306040904549089338) (lf 8781316789903305113614)) (node (node (lf 131403384971407) (lf 1098986069003108390) (lf 131403384971407) (lf 131403384971407)) (lf 8117540287063797563540) (lf 3162407) (lf 9002920913168100835342))) (node (node (node (lf 9597722763) (lf 9224281845351552991252) (lf 9597722763) (lf 9597722763)) (node (lf 12685107373) (lf 130855037943876) (lf 12685107373) (lf 12685107373)) (lf 14967038159) (lf 963877534855512118)) (node (node (lf 3691241495) (lf 1071967769371164694) (lf 3691241495) (lf 3691241495)) (lf 13490512069) (lf 132506789224625) (lf 738667307253137420)) (node (node (lf 1384489) (lf 909817289648685092) (lf 1384489) (lf 1384489)) (lf 8781650092566125297806) (lf 1153060609204125884) (lf 693632410490978318)) (node (node (lf 11879653521) (lf 1126010965704917030) (lf 11879653521) (lf 11879653521)) (lf 135804116164807) (lf 3178821) (lf 81366410772500))) (node (node (node (lf 95118293082253) (lf 1071941381091704854) (lf 95118293082253) (lf 95118293082253)) (node (lf 17114325179) (lf 9002956972751445442630) (lf 17114325179) (lf 17114325179)) (lf 2900074) (lf 2105366)) (node (node (lf 102814874558603) (lf 6272631660065350516762) (lf 102814874558603) (lf 102814874558603)) (lf 129207314784459) (lf 1675405039931916340) (lf 9224137725765430362124)) (node (node (lf 837765199746654346) (lf 107763145932836) (lf 837765199746654346) (lf 837765199746654346)) (lf 1728595) (lf 2105593) (lf 891790796242862094)) (node (node (lf 12685058197) (lf 7748515309948968140842) (lf 12685058197) (lf 12685058197)) (lf 14564368537) (lf 3227987) (lf 9002704743684521541652))) (node (node (node (lf 927837190414786698) (lf 311318) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1630403) (lf 127556905664586) (lf 1630403) (lf 1630403)) (lf 136905372803301) (lf 639588115450806284)) (node (node (lf 6936696433977169445004) (lf 93468823470106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 112713566560397) (lf 140204310192311) (lf 8560235083095773691916)) (node (node (lf 6936768500368374268044) (lf 130852890460196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 46734814781461) (lf 3293461) (lf 7453367389375915655182)) (node (node (lf 3825639465) (lf 8781559999676346351658) (lf 3825639465) (lf 3825639465)) (lf 122610245066955) (lf 3309923) (lf 1098959680723795988)))) (node (node (node (node (lf 319511) (lf 7453376399873705295892) (lf 319511) (lf 319511)) (node (lf 16845889723) (lf 7748542345840383574084) (lf 16845889723) (lf 16845889723)) (lf 14832803997) (lf 3391869)) (node (node (lf 1243039680132481045) (lf 1107993268392067094) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 118211393167559) (lf 134155988795496) (lf 118211393167559) (lf 118211393167559)) (lf 15772246187) (lf 945832893064855564)) (node (node (lf 1351717) (lf 8781559990880253329434) (lf 1351717) (lf 1351717)) (lf 131405532717255) (lf 9372081034555501134010) (lf 738668406630432782)) (node (node (lf 1071953480082866318) (lf 945864778902454310) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 9003002018649834291348) (lf 3506473) (lf 8781596013080202592270))) (node (node (node (lf 10403045515) (lf 8781695095570539806740) (lf 10403045515) (lf 10403045515)) (node (lf 12685058205) (lf 9076897070334237114436) (lf 12685058205) (lf 12685058205)) (lf 14966972575) (lf 963886881576763476)) (node (node (lf 14563877013) (lf 14093533206) (lf 14563877013) (lf 14563877013)) (lf 128107132035269) (lf 16846332147) (lf 891789696731234316)) (node (node (lf 10920724719606218145828) (lf 1125990074983694372) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5436465169) (lf 69827243663423) (lf 8781343811501069385742)) (node (node (lf 16308986003) (lf 1098993765584617510) (lf 16308986003) (lf 16308986003)) (lf 1108004270019068102) (lf 3342661) (lf 909808493555531796))) (node (node (node (lf 918828891648401546) (lf 882795691481792534) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226783) (lf 134153707094086) (lf 12819226783) (lf 12819226783)) (lf 1990891) (lf 1318950)) (node (node (lf 8043618171440365453450) (lf 9224110711864247484442) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8634058123378647646346) (lf 139104664330421) (lf 7453376395475658784780)) (node (node (lf 1053944579064422538) (lf 9224254832549881741348) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 185823505596499) (lf 3252619) (lf 1071934784022036494)) (node (node (lf 16443154581) (lf 9002893906963499352106) (lf 16443154581) (lf 16443154581)) (lf 1794139) (lf 3359063) (lf 6272631656766815633428))) (node (node (node (lf 10035389090458612408334) (lf 882798990016725014) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 46734412161093) (lf 134153975529546) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621449416) (lf 8559928838321111941132)) (node (node (lf 8117414157133615890572) (lf 9224137733462011756570) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 990906280989769868) (lf 66528440393833) (lf 9224317869750525509644)) (node (node (lf 1433647) (lf 882798990016725030) (lf 1433647) (lf 1433647)) (lf 119311307530437) (lf 3244315) (lf 8781532962685419290638)) (node (node (lf 12416639129) (lf 8781596028473365381162) (lf 12416639129) (lf 12416639129)) (lf 138003407855819) (lf 3244399) (lf 7305676346494193844244)))) (node (node (node (node (lf 13490135185) (lf 9002902902068126203924) (lf 13490135185) (lf 13490135185)) (node (lf 16845856923) (lf 9076707919149887209540) (lf 16845856923) (lf 16845856923)) (lf 6376087639) (lf 963877532305375248)) (node (node (lf 117108525670547) (lf 1044943972181000214) (lf 117108525670547) (lf 117108525670547)) (lf 117661570228418) (lf 140203773255855) (lf 1098955282677153804)) (node (node (lf 125906229502117) (lf 8781695098869074690074) (lf 125906229502117) (lf 125906229502117)) (lf 131405532717199) (lf 9372076526007534436538) (lf 909805195020648462)) (node (node (lf 3288719377) (lf 1098987168514752550) (lf 3288719377) (lf 3288719377)) (lf 47834326425623) (lf 3309867) (lf 130851414065166))) (node (node (node (lf 13624369291) (lf 137448886583316) (lf 13624369291) (lf 13624369291)) (node (lf 16980091037) (lf 8560199086184591867974) (lf 16980091037) (lf 16980091037)) (lf 1827033) (lf 7822203199355556839452)) (node (node (lf 50031738724379) (lf 15570108438) (lf 50031738724379) (lf 50031738724379)) (lf 8560262142083443769540) (lf 16577880275) (lf 1071933684510408716)) (node (node (lf 12416524453) (lf 8560054952304818077732) (lf 12416524453) (lf 12416524453)) (lf 16174948559) (lf 140204578824383) (lf 6272631653468280750094)) (node (node (lf 133053390684306) (lf 1108013059601661990) (lf 133053390684306) (lf 133053390684306)) (lf 5973401673) (lf 3195211) (lf 1098959680723664916))) (node (node (node (lf 25840603766799) (lf 11006148630) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564861) (lf 9076870049835984470086) (lf 1564861) (lf 1564861)) (lf 16443580645) (lf 130850541649958)) (node (node (lf 51129237069845) (lf 945840589646381082) (lf 51129237069845) (lf 51129237069845)) (lf 42336231399437) (lf 9298262528114529304756) (lf 9002902897670079692812)) (node (node (lf 11068316686594672459788) (lf 8781559996377811468324) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8929188018558074372242) (lf 3178765) (lf 7305676343195658960910)) (node (node (lf 134702322458773) (lf 7748524317148222898218) (lf 134702322458773) (lf 134702322458773)) (lf 67626072694859) (lf 3408225) (lf 9002749779680795328532))) (node (node (node (lf 14026940559) (lf 1044928579017981974) (lf 14026940559) (lf 14026940559)) (node (lf 117111747322053) (lf 9224471026222716846154) (lf 117111747322053) (lf 117111747322053)) (lf 1925227) (lf 7305577262904345001996)) (node (node (lf 122606218076303) (lf 107762474844186) (lf 122606218076303) (lf 122606218076303)) (lf 44535523139599) (lf 9445854497302812360920) (lf 666610811652964366)) (node (node (lf 61026049810447) (lf 1107978974740693030) (lf 61026049810447) (lf 61026049810447)) (lf 134704470319301) (lf 3490077) (lf 7453376396575170412558)) (node (node (lf 16711622837) (lf 9224416965435002257450) (lf 16711622837) (lf 16711622837)) (lf 9224371956933029675162) (lf 3277173) (lf 93468420816916)))) (node (node (node (node (lf 13423018128) (lf 8560199058696801173524) (lf 13423018128) (lf 13423018128)) (node (lf 8389107765) (lf 8781596042767016542276) (lf 8389107765) (lf 8389107765)) (lf 14967070935) (lf 954870334661230632)) (node (node (lf 954862087250813074) (lf 1126008766681628694) (lf 954862087250813074) (lf 954862087250813074)) (lf 12101532535098593321030) (lf 1144045712696787118) (lf 7748326142271943819276)) (node (node (lf 125356406571173) (lf 137449289236506) (lf 125356406571173) (lf 125356406571173)) (lf 131406606491791) (lf 139105067245789) (lf 1071934784021905422)) (node (node (lf 16174686383) (lf 1044946171204288550) (lf 16174686383) (lf 16174686383)) (lf 119311441748167) (lf 3350935) (lf 9224443971639603740686))) (node (node (node (lf 1207006483456327693) (lf 882790193923571734) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8523341871) (lf 9076707920249398837318) (lf 8523341871) (lf 8523341871)) (lf 1810641) (lf 882786899482673172)) (node (node (lf 1270064576834289691) (lf 16509747222) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1486246156383649867) (lf 1990867) (lf 7748398199865981878284)) (node (node (lf 1400875) (lf 9224137738959569895460) (lf 1400875) (lf 1400875)) (lf 14027432081) (lf 1056893) (lf 9002749776382260445198)) (node (node (lf 12416622757) (lf 16778215462) (lf 12416622757) (lf 12416622757)) (lf 16711885015) (lf 3391821) (lf 7305604288900155785236))) (node (node (node (lf 96216999387275) (lf 107756703236118) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548465) (lf 115462277578826) (lf 1548465) (lf 1548465)) (lf 16443547813) (lf 909835985037639750)) (node (node (lf 103914386186381) (lf 1125984577425555482) (lf 103914386186381) (lf 103914386186381)) (lf 12249052440094493409292) (lf 1684412239320891446) (lf 111060070252556)) (node (node (lf 95119232770189) (lf 115459727441956) (lf 95119232770189) (lf 95119232770189)) (lf 64327403610195) (lf 3440913) (lf 8781415869095107444750)) (node (node (lf 16577405111) (lf 9224263843047671382058) (lf 16577405111) (lf 16577405111)) (lf 104576584825608357357895706) (lf 3162467) (lf 945837291111497748))) (node (node (node (lf 10403094675) (lf 1125993373518610454) (lf 10403094675) (lf 10403094675)) (node (lf 1026932878649893058) (lf 9003056058540317540434) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8255266891) (lf 9002677717688710758412)) (node (node (lf 270367) (lf 9224254827052323602458) (lf 270367) (lf 270367)) (lf 61028197556239) (lf 9445854496202495295672) (lf 7305577264003856629774)) (node (node (lf 131403519221931) (lf 945863679390810150) (lf 131403519221931) (lf 131403519221931)) (lf 134705007206597) (lf 3227941) (lf 9002902898769591320590)) (node (node (lf 1531963) (lf 137450362978346) (lf 1531963) (lf 1531963)) (lf 8389369933) (lf 3277175) (lf 7305793440084505690132))))))
set_option maxRecDepth 524288 in
private def p19800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c2cb4b59863a0a4a5abc2350a4d2d4e1798292969f153c0a04b49895e147c28a4b4384ca001a599c265095e2d0a595c4ef164b17842fd84de95ff264c00888668af3089c0b5423d847a15e257ec29905252bde4bd801110bd12860e6860488cb136c23285290942126256fc4610505184617980c68c0f0bcc15f4605897a085c2fec085036d17de2e5834a8beb17942cf45f3895e2b7a2f8c02900fe036c06745d3837606da2cfc3d9069d059e11681668ad709945924105805215aa081c1f315ed01b6082806c8157040c055451b8a7e146a2bac59f0ae915a62cf85688ae7174c2b945678ba6159a2adc5d30ab517062f985c08ba318442e845bf8c2216fa2f5c5f10bed15c62f885708acb17c42b245598bfa15622f3c6070bd5176630285f4888f179c22344338bb210ca2ebc5d7086517562ea843295d70994553406f820a01ba195c4790655150e2a18b568c0704345ac45a5821a2d4a2a4c26b169d151e1358b328a8b099457f410984ca2bf2075c10901d509fe132827e80fb043403e40e9821203a2073c10901cd03b608480ec859b09a416640fd820e03f207dc10701f512a62a484a884fb099413e428384ca0a0a1abc26b06ad0d56135835486a709ac1a9435b89060b0213dc26504f50a5613382948527099c149435984d60d62168c26b06b50b2613482c8821709a416840b3821602ca165c26905950b3e13482ce8a4f151429344ff8a8e13fa29dc5430a7513f62a384fc89f7151c27d44f98a8e13e227bc54709ed14e62a185388a4b151429245238a8a148a2d1c265165516360858b4884ab00e45754131826209542d186030b19146628c85148443095421982210b4916862d0825496ef003c45b4b7580161cf25b9c00f10ad2dc600788549537009c038804e852f099c18e82968c2b050409081108bdf11fc24089e4865711f44ff4325888e2a6c2f74193865610e4192418f831e096c0c9459d8c2a16722a9c55302212dbe1ec8ab48c1700c403545ff8be217fa2bdc5f10c15154e22385530af52db623c852b0a0d2a861ee8ab48c1311fc1ee82c28a0f141c550860896d70f6c2f64ae582aa050a306c50715ca0d3a2ccc5990a0e167c3064b69872a17b62f2834e8b6f16dc24a86070bd917a62f4844696cf08045524b6589062afa579c48315e52d8e0b98a9c96c30a6c1384b5f839602825aec3dd16b711fc55b4b59834601f25abc4230a752d5619d840508892d4e1a1807c81df04240774b51834605aa0b3c263037e059a5a7c4b901120d6a595c45916552d260f78b48969b10d421c82ee96970ef42138335088915e607f832d00ba03ce219857901e52d261e080b2964b0bbc13e451d964a09ca200c2e7005a0132111c45708a9036608082230802147406c4b4784ce0a9c13f4b45854e008a5a1c45d08a92d061338454967f0a9c0104b3d8402050a59dc2a7003d2ce601c80068bb700c4003428188c20a022b5c07f000d157e2b586030abd15b62ed856c966f00cc0034b3580fe2c3a06cc22301b12cce04183568af3175430a85788bf7181c2fd4b31864e031a597c45f09a50a261448272965b117c08e4b2b856a09fa58bc2750ca72c5c08946478c8e194a594c089000d2c9e2bb82748bbf177c2234abf888e2afc15f4b25962e0442591c043000d16ce2f985b2964300ac0034b1f805a001a58ec037000d0ca603883288c1f18443074b1b963209d22a5c4470a96177a58cc5af0b0a045258bc5830b5b174c2d64613810a001a2d3c2710aef111c2d385538c0a177a28ec5770aa6184c28e4b15897a085c04281b896272a8c2e34aaf85ae2aba588c087161f00bc0034b0d837a0452585c543085a1112063c267052d031606380c5000d2c2613583aa960f0424114824104c52c1622d811c96070f0c1c444ab8a920d042554b018a9212aa57fc403080a0a0a54ec447153a05022eec2650501170e13380068b3712e40db45558052012a110c5550bb9055e110815687ff10dc191415787fe055c16f859b0bb6170a4b2c96507b225722b7c5fd0add2bf622c828095f712d422a4af9891a115257bc22d0342098a57ac4830fed2bce15f8ab99572050a578c4bd08a92bbe2bf85c695db122422a4aeb84d2123c1684ae9891a08540a74ae7890a1152148c26705212b962e38ae38bfa1822570c02b02be012a56fc45f08a92b7625c84548b9f18542e745e18bc2111a2d8c5d30b6116e61798ab48aa315442cc459589060b0c55c81448aff17f42dc454f8b2a04442a7857e95b70d9456545858aa2161256cc47d15492b5e13482e70505152e2a5857b02291646560859095ab0d94569c34d15a309d4567caad0b8915863028560959b035405e45cb8ba6172a2f2c5e5088d2b2e223834d0bcb17942e4c5f10b912b26152846e8b13049422385890c0e1782563c12902252b1606a8090958717942234ac18c0a15ea2abc6050aad2afe54d85b8957b2a7c0a14abb85a62ada55acab505852abe1608aaf04e12ae62cb85bb8ba616ea55bcab505812a5e23e8a968a9b15342c48124956b2a842dc4647801e191a559c2c1156309d4557c5b5155b18142d34aab804e01c40334aa981aa0102553c027000d2a962238a9d02892a8e2fe85949543153c2f1c5e3088d2a5e54b8a9f888e2a762ca8a9b8bfa178a54cc17508fa051254bc1750289) (ReplayFast.packedGroup 6 0x343e10781e117d534360aa8ac5022a342e2b2858099cb060c0388263015a007266ec48f04ae08446728cdc9a130a9422c84729a0f14c424c410d839a2cb2083c10d020e3416188806495730d6c2418ab89a0712cc0da4d01897a081c2874cff83962c12639c403083e31ca67ec3db069d157e066840901dd0ece15682928687098412e81eb02d604620f4c023003a0ef41a1844480df07a41dc80ab0abe01ba1d7c3b3086e0eba15bc26504ce10f421f82b699f7099c1348335064533e61328267087210dc15b40fd886203f267bc3db069933d61e183bb0529058e0b1816504c52b3e1a58acf04e533ce126842909ce14ea678c03306220b32677c5690b5d33b6230811c99d7148c2938435080e14ec28b4ce9880e1492629c15f029605346408c5299cf10d41784ce5891e09441238c5899c70f241e2828099c3123c124824118b1337e1288c2e99bb144428b84af0a4d332e2308039091e331c08f811b029a08946654cdb8072123c56f8ae099b3126466bc49f033f067c5804adf88c22b7c167827f078610842018335088933562478ae104aa334e14980c71967107c6594cc985ae09c2629c15f18a6330c664811e99a300d40a64ccf87ae0d32664c22519913336244814a9997123c62d814b048633260cd8262998f04dc08d4cc5826e0472661c15f18a607cc08f4cc1879213fa65fc40b0889320e0ea8c82997b046c116811c95c300e4166422f82ba2b84117811e997713ac27683bf09fd30be2168c2e99730a6c1394cb787de2f1265ac14f044e052a659c3bd16a932c617f82c2841308240a64caf85ca0a8c2224cad83da3292655c14f194a052a654c24b085603f2653c02b02d9316e2478c5a994b06841138262994707b41314ca186da09ca64fc34d0ad2173264ec4bf06ad326e1dd8c99884e111264bc53109d132561f782ce992712f40db40cb848a109406580fa992307340d94c8f897a06d2646c02700e22a6c0268c8b846603aa644c03309160b3a272c4e517b130d603480670856092c61a4c87846a1492642c3cd0165320e071809a8997132c1188455090a1492640c02b0296090c0a64c15880a102c1ac46478c8e30525f1c64717c52f2e3238bca96ab191c5aa4b4b8c8e2d2a0b3c64702cd040e3238102960f191c58344458c8e1112131c64704c531fe117808501d50a361ca828c892b123c22a4325864a125263ecb7b0699194e329827298f70c440854c7986d22b2a63bc4bb15f131d625a8af898e70d441fa4c7180e2007a637c3990bed31b601480068b730e442dc80c698d708040a24219891a0862634c035010a0342633c3dd04021652632c3d90699318e1b2827298c3036c03f80a098bf0e642f64c5d955a09d262dc0390299316601c814e98af00b417382cc98ab0e542fb4c5382be046a26dc52b09b531462ec85de989f12d41d64c4d837a044a625c1db037606d2624c47d02812c6658c8270988f054408845998b320512622c3650bed310e04482d098830b5c55f454f8a9e050a2bbc57704e530ee61d84e0987f0f5c1a74c3d87ae17b226ec4dd187717fc5614c3989de137210cc0350432053a61bc213029d30d601780fa986705d454e455382aa154a618c29b0b4d30be24b853a83e307c427e40e981d203b4117809e985b100c1fc4c2b897a02040e581b6985312ec1f9808706b1309e21483ac984b0a6414a4c238d66009c3a5469b8d36009c3934c2187320d2a60fc35d079e0d6260dcbdf049a306c2934c1d83962f5a60dc4350a7530661f980871789305e0d0816a962309ac5884c15845a06641314a478026291a609c293077a0eb2608c5170a1e101c5ed4c0f879e0d6a606c4af099e14522c9c33d160115362a685928fcf0d943f34b93897a07145c94c0b878e02ca604c2fd057d301e009800f1135301600788809807102c1774c0187220a425ffc1cd03692ff61ec85e3088e15fc2e58b848c2318442cf4bfb8722031a5fcc2a716a52fde0e8811c97eb074c5964bf381a601025f8c35d079e0d32284c50909ad2fbe22d813b055a11ca5f6c34b05320e4414a4beb811206e25f4c5bb0c012f9e4c7801110c92f962d6827497c712ec1ac8357073e2f2a5f0c30717592f7e28a850f049a150a5eec5170a1a08ac2934bdb8462149a5ecc1f109f52f5e04481b697ab0a9c14a4bd3809a0664119816897a3003c4274bcf801e1a0a5e6c08306ea0d62232c4ef08c9181e14c8606940f004c5034bcb87c60fa42224bc98a2a149c12b853a978f25fc0b98768978b12ec168407380e6012a5e1caad04e10bee17d8abe97830cdc2544bbf85862ef6577834c977712145994bb986d20d2a5dbc4af04452ed657782c282130ad40844bb3801e21425d8c35d175f0a9c2ee4bad85420a4a289c2a505251446289844f0a212eae0bb8140975312f40dc4ba7897a2e725d2c2a505292e8e169835d05052e86239846f03f62e7e1df84fa973b099422c8454973705cc0a04b9980e200825cbc5cb0b760f641ad834d05a60d7456f4b9589de131a2fbc5f7088d2e4e10381b69723118408f4b8f83aa047a5c6c1ff02850bae17582829717073c3024b898a52127a303c60705252e1e0938110970b167c1618611872218425c1c3d905260a54179839105862e06577859e96ff050c2e9c11503fe174a5bec2a704f92dee2e5858296f3)) (q (ReplayFast.packedGroup 6 0x13342874e3b846a143a71cc4491c6f0004083460b80e20132064cd2f030e0c74064860a9c670ab45c14bc39b2a2e0c2da8299178518062e5860099a7003c71942e382160b8c167470980161c22083c10719a538d6188810719a91d4600780090ea1265e00789969c2b0d9c6d84d8986ce385414c8d889c6700243a44431886203ea699c001063a34bc14b818700d6091469940cb8196182a69fc449000234fa718c00f0fb50e861d082949a7f360469f4cd399e20c446694e2f81122212716c0810f5538ae21e844105da3232714c089010220aa713c41f07e9389604488549c4702244574e2186d20d3270fc07100022aac031814f085e38023e0c081010a1f0270eca13095711844aa44a59a0e335c25284aa9c37003c4dd4e1980e2376270bc95508be29ba70ac3670aed384e2ce817a97a72f4c555428b87b2111c55a85cb0516167a708c93908be27ea6f6cded10ad383e533845b12a938361b28c6499df33bc56248f78022218a466c8f71199382e21780fa9bef02046fb485b9c16118422e885a9c17213c22f888c9c1314c428b4131832a04c2703c1291a6d23de23088f69c0b11844024e03837a3432700c24501f537fe0d383389bfb00742d280229bf30d9c6fc483386ce0d9441949c9834a2c0249bc93708c227226fdc369158932e61b28cb89bf30d943fd4df7810a1f0a28cc3c3078e31c2264c519099137d64e5847d144d37ce042883e9be301c400e4def80e2012a6f6c45f117937ae09b81d1023137a62248cd89bcf02a40474de586fa3792685c1bd06d2342a6f2c2b304f9342e0478d0b1899378e00888a49bbb01c46ee4de186da2a126efc215029937766388d599ab200825e9c07100022f4c54d4ddb886a10fc1904cef99de09d26ecc3cb0039375e23e89ec9bab0db45934dd3833a098a6e8ca4d08fa27626e5c0011b95335e224853119ae341a6e7c15115353736008801310cd372e0388aab00ca372612780fa9b8f25446e2c01110ad17d61cb85f49b870f6463c4bdf99d62f7a6e0c3690bed36fe00886f69b7b004c38a43cb81660f2c0104dbb889611240b08d389b7310d421e83aa9b6f012c027841301d536d62108c2c9b67160c303c5ad0b76181c1384db18b5a172c5f6cbed04e536be19982ec9b5b112c224820b037209240a74dab840608b40a64da982160b3420f840507ed0b8e18682e29b4f0ab40114d6d9ada1e2424087589b4b12042ef438f87760e3a6d1c3d9177935f66be87849b2f112c6cb4b1785a62c5a6d0c2490c8d367e23e85e897b72b0c55a85c905160d3a1d8c43d07610ba612884ea85c70b8c174479197b61e426cec44b073e33d41ab4c99821634ac64c4d9b886a10dc1c74375887e11041c740e581060dd407280a09b33089c0294209805608226cbc53109d536561ec82c09b270aa41494d9180261bfa6c7c089036936361008a989b1707fc5eb4d899ae20a526c3c00f0e3d3616007874c9b0706640c84d818806102c1674d7f89060b0a6bec4830eb935ee18780c69af308545eb4d77889a001a612c4470b5a35c46124cd399a6042a64dc3ef192a326c0854d75880611126b9c2990aed35c61c885f68e37003c38d470f8e1e1cd26b7c2ad05291c3e007870e984b309413945fd801e1c721c6c2130bf90e2e1c6843d07152ef65de82c09adb11fc24187629ad71e6c23f87849ad30f5c23f8aca8413058410442e985d21112388c0110e21359e00787149acb003c38c4d63861e0a4c06382cd1966042a3c8c70306da1e426b0c43707ed2f6e1b283670e110146069815100a1132e2658bda8b3312042cc4cad88be32b2657c2a1195d2b7e56f82cc9aa70ccc6a9434383da0d0a651c085194531fe2428afa812b025463f4d1f88be347a6afc45d07061772621c4bf1885341e2428d069a0b00cc6824d19805a3462687c4b71a1d35760f780b2992b122c64a4c97896a325a648c4b3192131a61098c68983b12fc60e4d5b89060afa61bc035186d355e2478d569a5f00c469741078066041a07ec25301f9338e1328ce289cb0efc2724c9d81123272642c1fd1909321e2088c8698b3123c62c4beb897e2faa5ebc4bf17ad125613484949ab307e40594339867201f26abc039059d355611a840d0a49082624682089aa710fc220833504fe09f422e83889aa312cc26a4d4f8332062a2dfc4bb08a90b762eb85bf05b9353601682ce9a9705542a54c2f8a2a144425a8c2e986711f46194d49896e0e9c1684d47862e3442270c52b09c1351609d811a9a870f5c55b44cb899a132a2a4c48d0a29139e25c80890372139c2a44d41872a2ee269fccf5088934f60cc816c9297102407547d78526031c14c8391159d1f463e887d706ce252a645c40919151f461b283690fa134ee0428205036d34e610181b70002053269bc155022134d6244849c9a6710ac07d4ae1891e2b82698c37b06fe1112697c489030e053a696c295066a031a695c2cf0666042a694c40505dd349e23083790505328e1098035039606c40db844f089630dc0a6811d033209240ae8ca29a4b0d740504d2386ca2e52690c47d088d347e0e684b309ad34760c1817d04c5346e04281b703d606e268cc2e70595345e2458bdc995b090408f8cad1659345615185dc99370ccc25d8c1509762f1464d83589a270d9c1a64d11890e042a140c2650501) (q (ReplayFast.packedGroup 6 0x10ee161843b0e5e1d64002815b1cd20214396844319a639040048d6a8887110c1798367019229b46378ea68e5b00140ad8e69010a247c486847f0e591d66002815b1cd2385445288c108fe1d6221dc2c30e5e02140408e1f106a1f140048705019238d4418843b10411f060ee8da88e5f056c00284b908aa11dc6c4872e8eb33904452472f8102392470f472d810a0204461890c8c830734086811f026e058c107861183c2324221dc47b18bd0b0e320861108761cb422182c30012056c002872f1cd60c443b18eaf0ebd1cbe0ad80051b1211dc5788e9a8877184432080850586056c002800108761fc43ac84428c2319040ad80050c221cbc3e08e4108ee11ec23f8455097a28023e0c72f0c221904040834d0ff11cbe30882b90586056c0028c850e5a110c720831d1d311cb632080810fed184632080851cea0d9c308808502b6001464288ef08fe1f5a320c2c302b600143968b850c82110c75a8455097a362423e84811cae0c4453a46418102056c002872f08ee11f42408455104612f4320472f8e5e02040ad8005104239ac41b8b6b0722031c1888cee8e5f02143e080091b1211dc23e890f1c6e1cba5c2c48317fa120c6c487c1810a02043e2472d810a0204161815b000a000421d872d1042110c004831d0f091cb6000800502b6021421d8d85170a1f04221831d0e592e16002815b190a0214040848311871f14744891e9177077475545cd87b217342de8b8490f7230c43d847910fd21262f28d1285870b0c70f88791c8e22ea161ce1f08860c3c4528e1f08860c3c179815b000a32142f78e4d058621223c7c1730f1d27be23d848313dd3ad623b8d889d67120c23d887a8b7311fc2dc48bf801e22fa758c023003e069c09e4eaf88f236226d4c4791b513ab6005875c95a30d9c1888cf102160b4c1e78ad099cb33944f24ad195a2344a62fc3d918bd3aae1eb84e10c020d3a754c2d70d693a9e48e8e4d14e13a964df847913713a8e75189f308f227ba751c48108fa2a22750ce9f13c211fc4f94e9f8902120c5324e9d80121e3272bc48108fa395a549c48108fa2a4a74dc9eb08f2279a74cc0091ad917be5f685ef13fd29b65368e9788fe11ec5494a6d94e611e45364bed8902120c5394bbf801e335a3ebc3d7177e1f5a55cc2d702aa2ae22e7c36517d90e762e7839c8b730f5c2dc8c3c9d2b002c381470b80161c2a749c00b0f353a4600587049d1f11fc1eb8ada85870f5c1614e8d87b2269a745ce8b1175230e23e848111853a2e23c88c09d130d9c22183d7177f0bcc5df4e878a761432742c00f10e93a0e00788c29d030c7457e472d801202143964b6d84022db23f8c0810fe139fe18880c68f27002c3c94e7d80161c8a390c00f00161c82436c753001221b273dc00f10e5208e04088228f6b02043da4da9958617fc2704b8f8916042a434c15d171d1d3e3a7800910d1313e1ed8c7888870d9c3eb443b861e121c6b180c708aa36a421d8443189d212604288489cf3002c38b4e7781021eba73ac081010a1eea487c085121d39ce0af811e89e313c42744e7181021f4a737c48d029d369e005873a990b12f4573409382760ab40498c851b4d2c161ee82c0812704ec58280931b4d1e0e00587829cdb13c408f8d5589aa3554269451f89aa134c28f83869cd7122c5784e69897a2be2642cc8508e9399e18e83b29ccb0c441d94641800219046b18838848f091c29d4e6380161c621b5c36b18e1398672e874b8e96397e00488649cbb002c6b24e5b801e228272cc00f114d358e2438d629caf00243cf4e55801e24ba2dfc48b0b7d394e007885c8e3b002c37f415b9b9a056c38e88989ca302144204e4f80161caa3bbc00b0eed1e8e04080850f4539160ba8b4e8e3b056c38e8e1f81021eca38ec15b0e3a385604288448e3b056c71183670fae38541798e1f114a3934722871c908f02144234e4b8112228238ec4830e3a21e26c2c48317f91c766c288bb01921c72720c3670fae0bcc7264e3f874e0a5270fce3902b637a638e8d858016219a699c00b0f0d1c96005872499df00243824ce588fa29b266bc0090e99309e6f48cd7184d03260648d3297a70b5c374415b801e056c5e1c08913552ed616b8cee970f0db456247f386da1fca5b7c31b0612111254dc3a90636031a474c607088d0dae1e08ddc84e70a741b582728e4f0024393434d87b20d32308ce4b11d10d3623d8610814b02941a5415b9c7e3904004815b010a1f5c040834c82c311ec24189f882b7056c22f83651c35056e720815b001e0584241897482c3058472080091c7e056c0078bc305a60b5c6c28a9b170e2dbc17980c70722167c2e58e44970f003c4dc4a9b863a2f4c35a4161976a01fc727415b9c7e2ed403f80091c82393c007815b08f61d3469989b882b701fc2248bc305a60b5c3a6892b0c9e1ad454d8e1f02a2056c0b085e919ca16145c346119c8a172c3088ab49c9f003c46d4e4d87b20b0e1618aef1a252ed672080091c7e021472687d7069b0d3417980851c82003c46d83d91a26171c2bf82c308f61d3418e89b8869b0bcc38287c5063a0f64418834d08f62ed2726c3671c91392e23d8d889c93003c3f14e4588f6111a720ce3f001239047224e4788fa3622722c00f1341390e1ed8aca9c8338e46c24e3f9b9a38f600789928eb3002418e8758899b) (ReplayFast.packedGroup 6 0x2140db8d1b0c8d10c625e8035162a26741c6425384a610c2783c1ed04c53c16298848509353c0e1078517049a06e2780c2a7052514e612885389dff004c4834ef586e23bd413e828f1b9a3bf677c89929df7003c3d64ef9801e226277bc44b06b13bd61a9844b05053426164844905052b2622c8ac91a1207ec5cf8ba48c8b19145ff4ef383f6098a113c22704c608440b54ef189062c9a777c40b067611126ccc2291b313bb61e681fd09f50e9625b83a505a13bae112824304c530d618e8c35052d3ba61b78444974311245d04ee7890e38f61738ade92c7097c12b814d1c7a051a435c33508892196430886b072a21924a2c00b12e90c1e18384448ec3002c3b047d589062b6a3e8c7d1128a258c1b687d48fe71fcc4e383690fd937e66fc89ce9dcb165c2b980bc900b2014419882a9dc706640c64ee1801e1eda76fc1550d693b76007884c9db725d476cc00f10f13b5e35a800f0d253b56041837919fd010e021801c9da7000c5734ed182aa0452767c21303711666295820102ea166220ac2010b3103ae20a823701d5382625a84851c110abe19982af04fd3b36213827f066632fa6dac3571b6a0b42765c4b106ee33fa591c2671202116c09d809316463b2615680209d8f0f5c55a4e4780261d5e00587569a0f122c0834cff99fe0d5a656c3350682341a322c645195933fe3228cfe9ba719146e948cf8c8a233a65fc645197d0df6322837c9933191464c4b0b8c8a2c2a4cec64513391906322864098a719146294b6f8c8a2dba69fc6451a7d0b8e32282e29937191464d4d758c8a391a6b1c6451ac534c63228d309947191465141638c8a058a0f4c64503d134763228d1c996719146594cab8c8a32aa652c6451949332e3228cca99b7191466d4caf8c8a32ba66ac64519a92b7e3228ade8c8f19143234be38c8a2f8a5e5c64517952d563228b54969719145a541678c8a059a081c64502051116322844484c719141314bbd86ca2ef26a3c645018e108469683571b3a35d2301c0331a8d0d1603e86030689193e2438adc8c8b193c3224ec583fe06ec4794ec381022ce2760c085161d193e007864e9d7f12f410a81b89d7b08545f54acf86ce2b3a75dc48302812eae1338c84870311f45d5437d86fa0e042224d8588b6361275cc4b903692ffe2598bfe9d6f102c1c44eb5884e0eb2671cce309f935461c1845d1aa1068e0e6845f1aa10096230813303460092559c2d71565351648180b28a47148c29383e3081a358258ec22b0435150e29d85430852310a485c1f51b1d240e1e083c706ad237e1e388de9203116c6a24233890a2f0204bc2490486096412b81d9096606e2022c40f046601140758097000d081e1038c928faf240c48087d71469240e4858a4907ba240a485c3d907ae242a2e8c26916390f7e2eb85d107bd374e1248dd29d1b166c0f14e3d891206426ddc4150a4d02ee1ec80ba868b06740a541ab868a06aa6d5c02b02be051a6d0c1591b0304cc08d4cad8966073465641a38346046a64fc40f07112c1e0d181a702310dce1b98d2a93670da464f8ac4933b07ac6ef8da115d12596224802b1b5636ea4a9c1df038206d247fc00508a606d40db81ed160d03b604d809f081e03b2064c0310192001a479c4b3036d237e04c80b291af123428b48cf830a38f2465c8cb119e0f641ed8a18919f288c1ee8a0e919723fc47a83d711e5232646b88cf11960f5c46448d792ca0f741ed8952871f0e3c6b048d591aa26cc46b83dd1339235646f83db07ae235246fce8d11bd358625f808906b132666c08c98935f00e4247814a930f100c6b083888fcf1f9c4bf898706d21f623f3c9af0fce1f7a4d7c36d06ce26ba1fbc54507ed304e60983ae9d5f00045744eab810a033412581b89d4f05740e2814d0892047a705c0631c16019a2d0c21d0b41363e25f8d8e9d3310540764e89881e03aa2d0c1e70b41184e01a86129ceb12e457641ab835601f2656ccad036d34ae258835889ef0f2427b4c998776326267fccff0bb90b0616b82c08a070f5c23f8502961734ac585810a85f711ec17d4cff850632cc1ac4ce5884e0c9a65fc5dd04fe0eec65f4b2d85ce09fa0bcc9cd02f225ba3f9c3650fe5107609d8cfe83af075c596423d883a08f2171c02d05c505860b08ce48b7f09a42df4e6b84d239aa64dc48b1935036629f80d8967b120459e4c7784d631da635c48118d5377e2468dde8e4f003c393479d82ea1e7259cc269167138467068e109caf099c5534e4980e2009c14b831d00ca2aac2158dc89c8f00b46b14e41890628e271ec17f04c538de0d0823502d51b6e16b86da9bd310e4613433d88fa1e5a0cfcd07093e0cf40cf4c538056314a6d4c4831705361609d811c9a9700c40a64743801e1d0a3a9c009001e1d4a59bc269166d1d060058740820f00cc0834cef88fa352a669c0810f5931d614d8395159d317e0028c74970b0d9c1444b6b86ce35a2254c475035212a2578c00b0f0128060dd8090921f003c44f42c3858600444338013058523be007889c85870b0c44c82c31c79230e1ed8ada917712044ec482389721252144c5df0bee2ab414447f98ff2290424189de8ff3120423f89d48fe321c4240889e8faf0f6c5204759801e004c3d642c3868e0b0a397c95d08f2255a21dc39911750b0e161843b0e5b38d4221cbbf1bd1)))) (q (q (ReplayFast.packedGroup 6 0x20404282cd0e8a023c3e287f71c520a9c1b58da910410dae71c8f590e09023e04480850e8a023c79f8b3f1221023e3a2845d06d6023c59f88bc811f1d1422e836b011e38e43a8408f8e8a0a9c3a282cd08ba0dac14a83910ea22d640b0808f170629ba3a8cb3f0ea10dae044874508ba2a1445781bd054e2ddc1b58b591d390dae1668745011227b4153829317aa109c04080a915060c9c1b58cef0dd12dde71c8e9c967f2f541c8808e8def10f41e08c710ad50b3600282cd01921bdc04483a10e952a3e005878a8def1d145ea8391059a001406486f7011e1d1422c845d151e1bdc59f89ba811f0da40474b3f8e8a11740948b3f1e2d1ed60078e788def2efc70f42cd81020b347ae8b77001e002c3d187b50dee0d3471c8e7696ef2ddc16681291eba1d1422e800f054e0a541c888bd167f31345bd8bb8859b0b3404288da859b3d741a3874508ba11240008081015226ec43389b90fc602941a68127134238e4166830d1a7e0a9c59f827d05ce0d127aec08913560e860448f5a85470a8c1d0436b8e8a0a9c1b58bd49eb7003c4574f5980121eca79fc74508ba021448d4f319b9a22625bbc74508b22ddc4da4f17801e22f26ddc0e914bd08de11b8dba9bd3109c0548326984f003c4374a198902120c50c4c138526031c1de8de9182632b46134da39b46250a47ccbfd11f11d1678b8744894b2d6418e84a49e2f056c785c00f111138be1b48a149b47117c50a4d0b801e220a659c00f1c5d26161ec8e20814b31342c185cb06d20294685475580161bf23a2c15b13050916000807119b2091403144a985a6368a166c29308920004063810b19660b32237c4a908dd05e60bc87550e8905e60bc817302ee2612781c3e1088907c626984d7078a07c2238c4a308e13bbe0db8f191d713b3e25f8f169a8711fc6a1464188be190274cc2a71d3131f61b48c7c9d5712f478140c587060312753c20d1d552e7e03f8b9e9a4b02146924c99806e3262278c4ad09e13a1e25d8f0a974b11645d24db9810a3b3a327c2690c9d254e04089529aa3073c6a8450b84063a9a049c45b01250fc60408f30845708ac2854087810e0fc228fc3c31ddd13ae257851e8703367c2a88380885712f47818e86877f13b42758db91e7e10ac1df84448ce31cf40aa86709eaf05543ae41e983d2007a7aac337093d3d4e2988cba9ea3004c40b4f4f82aa30ca5e5c00f0ce91d563b781750ea926c61e0801e8617019418f830a83d311141e0807d034e07a2432c25f03190e6e432839b13320e5c4d8439b87320e6c4c74bc5802629422eacbcb17890e761ce85d486170c2c22242478852091a7a6c0110fb5108e28a84230a1d3d2e12186469e93101420f84449e8f225400687189853003c44a4c0d88420f94181844487d702041bc84bf19fd0d661ac83eb0889150e1598281078e007a273c035042630dc784814c8387070c0e48262899f0fcc6148605042e2c542678c0d0a22093424284e70a853d1624583ef059120de23c88369e8700cc6b145cf8b5a172c2e74ee5967a08047724c7d98fa2c3246fc1f511bd3c4613181631d9704cc08c4dc995462cf2189c439090e0c4a692c2130361336601380711c1522ce06d85548f7312f410a8ae9000206da3dbc30d06060df47888caf05051ec60a6851108222d5a2abc0651b92019a29ec00101a7117476540418aae2ab4020827501a634921e6c7ad079a1ee220dc41b0f6e22341b388b28837106c3d8836d1109106e1b483650f550f361ca87b086270c4c66c423f8496098a0fec3cd03fa13f2110c53d047e106c1104df9801e1c4a4f8c08103711fce3f98df913e1142e2858ce89e8302143224f3f887211041d545f98ad217e279ec30905420a4279dc2e108893ce614d8ca09e6f30ac0e58f19191d174604385d09a570ddc6954f3586062eb2799c4591da93cc60e38206973f036c04d41a984c22e7c2248ba1035211d264dc03319350d6616883591e5f0e8c796c371088931466288b949dcf020423081cb1e3206d2645c04d1916013a264c44b0892181410b81bb09913ad614a8eb50525151e25d8ed48203177422585468177040407f80ba9d8f11fc7634319805a3b9a183c319060d3a665ea8e9905253cae23f82fd1d8d3ca620783849e4f073c6814f25997a05aa63ac36518e936de0408644845f08bc6db4073804e01ca791c0890c892b9e25d826b15cd3c860df864687ff11041ff4cb188f632c2670c4bd19c131ee0198c7a858b09f416282929e3f0e9c78ec2d106ae031c6968421080633d422243c9879213ea655c19b04c2096c2468caa855f11646b78109168e0ecc1dd840b084e0abc2224e3f854a38fa78dc02d19353c66120811f023a07b46524d53802627622e2c277191902a66a98bac811f06f41a585c50ac22b040478c4d0152049c5a24f179a8a0f1c6ae890a9e2b095c12f818a99c308540db8ce103712e965d28513054a3a662138f10818b12cc22e84d704ca020447980a10456031474c4f1382aa3aea624c175189133860f58c5918b63384323419f8a6212140cf4f1184fe1774199837c9e1f00e464d4c99805e00d46be4a0388fe280a1f8c44b07e232641684f0d98a2131a074c8ab074e224a04ec0e901393266225844907e200dc64c83589a8f112c6a382d09e170fbc1ac44cd889611240d684cc9e13) (ReplayFast.packedGroup 6 0x1cca6f0c2f31d8d1a9655386a49af72b045634d2d82523912252c4a517552cc66968b3096fb35ec75f4abb95760a0a485cde102110a865be83790106382c5ea890b05d636741d18f4905421112705cbd5054e3b34149427b84f62f8a5fdcec705e62fec61f4de186ba35a26dac47f1b69181e16b86069b6b0e5461e432582ea11fc5528ab50a020c926d9c2d7164d36b623f891e96c30b5c5b04da985ae307e55b8c1f164d35ee6bd8d9b800a39a26c5c1bb1b1535ee25e899d000639a2420c00f1081267610a899d036d35d61ae83cf1ac133a667482949077004441d4d7385322e626b1c00f1079357e75f808f1cd1357646d800f108932fe1b28c5497ff0a9c5f7c29501520ea465f4b2388820bba0d5c13b07662c8c5f78ec900c206aa5ebc1ed027908ae25f845f039a2ffc5eb822b03e135660e58d568a7b09ac29e8b2899d333a41494c2d9b3630b26abcd8f1e322f5a23ac0231dda11d225bc4b71e3d34fe22b8b4083a307446624d3d872a2caa688c3e306e50c1e22283071b250b165d782a7011e0b142e1474385661d0a684cd59003d340e1e38d08961712ec17882ef06ee0dbc2458b0b1a2d027e12c80811a22090475c8d03013d344604082590b36303c04fceed09f60f1404f4d098786007a07bc0f700c933a61cf8b6e866f0cdc24d4ce780161d8a4ebc75b001a275a657cd7305252bbe5778cce86a30aa4222416b846a05ac6748d56859739fc188803306a20b2a432c24310ca086a656cc0d06f22d2c13e4305845a0764130816c859b0c14166428f9e022f54186828e96fb0de45be428f86060a3c1be827c981b0de4041828308960d5a5eec3c3077a32721c4c435086e0e222eac3e11dea34221acc3711e5e17541ac8db5052104061bc8100979322ac45184ef11512eb6643852504622e42570c0d51dc90d561bc808306a90eee1dd8f2c945328a41d1839f0b560c0c1478f2f04f928a65d683a3073e16ac79783e71a1121ae374815512bd15e60d085788bcf0c542ca42e3886a10e421b841f084e0b8c2f346f7877a0eec37b456b856201dc00f42eb854e242c5d7872704fa15ac2258c1485430dc477b837105d509ee150886b04f5242e150827d10d70ccc5d6475397ba091c5e4474385621112393c08f0bb90d062d583711e8a21ac13f430f86820c3a306c5970ab62aa22d5c2e51e750f965708c0d1aad0c4e6ae890b01650c3e1d38246859312dc76a4099854e2ebc04c8eb084e30a9c6af419f87ca2ce40cf8f4304e200243a1427190f2067e1a0819f061e121c7a182710b56344401b8d7b07220b2418987270c1a1d4a393c0090ee90c4e448860d107d0b261878d7b0526121c18982c88b570f3c1388341033e0c3c2438f430e4e35ec1c88f010b561d4e41f80090e5116ae2d5877500122242138c2710e4f00dc6b1427184e23d0c3a987270e191d4e004800b107518361ed85aa84e30d040cf830f1e8609c46bd848705920f3c1c887530b5712041008cfd0c1a171c2948aa3093e05bc63542718682067c1878f4305a60a4c6bd8299072209c42d585c919fa1d4e3a988c08a7306e411281b486833d0c7308a29061e031c149839f06820f9c6b043418872067c18784870682127424c80c7074e14e21f3c3e71e0528a61878487052635ec1d183510a3e0b22189cd3d195e10a418945e7888a0bc420f82c8833f0f940cf44658bf6179c2324805900a32b450e8369145132b61b38de087cb00046b1419f861e067c243829305920f941f68d7b077a11147a28cad07591cde00587988cd319c43348f570e6d067e18783b31aea0a4c6bd83bd06760a9c69f8e8719ce067c1d64d3f852609dc69f434b869627b26bbc00b0ed9352e00587689a7f0a4c19d840b05e134f618785129a770924120825b04ae05b40a34cf5913a0d9444a4b8d84ea2c6c2d481bb15462e345eb4c0f839e23ca290c1151636160c1ae85bb181e3582269c4af0a42134a660c5dd1d6e09fa626c1a11de52fae10582628c8f022464d44cd889212f41078beb17ae09342668c1088d311a4660432588f60c920c1ced705ae0af20bec17d0306191c7758d4a96f7002c3364b77840608b40a44b0984c634745844b1f82b23b2a584c03100ea382a542c08f1aed29be10182628d1f003c347499787ce0f847748c9c92cf023c59b4069830201a245ec00f0d1119ae00986d68b4b003c34b409b813e026c67a8f288a47004c369419d88fa1b0202fc023003a017c0ce85a48a37002c009866a898f12f40dc85150a22121467942078112148c1188206818b073c06241c7838e34ea262c5cf088d0a261b28288843f131c262821f0a35150629f8541098922be24182d71b6634da3a8c08f0896112401a8dad09cd1d161338b0883e707cc775473d846a34f2382c79b14a60bf4539469b83da07cc6c74667811e112c0f781f5036916561348b1e89bb1a6c01780290ccd05de17f81770b290dae105895304c50d3627784dc862b023c1738b46859b0c54222415b97662492047c745011e11840ad808912bd056e3a28461011e37344a882cd0e7a38e44aa815b010a23341a68967054e2d62166c745011e1184052c00910ad023e0478dcd014a334c0408e30814b02940478f30814b023c3a2845d1b9a265c166808f1b9a022452180a50252264a166c08f0e8a11646e68a4a811f)) (q (ReplayFast.packedGroup 6 0xe8601787af1782055430281bb039e04542c085eb0b8628fc51b8d2314790dde2fe82e31042145405a83a106ee112401e81bd0bfa0b8c43988ab114e224c45181ef052e0c745ac8e0711520e4414c84650af90dde171837687430b8c7a7887286b314646ee41bd86b20e840de4359837a0d6435ec08f1b35194e63c889c86b3003c00981bd0ca60abc1ac88711c8a3942329c00f037a0b0c444460d802628122b2c00f11510d6671f81bd05c615941ac45bd801e392a1acc08906b2283a2b2c2c31a15156e0aa82d716350ab60098d468353399c1d982ad035114f60178b428a2b28e472b86de8a1b0d9458d44fb837618120dec5fd037a00bc2e1846f80263be2206c02f01b6182a123c155042e0b5c12343bb8226194c2c182990ace379c63843a7801e1a1a18dc00f1109091e2da831b079e156c5f980ce837b17f41238e61002606f213dc40d158906f612383a705c6323c6ae85fd097609ec22c8ae7077609940848aa70a7a0d740de846f102a1b547018a5488df168c1698265154e09ec0ba800f08de1a2c0aa860d1e2511be22c84bb1daa09ec1368f4f1c4906f6084835d0a7a116457384bb1daa09ec13689db0d7a35944ee847b01aa06f4048840d8aca2b0a1ddc45904da275451d8a44874f004c647824706e70abc614431b8b2e160c1dd42478026323c2fe831b08de399c1d982ad1ade28740d4c309097633a41d38be307c60dcc206824703522e82123c50d048e1452237cc05063717f418d80310b8617f418d8031191e30a41358006885711ec526431b991a17f47358e6707660ab46b78309063616f425d8ce9073e0e9c5f183e306e6103427d842b089211ba2dec3b305e617f472b8e67191e27bc620886b0c2a16f45e98d5a988327bc62086be9cd7323464785fd001e30a41358aa710e22e3436946158b0a154430a4b8d971a35d42da4dbb9b760a5a646c2e3191939860188b429c8b120c2544e3f80260b8c1578a388193099c0644e3b8062170a71cce571125103e56982d3081d38ce2518f049c630e541cb888e9c4b1ffc5758676991f38946474e2980263012712c2e31aba3234241800f1c6635460098898991b003c4524b7980ea0072254c1090952168a51dca0504ca116457585a3190a1b3c1698a3b02aa2aa45bc8c48979717f477d8e571795322e00788aa8c63003c3d7440f804e01c45538c8d1916013420786308b6b120c16085b50b7a2b042a88d509bfb2a9c3434c8f8bfa2fc476c4c5f85ae2b5260cc01313a92fc6018899c9783170c4ea4a45946a151c4074815948a3ccc40a412182aa120c2f485530aa2048475d4b9d98c22fc42f84ac98abe0342558c485096a14c471d8d488b232ac46ad44cf8052170a1f9cc1907e6133c10b8207098d129e0478c5e86ef224c5d588a686b30b0c52f42a5991e06e40dd81ff022616440a2427b89762e7422c8e3f054a121413d837706de2b241ac84a71782144a6cec4850a623d547824d658fde0abc3f6430789760c1a6a3c00f11250c1e7698d9d09760c1c769413d827a37f2599cbab1b3a0c1e6a383a3060d2a7e25d8a9e8a1312f42848b328e8b109c3a24d498a6212d42428e090a4f143c203852693b7276c15789cc992b2d1c2548bae933b12f44ce4bff982206da254c35d09512d2674c8bfe9367233c0a445fd801617f22a4c1bd1365132e2468b49099615225d9c36706ca20921ddc4831aa10d4e0098bb2821712ec1f7848b0002023c64a810b07760b941a98b4b0bb934b60078e249a2b004c614430d9a2a0c32695cc3314990f9601b808507c9338603f85c296ab10c443843e584d2001a155c2ab16a90c3618683e485c7004c67082e30916041c5d94ce185c62dd2585c36518a10f962d583e493e312f40f0820f13e126c60408006877712ec170840b07de0eec0008b0a87770fbc6958cb7077610a62148d1685c7004c171478b8f16381c33642e389163be408382e31a5a3be2171cef90916041c77c8ce1061a0b8c6a489b107ca16ac6bb49b19df2338401c848b08820aac1a289b1003e00840588cab027926c615589b11add352601c82c30b85338677c848b020e3be46708d2d85c616542f382c31aed33866708ef91a0e067c005867118661e5a670cef9176f341c756482f9e9e20ba0f7c3f1039e303c79380ed041e07bc0f147799cd6023c670430d861a0fb412a475382aa1c6e23e8d2c8b7f002c3bc430f80161d92171c5bf04d2122c1718e31061e16fe521800b1a0e3592187c5bf011e326c78d8f0f1d5a11f476b81551a5a002c38d42e3976e0fbc25d85bf173a023c65b8e871c52067c1718d490ea6103428a830f0a1938c67188d07033e002c6c34e31985216fc714c08f1936359e0058d66999b00c40c38ccc95770d7455d4e1f9c2616826a8c15502860454681c1ff0376324a5eccd8b02852e36241815505ae2e3227dc4fb17b207dc0da4c3d872e30f2618c2a717aa0a4c1c882f31a0524166288904979b0e6461f4b1d86d23142201c4030a210aee22e8e0a84672f847978be2835306a4119428d853630c415d828c953f0f8c5e6452185ae055454f81431b1614824cec99d1d7d134669884d089af09940408b210189027e22e8081070635440e78c0f013e2c7426b450988ba02041c181cf0a12303a681c5f7157e0b4c1ae827c8e67340c68446a58d4a) (q (ReplayFast.packedGroup 6 0x8cc1d18e671ade0ecc1c881a905e607f41928bd1001e1a2c429868310ba216416b852b02ea16dc6ad43258d1624c43548935109a24ec49f82d703ba0afc5f484e083fb35bc044844307660bcc0d483911cce0e8c72b86c303fa3c2c1d183250a423d3c72c4325801e1a6434683250d291b0e1d18089097e22a436187c11d2e36a23e0c9eb10e61f044f346c38d8e1a1c3e086c2915327344e987c110dd229e23e84811432067c5164233914208cc45381ef1db222a45b948ab801e22b2454c8a917da067c54948a99e9e14842a98129151a067c53348a7846622844538c2717a2205424082471449229e034894684672284044823291470b5c5938d75156d228604484431cae22844d0819f0c8e3a944ba892b0d6a26e40aa8d9f0a9615445ec48a18112110c72b89830d6a25d449584830a41225e55786b4845f00c40af8071045d1cbe4d0847b13711a2e345872e912b020c5a146c18d82278a442c69312691d2650189e883fb120c0fe43a39cca110a1a8cf1d07460e7c1a8844280c3018454244f985ae2d72030c29300c234221a8c35119d113de1008a9683fb1d2474d847d14e9008e0fe84f709f204dc01148799e6a28a44cb8c428e1f042c65b40a5814a1c3a43bc00b1245205600788908e93120474d473b80161d9a29cc74900d21cea266c089097e35640e584cd036a35e431041d9836a14e40ec825904351ec60ee8b2a8f5f310c6168c9c8f5b120c4e5475385e6319a34dc089097e35640e58c1d089206d412081e304ba1a6c33381190ea6072c18386f68ea7086c5cf83428def057c07646d788fe28aa36ac48308fe274a360c47f13ed1a4e241847f127d1a2e23d847f12d919ee23f88c08abf084c01a8ca318d2142c2af46218686078a2eac2d711d116d616b8ef08b17120c23f89788a132c8433941ab88c2382a049c09304ce06ac003422b811208aa1a0c36f06810d1e2568346813f142404f4587811e2fba0b5cc8702d50dae101836a8afb12e477744f586de3cba273c4410ded10462088bac89ab0224767446585ca17521f9c26b16510eee23f8b048743020460741f3833607ca1abc4b912a501a6087806881ff12343d840f381fe03ca1a3c45b1cd90c1e6dc84e7049230da168c3dd16d90ade66b8866854b1cd4004884a83df01a45b941bd897a2ffa0a2c06916e104960478069024a0b0c007884f0026382c428412580d234b2090c4f509a9044e0188e6e81f7004c51a40b5954e19ea034c00f002601a471180b501f6044c0de85fd024204940a281ef046717f472b8ed683df04a42fe83470249051645c8b59052e2f741198887171a0eea090c5fd17e209ac0de889710e204a41a38120822717f407d811300d206f4458831d18262eaa089c069112903ee05a847b01f604a408985fd024b2fc443c4113897a05d415281db024a161c2c58ac11546044c6818a98816b01a42fe82e31c960e840a28bf110e602d46ae83f3114102d603485fd05c602d44498dbb114d02d62da826b0bfa0b8c15b80b503de12f4703857d0b0615cc1688391114e12145ac831d16660a642328d11115102d645387af016a2a7c18342d185a20d5c1e7835d159a362c68645b580d20b8c52f4145874201a417185fd1c962fc47258873025205d423e84bd054a076c09285870b162b0455181131a060512034c00f00d114660428d5c80d301a435e801300d2323428c8e15011e0f6428e848310e22eac759458187b2147655d8aca8a330b0c437888109060b0c5fe8df2881f22ac63f88a6874306f417188a280d3003c0344377916637620f7caa70d1901a600985fd17e201a2090caa70d1503ee0de88b680d301a407d81ef024217f45758ed6868f120c2a941ef8bfa21c45a182a7005e2d646ae8eb317f903ee17188a480d301a443785fd05c607bc441406980d217f407d837702420d1c1d043bb9cae1a421d0c37702420d9c0de85fd0d16225c09483a10c0a06ec1dd43a186ce022c6ae83d9081d0dde1b381bd0bfa0b8c15b88a3074204a40aa871b0a3a3a0445342b785c6224a07dc5fd13b203ec15b8e570d810ade1b381bd05ae09d456985af07b216146ae860503762b1c43b40fb85c621ca034c0fb00d221bc2fe81ef9102395c090868881f703ec03481ef10f204842fe82b7068f395c34942b782420d1c0de85fd056e18140dd81cf0d16225c67a840d02522c5a15bc121096a254c1f889f104c60d1c0de85fd05c635741ec868b112e33640388aa70252066c0108621056e33e41fa41ef8f5204842fe87ad1cae19d207dc06903de03ea123c1290aa507be0de85fd097a091c0f7802f0c0a2c5410b81bb039e0ddc24185810b8614622c0cd1b005e036c75381e28a331b4436c8b0b0dad0dde01785c316a907be1238377090607bc28acbfd1ab907be2418d5d07b217f456d81ef09062adc2f482d31b9e18520f7c1ef0dad0dde12385fd10e2099c6fe42478bfa0ddc01782470b8627621bbc2d71aba0f6456a8d5d07b216d401e81ef10f903ee0348bcb0bfa03ec6ae802f048e1ea207dc2d707b22bd455b406985c6220c0de85fd05c60ddc3d780fb1aba01a444983a19cae1a3207dc02f016b170c4494069816a12d41f8895313e2098c1d08893153601d445380fb063a01a21d0c8730ea6228a1bbc1bd0bfa0b8c1bb8d5d005e0e8471c85c30d9d) (ReplayFast.packedGroup 6 0x1e7a214c47d08f21d8a165c2cb14bd0fbe3d68a1286830dc41f7870f08520d02266c0110e45131e19e875c896f0ae424187488963055436f44af90d627b2243c269090e115221dc449089e3b52215c265164102462fc8090806f00dc670442785ae282220ac2d70d550cae053889883870f740e1422384d612c411140f3865603ca1f0c42b14710f061ac837f0b890eb62418a7083fb07f42fb4361890625521a2cdd715050c963fb847d10610c4e48c847d11cd0bd60308960854701844a4420780c225b20fec397110501460008201167a014405e41ef99ee2c4c59e41dd890205542f485850aa22dfa0e4c20714ca11e453041c382aa2b820adc0d507b63b92079ca9313f1035e5168481139901d67448d6080c3056c4af81c91b8e018403a84311aba03cc0ee81c304ce035c1ec800b0df61ce4161836716422acc33241dd891a12f45f8808f1681070e0e181c988f6035a0e1cdc700c201d42188d5d01e6070c06b800b07b21bec63c84af0e7d035e030807501ae03cc19281c3824a2fc2079c0d701e611ec49340f380ea01842188d5d01e6070c49187350f9a072417f8e4c8393035c49341c397e20b0c49140f381e612446e380d703b903ce03080750862035c6ae8dc717e2023c493847b1929035e030877900eb124406b81c300ea0bd403a849101e501d624880750386035c6d340758386124406b81c90386124406b80750e4a12440f781c301ae1d041ed800b159612dc0fe41ef80c200e4247849101ae371c79a82a70bce2ce41a287330e4d072623c8740838712440e140f38572035c0ee8dc680c3257c030849103de03ca030cdc703920184052892700aa11ec1338923098e0b0c6d983e080c3124407984271272371c0e4806116ea09c449340619b8e0c4c1518b49054e0182189c1c91b8e0a9c18942a5887211041d68f3c83bb0a9c5ea8de90525072624880f305c624aa0e1c2a501af01d40798dc71c6a1a2c6ae88c901ae2ff426a40d7925601d46e380f31c6a357434584151c6a23246ae895d0fa6214c06b895b18f2256422e8b4881af07741cc80d719f901d6052836101e624ac01a8213010a371c71a868b0782394c26684b311e607246dc8d1b0876078468e81c300ea3784033443b90ae10ec4b444cd8fa235a21e0c4cd0fa50d866e380f30ea2382a079c0f312bd0bd6268874100162dac39c40f3814a0f046e382f501e60ae46ae88c906c21f3c49f84e116d624c2270c7cf18f224f4257c45d19290d8615c88c91aba015413384af06c2395410085cd0aea15446c687cd12462b3416183e0895f357420ac2a717050d8642e85cd109615446c640f385ea0f046e380f30f9e24fc49a88c707b61374424893081e7371c0798361001e12ba1b0c36109ba249c27b8d5c81e7371c20a80f310a505de1b38176895f24bc2638e43118910566e384dd10a50d8626e895c85eb371c1338ec082ef35c473f40f3862239fc1498391053212ba06bc60109c102fe1eb81750402363420a8c6702ee165c297852d05ea15cc2e580bd017e33dc06b8361001e03ca0adcdc5014e056a26ec9671c1513563e988491285134600586fa899b36244a144c78f9a0d9c49144b786ce1bea257c84f10aa2b3c3d2444399be03fe07f84af11ad109e0a2892887e70f5c5ad8ba315950f8e22e84ad09e613421f0c735154e1a9a1bdc37b06fe34c416683ed171d07660ec81b887830f044b6847d127d0f06240847912750e8e0ba8b66847b08f405f433f821e3872138c4831861069e153827106f6342419f807d04c2069c6058b4486eb0a9c0538bd506ea0a4a1cfc00b0cdd00be0178ce0822734740894375884e3ad422081e886df0b5c241844716ca16b41798afd19910d4616b8d4281bb037405041e9878210f40f44325801614e2189c2950526109c27383ac85e327a42408a7685d7002c6b542d180d227fa150c47f05410b2e24189ec854326ac0a28a86845705cc635420788fe11ec544405b95862ad42b8805b017d07f643b8738835315d42e640b98baa1bb2053c0a7011212da053c0b90112110c0538aeb10f20bac153837106de13545b7856b09ea0a4205cc0a710f20a82053c0a7117e26f2053c0890886099c2ed80a70456110c044826703522a9c049820716223c8c59b869b05960e4405c890d0bde003c2f488ad10e62f242a88b25024631aa05cc4430112099c553869b097e17bc00788a30d2219d434b81fd06da312c62840a78886022413385db0352024c2218b110456110c044826703522a9c1038f2307e62cdc34d82cb07220b443588863121a269c4d2899f12e61f7406a82010902178c595856f014e02e2168c4430112099c55380550b160bc4189835105a20f741928b590532225a1a8c8a309b90c9645186b68627228c35d42f191461ab2115c1a9012608aa165c443188632743d783e105960dd4178422b8626260c221808904ce06a42ed820716223c8c59b89c50d3608ac50a88831422229c1c887b08457310c11587ae8627260c221808904ce06a455385db1622081c34d800f0daa2244437883f0d121eac1ee82010bc615bc5664207888602241338aa7099a2e4c79185db097e3c741a8839f07c6081c18984c7041e18840da81bf04c604cc5bc423387ba080456641a98352110c01883f283fb1a445958696835302242218e571142))))) (q (q (q (ReplayFast.packedGroup 6 0x10a1abc33b0026276425e81cb05de30ac10781ff07e20d5472089671acd0d5616181b50bd215441a9c14302a204640f6813304c50d160078e2c8677026478542ef81023cda164c081039615f215ec2cb033e0d12158cb630ed10a8616b8ed6852302646bb4113844e044a0e8c8691b42074413141c1896a3d4a0a2ce31069d04961618874813f149c28b409d8a6212d42428c111562047a04cc09d00d202642a38461014e0d4a04cc09d00d2027c0528265013200c4092800681330274034809f05c602941328291166a357404c836103822ff40a241c185c601a425540998522027c04e8069013205140e0848308f62eac49d41c1813a01a40528265166a35742c08099813a01a4171808b126a39c425e8bab12ae05d456c81ff036e070404c4291813e004c04e806912a1027e04f809c851f002c26341c9805a0722140ce4113b109f60ba878e8393122c71e417d9e0a36744e440c5896a10d41f685331a2d027e25e868a813b027c0418265013a2a9c0be409d813e02740be846106f20a04693833b0592020c59b80c482030a4451c40c5814e0a84080409d813e029c6e3809f06f2020c6b0809d193a107c0be8b1107f2102405081bb07d6116406285ef014e072204ec09f013a119421d82b0813b027c2e8846506f2358425f8083013a240c13e83e682030404606833b051d072600981c885630b9c6568c5685432d341d882ee851f3034694835484fb0ac4170827c8393177c6bd8a4a818b027c062817d813e04260538694818b00c444a409f818a1a2404f81090f1a00340d58a428213042404f846100161e146b5828e8297067c34a409f813e042676180c4817705f40a5409f813e02ec062826501020a8205dc1090176072406282650102176c3c985e30afe0af41a5c00f1e8d0af62e180351aba2fe430440bb818a099404085db02120d2c23f80bb0bc60af42bf800f07ae32c46de40bb8b720f5c23f82650102176c4858ac30b920dcc5e68c3f072e295c25c83570a3a1d4405d43738e3e3cac44d434b818a099404085db02123a0c15e82c5858a2bc215ec47b0b8600d428a41098102042406282650543176c3da41098026027c08480c504ca02042ed85bf018a0a9c2e18293006a0bcc6ae82a115422a1a084c0c50102042415e8373069611fc22385cb09aa22621b9c48909720d5c29780bb9aba13641eb847f16ba35a42238ac3156a0b4c1fe832d0ae6172c2bd8de5017633f427f8391076a106427485290a0614fc007839c857b031413280810bb60af4578834b84ca176c2e1802b06e90af6244852f1aba294c1ec82a717aa0a4c1c883a917c20bcc1be827d05a62e0415e410980260dcc08480c4858b0034266429188fe294a084c4f50026099422c8e751586172408482af0521042608482af06ba28fc610889285230424485835d113e308452d4105801610a2062c697018a041413cc081166e1a52062c0c5020a354a062c08104f217bc3488265018a29ec094855300161ba40e7caa70f19031634885ef04f2020413280c514ce091c00586df154e1e12062c5ef0d22041413c808104ca0314123800b00261dec55386d2818b2a445258c3d116d027e1c180c50966073c630809e851f0fcc3cd4279820a020413c810906ba17bc56185c9051e14f46ae89ed18ca33dc4f5428f888e275c2dd828f002221cc2d182d3121630243b1428f93be242c4ea42798b460b4c04085ef020a09e429e8d5d051e297c5ae8a86851f12a4349427984f217bc0828691051e12bc5b1878c851f168c16985ef0bd20a3c2a8878509622e6a13cc0810bde04141328aa704f2168c1698693051f111c2dd835b0e0a2afa13cc78d001a290a082c1050bce067c0798ac30b920a9c14782c506ba09e43db829107220d2a2f3c691174a04140cf80f30bce1374153828f058a0d7413c87b705220e442fb84af0d5104165d28691020a1a844f685ef04ca19a459a86ab93ca2ff447346698bde177c56086ab025204444a286688d57278c2dc89f68d4304143488ba50bde1a8425782a70d522d642ef8c33158229f470386ea8d53177c5b18ac10f151a8608285ef174a1a4404082a70bfa14f45ac869b8d363d3c6ae8bfd0dbd1a6e2ef8ac10d36381c3708bfd0d411a6e48b8bfd14d104160408e571cba020472b85ef04ca04146ae8bfd0f691a5e0d5846e8d2b004c6b346939bc628e2345c1cb01021a2a1adc3d706b51a46052869109ba371a348c4d112d6257c4aa8857187a16e44a8468b9dce06da344c03104ca26c227ac00f09e91a0e0098a488cf7003c43f46758026243a337c5e3154635a459e890c8ccb003c45a460b80262902300c013147917e623083f28b9b004c52c41bd810a06f229cc48d0a710dee019837a8153029c05445c5814e3ad22afcaf510410a9605382a487c710dc1f144b7804e182a06ec07f01b90bc625b82f089af02142af409f89ae027a2c3c0a70b0d0dae25c836a8b6f02045af458b814e2d222bac0891bed11961b8846481330abc04c457186d235a2290c4810a4115ae10a83a089c3099c27041bd842e06f229cc215037914be25c83068a5b215405388508a430f5c63c44f58cf62292273c4810989035e06b847d08f2274a270ce69011e267226aca39179a29421b0c361127113463498885090225720cec19d0de110a6214875f0902) (ReplayFast.packedGroup 6 0xaf201fc01b014e004c04480e9172601d4409803f014e003c00581810c8e1c5201fc04106da006c7918089097e120c19d80d505ae2ed4559800b04ea164400781bb079e16a42d78d8f18860a3c2ac856909ca3054554803f011a18e40a9832f00dd03a6009804100360a44053808901d219dc40d84f9101e2cdc38e40e98026010414880a7011203b41a08147001603a4240810b0ff103a6007800b1e460224053801b01d22cdc38a40e9801e029c3d78a37148203a41c88201154a048c59541479b0a24040dd8151170e158c551800b167a051a1a0c6cf166e146a076c36d0522029c15c848301d90cee14880a70da5055e0ab85048593116c64242b58902294a159c0290ea2084c2858cc31b7236ac056824904c50aae1218278852302241358aa7021101d64a58074851f0e3c621427984c6058c6c0420d841a06e212fc13b1e4a2402114c0e3051d086e245831118f633c41e783ed055630041a741ed8506177415985aa83a304ec4808d85197a00745a881f50795035e06b82c31d450496092886e838f2d446ec4179811e1134587415f8276240415a8cbd16a200820a3ca4102172cdc3c040d38216034c25d810b06823a1a033c19f06223414033824f1dc503961b68c2481c700cc568408785ae0d9c577835a8107120424188268077120423e8838806f36941b68c5c8037006c60e81cb1b1e0904041803b19462c7c01b8a6e8077006c60e81cb1b1e09040ed8d5908b6112401d808304d602640438aa7038e039410d825f190605940718f15023216dc093801506ba16546cc85ef05a60bb42c98333093a2c9c0bc8588810f006c05380991c52004c00d8c1d0396363c1208083014e00ec043821b045216dc1ae81471176294a0a3c00b01da041659b877a810f004c00d81cb1b1e0d0c60e82411ab207fc053803b010e08142f782630bd204cc2a8811902a2050c4ec40ed9472111c1508be48083029c602401d823632f45a8801c805f1b5450c89c4803700bc00d844b011e328c0e581b7036a2c7c01b80408037006c017809903a2072c040820b036e114c2ed8d76815f1b5c509404184160dac0f1401b9eb600bc161846f1946072c58f80370036112c0db820b14dd006e0e58ca3008215f4434811d01da02bc00d85c4815b056408d819b028d0106739815f12ca11242258119190206d40f68f10806f097405686f71bd500be017803701022cdc1484037806e02040178b371cb900de040802f007601040cf8b37020a00da029c87f19ee20f201bc02f008213140408b37033e191401d803706aa0d2c00587a116ce1cc2020c279005f36dc01d8099005e0104225808f039606d40db8241038e086c0b280e3190604642db83c7070a00542058052838f072c225808f036a06dc12081c7173e07563338f10808300bc01d804103aa17bc16481cb023e0544040800b0bd215440a181ff036e114c0078aa70e310b2601d85ef05923c5c0e5811f02a20474040803d00762b6c00585e906de0f3c1ec8551028607fc0db85f108a61a92164c03b0bde0204164833b1a650b260e5811f023a0b24040803b06ca0d5c1b7c36502a2072c56d866f079e2e7c2f881f9041a058a1abca7900161e2462a8e5714810cee72b860083ab010419d89ed007617bc73d83d703a90cee01d89fe83ab003c56d887c82df07540b2811e8083010419d802f06ae0dbc04c803b0daa111c2e585e31546002c76382f30396047c0a88143153a2cf40ff816f173a2aac394436f81320c6a1abc03b013220521a9c0131419010604c8a12805f00ec04c80410bde0d4c1ab802f05423b5c22d8373088e16b46648a7b05360dbc52143739a8600ec22385ad002609d41b7836514b100be52f810f088e16b42e58e17007629cc087836518c633dc707829b005e24321abc099007601041a985ef067e287401d809914560f5c047844b0892026476382f3039606dc0ff8aa5152e141c0b78b89144d0d4e4e589ed13ca0a846a189fe80830d4c1ab837306ea010434743759cb60dce1ab835300760dcc1ba837d06f216921bec00f0d310de61eb87d486eb0d5c1b983530083072c08f815105ae120c0e5808100810dce1ab83530396047c2b2803b115605441b284810cde0a24017c00f0f6a00bc449435786a6072c08f8151010200ec1ab8ea10d7e278416b804086af0d4c01d8e7b074e0b5c33d847f07ae2ef41aac00f10f90d4e04c803b0676286400980990396047c0a8803b001620546fc800f110200bc2f18dc9107d0cee04c8c26807700ec041833b193604221a5c1730f390cf60098280867700ec19d80130106029c13585db1acd0cee009803b014e0264041833b04d6002c553877a8677029c140833b14120a8425d8c1e8677003c0c042cb8a6e027a15ec0a711dd060605388928087029c6a9403b830230ac10a81ff00760b2c0cf8d07057a002c02142cb8302020401d8b370695060601d8081097a072c61581ff042a0b2c0da820f07e217a42a8835313d9010e3ad827d154900ee01d82151855010602085de80770d5c19d82c3097a072c1f88c2b05de06d430281ff041e116c02183550076395c59b8161094a188201dc03b033e002c19e403b858600ea021cc2b041e072c30284bd058606d41f88ead1cae2cdc1a18263160e1aac0b08181186900ee0e585c300763c446f58667026e)) (q (ReplayFast.packedGroup 6 0xdc00e801b02bf002c6df86fe82a7010c01b81530ce9007623082690066180c18b8ec1130e0fdc2ee842500ca006400b801c82a71204009800b001e0f940a981570efa13dc3954157966e394427b889a82a7054c3bf8c4f0e55054e30183cf0ca5051e1b28cae828b344c7108145141503a6163854504fe2c0c1414083868e11b42e2407d887a0f142928d1e808b09a456b8b2d008a00642004043807e199401f803700a20f94007819f116213dc421402588c23cd415384dd175e33042a183c7004a01f201bc03713ca010c0748083028d03a60a98043028e0b0c01b801b007e03a43f98d690026277c72b8ce682a703a401f80370036051c3f980430cf611fc1eb8ccf0b8e15fc1608adb0d89051e01b80fb807e3a12021c03701d2309a01bc0e9006e010c68580830b7a1912021c03701d2010c07d8083007e006c41540fb868a1912021c037008602e6046808385861912028c03f1a29010e01b80e9008601443228f411c522054005800f1be61c4c32180bf1c92222a028c1cd08be00fc3228f41023e22f44658151102a003c5708df2808700dc0748cb30c8900de05c8037010601441618e570086006c5d985ef1596002c3c483db099e243205cc043010600dc02880e9005e285400d803f100231e44658087805202142e14043810600dc028801b00860b0c72b80870e12021c1618e5700360de4385408786ce0b0c72b8d691d25010e041803700a203a4043801b101a0f5c241803d04ce006c08785e31a863b1c5518ae3065a042c3de8201008631aa043c087001e2232043c5711029020e04180b914ee0bc4028801b010e2ecc01b826700161e1c5658ec101cb0f6c48640b980a2020c043803709ce29ca043c051010603a400d8801142a00bc01b8267007e002c63c87671d82232a041c03700a2006c2418083010e02e400d8ee081730d946d98d690d01021e5b5848301ca0d9c6d986f4810700dc02880e90106006c241826700161bf47608bfd0f79020e04186cd1462120c133800b0ee23b0447d81a90465020e241803f04ce148463c800b11963b043ba403780a203a400d8087017203ec5d98037101e209404184470b5a15dc65c8299103e04ec0058b990e0100de02880e9010e02e400d80fb1766051c3fc8a3d0cba197c520803d188a2b6c01b8577082e0edc1e8833105b9051e07d80510bde2e1207dc0e900a2021c05c801b005e28144008a1506d207f205cc01b017203ec009881706f2206a07dc01316d6294a05cc01b01721ffc00d863f0c7a2034404803d01f60d7c1b18d431d8e0cb417c84330b820b7a07dcd69101902e607d8369017235a450640b986d2120c2b885f7072e2242043c0e900a2021c300805101d2021c05c860b09020a246a340b981d201443068087803602e40438f511d1e048e009881a810f048c2e680870cd5048e241828906ce35a436d8b268173006c05c80130ffd02e605c80fb8026282a05cc3691ad20d4a028c0fb017200fc74f801b0246207441685e30ade2a8c0288575099e1f0a028cb5d07ba08ac16980511cae1c0a091c0e901f602e4091803f001e392c72b87828247048c01f8e9f0126099c01f810b088e17a40a385730b5a16ec2a88a8b0cc229fc48983bb0c1231ac1ee820104e6003c16a823c828f0db401f8ac30aee2c9c2f582d50a8229ec14e85e90aa2111c2dd8573150e24441ee82010c1231ac007823c8217021463640b981f600fc74f80e90216298c01f80b91441042e074803f01f63a7c0858a0f14ca006c01f881d06da099c2bb82990f063b045ac890d09ee2982085c03f01d203ec74f801b007e099c08581470cf220b416b8b5d0f863b0474a414786da099c01f8577164e0a6416b800b0dde19b47608b590d3e13dc375410b84ce00fc00d86cb1006288c2f1856f046623d40058ec10ed103ee07480fb007e006c0858146827306fc662410b807e291c01f8e9f02160db409c813b0aee002c6b9878c827300fc3418da5155a29ec79c8a4281f700fc07d801b007e04e40a3c013102104e601f80e9148e00fc74f812317a63752091c03f0635042e01f8a068213116c0df81390239034e08681cd172212cc322846101a503b663c89dc81a7034c6aa40e98356004c6a380130ff202342fc890e81a707ec15782a70b0e338a046c03f1eb501d66e186a2807f00fc5888108807f00fc230807518ee004c79180a711de004c05388410026029c00d8813011a029c009803f0522118403a80d30502355c0dd84bf011233fc1ae801b01da09ec07440ed88c2355c0df81c5097e022467f83711a1e098c6a280250e860fa41d2408d8522010401f4075802600fc2308d5703760a4400d80ed014e241c0538075097e022467f835d02020232076c013014e2104009803f08c2355c0dd84bf011233fc1ae8291014e006c4ec82b5011903a63688c510db1023640985df0ac22b143694075897e1252037c8e518a223b2021c17102ae2cf2020c46102bd00fe0538eff007e022400d80411726123410a8ebd1af207340df8539049a098c0ac81490336374c6ec4041814e004c01f808904d6176c18780a7011209ac2ed82910a36022405380411672029c3bb404185ae002c5ae8780807f010c04480a7007e004c020890d166e393a020c0a711e23c8c484801b0f7e0db414885b50d3900fe009803f1e46) (q (ReplayFast.packedGroup 6 0x2c540de817919e614cc04acb310d29012e00e806f011e2e4c25e8d49041e012c0da81df04c604cc08c819902f9012e0df804a80df007401f801b00de181404a812501d205847428e7b001e03b441e4125812a0074037812501d2047c0a88c331cb1049600e806f012a12f40928139023e04740a880ef02c6083c64981450586120c619800f108e16044444145807e30cc5414125803a01bc04a80e9897a04e408f811d01d203be60b857904ae078c0d940e982c60594057c20f0245025604a8e7b012a0074037807509b2047c0a88c33001e103a04ac01d00de01d463f8161011a181400d80e9003a01bc03a8c7f02c2023403e8605007e006c09c811f0afa05440b182c3024a025461988f880fb12f410781e1036501d6002857c80df007425e81bb038a06fc046807504f2083c03e812302c201bc00d8c8b0aca18c422385cb06d23c346108bc880df007425e81c5037e01d413c820f02460584077807d011a06ec01f801b015e03b403740af807e006c0a284470b9602bc705880518ca1f120a2c03f0036051470584470b96055c4028c65184221120abc16b1239051622381710b96055c48d8b9707b205120b8c171088d055e6a0815682e3172c48e8b9702d70f644c28d13145d048e24282ca81df00740df81c500ea09e40778b1481db111c2e585810fe63192037c06f0f7503a64fd84470b96239c2c089851c1a1fb203ac0e902c202340dd803f0036048c0768075121a17a42b48a71104205ac04a8171158a2ecc71741718dc62c7436e407581da048c0748161011a06ec01f801b00ea05c404a8805088e172c632891b18a224520b8c161003605c4057c4470b96004c3df80af1c1a205a0b8c013088e172c527815786d22614482407580362f1404a8835152a0da403a8c791b660f6447e40ed837e071400e801b00fa03b2092c0131a55048e0748161011a06fc0e281bb003a006c092803f0036048c0ab87588247099c04a8ec10e42002c3ca81230f31055e0ab8bc4824b2c540f080ed84c604cc0e38d8081d302340df81c5037600745d5804b024a03a460c801b01da157c3dd828b0fdd03b619e801300de0f640764125803a07140df804b175602340dd801b01d204940b88013101d05c619e816b921a17a400985690d9e37ec51e41258036120c09284470b961f14057815b90663192092c01b024a120c0abc01314962c745274125890604943e4828b1031049624184470b962a544c2891c82472014628407d897a078403e40ef849a06f4228810a81d3007458a81bf038a121402581bd01af14dc0f140af888e172c2c0859f0ffe0e54405406f91d60da4037407d8a6a32ea025cd49035a070200ec04b039a3614025801d039a12cc22f8da10272047c0ae8d5504c601f4105861109f9011621a842501de0112041c21319a1012e00e804b011e2ce400d801d00961d44057803f0106397406b82eb01d1020e00e804b011e11342ed404b815e007401f8139009600e4041850b1a3a39741618b3881a7003c745404b803a012c057803f01a60bac00d8e5d01ae03a622385cb00161e446328cf70f11035e4868dad088e172c06b87cb1d1e1f1a06bc367199e247a069c0af007e007409c8da10062142c1318d1d0416053c22885db05863d6a025c04b18a6113c15940af803a00fc00d80d3089a023c23087510bb62ce446580af143a002c06b40d3803a04e406980830072142c68e8d77003a04e401c850b0036123c62980831a3a00fc012869481a7007401f801b01a6314c23b844f056608bc005800f0f6a1c3438c85810e25034e00e803f00961a5c05788cb003600fc06940d78ee231e437e40d386362b2c007841a812b0a9c5a38baf1982102c591404b9b42084c01a84d70a16012c2278c37029a093c7908cc504c5020e01c850b135e31640ac8bea8097084c6dc8d1b047d01161098085006a033a021c00f0249007600e8ed880770e4459b8e7f058621bc1cb89c2806f17dc3ab83950ec1007601b801b0086007401d84b308be0734322810d1e82047c16181651aaa07ec03e8c4d090e0114069808309fa002c0f08c9110ca09146fc4045803a00ec01b845f039a047c08680430c8a0b0c7a080451c5100ee01b8123033e010c00e803b007e03a404282c301ae178c0058aa30096055c3ba404b811e00b403883111b96019c0258435012a047a0a9c01b0ea9048e00e8037008600ec09180e9803a165401b403b88c2382c01682e7003600fc2308ad7165a0f0c64f8adf01d234642008b03087e0e2418c8328803b010c00e803b02a61914161834482a700ec00e804302a61914161881482a7010c01d801d039a117c322811f058622f40a8800f02b637ca01dc01d039a010c01b801b01a62e446768f4102a206840b58d1f06ba19d40f78efe803b010c01b803f003600740cf802507ca054c01d817105862cdc385801b0bc6002c55187071b1a1be20b8c80d100e13dc3de4153806e007402181531d2600dc021801d02a60f9400d803f004a12040cf800b0bc62a8c6c481578ede36343944153803600fc0128b37058620540cf800f111613dc6f9401d803a055c021803702a60b120abc043003a00dc0a984810016004c1f287650efe230c3954153966e048e1618e28803b006c0a981230036054c01b801d00163644009800f02ad007600d803f02a6) (ReplayFast.packedGroup 6 0xcc2e140938032029401982671362067c00c80a509ba0a8a048c019014a00cc0cf80a704ce26c417a403f803202942378267007e024404982c3154e00644aa8093003217545e74093813a006404c8943014a099c049409d80320184151827112ad025600c894f0132081a048c03f0032029423780910586395c00c8955003202945ac8299082a169a048c46f007e00640528b5901220a9c4a1409397fa2cd46ae4091803202941338bfd1d823572046c5e900fb055430a407782aa2d3a037c5970b0605542e98ae480d70f5c0724067888a01dc185403f8032004c007852c805b1654016831100e22a6c03280670aae030400d4027999605740ac8cdb05ca0b840138411004a0f8c131803f0b5501465a38baf09ba069a013c4ad19b60b8422f837b004e074c090403f80720b3407c8d1d00d500ee12482e8806f00a4038831f01ed009e018802702b232ac08d402780621234013815d0225009e05d811e804b04dc5fa4023803a345200fc3d718bd0076053846e8037009c6f74019803a00643bc801d0032122c13485f30036008c3fb801d0032122c01280230d2e006c01f87f300a2007c01b82291be900de56583cf18f63ab2012c0230d2e006c01f87f300320144012801f012617dc01d803680a303ec011c01f003a006424583e5007e006c34b838b00a2023401183131bea0c94161836701c62e4c2ca818f098e039c0ce817301aa18da011c08d0d2e014400c801b004601bc1618b371d2101be56185c9003a006410d815280470234028801f0d2e009400e801909162b0c00585c904361db41618d1317260f3c3cb8eab152e07fc011405180a21a5c0374025803a00640128bb71aa6009600c801d0916009408385fc804b0234012806f80de0062012c019003a00fc00d81c9004a01f4009800f02be334c59b407d80320074062846103da0d7400f801b007e0724012807d01260244005801b007e006400e81c9004a0f94009800f012a227463c8c331a422a5c0a88567016e28045c84095801e004c3958e51166d024e0098dd08123006400e801b007e07240128c0680fb006400e801b007e07240128d14809712f4057401f809600640cf801f00df002c0098e290586041200fc019033e006c3ac804b00321184327801d0392007c0cf83e501d206ec291801314a2241c5258a4f01aa0da40488b94809700640cf80508033007425e8019091a0854025806f08be07344798c910f72000412480ad1e0e0432037c01d097a0064246804b042a027c037807d012614ec67584228127007400c807d091a085425e804b013e14cc03a844d011e357c5f88cf3012901f625e848d0096085403a808f036e06fc08b89b280eb12f457c800516f901be12682511d5e3afa025c1c502ba34e200cc01908b604e409d809300361a5470c81d0804712f45ef8ba8803f116c164802300ea042400f8900804712f4164800502122e4c01180af04c5008e22d813508e2128c1e48472803f116c04e820f1e96058c71981668033007425e801b0046128422f81cd00de01f409c8645021a047c000804b01de058c1078c9103e203ac05c8ce30346302c00c804904ee007a00cc04d003209fa05cc2c3184d01f607d806f804602e4037804b0046073422f801d094212f401f801b0272043408f800b01de01f43b6406f80460734676812717220544025801d0942117c25e801b001601bc09c8ce301de068c0b183c1041e32440ed8d8702ea1534624406f80de008a03ece2b09fa13aa037cbbb0039012e00e8023003600fc02581cd00fa117c25e86410272043408f8e37194a347c5978c9109e6138c20183868097007401181cd00fa117c03a8c7f172233b40d0818d0c8a0004250803f0c8204e42c58227182e38dc64884d31a3e138c1bf851107ea1094210806b0d29008e08c89e500de118400d803f02321fcc025838b003a023c5c9844d021e03b44f681230abe27d44fd89fd09de002c0038d7d1932008c4734123888e172c70881250f761fec3fa81230ff9049656185eb088e172c689816513f60f3c26440ed8fe6271c49b83ef13a2273c076812389f6314208cc03f0036046452f812302c204945d981451041049608c833f00dd048e08c801b1042006c01f801d00de023c230804b0232297c0928bb307162e4c0878123121a051470b8e0f075a13bc3da8023811e113455380e71dae0354011863a828b17dc2bb8b8507220a6414a8a38824701bc0258122824b118400d810f07de368c400873b142e37041b48c5507220a5c502411980960074037808f1726112400d848302ae05ac0a2815b003a11240478b9302d6120c230810f024a003c08c416b897a2c5410b8c1b0379055e241804b00de006c0a281570246056e22385cb02ca056c3e24165888e172c1b38b8518ca246c2e7890682af01bc02581450906118400e810f0bc2002c2fd81570906004c5048bfd1199055e2248b15037a05e40ed85290ee61dc461c876a824700740478b93097a2c543028217037e048c0f1414580de118401f801b143a2014241808f089a002c59381cf054103b64e787ed1b862382025c06f0036043c025808d01da3874410816106ce004c0078c25112503b600d80ed0267003c3d9412580363812076c06f009602340768161021e003c6f68c7907b2211208cc83f1b86216a076c449003a)))) (q (q (ReplayFast.packedGroup 6 0x843a6826700f90086015845308a20c1c03b801b04ce391a00dc03708a61144183826504ce000c13480711556018c179842f0036098402781ff018612dc03982d3066605440d080211c320bb414c851f01ba06ec237806715e625bc58c892080cf249c58c897c809f006c1308037000601c403180f51556114c002826504d206dc03380e101b637640818daf009d01e64bf898f053626a2033c00504ca000c13480cf096e10146d7401b806e000c038806301ea00142298067036e346c13180df045a006a033c037000601c4031845308a20c1c10280c302d2006a01bc45308a20c1c03c826104ba05a4229809508a20c1c130818b031a00dc0388d1b0006013c2aa84130186019c0588df103e623fa03cc453012a114418380790316098c10280df1e12006a03cc19b00f206641bb409584920252062c02b0bc1030656080bf8056177a05ccdb1015f00ac22340a18056179204ac0850419024e015854a809707d40fc811c805f0064025402b812600ac4d08013005d00ae017802b08fe004c4df402f8056024c08080950056024c536802f019211fc17589a0812b00ac0498a6d020200b44df4093812600bc0158ea5033e02bc04f409380320254049814a812b0254050847901261d3a050c093005621b401580931d25025601580d28127024c01780a10172025436f802b08fe1bca05cc03d005e0284697820b0426080c666816d04c22c22050c02b14d90256697820b0426061c66c4093966e11dc017803f0056034c752403f811e001469781af08a900ae0158779005d00ae015803f00bf006415b403f807e00ba015c02b0e5e00ac02f802e805700bc015804b80d2029401fc03100e900ae017803f042a34bc03a802b08ee012c3a68001175212f40db81eb012605fc467813d046234042c68497018e01f2049c2151a5e029403a802b08ee012c3a684bd000206dc0dd800302922ddc0a8830502da04540d285830b7601f45d58093079e132a049c45d1a6a260c17981831341012e10a807500022ea425e81b703d615ac1f8804b1a92078a03ac6bd133900fe017803f0e5e017e03480a51b8a00c427083e0807f11dc01f807501260854218818502fe14c425a8e090a1e101c04a8ab11a92304411b814d04ba08240018afb00be325c234846708d6008419c849880bf000470484b5083e31cc1fa80a11a8a3a3402f846b1b2d02561118e2709e1024e29884b51e0a128c10a850f029e052411a8ca680eb00c466681871a5e32d410c8f050422128c66c816c807f00fc22b8074807f085403a844d011e357c649853903d6035a017c02f003200fc171806906c100fe2f7802f001e21ec0cf80130fe100be4ba8483134200bc0cf8afe805f25d423e89b8805b00640cf8e93019200b4268803f127d00b674980c916b2067c05382a7017200b404a8092805b00bc01689d281733a8403b89f2812b067c74980c91cce02e40078095115902e64fb80b900ed024e161800b04ce024c06485088127002c0cf80930ec635b403b4093833e024c36386e5090601da04ac00b025222bc3cd80c913fd00e601c809509ba01dc6734095891e041c7494039813202fc01c8827033e20dc41c4039817e09b41538095014e099c15d8e0b011e001c01c819f14ca2cfc53b403994da00e407940bf854e3a5c5ac8e92812b006404a8b59014902b600c894d13a201a40568a32817700644a08069141902e636084830d82120453540b7803224cc03489de816b00343a640af830e34bc18b80cb0c0502b62408076804f31640cc82550072122c17382e519ba03fc617849719be2d5c39e80270321027e03e87110e8d01f6006807c813b018c217832108820cd4684403b88a60964124824f04a200ec0328cbb09da13cc3a2409184c2066c70c408d91ee263203ec00910c101de01f802d08de01dc046800b012201f416185948123002c161826700fa31b46ae8bfd0f0901f62f4800f00fa198a046c07708de029c72e4077805a11bc1338077011a0b0c553408d88de029c7ad407788de00fc016826700ee0b0c2f48585011a067c0bb831100660ecc4d881470122091c4174091816a19f433f8ac71d8a2a5a046c5e900fa30941b384470b9601a4133800f0d1a2ff45fd8d5d166a1a0203bc03f0bd201f423780a70d1d00b601f846f011a00b404e8d76805b11bc01f8077011a02740348093001e099c553813f1c5a37cc448888b0c860f6c2cc80bf111e00b4441408d88de00fc03b808d117a023404882af003217a42c2839f0252002c3388110812313741338ec1054e2d64157869a80ef11bc01f826700ee042c0488069014e02745118a1f074623d204ec069027e027a03bc091014e01dc50f8f4f0d9501de04880a7055e0274547827d025201dc5bd409d814e0264157806904ce13747608d5d015e02b404e8a811052070c52e40af82aa3b5a056c12900d21c6c2a7820115110246048819f00d2029c133813f0216357404980ad013e288c5078a1b178e1d4c1d9409f855e027a056c091012601a4053813f08c6352c04fc2670216006404c82bb17aa382c225808f03b2163459d8b4500f22f5a049c26702163922048c091014e024c04e81550562029c1578a7a813b029c36582af0dcd024e053824716f502460538b591cce0a9c3658247143500fe237803f0032029404880930586) (q (ReplayFast.packedGroup 6 0xe000800280ff00040d84073886e07a2035c13b08b611cc251825e80d300045754061800210aa029c07f137501461eb89be8087000459c403f807a031201cc0a71325009e0538afe803700644d540058032219a000c0530002006c6a840019eba01440298069003602140028001007202bc2e5802706ba33dc4224027811e2ebc000c01b0002014c0478043000a123c072805100d23d7416180811be61eac4478891111614ac1ed8073111a12cc69f80bf012a221c56081ff0252311c62d40059eba00140468518800b0144029806900363d741618085011e22b4441806b176201b2000c0530036010c0448489007e00140008e62800b014402980690036010c244803f1cf9000616180430112006c002808f1cea020400087a31c5a0f6c0488e0b0799000600d8085108a014402180010912009c0d7814d02a212cc029803f07b631f439b405180a20064029c01b10cd014600d804301020184052805110b1006e0078bc3001e021400d89a100a602346ae401b803612cc021808f0929014e008800f05860214047897b01be3572013c043011e0014576401b801e010c4dd801b058602043ec808511a202243f3807300ca0f6c1cc898b094e262200dc027001e26d428c8027001e26ec02982af06d2010c04780110036266441180cd1341014e04087e1055e3d32028c489007d009e28c8e1b001e010c0138489007e2efa013c027011e004402180810002016406f85ff134201443f287e900360e6427784db06ba1fac3ed808f0619014624780590b920da40398c2119ee0f3c4e08b8f059e2ba410a8442804f023c0088043001e009c24780df1341009e021808f0102000407287db00b2037c1b480730b92268467b83cf13360b3c6ef8215004d010e021805113260044021886680a3014c0218867019e023c5df858b00a1033e0218081011e014c1538baf06b20ada029c0530586010c4c140538112010c4d5405189ba2d1c1528c03175d010e021808900563a12021c02b010a358c00780510056010c0478873019e354a028c02b0102014c0768043011e0b441ed800f0f521a1c2a4887d002601444384053810a357405b80530056003c0468872816f00ac6a9405381da01a4021802b010a023c56b831506ba016403685c900a6004405b83db11c503b601580191db9010e0158089008503ae1ec809081d30f6406a40e786ce01b2072c26715b9036e1cb806481a308b41128962818b06ec049407f86ca0342014c36500e1001e03f8029000d01de06285fb015e172c26f80db098214041a4406f81a601ba015c02b00ed01be015806e81c700ac5ed40e180562af206fc02b0b0103760158cbe81b700ac61d40d780562b9206ac02b16d1034e015860681a300ac6d9405b8056016a067c02b1929033601584a8819700ac14640c380562e12058c02b0aed02ae0158d3c814700ac2a940a180560d3204ec02b058102560158506811b00ac5fe407d80562b6a03dc02b1b2901ce0158c7880e300ac593406d80562b2a033c02b1569019601585f680c700ac55b405f80562afa02ec02b170501660158ac280af00ac2f1404d80560afa025c02b0a0901260158142808f00ac0a0400380062c8201ecedf12e900ee1c0874c806f00ac2f4402580560a22010c0a11771006e0158c6e802f00343a6801580062a9a003c00700071144226826504d6006c087801918a6000c12c81e5026e012c5fb8cc7004a33146f8838b0fce07dc6a786230c32187c3198195077204bc2c7856d177e02aa001c01b003209ac133845104d202c401b83af073600843a6800301fa093c00a8193085e030a00ac26708a209a4316849f00cd000e00d801904d600843a68267006e0e6c1d780b110ce0014132844d00061874078803b0c5a017402c86250c2e025412486270146186c00b80150c52047408d88df008e012431780cd0c5609bc468403b84d6006c00c886700421d341338037075e0e6c30e80f1000609a41ff803b064633ec03d83331a12013406d88da8077099c134802107fe064c1358037075e006c00c839b0c3a1d34058825b10ce0014229844d0006114421c8421085a18d403e80950482189424d862700ae028c30b861b002e005405981d708ea2c02010c0710162008401d8243013900ee03880b100420154133826b0036006401b839b075e000c134803d1556018c31280f900da1244046807308820c8201bc0b10006017c038803b00c603d401b403b80be01c405880210036114c133800304d20624128803b00ca13b409d8ddb16962e62061c3370645017e02f801a8163113400d816304f2071408f409d800a114c0dc407d8a2e034446a406580e21134228801b18a6000c555806500fa093c0b78278812b1134228801b18a63c541554091805617b2036c26b04ce0ebc1cd86170c4e065c036823b1c261572046c26704d2064c0388003013901f60018071155601941278091031901ce038826b08a6099c001845104d22aac0318ddb085e0c841d58333081a00dc1298e0107ea0e6c28b88d50c69019e033898d05fe2652033c30105fa268a01bc26b08a6099c001807119b2018c0108253077d006e133846f003609ac1338be68037006c0334021800600da00dc02b10ce006c6ae85f50041019e1338992809f00ac14540378492092c031402184ce09a4046401b8036) (ReplayFast.packedGroup 6 0x8400180c90046007a001c01d1db6008c0018103001e0c6a00fc00f1a95000e0108edb0e5a008476d80fb1db6040c011800f0e763b6c0138021006a00c40018ce1003d00d676d8035006335740468020804f008401383091b25009e01080231db6040c007802704ce184c6ae800b0ece0aa402e402786063352011c0211db6008c013401f8086040c00c8213003e00c4068832701fa031c6548db9089e020c61b8199012d00c601a8213003e034402280fc804f040c04c804304ce0a9c0628bd5052602a467240239db6040c04c80210192382c5ea82a700c22f84149807300462d1433380b28047018408180991bfe3422010c10d1db5003e76d810300263bf400780fb003a040c0098efd0006002c057802101a619b2010c5cb0206004c77e8003001600bc5fd80d30ce5003e081800b001e010c38b8103002603ec77e401f806a040c00c8d25071a34ec22780831b0630da008c0b91df9001e05e80d900950006010801f1342009c0818001137e001c4ba400180023bf400880230002008457b801f1342009c1a886848047000477e8027003e268479580fe8043000477e80b5003e26840008efd004e03dc084401f810a040c4ba86b50042007c01b40218002008a00fc5510b0a3b4406b81bb0161000600086b5010a0a1401389a10072007c01880208073000435a804910cd00c64d0801f007e26fc0138b6b1305008601e89828003000400fc10312e9000601c89a102aa009c00089b90702367c0708cef0aa207fc0dd804701ca014401d40018072268400f84b910ce2efc0008b59054e260a00fc4910072268401380310042010400f85131305010601c89a10a2600044c14021937a19443268155004e26d401b80210aa201340234031937a193401c89a102aa009c179831d0e9a010401885bb1afe356c1eb82d7137e260c2428ba7004226d2020c027097a010201dc0391342019c01d86550cae01360aa80bf01c2028c5608239032a387c768403b85e600e44d08155004e124c02c80e119de17242bd81ff037603c407289bb137e031c281839109860d2201cc19f02aa26e401d81071a0e113c01c404980d22efa01fc01d1356001e4c18049000e00f677e82b902061f8c01e803f1aba01f44dd83a103fe2ae435a80f500b61d3201fc10b00c5001e3f1804f1aba001c01f404995fe0d9c07383d91aba18140dd855b010e1ad2020cec7137d00e607c89be8063160c2cb811501220122011cefd002b003400a874c804300dc2c280571546028c06b81131da204ac09681ff03760874072807f01e226fc0ed89bb1d8e350c03b80a105ee0b641c98220802b01540768023020600c40108039134201044cc89710c92192c49280150d5e015c0aa80a31546024c070812b022606ec0ff823901ca01fc07885a1137e076c4dd859d1d8e0284249817a808300840768023134200c4020806f015e013c2d68d5d16c203dc4c4404193420e5402080f701d63572020c9a10022217c05785b10196038a01cc0210062008c07689a10072040c07789bb015e16b40208977009a03dc5cb88dc809b040c65c80ac808303bc4dd80af0b960e540558c751a82167c0ed804111a21f6476081cb08a60252020c0f7107500e60768023134200c400a805301ee11840804021807200540188023020603b44d0802101ee010423080df11b100860768023134200e400a803100a60084037804d131100861ca80ef137603744c0841d00421f62029c6af12f601360778052807300540188023020603b44d0803912e21abc492899102aa01344bd82d70182018c01e87da809b03dc0668d5c807303b401189a1006200e407b8d5d07b2035408189b712ee24b432d865900de168c16981110b7601ea01cc0ed00462684081803912ee24b432d865900de262402681108073008c07689a10062013c6ae802301da00e401880ed0046268400a803f1b6a26fa01fc103007e1812018c0270047008c07680b700e200c4087860c8063004c03880b70062005407980bb0d920f5c213806280e3005407680b7055a004c0188075003a01c43eb80570afe02743694071814e0d9c5b586db00e1029e01880a71362114422983068183024c060811701c102b60568988822f26ec0dd81ff01e104462cb85831a6e3b4406b811303ce087411c8130807b268404583d907ae35744df8007171618144dd81bb007a042c286401f897a12cc4df801f137502460dd81ff012102c60ff80b0806700cc0794039815e02944d08923009a044200ec117003a00e208bc0111b9a0caa089c155008d044600a86a6821f00c4079410d821a3be40814097812e0642086c0130205029e09981028137029c04d410b9d52001c3f14109809e3572081c8670022040a03ec3d900f9040e02189a1004e040c6ae808d132504165b587e28207264c1338612804f009c4d5410181be234a060c0c1161903fe00a874c80df005435c4001800201ba04dc001013503f60008ac881f7000471d40f98002077207bc0010a7903d60008e5681e700045a140f1800223ca077c0010c89025e000809681db000459b401580020052072c0011925033e0008b92818b00042ed40b18002166a04ac0010369024600081b6811f00042e1408986ca02c2042c0010b29005e0008016809b0b5c2d685bb19920a1c0264073877a01ca040c0191341))) (q (ReplayFast.packedGroup 4 0x5a008c0ef003226ec05f85d90a8201b40328417011200a41db833107f619341ef40098032001c004845f13760d9401280108013007400c89bf000e0bbc07789bb0fce00a400c800700da0f3c4df848b05a6353400d8065015e16b400483b718c5006e16d86b48013001c00c806d079e26fc1698c890e9a0f541e980650012009400c864d017e17642a084330b6602bc2d6801b053e318a00dc5410bae0e7430784ef043d002e00f8005000e00644df801b185603bc10b800b1375006e00e8007003226fc00d84a113761f9c0108efd010e3aa401440218186036c3d3401b8032002c00bc0ef1375002e03e88da800f00644df8007003a00644d0800b01de26ec06780af0b5a005c6648ca10d661f7c61582ef0396083c0ea809a802f007400c808f13420a6400b82d71cbe308a00bcb5300bd002e00e800b00323bf405785ad002e1acc16b8cc905f60a6403c806b1359005e77e8019002d001e00e801901da1d2a002c01f000e020400c80ed0e9a002400240078032001c082801d0035001e00e801b011600646a18057015e0b5c2b78ae30b96008446d800307ae080470680068043350c04580190215007e495800f8056000a005c13f000702bc2e5801f0042000c0cf8edb0192008c081802f001e002c0168bfb0ecd007e00e8edb0206) (q (ReplayFast.packedGroup 2 0x7c00c88da8013007400f801917ce001400f800308c2162a003c0050006007c230858b003e006404f80330009000e001802b1256001c77e81ab0009001e0038019050a0052003c013003a029400280ed01ee3574494892d01d22682002c005003e00644c14005803e00140058081000e0064004801106ca) (ReplayFast.packedGroup 1 0x78001003e001423080030b163bf400f8005003200343a680f70012007c0038081009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19800 : (runProg 6 (evenMask 217) (s19800,get4 s19800 0) p19800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h75 h83 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s19800 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z7249,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1486,Z7684,Z1486,Z1486⟩,(R u48 Z2364 48),Z3856⟩,⟨⟨(R u89 (R u65 Z440 65) 89),(R Z7353 u75 75),(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R Z1762 u66 66),Z7822,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u49 Z2699 49),Z6916⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7453,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1996,Z3121,Z7045⟩,⟨⟨Z1184,(R Z7591 u83 83),Z1184,Z1184⟩,Z2180,Z3493,Z7144⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R (R Z7267 u54 54) u118 118),(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1534 32),Z7751,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2429 112),Z4296⟩,⟨⟨(R Z510 u66 66),(R Z7370 u75 75),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1845,Z2840,Z6942⟩,⟨⟨(R u3 Z942 3),(R Z7489 u83 83),(R u3 Z942 3),(R u3 Z942 3)⟩,Z2024,Z3191,(R Z7066 u75 75)⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7607 u54 54) u83 83) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2223,Z3614,Z7171⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7298 u75 75),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1599 96),Z7775,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2481 112),Z6230⟩,⟨⟨Z645,(R (R (R Z7391 u54 54) u75 75) u118 118),Z645,Z645⟩,(R (R Z1896 u5 5) u33 33),Z2962,(R (R Z6977 u54 54) u118 118)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z7522,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u112 Z2073 112),(R u48 (R u32 Z3283 32) 48),Z7094⟩,⟨⟨(R u89 Z1336 89),(R Z7632 u83 83),(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u112 Z2275 112),Z3675,Z7194⟩⟩,⟨⟨⟨Z330,(R (R Z7323 u75 75) u83 83),Z330,Z330⟩,⟨(R u96 Z1652 96),Z7799,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2558 113),Z6643⟩,⟨⟨Z706,Z7424,Z706,Z706⟩,Z1951,(R (R Z3025 u51 51) u57 57),Z7012⟩,⟨⟨Z1129,Z7548,Z1129,Z1129⟩,Z2140,Z3412,Z7116⟩,⟨⟨(R u89 Z1399 89),Z7660,(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2326,Z3767,(R Z7221 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z7254,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1501,(R (R Z7736 u54 54) u118 118),Z1501,Z1501⟩,(R u112 Z2378 112),Z3869⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R (R (R Z7357 u54 54) u75 75) u118 118),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u3 Z1774 3),Z7829,(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R u113 Z2720 113),(R Z6922 u75 75)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7458,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2010,Z3140,Z7050⟩,⟨⟨Z1194,(R Z7595 u83 83),Z1194,Z1194⟩,Z2185,Z3500,Z7151⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7272,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1548 96),(R (R Z7760 u54 54) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2433 112),Z4568⟩,⟨⟨Z565,(R Z7374 u75 75),Z565,Z565⟩,(R u68 Z1851 68),(R Z2890 u118 118),Z6947⟩,⟨⟨Z993,(R Z7494 u83 83),Z993,Z993⟩,Z2028,Z3211,Z7072⟩,⟨⟨(R u96 Z1245 96),(R Z7612 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2232,Z3635,(R Z7176 u75 75)⟩⟩,⟨⟨⟨Z289,(R Z7306 u75 75),Z289,Z289⟩,⟨(R u96 Z1603 96),Z7781,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2507 113),(R Z6413 u83 83)⟩,⟨⟨Z656,Z7403,Z656,Z656⟩,Z1918,(R (R Z2971 u50 50) u57 57),Z6992⟩,⟨⟨(R Z1090 u81 81),Z7527,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R (R Z2105 u9 9) u33 33),(R u112 (R u96 Z3310 96) 112),(R Z7099 u83 83)⟩,⟨⟨(R u89 Z1340 89),Z7646,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2285 112),Z3703,Z7200⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7328 u75 75) u83 83),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7804,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2668,Z6889⟩,⟨⟨Z719,Z7430,Z719,Z719⟩,Z1959,(R Z3046 u115 115),(R (R Z7017 u54 54) u118 118)⟩,⟨⟨(R Z1143 u118 118),(R (R Z7559 u54 54) u118 118),(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z2146,Z3420,Z7130⟩,⟨⟨(R u32 Z1432 32),Z7664,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2333,Z3774,(R Z7225 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z7258,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1507,Z7742,Z1507,Z1507⟩,(R u112 Z2388 112),Z3875⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7361 u75 75),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1812 u115 115),(R (R Z7836 u54 54) u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2787,(R Z6926 u75 75)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7469 u54 54) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2016,Z3154,(R (R Z7055 u75 75) u83 83)⟩,⟨⟨(R Z1199 u83 83),(R Z7599 u83 83),(R Z1199 u83 83),(R Z1199 u83 83)⟩,Z2189,Z3517,Z7155⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7283 u54 54) u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1558 96),Z7767,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2437 112),Z4656⟩,⟨⟨(R u68 Z611 68),(R Z7379 u75 75),(R u68 Z611 68),(R u68 Z611 68)⟩,(R u68 Z1857 68),(R u113 Z2927 113),(R Z6963 u83 83)⟩,⟨⟨(R Z1014 u4 4),Z7502,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u48 Z2041 48),Z3248,Z7079⟩,⟨⟨(R u89 (R Z1301 u81 81) 89),(R Z7616 u83 83),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R Z2240 u75 75),Z3649,(R Z7181 u75 75)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7311 u75 75),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1607 96),(R (R Z7789 u54 54) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2516 113),(R (R (R Z6431 u54 54) u83 83) u118 118)⟩,⟨⟨Z670,(R Z7413 u83 83),Z670,Z670⟩,Z1923,Z2993,Z7003⟩,⟨⟨Z1095,(R (R Z7534 u54 54) u118 118),Z1095,Z1095⟩,Z2110,Z3328,(R Z7104 u83 83)⟩,⟨⟨Z1347,Z7650,Z1347,Z1347⟩,Z2301,Z3735,Z7205⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7334 u75 75),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7810 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2676 u115 115),(R (R Z6896 u54 54) u118 118)⟩,⟨⟨Z735,Z7444,Z735,Z735⟩,(R Z1976 u118 118),Z3080,(R (R Z7027 u54 54) u118 118)⟩,⟨⟨Z1149,(R Z7569 u83 83),Z1149,Z1149⟩,Z2167,Z3446,Z7134⟩,⟨⟨(R u96 Z1446 96),Z7670,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2339,Z3823,Z7230⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z7263,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1512,Z7747,Z1512,Z1512⟩,(R u48 Z2406 48),Z4096⟩,⟨⟨Z501,(R (R (R Z7365 u54 54) u75 75) u118 118),Z501,Z501⟩,Z1818,(R Z2834 u115 115),(R Z6931 u75 75)⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7479 u54 54) u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z2020,Z3158,(R Z7061 u75 75)⟩,⟨⟨(R u96 Z1229 96),(R Z7603 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2205,Z3525,(R (R Z7164 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7289,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1574 32),(R (R Z7771 u54 54) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2474 112),Z5162⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7384 u75 75),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1871,(R u113 (R u89 Z2934 89) 113),(R Z6969 u83 83)⟩,⟨⟨Z1030,(R (R Z7507 u54 54) u118 118),Z1030,Z1030⟩,(R u112 Z2065 112),Z3260,Z7085⟩,⟨⟨(R u89 (R Z1306 u81 81) 89),(R (R (R Z7623 u54 54) u83 83) u118 118),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,(R u48 Z2261 48),Z3665,(R Z7186 u75 75)⟩⟩,⟨⟨⟨Z309,(R Z7316 u75 75),Z309,Z309⟩,⟨(R u96 Z1644 96),Z7795,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2551 113),(R Z6441 u83 83)⟩,⟨⟨Z697,(R Z7417 u83 83),Z697,Z697⟩,Z1933,Z2999,Z7007⟩,⟨⟨Z1122,Z7543,Z1122,Z1122⟩,Z2134,Z3375,Z7110⟩,⟨⟨Z1359,(R (R Z7655 u54 54) u118 118),Z1359,Z1359⟩,Z2313,Z3761,(R Z7217 u83 83)⟩⟩,⟨⟨⟨(R u68 Z391 68),(R (R (R Z7338 u54 54) u75 75) u118 118),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1755,Z7817,Z1755,Z1755⟩,(R u49 Z2692 49),Z6910⟩,⟨⟨Z770,Z7449,Z770,Z770⟩,Z1988,Z3100,Z7038⟩,⟨⟨Z1167,(R Z7577 u83 83),Z1167,Z1167⟩,Z2171,Z3460,Z7138⟩,⟨⟨(R u96 Z1456 96),(R (R Z7678 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2345,Z3849,Z7234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z7250,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 Z1497 89),Z7686,(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2375 112),Z3861⟩,⟨⟨(R u65 Z441 65),(R Z7354 u75 75),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1763 u66 66),(R (R Z7823 u54 54) u118 118),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u49 Z2700 49),(R Z6918 u75 75)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7454,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2004,(R Z3126 u57 57),Z7046⟩,⟨⟨Z1188,(R (R (R Z7592 u54 54) u83 83) u118 118),Z1188,Z1188⟩,Z2182,Z3495,Z7145⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z7268,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1535 32),Z7753,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2430 112),Z4396⟩,⟨⟨Z518,(R Z7371 u75 75),Z518,Z518⟩,Z1846,Z2873,Z6944⟩,⟨⟨(R u3 Z953 3),(R Z7491 u83 83),(R u3 Z953 3),(R u3 Z953 3)⟩,Z2025,(R Z3206 u118 118),(R Z7067 u75 75)⟩,⟨⟨(R u96 Z1241 96),(R Z7608 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2226,Z3616,(R Z7173 u75 75)⟩⟩,⟨⟨⟨Z276,(R Z7300 u75 75),Z276,Z276⟩,⟨(R u96 Z1600 96),(R (R Z7777 u54 54) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2483 112),(R Z6255 u75 75)⟩,⟨⟨Z647,(R Z7394 u75 75),Z647,Z647⟩,(R (R Z1897 u5 5) u33 33),Z2965,Z6978⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z7523,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u112 Z2074 112),(R u112 (R u96 Z3300 96) 112),(R Z7095 u83 83)⟩,⟨⟨(R u89 Z1337 89),Z7643,(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2279 112),Z3677,Z7195⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7324 u75 75) u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1658 96),Z7800,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2628,(R Z6885 u75 75)⟩,⟨⟨Z714,Z7425,Z714,Z714⟩,Z1954,Z3032,Z7013⟩,⟨⟨Z1133,Z7549,Z1133,Z1133⟩,Z2142,Z3415,Z7117⟩,⟨⟨(R (R Z1411 u75 75) u83 83),Z7661,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,Z2327,Z3769,(R (R (R Z7222 u54 54) u83 83) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z7255,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u89 Z1503 89),Z7738,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2385 112),Z3870⟩,⟨⟨Z459,(R Z7358 u75 75),Z459,Z459⟩,⟨(R u3 Z1783 3),Z7831,(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R u113 Z2724 113),(R Z6923 u75 75)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7460,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2013,Z3141,Z7052⟩,⟨⟨(R Z1195 u83 83),(R Z7596 u83 83),(R Z1195 u83 83),(R Z1195 u83 83)⟩,Z2186,Z3501,Z7152⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7273 u54 54) u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1549 96),(R (R Z7762 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2434 112),Z4600⟩,⟨⟨(R Z590 u4 4),(R Z7375 u75 75),(R Z590 u4 4),(R Z590 u4 4)⟩,(R u68 Z1853 68),(R Z2892 u118 118),(R (R Z6954 u54 54) u118 118)⟩,⟨⟨Z1002,(R (R (R Z7496 u54 54) u83 83) u118 118),Z1002,Z1002⟩,Z2029,Z3222,Z7073⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7613 u54 54) u83 83) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2237 u75 75),Z3637,(R Z7178 u75 75)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7307 u75 75) u83 83),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1604 96),(R (R Z7782 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2508 113),(R Z6415 u83 83)⟩,⟨⟨Z660,Z7404,Z660,Z660⟩,Z1919,Z2979,Z6994⟩,⟨⟨(R Z1091 u81 81),Z7528,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3318,(R Z7100 u83 83)⟩,⟨⟨(R u89 Z1341 89),(R (R Z7647 u54 54) u118 118),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u112 Z2286 112),Z3704,Z7201⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7330 u75 75) u83 83),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7807,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2669,Z6892⟩,⟨⟨Z720,Z7431,Z720,Z720⟩,Z1968,(R Z3047 u115 115),Z7018⟩,⟨⟨(R Z1145 u118 118),(R (R Z7560 u54 54) u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z2151,Z3434,Z7131⟩,⟨⟨(R u96 Z1440 96),Z7666,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2334,Z3794,(R Z7226 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R Z7260 u54 54) u118 118),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u89 Z1509 89),(R (R Z7743 u54 54) u118 118),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u112 Z2389 112),Z3878⟩,⟨⟨Z488,(R Z7362 u75 75),Z488,Z488⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7845 u54 54) u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2807,(R (R (R Z6927 u54 54) u75 75) u118 118)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7471,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2017,Z3155,(R Z7058 u75 75)⟩,⟨⟨(R Z1200 u83 83),(R (R (R Z7600 u54 54) u83 83) u118 118),(R Z1200 u83 83),(R Z1200 u83 83)⟩,Z2192,Z3519,Z7157⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7284 u54 54) u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1559 96),Z7768,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2471 48),Z4664⟩,⟨⟨(R Z614 u75 75),(R Z7380 u75 75),(R Z614 u75 75),(R Z614 u75 75)⟩,(R u68 Z1859 68),(R u113 (R u89 Z2928 89) 113),(R Z6964 u83 83)⟩,⟨⟨(R u68 Z1027 68),Z7503,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u112 Z2058 112),Z3249,Z7081⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R Z7617 u83 83),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R Z2241 u75 75),Z3656,(R (R (R Z7183 u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7312 u75 75),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1608 96),(R (R Z7790 u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2518 113),(R (R (R Z6432 u54 54) u83 83) u118 118)⟩,⟨⟨Z671,(R Z7414 u83 83),Z671,Z671⟩,Z1924,Z2994,(R (R Z7004 u54 54) u118 118)⟩,⟨⟨Z1098,Z7539,Z1098,Z1098⟩,Z2130,Z3337,(R Z7106 u83 83)⟩,⟨⟨Z1348,Z7651,Z1348,Z1348⟩,Z2302,Z3756,Z7207⟩⟩,⟨⟨⟨Z382,(R Z7335 u75 75),Z382,Z382⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7811 u54 54) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2677 u115 115),Z6900⟩,⟨⟨Z749,Z7445,Z749,Z749⟩,Z1977,Z3081,(R (R Z7030 u54 54) u118 118)⟩,⟨⟨Z1160,(R Z7570 u83 83),Z1160,Z1160⟩,Z2168,Z3447,Z7135⟩,⟨⟨(R u96 Z1450 96),Z7672,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2340,Z3830,Z7231⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z7264,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1516,Z7748,Z1516,Z1516⟩,(R u48 Z2407 48),Z4100⟩,⟨⟨(R Z506 u66 66),(R Z7366 u75 75),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1821,(R Z2835 u115 115),(R Z6933 u83 83)⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z7480 u54 54) u118 118),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z2021,(R Z3182 u54 54),(R Z7062 u75 75)⟩,⟨⟨(R u96 Z1232 96),(R Z7604 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2209,Z3533,(R (R Z7166 u54 54) u118 118)⟩⟩,⟨⟨⟨Z244,(R (R Z7294 u75 75) u83 83),Z244,Z244⟩,⟨(R u32 Z1577 32),Z7772,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2476 112),Z5175⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z7388 u54 54) u75 75) u118 118),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z1873,(R u113 Z2936 113),(R Z6970 u83 83)⟩,⟨⟨(R u68 Z1031 68),Z7508,(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R u112 Z2067 112),Z3262,Z7087⟩,⟨⟨Z1307,(R (R (R Z7624 u54 54) u83 83) u118 118),Z1307,Z1307⟩,(R u112 Z2269 112),Z3668,Z7190⟩⟩,⟨⟨⟨(R u3 Z318 3),(R Z7317 u75 75),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1645 96),Z7796,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2552 113),(R Z6443 u83 83)⟩,⟨⟨Z702,(R (R (R Z7418 u54 54) u83 83) u118 118),Z702,Z702⟩,Z1937,(R (R Z3020 u51 51) u57 57),Z7008⟩,⟨⟨Z1124,Z7544,Z1124,Z1124⟩,Z2135,Z3378,Z7111⟩,⟨⟨Z1360,Z7656,Z1360,Z1360⟩,Z2314,Z3763,(R Z7218 u83 83)⟩⟩,⟨⟨⟨(R u68 Z392 68),(R Z7339 u75 75),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1759,(R (R Z7818 u54 54) u118 118),Z1759,Z1759⟩,(R u49 Z2693 49),Z6911⟩,⟨⟨(R Z773 u75 75),Z7450,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1989,Z3101,Z7039⟩,⟨⟨Z1173,(R Z7588 u83 83),Z1173,Z1173⟩,Z2176,Z3488,(R (R Z7140 u54 54) u118 118)⟩,⟨⟨(R u96 Z1457 96),(R (R Z7679 u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2350 48),Z3852,Z7235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7252 u54 54) u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u89 Z1498 89),Z7733,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2376 112),Z3866⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z7355 u75 75),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1765,(R (R Z7824 u54 54) u118 118),Z1765,Z1765⟩,(R u113 Z2718 113),(R (R Z6919 u75 75) u83 83)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7455,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2007,(R Z3130 u57 57),(R (R Z7048 u54 54) u118 118)⟩,⟨⟨Z1189,(R Z7593 u83 83),Z1189,Z1189⟩,Z2183,Z3496,(R (R Z7147 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z7269,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1546 96),(R (R Z7754 u54 54) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2431 112),Z4400⟩,⟨⟨(R u3 Z521 3),(R (R (R Z7372 u54 54) u75 75) u118 118),(R u3 Z521 3),(R u3 Z521 3)⟩,Z1847,Z2876,Z6945⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7492 u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2026,(R Z3208 u118 118),Z7068⟩,⟨⟨(R u96 Z1242 96),(R Z7609 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2227,Z3619,(R Z7174 u75 75)⟩⟩,⟨⟨⟨Z281,(R (R (R Z7302 u54 54) u75 75) u118 118),Z281,Z281⟩,⟨(R u96 Z1601 96),Z7778,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2487 112),(R (R (R Z6274 u54 54) u75 75) u118 118)⟩,⟨⟨Z650,(R Z7398 u83 83),Z650,Z650⟩,Z1901,(R (R Z2967 u50 50) u57 57),Z6979⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z7524,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u112 Z2076 112),(R u112 (R u96 Z3306 96) 112),(R Z7097 u83 83)⟩,⟨⟨(R u89 Z1338 89),Z7644,(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2280 112),Z3697,(R (R Z7197 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7325 u75 75) u83 83),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7802,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2649 u50 50) u51 51),Z6887⟩,⟨⟨Z715,Z7428,Z715,Z715⟩,Z1955,Z3035,Z7015⟩,⟨⟨Z1138,Z7551,Z1138,Z1138⟩,Z2144,Z3417,Z7128⟩,⟨⟨Z1413,(R (R Z7662 u54 54) u118 118),Z1413,Z1413⟩,Z2329,Z3771,(R Z7223 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z7256,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u89 Z1504 89),Z7740,(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2386 112),Z3872⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7359 u75 75),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7833 u54 54) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 Z2725 113),(R Z6924 u75 75)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7463 u54 54) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2014,Z3152,(R Z7053 u75 75)⟩,⟨⟨(R Z1196 u83 83),(R Z7597 u83 83),(R Z1196 u83 83),(R Z1196 u83 83)⟩,Z2187,Z3510,(R (R Z7153 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7277,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1556 96),Z7765,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2435 112),Z4628⟩,⟨⟨(R u68 Z605 68),(R Z7376 u75 75),(R u68 Z605 68),(R u68 Z605 68)⟩,(R u68 Z1854 68),(R u113 Z2921 113),(R Z6959 u83 83)⟩,⟨⟨Z1004,(R Z7499 u83 83),Z1004,Z1004⟩,(R u48 Z2032 48),Z3225,Z7074⟩,⟨⟨(R u89 Z1281 89),(R Z7614 u83 83),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R Z2238 u75 75),Z3639,(R Z7179 u75 75)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7308 u75 75),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1605 96),(R (R Z7787 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2509 113),(R (R (R Z6429 u54 54) u83 83) u118 118)⟩,⟨⟨Z665,(R (R Z7406 u54 54) u118 118),Z665,Z665⟩,Z1920,Z2990,Z6998⟩,⟨⟨(R Z1093 u81 81),Z7529,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3320,(R (R (R Z7102 u54 54) u83 83) u118 118)⟩,⟨⟨(R u89 Z1342 89),Z7648,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2287 112),Z3706,(R Z7202 u83 83)⟩⟩,⟨⟨⟨(R Z374 u4 4),(R (R Z7331 u75 75) u83 83),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1712,(R (R Z7808 u54 54) u118 118),Z1712,Z1712⟩,Z2674,Z6894⟩,⟨⟨Z721,Z7432,Z721,Z721⟩,(R Z1971 u118 118),(R Z3051 u115 115),Z7019⟩,⟨⟨(R Z1147 u118 118),Z7563,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2156,Z3437,(R (R Z7132 u54 54) u118 118)⟩,⟨⟨(R u96 Z1444 96),(R (R Z7668 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2335,Z3820,Z7228⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z7261,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u89 Z1510 89),Z7745,(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2390 112),Z3881⟩,⟨⟨Z491,(R Z7363 u75 75),Z491,Z491⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7846 u54 54) u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z2813 u51 51),(R Z6928 u75 75)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7474 u54 54) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2018,Z3156,(R Z7059 u75 75)⟩,⟨⟨(R u32 Z1206 32),(R Z7601 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2203,Z3521,(R (R Z7158 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7285 u54 54) u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1560 96),Z7769,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2472 112),Z4676⟩,⟨⟨Z618,(R Z7382 u75 75),Z618,Z618⟩,(R u68 Z1860 68),(R u113 Z2930 113),(R (R (R Z6966 u54 54) u83 83) u118 118)⟩,⟨⟨Z1028,Z7504,Z1028,Z1028⟩,(R u112 Z2061 112),Z3250,(R Z7082 u83 83)⟩,⟨⟨(R u89 (R Z1304 u81 81) 89),(R (R (R Z7618 u54 54) u83 83) u118 118),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,(R u48 Z2243 48),Z3661,(R Z7184 u75 75)⟩⟩,⟨⟨⟨Z300,(R Z7313 u75 75),Z300,Z300⟩,⟨(R u32 Z1642 32),Z7791,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6433 u83 83)⟩,⟨⟨Z676,(R Z7415 u83 83),Z676,Z676⟩,Z1929,Z2996,Z7005⟩,⟨⟨Z1101,(R (R Z7541 u54 54) u118 118),Z1101,Z1101⟩,Z2131,Z3339,Z7108⟩,⟨⟨Z1350,Z7652,Z1350,Z1350⟩,Z2308,Z3758,Z7208⟩⟩,⟨⟨⟨(R u68 Z385 68),(R Z7336 u75 75),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7814,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2678 u115 115),(R Z6901 u75 75)⟩,⟨⟨Z764,Z7446,Z764,Z764⟩,Z1980,Z3082,Z7035⟩,⟨⟨Z1161,(R (R (R Z7573 u54 54) u83 83) u118 118),Z1161,Z1161⟩,Z2169,Z3449,Z7136⟩,⟨⟨(R u96 Z1451 96),(R (R Z7673 u54 54) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2343,Z3842,Z7232⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z7265,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1520 32),(R (R Z7749 u54 54) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2410 48),Z4232⟩,⟨⟨(R Z507 u66 66),(R Z7367 u75 75),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1832,(R Z2836 u115 115),Z6937⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z7481 u54 54) u118 118),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z2022,(R Z3184 u54 54),(R (R (R Z7063 u54 54) u75 75) u118 118)⟩,⟨⟨(R u96 Z1235 96),(R Z7605 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2214,Z3536,Z7167⟩⟩,⟨⟨⟨Z247,(R Z7295 u75 75),Z247,Z247⟩,⟨(R u32 Z1580 32),Z7773,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2477 112),Z6193⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z7389 u54 54) u75 75) u118 118),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R Z1893 u5 5) u33 33),(R u113 (R u89 Z2937 89) 113),Z6973⟩,⟨⟨(R Z1037 u83 83),Z7509,(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R u112 Z2070 112),(R u48 (R u32 Z3274 32) 48),(R (R Z7090 u54 54) u118 118)⟩,⟨⟨Z1327,(R (R (R Z7625 u54 54) u83 83) u118 118),Z1327,Z1327⟩,(R u112 Z2273 112),Z3670,Z7192⟩⟩,⟨⟨⟨Z320,(R Z7319 u75 75),Z320,Z320⟩,⟨(R u96 Z1648 96),Z7797,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2556 113),Z6569⟩,⟨⟨Z704,(R Z7421 u83 83),Z704,Z704⟩,(R Z1948 u54 54),(R (R Z3021 u51 51) u57 57),Z7010⟩,⟨⟨Z1126,Z7545,Z1126,Z1126⟩,Z2136,Z3392,(R (R Z7113 u54 54) u118 118)⟩,⟨⟨Z1380,Z7657,Z1380,Z1380⟩,Z2315,Z3764,(R Z7219 u83 83)⟩⟩,⟨⟨⟨Z403,(R Z7340 u75 75),Z403,Z403⟩,⟨(R Z1760 u66 66),Z7819,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u49 Z2694 49),Z6913⟩,⟨⟨(R Z775 u75 75),Z7451,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1990,Z3103,Z7043⟩,⟨⟨Z1177,(R Z7589 u83 83),Z1177,Z1177⟩,Z2177,Z3489,Z7141⟩,⟨⟨(R u96 Z1458 96),(R (R Z7680 u54 54) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2359 48),Z3854,Z7236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z7253,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u89 Z1499 89),Z7734,(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2377 112),Z3868⟩,⟨⟨(R u65 Z450 65),(R Z7356 u75 75),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u3 Z1772 3),(R (R Z7826 u54 54) u118 118),(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R u113 Z2719 113),(R Z6920 u75 75)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7456 u54 54) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2009,(R Z3131 u57 57),Z7049⟩,⟨⟨Z1190,(R Z7594 u83 83),Z1190,Z1190⟩,Z2184,Z3498,Z7149⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7271,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1547 96),(R (R Z7759 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2432 112),Z4492⟩,⟨⟨(R u3 Z529 3),(R Z7373 u75 75),(R u3 Z529 3),(R u3 Z529 3)⟩,(R u68 Z1848 68),Z2885,(R Z6946 u83 83)⟩,⟨⟨Z989,(R Z7493 u83 83),Z989,Z989⟩,Z2027,(R Z3210 u118 118),(R Z7069 u83 83)⟩,⟨⟨(R u96 Z1244 96),(R Z7611 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2229,Z3632,(R (R Z7175 u75 75) u83 83)⟩⟩,⟨⟨⟨Z287,(R Z7303 u75 75),Z287,Z287⟩,⟨(R u96 Z1602 96),Z7779,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z6276 u54 54) u75 75) u118 118)⟩,⟨⟨Z652,Z7399,Z652,Z652⟩,Z1905,(R (R Z2970 u50 50) u57 57),Z6981⟩,⟨⟨(R Z1089 u81 81),(R (R Z7526 u54 54) u118 118),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2083,(R u112 (R u96 Z3309 96) 112),(R Z7098 u83 83)⟩,⟨⟨(R u89 Z1339 89),Z7645,(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u112 Z2281 112),Z3701,Z7199⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R (R (R Z7327 u54 54) u75 75) u83 83) u118 118),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7803 u54 54) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2665,(R Z6888 u83 83)⟩,⟨⟨Z718,(R (R Z7429 u54 54) u118 118),Z718,Z718⟩,Z1957,Z3044,Z7016⟩,⟨⟨Z1142,(R (R Z7557 u54 54) u118 118),Z1142,Z1142⟩,Z2145,Z3418,Z7129⟩,⟨⟨(R u32 Z1424 32),Z7663,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2332,Z3773,(R Z7224 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z7257,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u89 Z1505 89),Z7741,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2387 112),Z3874⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7360 u75 75),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1796,(R (R Z7834 u54 54) u118 118),Z1796,Z1796⟩,(R u113 Z2726 113),(R Z6925 u75 75)⟩,⟨⟨Z883,Z7464,Z883,Z883⟩,Z2015,Z3153,(R Z7054 u75 75)⟩,⟨⟨(R Z1197 u83 83),(R Z7598 u83 83),(R Z1197 u83 83),(R Z1197 u83 83)⟩,Z2188,Z3514,Z7154⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7279,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1557 96),Z7766,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2436 112),Z4652⟩,⟨⟨(R u68 Z606 68),(R (R (R Z7378 u54 54) u75 75) u118 118),(R u68 Z606 68),(R u68 Z606 68)⟩,Z1856,(R u113 Z2924 113),(R Z6962 u83 83)⟩,⟨⟨(R Z1010 u4 4),(R Z7500 u83 83),(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u48 Z2039 48),Z3226,Z7078⟩,⟨⟨(R u89 Z1299 89),(R Z7615 u83 83),(R u89 Z1299 89),(R u89 Z1299 89)⟩,(R Z2239 u75 75),Z3641,(R Z7180 u75 75)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7310 u75 75),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1606 96),(R (R Z7788 u54 54) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2515 113),(R (R (R Z6430 u54 54) u83 83) u118 118)⟩,⟨⟨Z669,Z7410,Z669,Z669⟩,Z1922,Z2991,Z7001⟩,⟨⟨(R Z1094 u81 81),Z7530,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3322,(R Z7103 u83 83)⟩,⟨⟨(R u89 Z1343 89),Z7649,(R u89 Z1343 89),(R u89 Z1343 89)⟩,Z2295,Z3716,Z7203⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7333 u75 75),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1723,(R (R Z7809 u54 54) u118 118),Z1723,Z1723⟩,(R Z2675 u115 115),Z6895⟩,⟨⟨Z723,Z7433,Z723,Z723⟩,(R Z1974 u118 118),Z3054,Z7021⟩,⟨⟨Z1148,(R Z7568 u83 83),Z1148,Z1148⟩,Z2164,Z3445,Z7133⟩,⟨⟨(R u96 Z1445 96),Z7669,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2338,Z3821,Z7229⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z7262,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u89 Z1511 89),Z7746,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u48 Z2402 48),Z4028⟩,⟨⟨Z492,(R Z7364 u75 75),Z492,Z492⟩,(R (R Z1817 u67 67) u115 115),Z2833,(R Z6929 u75 75)⟩,⟨⟨Z927,Z7475,Z927,Z927⟩,Z2019,Z3157,(R Z7060 u75 75)⟩,⟨⟨(R u32 Z1209 32),(R Z7602 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2204,Z3524,(R (R Z7163 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7286 u54 54) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1561 96),Z7770,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2473 112),Z5108⟩,⟨⟨Z628,(R (R (R Z7383 u54 54) u75 75) u118 118),Z628,Z628⟩,Z1865,(R u113 Z2933 113),(R Z6967 u83 83)⟩,⟨⟨(R u68 Z1029 68),Z7506,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u112 Z2064 112),Z3252,Z7083⟩,⟨⟨(R u89 (R Z1305 u81 81) 89),(R Z7621 u83 83),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,(R u48 Z2247 48),Z3663,(R Z7185 u75 75)⟩⟩,⟨⟨⟨Z308,(R (R (R Z7315 u54 54) u75 75) u118 118),Z308,Z308⟩,⟨(R u96 Z1643 96),Z7792,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2550 113),(R Z6435 u83 83)⟩,⟨⟨Z678,(R Z7416 u83 83),Z678,Z678⟩,Z1931,Z2997,Z7006⟩,⟨⟨(R Z1121 u54 54),Z7542,(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2133,Z3372,Z7109⟩,⟨⟨Z1353,Z7653,Z1353,Z1353⟩,Z2312,Z3759,Z7212⟩⟩,⟨⟨⟨(R u68 Z386 68),(R Z7337 u75 75),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1749,Z7816,Z1749,Z1749⟩,Z2681,Z6908⟩,⟨⟨Z765,(R (R Z7448 u54 54) u118 118),Z765,Z765⟩,Z1981,Z3099,(R Z7037 u75 75)⟩,⟨⟨Z1164,(R Z7576 u83 83),Z1164,Z1164⟩,Z2170,Z3456,Z7137⟩,⟨⟨(R u96 Z1452 96),Z7677,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2344,Z3847,(R (R Z7233 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z7266,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1532 32),Z7750,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2428 112),Z4288⟩,⟨⟨(R Z509 u66 66),(R Z7369 u75 75),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1843 u4 4),(R Z2839 u115 115),Z6939⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z7482 u54 54) u118 118),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z2023,Z3190,(R Z7064 u75 75)⟩,⟨⟨(R u96 Z1236 96),(R Z7606 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2217,Z3613,Z7169⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z7297 u75 75),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1581 32),Z7774,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2478 112),Z6195⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z7390 u54 54) u75 75) u118 118),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1894 u5 5) u33 33),(R u113 (R u89 Z2939 89) 113),Z6975⟩,⟨⟨Z1042,Z7511,Z1042,Z1042⟩,(R u112 Z2071 112),(R u48 (R u32 Z3280 32) 48),Z7092⟩,⟨⟨(R u89 Z1335 89),(R (R (R Z7626 u54 54) u83 83) u118 118),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2274 112),Z3672,Z7193⟩⟩,⟨⟨⟨Z329,(R (R Z7322 u75 75) u83 83),Z329,Z329⟩,⟨(R u96 Z1649 96),(R (R Z7798 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2557 113),Z6571⟩,⟨⟨Z705,(R Z7422 u83 83),Z705,Z705⟩,(R Z1950 u54 54),(R (R Z3023 u51 51) u57 57),(R (R Z7011 u54 54) u118 118)⟩,⟨⟨Z1127,(R (R Z7547 u54 54) u118 118),Z1127,Z1127⟩,Z2139,Z3394,Z7114⟩,⟨⟨(R u89 Z1390 89),Z7659,(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2319,Z3765,(R Z7220 u83 83)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7342 u75 75),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1761 u66 66),Z7820,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u49 Z2698 49),Z6914⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7452,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1993,Z3104,Z7044⟩,⟨⟨Z1178,(R Z7590 u83 83),Z1178,Z1178⟩,Z2179,Z3491,Z7142⟩,⟨⟨Z1466,(R (R Z7681 u54 54) u118 118),Z1466,Z1466⟩,(R u48 Z2362 48),Z3855,Z7248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19800 ok19800)

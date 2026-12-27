import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29082 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8855220860888101011472) (lf 2113540) (lf 2113540)) (node (lf 6789194545579406164104) (lf 1125988426656464904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965263) (lf 738667307118788620) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 8781397861293667696666) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95118293082253) (lf 7600842270470639566876) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 137449758998548) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 78066802130958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093889002892771967038) (lf 891803990382493734) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 47830836387863) (lf 9371927861033094037534) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 141303619682354) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 3355623444) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1126008766681940038) (lf 3375389) (lf 3375389))) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 1477229061658451976) (lf 74770146295816) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16174882985) (lf 1098962979258581014) (lf 16174882985) (lf 16174882985)) (lf 3342675))) (node (node (node (lf 13356032135) (lf 7895909108658213191704) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 1157540562351046668) (lf 11611185293) (lf 11611185293)) (node (lf 16174948497) (lf 6125012663782550487052) (lf 16174948497) (lf 16174948497)) (node (lf 140204310323383) (lf 1098962979259252762) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1216014783430770703) (lf 9297996768450533867548) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11437260579666835849238) (lf 747686059164614682) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564384969) (lf 693632415188598798) (lf 14564384969) (lf 14564384969)) (node (lf 3187075) (lf 945847188461338662) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320454280) (lf 9372026947921477763116) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 1157562556476244038) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 90167201529876) (lf 17114587355) (lf 17114587355)) (node (lf 3424553) (lf 1108019662308671562) (lf 3424553) (lf 3424553))) (node (node (lf 1319071) (lf 9372081008709192351820) (lf 1319071) (lf 1319071)) (node (lf 181424653697099) (lf 6051225685288554807304) (lf 181424653697099) (lf 181424653697099)) (node (lf 69826438094895) (lf 1098969576328445974) (lf 69826438094895) (lf 69826438094895)) (lf 3342703))) (node (node (node (lf 110511187370119) (lf 8043681219631762702360) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452239) (lf 88520215904270) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970954113170) (lf 7748380185467472363532) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056315) (lf 90167201644580) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 6715398556030482104350) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 891802890870751265) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 8781397854696597929998) (lf 67626072694811) (lf 67626072694811)) (node (lf 3383707) (lf 108858899480626) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 9298276001523035996206) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105535) (lf 1126015366369067090) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 7248166932) (lf 1827025) (lf 1827025)) (node (lf 3506491) (lf 135256305729644) (lf 3506491) (lf 3506491))) (node (node (lf 161631296618535) (lf 9372026973210245202010) (lf 161631296618535) (lf 161631296618535)) (node (lf 13758980237) (lf 7748380183268449107976) (lf 13758980237) (lf 13758980237)) (node (lf 1080995317645164718) (lf 1126008766681628694) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3187075))) (node (node (node (lf 13624270987) (lf 7379409283991684235292) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 90170758299668) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269854716114) (lf 1107994369380106252) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732019293) (lf 1107996570014007332) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7674638256168252833928) (lf 7896044219945569435678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325083) (lf 945847192018108454) (lf 12819325083) (lf 12819325083)) (node (lf 8191345281055680184474) (lf 9002920913168100835342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293461) (lf 16509665330) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 9371864823832450269238) (lf 33537050976269) (lf 33537050976269)) (node (lf 1736908) (lf 6051162634893771505672) (lf 1736908) (lf 1736908)) (node (lf 892965) (lf 115455969345556) (lf 892965) (lf 892965)) (lf 3457353)) (node (node (lf 31338833174537) (lf 725164211529007112) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858267791) (lf 9002920909869565952008) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 1126034055449444374) (lf 2007157) (lf 2007157)) (lf 3473791)))) (node (node (node (node (lf 9799024774) (lf 7896044212248988041232) (lf 9799024774) (lf 9799024774)) (node (lf 12550791307) (lf 141296639574028) (lf 12550791307) (lf 12550791307)) (node (lf 5436448785) (lf 909804095509004300) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863540) (lf 84669643505690) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 918820095555379338) (lf 9371756723147742019612) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103366442524836) (lf 141300532297750) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108007568621101254) (lf 909805195020632078) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445881521099197104318) (lf 7453376409769309945894) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1252047977422454807) (lf 8043618178033072422952) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091053) (lf 909835987185123398) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 7247937556) (lf 14832738461) (lf 14832738461)) (node (lf 3440927) (lf 1108019662040236102) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550798350) (lf 8855419042361449857082) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13490512009) (lf 74774038609928) (lf 13490512009) (lf 13490512009)) (node (lf 131956832010408) (lf 909817289648668694) (lf 131956832010408) (lf 131956832010408)) (lf 3424599))) (node (node (node (lf 40133852209157) (lf 7600770210677578252312) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026049777679) (lf 1157559254048997388) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505580115) (lf 6125057699778824273932) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372063017957968232630) (lf 747687701452734500) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 113809185431687) (lf 8043708243428550230044) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974287311014) (lf 1157536165243994138) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 738668407570071566) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 9224317884044176670758) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 7600878309163263246382) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 1157555959674814538) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 1125990074983677972) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 1098993765584830546) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 9371909873022863589454) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 6125057697579801018376) (lf 119860593524939) (lf 119860593524939)) (node (lf 13503584177088541343790) (lf 111055640870934) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 8043744270026546003992) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 1157536164438687758) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158293) (lf 9224119711366920847372) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 1125990074983792676) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 44531361882121) (lf 8855220868584682405918) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416524441) (lf 909817295487451172) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139083) (lf 909805195020877838) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244301) (lf 1126008766681628722) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 8043618184630142189620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105533) (lf 134151224066156) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 909835981346619412) (lf 1810641) (lf 1810641)) (node (lf 3408193) (lf 9224471046013926146158) (lf 3408193) (lf 3408193))) (node (node (lf 96218610196615) (lf 9372081028500401651824) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 1107976776925364232) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323012656) (lf 135253486813206) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309947))) (node (node (node (lf 1155085) (lf 7895918118056491204636) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 10804936724) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232641470487) (lf 945832894810177548) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792886373586534460) (lf 9002956954059747770404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190542357) (lf 9297996769550045495326) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 1157559255793827878) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 9002956941965119864846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 1126030756914511922) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736230924) (lf 9298086854736732602422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167279687) (lf 7748263089678137262088) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892551) (lf 130849266565140) (lf 1892551) (lf 1892551)) (lf 3244363)) (node (node (lf 101716168335525) (lf 88519813251080) (lf 101716168335525) (lf 101716168335525)) (node (lf 131406606491851) (lf 9002956938666584981512) (lf 131406606491851) (lf 131406606491851)) (node (lf 8121131093) (lf 7305649328194964455450) (lf 8121131093) (lf 8121131093)) (lf 8043465042451602014224)))) (node (node (node (node (lf 1409392645) (lf 8043708236831480463376) (lf 1409392645) (lf 1409392645)) (node (lf 12483674250) (lf 747686058225090572) (lf 12483674250) (lf 12483674250)) (node (lf 14027448525) (lf 135249325621260) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 9002902905366661087258) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1171471) (lf 9371765730346996776988) (lf 1171471) (lf 1171471)) (node (lf 134153036538020) (lf 141303216979990) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401673) (lf 1098956382188765198) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 9002902911963730853926) (lf 1056893) (lf 1056893))) (node (node (lf 13745439023113) (lf 8855220876281263800364) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 141300532609094) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 747682203089190932) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 9002956974950468698186) (lf 3162407) (lf 3162407))) (node (node (lf 999903581619609754) (lf 9372026955618059157562) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1712329) (lf 738665108095549448) (lf 1712329) (lf 1712329)) (node (lf 68727060930637) (lf 1098968476816801814) (lf 68727060930637) (lf 68727060930637)) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 8043564126041450856472) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702671) (lf 88520215658510) (lf 11879702671) (lf 11879702671)) (node (lf 133605361361107) (lf 7748371178268217606156) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710125068344) (lf 747687705345048612) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 113811198697607) (lf 9298140883638609985564) (lf 113811198697607) (lf 113811198697607)) (node (lf 3825639449) (lf 1157555956453589018) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 738668411462385678) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1125991174495895590) (lf 3318163) (lf 3318163))) (node (node (lf 1270064576834273307) (lf 7600977388355065577518) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516145) (lf 141303754604618) (lf 516145) (lf 516145)) (node (lf 778329) (lf 945847186716147732) (lf 778329) (lf 778329)) (node (lf 3227955) (lf 1108016364310610002) (lf 3227955) (lf 3227955))) (node (node (lf 10773132750418941878276) (lf 9298239990318203011150) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 119860593516682) (lf 7748371176069194350600) (lf 119860593516682) (lf 119860593516682)) (node (lf 140203907735727) (lf 16509190166) (lf 140203907735727) (lf 140203907735727)) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 9372026936926361485336) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703081) (lf 1157555955648282638) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262711230484) (lf 76973062111244) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1144052860663513306) (lf 8781541981979301953572) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 82209907429036952849072136) (lf 7896017198347805163550) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624059232307) (lf 1071946879925600292) (lf 67624059232307) (lf 67624059232307)) (node (lf 122610245066907) (lf 135249460084750) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408145) (lf 1098989367538040882) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 9150548929844295155764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1450145) (lf 141304022384748) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 1098987168514752532) (lf 2105561) (lf 2105561)) (lf 3522881)) (node (node (lf 1035927981531660455) (lf 725156514947497992) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 43435743043599) (lf 1098953083654127624) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731607728) (lf 130849266565142) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3416479))) (node (node (node (lf 42334217805837) (lf 9297870667660967264284) (lf 42334217805837) (lf 42334217805837)) (node (lf 168229171806259) (lf 111061479538708) (lf 168229171806259) (lf 168229171806259)) (node (lf 12617996333166656798742) (lf 1098955282677858316) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 9445872513900345000124) (lf 135250936954916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29139004465157) (lf 7896134291938117009438) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107765) (lf 108862456250418) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 135249460559886) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 909835983628353606) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939724) (lf 9298140897932261146678) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118210990497927) (lf 639585915219591176) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1099009158747635732) (lf 16040911015) (lf 16040911015)) (lf 3391821)) (node (node (lf 12416524455) (lf 909815644542287880) (lf 12416524455) (lf 12416524455)) (node (lf 131405532684431) (lf 1108016359344553992) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 8781388854094412939290) (lf 8389566517) (lf 8389566517)) (lf 8043483056850111528976)))) (node (node (node (node (lf 11208302727) (lf 9372080975723843518480) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 891801246301208588) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432137) (lf 76973061881868) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 945840591391571994) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 43433863667727) (lf 7896044218846057807900) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796951) (lf 17248993302) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 78072573509646) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 909818391442309158) (lf 2105597) (lf 2105597))) (node (node (lf 101165808427144) (lf 7600977387255553949740) (lf 101165808427144) (lf 101165808427144)) (node (lf 8523341871) (lf 1157559257941311558) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 90163309215764) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 1098989367538319434) (lf 3309863) (lf 3309863))) (node (node (lf 270367) (lf 9298086866831360507980) (lf 270367) (lf 270367)) (node (lf 14027399305) (lf 909801896485765128) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 909818389160312854) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 9740205152083657170948) (lf 7600878297068635340824) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419407) (lf 738678859104550926) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954121427) (lf 1107975677682155532) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775554777) (lf 9224119724561060380708) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7600842263877932630150) (lf 6862945487022662680606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 141303754211354) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 9224110705267177717774) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 9224471006431507546150) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 9150512897748741242926) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564861) (lf 1157555960211685458) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1125991174495322132) (lf 729121) (lf 729121)) (node (lf 3391797) (lf 1126035160866701394) (lf 3391797) (lf 3391797))) (node (node (lf 12080971941) (lf 9372026969911710318676) (lf 12080971941) (lf 12080971941)) (node (lf 12249124504285802504204) (lf 1107975677413720072) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 131407143362735) (lf 108858899480598) (lf 131407143362735) (lf 131407143362735)) (lf 3449251))) (node (node (node (lf 1155211) (lf 6420178592157042720796) (lf 1155211) (lf 1155211)) (node (lf 11879702673) (lf 1157562552718147598) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206611) (lf 7748524300655548481548) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144052310303523002) (lf 7748542328248197529636) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 97316511015049) (lf 7379535385880762466334) (lf 97316511015049) (lf 97316511015049)) (node (lf 67623924949019) (lf 91270270042150) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410684874907) (lf 9002902898769591320590) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522833) (lf 1098993765584617522) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 9372080995515052818484) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295867593) (lf 141303754948724) (lf 14295867593) (lf 14295867593)) (node (lf 9445732885817342951584) (lf 111057922768916) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260743)) (node (node (lf 1384489) (lf 88519813005320) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 1107994369111670792) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846348531) (lf 1099009158747635734) (lf 16846348531) (lf 16846348531)) (lf 3539325))) (node (node (node (lf 9887797121271134789636) (lf 8043555121041219354652) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 33538661834773) (lf 130852689133588) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631495) (lf 1108016359612989452) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243663423) (lf 9224443983734231646244) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10182981046451145187332) (lf 8043744273325080887326) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685107381) (lf 115459526115378) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1108019658282139662) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 945864780647383110) (lf 3162395) (lf 3162395))) (node (node (lf 34636696870935) (lf 9372062982216054931510) (lf 34636696870935) (lf 34636696870935)) (node (lf 1035941177416278150) (lf 1107963582785634312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175128777) (lf 137455463251988) (lf 16175128777) (lf 16175128777)) (lf 3195219)) (node (node (lf 101716168319113) (lf 1071945231127920648) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781587041621250719886) (lf 639588114242846732) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905641320661) (lf 747682203894595610) (lf 136905641320661) (lf 136905641320661)) (lf 6715398548333900709904))))) (node (node (node (node (node (lf 1138823) (lf 9371729694952907980816) (lf 1138823) (lf 1138823)) (node (lf 12550791341) (lf 725157614727577612) (lf 12550791341) (lf 12550791341)) (node (lf 5436465169) (lf 747674506507747340) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 9002758790178584969242) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112711552868493) (lf 8043564128240474112028) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 141298250317846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917878962176198) (lf 738668406630416398) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578889967) (lf 945847186716246054) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 47832447000599) (lf 9372026940224896368670) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 16510099506) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 108856348950548) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 9003083073541012045894) (lf 3391773) (lf 3391773))) (node (node (lf 34636696838159) (lf 9298086856935755857978) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027399367) (lf 891787497707831304) (lf 14027399367) (lf 14027399367)) (node (lf 16711753897) (lf 747687700647411734) (lf 16711753897) (lf 16711753897)) (lf 3391829))) (node (node (node (lf 891803995215036551) (lf 8043483061248158040088) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12684992653) (lf 141296640294924) (lf 12684992653) (lf 12684992653)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 135250265866266) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 113809185431691) (lf 9371783744745506291740) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669479) (lf 88521021210650) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 1107970180258152462) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 8781596026274342125606) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 9298276000423524368428) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 945866983227408458) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 1071946878649925652) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 9224471026222716846154) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 8043744299713359953998) (lf 1319069) (lf 1319069)) (node (lf 181425459003467) (lf 6125012661583527231496) (lf 181425459003467) (lf 181425459003467)) (node (lf 1648386740367253582) (lf 135251070599190) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3408241))) (node (node (node (lf 110512261111943) (lf 9371864807339775852568) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105872015) (lf 891801246435426318) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 747674511205515276) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 1071946878650040356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 9346855575561) (lf 6862972508620426952734) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 891802896977936420) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 9002758783581515202574) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178761) (lf 1071965570347876402) (lf 3178761) (lf 3178761))) (node (node (lf 120407194820755) (lf 9372080992216517935150) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548473) (lf 1157562557281550418) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 130849266090004) (lf 2105567) (lf 2105567)) (node (lf 3522875) (lf 1126034055449444460) (lf 3522875) (lf 3522875))) (node (node (lf 161631833489447) (lf 9372081016405773746266) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027432077) (lf 747672312182259720) (lf 14027432077) (lf 14027432077)) (node (lf 1144046262788145326) (lf 945866977925742614) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3219847))) (node (node (node (lf 1269899) (lf 7526983236581629083676) (lf 1269899) (lf 1269899)) (node (lf 11879653521) (lf 90168610816020) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 9224263826554996965388) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 9224281854147646013476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 8043618172535514284062) (lf 14161240211) (lf 14161240211)) (node (lf 16845889723) (lf 91270270517286) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675162) (lf 1107996568537612302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 137447141638194) (lf 3326229) (lf 3326229))) (node (node (lf 51129237020685) (lf 7896134305132256542774) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 958501) (lf 1071972167417741332) (lf 958501) (lf 958501)) (lf 3539273)) (node (node (lf 10920724719606218145800) (lf 738678858701897736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 122609439695047) (lf 1107996568134959112) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389599349) (lf 137455463251990) (lf 8389599349) (lf 8389599349)) (lf 3506559)))) (node (node (node (node (lf 872488965) (lf 8043618164838932889616) (lf 872488965) (lf 872488965)) (node (lf 102266259734666) (lf 141296639590412) (lf 102266259734666) (lf 102266259734666)) (node (lf 7583965257) (lf 945832893064839180) (lf 7583965257) (lf 7583965257)) (node (lf 1117027414004367540) (lf 1098962979258777626) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 918828891648401546) (lf 6863008536317934354460) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675520925860) (lf 141300800765974) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568553951430) (lf 945833992576466958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881518900173848766) (lf 7748524314949199642662) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1252047979033067543) (lf 9371864816135868874792) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341815) (lf 1157536168196784198) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 130849265860628) (lf 6376087639) (lf 6376087639)) (node (lf 3490079) (lf 9224471024023693590598) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550765582) (lf 9150566947541339553850) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027399367) (lf 1098953083653881864) (lf 14027399367) (lf 14027399367)) (node (lf 136354878521512) (lf 945846087204503574) (lf 136354878521512) (lf 136354878521512)) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 7895918115857467949080) (lf 40134925950981) (lf 40134925950981)) (node (lf 61027123585039) (lf 135250735890444) (lf 61027123585039) (lf 61027123585039)) (node (lf 185823505596499) (lf 738667308058443788) (lf 185823505596499) (lf 185823505596499)) (node (lf 9150697582724241866934) (lf 7305658340891777351716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113811198713999) (lf 8043744272225569259548) (lf 113811198713999) (lf 113811198713999)) (node (lf 135252682408119) (lf 1157540563290570778) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885001) (lf 7305649321597894688782) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 1071947978162143270) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 8043618181331607306286) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 1098989370558283850) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 91262820859924) (lf 17114587343) (lf 17114587343)) (node (lf 3457327) (lf 135254023962706) (lf 3457327) (lf 3457327))) (node (node (lf 3557105701) (lf 8855419053356566134862) (lf 3557105701) (lf 3557105701)) (node (lf 981897982156300426) (lf 738665109035188232) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1648386740299874350) (lf 115454224252950) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506545))) (node (node (node (lf 756688309946753158) (lf 8855419023669752184856) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288702993) (lf 945844441963970574) (lf 3288702993) (lf 3288702993)) (node (lf 64327403610133) (lf 891789696731332620) (lf 64327403610133) (lf 64327403610133)) (node (lf 1702428837122097210) (lf 7453376408669798318116) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 82208726765350394861289480) (lf 9371729702649489375262) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622825) (lf 945846092506480676) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 78072573739022) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 945866977925742642) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 9371864822732938641460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515697) (lf 141303619682412) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 945864778902454292) (lf 2105565) (lf 2105565)) (lf 3440961)) (node (node (lf 100617059360903) (lf 9372081032898448162936) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 9224119709167897591816) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188794928) (lf 115455969345558) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3342715))) (node (node (node (lf 24740957921293) (lf 8043492070646436053020) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378133375436881971) (lf 17247387668) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 47834326425623) (lf 9002956940865608237068) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245789) (lf 1108000968060583972) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29138736029701) (lf 9371783745845017919518) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094124061) (lf 135251071606822) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1108000966584188942) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 135256305729586) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186381) (lf 9371900852629469298742) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167328839) (lf 630578721870413832) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892519) (lf 134148204101652) (lf 1892519) (lf 1892519)) (lf 3260747)) (node (node (lf 92919941079177) (lf 141296371384328) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609439694991) (lf 1108000966181535752) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 7453223280784909303834) (lf 8121131061) (lf 8121131061)) (lf 5829873768000938803216)))) (node (node (node (node (lf 2483134469) (lf 8855364976076177129488) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1157516373094875148) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 747674506507763724) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 909811794372542490) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 25840603766799) (lf 7379535384781250838556) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 134151224066070) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 135249459838990) (lf 5973401625) (lf 5973401625)) (node (lf 1056889) (lf 1107994371124936742) (lf 1056889) (lf 1056889))) (node (node (lf 84628054252200188107210772) (lf 9297942734051098345516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 1071965573770756166) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 891797393312530452) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 1108000970610720842) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843104910) (lf 9372026963314640552008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1777865) (lf 747672307484508168) (lf 1777865) (lf 1777865)) (node (lf 68727060930605) (lf 135250936365078) (lf 68727060930605) (lf 68727060930605)) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 6715425574329711493144) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 141296773791758) (lf 16040468655) (lf 16040468655)) (node (lf 120410819158163) (lf 738667311950757900) (lf 120410819158163) (lf 120410819158163)) (node (lf 1693423836756377656) (lf 8781397866791225835556) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 113811198828687) (lf 9371927859933582409756) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 1098966830100152346) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978123) (lf 8781388847497343172622) (lf 67626206978123) (lf 67626206978123)) (node (lf 3326211) (lf 9003083055948826001446) (lf 3326211) (lf 3326211))) (node (node (lf 1270064576834289691) (lf 9371864819434403758126) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 499761) (lf 115459526328402) (lf 499761) (lf 499761)) (node (lf 778321) (lf 91266713174036) (lf 778321) (lf 778321)) (node (lf 3277107) (lf 9224444009022999085138) (lf 3277107) (lf 3277107))) (node (node (lf 99517413531813) (lf 9372026966613175435342) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 738665112927502344) (lf 1679437) (lf 1679437)) (node (lf 132507191861423) (lf 137447141163030) (lf 132507191861423) (lf 132507191861423)) (lf 3375481))) (node (node (node (lf 900812294652559497) (lf 9372080980121890029592) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 135250735906830) (lf 7583703057) (lf 7583703057)) (node (lf 14564368595) (lf 1098955282677383180) (lf 14564368595) (lf 14564368595)) (node (lf 1144052860663513274) (lf 9002902910864219226148) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 82209907429036952849055752) (lf 8043591150937750011934) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624059232283) (lf 1157555957124677668) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356811) (lf 1125977980355887118) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440913) (lf 135253486813234) (lf 3440913) (lf 3440913))) (node (node (lf 8043618172539877081226) (lf 9298122882434240004148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105521) (lf 1157559260625666158) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 135253218344980) (lf 1777825) (lf 1777825)) (lf 3547567)) (node (node (lf 1035923583082487942) (lf 1157502079175065608) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61029271330891) (lf 7453376393276635529224) (lf 61029271330891) (lf 61029271330891)) (node (lf 16577896691) (lf 134148204101654) (lf 16577896691) (lf 16577896691)) (lf 3441021))) (node (node (node (lf 9887652997286160605188) (lf 9371657643955939688476) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1482805) (lf 115459526115348) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 135249326342156) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606779068) (lf 1125990074984267812) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 46732801187861) (lf 8043708244528061857822) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 141300532297778) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 9003083042754686468110) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 8781560015069509140550) (lf 3473689) (lf 3473689))) (node (node (lf 990895282853224588) (lf 9150666024534118629430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023109831) (lf 6051171642093026263048) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 135255903027220) (lf 16577781959) (lf 16577781959)) (lf 3457357)) (node (node (lf 11342766217) (lf 945844441561317384) (lf 11342766217) (lf 11342766217)) (node (lf 131406606491791) (lf 1108019657879486472) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727329169461) (lf 9002749782979330211866) (lf 68727329169461) (lf 68727329169461)) (lf 6862900443329807499280)))) (node (node (node (node (lf 13355786375) (lf 5829873772398985314328) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 1157533965281181708) (lf 11879686309) (lf 11879686309)) (node (lf 16174948557) (lf 1098955282677153804) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 9002956948562189631514) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1215997190170869775) (lf 8043618171436002656284) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 34638307680295) (lf 137449758998550) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 1098956382188781582) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 8781559997477323096102) (lf 2105593) (lf 2105593))) (node (node (lf 118757994471560) (lf 9371864818334892130348) (lf 118757994471560) (lf 118757994471560)) (node (lf 8523341855) (lf 135253219090502) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 891802890870751252) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 135253487091786) (lf 3326247) (lf 3326247))) (node (node (lf 270365) (lf 9372026965513663807564) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 945830694041600008) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 945847186716147734) (lf 69826572574799) (lf 69826572574799)) (lf 3244399))) (node (node (node (lf 92918464454791) (lf 8043600154838469885976) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040452263) (lf 1157515273717448718) (lf 16040452263) (lf 16040452263)) (node (lf 981902380739747986) (lf 9224110704167666089996) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130777) (lf 891802890870865956) (lf 16712130777) (lf 16712130777))) (node (node (lf 7600842271574581174410) (lf 8043537107742221467678) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639157) (lf 1157562553523453978) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 7305658328797149446158) (lf 67626341195803) (lf 67626341195803)) (node (lf 3482023) (lf 1126035157913911334) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 9298086850338686091310) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564857) (lf 1098993768604794962) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 108856349179924) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424565) (lf 1099009158747635820) (lf 3424565) (lf 3424565))) (node (node (lf 12081004709) (lf 9372081013107238862932) (lf 12081004709) (lf 12081004709)) (node (lf 14027432139) (lf 9224110701968642834440) (lf 14027432139) (lf 14027432139)) (node (lf 140203773255855) (lf 1071965570347876374) (lf 140203773255855) (lf 140203773255855)) (lf 3473785))) (node (node (node (lf 13624254603) (lf 6641539521041959993372) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 17247158292) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 891789699281633292) (lf 16443416787) (lf 16443416787)) (node (lf 2072701) (lf 909817291930681380) (lf 2072701) (lf 2072701))) (node (node (lf 7674566190327676371080) (lf 7527109338470707314718) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751533025091610) (lf 891803996489564198) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407855771) (lf 1107994369514323982) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178773) (lf 135254023749682) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069845) (lf 8043618185729653817398) (lf 51129237069845) (lf 51129237069845)) (node (lf 14228750536) (lf 137455463571578) (lf 14228750536) (lf 14228750536)) (node (lf 1990887) (lf 1071967769371164692) (lf 1990887) (lf 1990887)) (lf 3293511)) (node (node (lf 26940786663461) (lf 141296371138568) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300615) (lf 7748542312855034740744) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 135255903027222) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 95117487743115) (lf 6641611578635998052380) (lf 95117487743115) (lf 95117487743115)) (node (lf 29140480991253) (lf 141303216979988) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068499) (lf 1108019658147921932) (lf 135804653068499) (lf 135804653068499)) (node (lf 14093889002893577404478) (lf 1108019659758534692) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 10182981059645284720644) (lf 8855419026968287068190) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107373) (lf 141301337702450) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 9224470993237368012814) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 1108000970342285382) (lf 3244315) (lf 3244315))) (node (node (lf 52228882915351) (lf 9372080996614564446262) (lf 52228882915351) (lf 52228882915351)) (node (lf 1035945575462789254) (lf 74768267247624) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503794345) (lf 738675003700232214) (lf 15503794345) (lf 15503794345)) (lf 3227987)) (node (node (lf 12416524453) (lf 1157555955245629448) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297806) (lf 7305550241306580729868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 7305658335394219212826) (lf 139104664576213) (lf 139104664576213)) (lf 7527055287578597376016))))) (node (node (node (node (node (lf 1204359) (lf 9371765723749927010320) (lf 1204359) (lf 1204359)) (node (lf 11745468555) (lf 1157503178955145228) (lf 11745468555) (lf 11745468555)) (node (lf 5436448841) (lf 76969169551372) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 1107976778133323802) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552966797) (lf 7896017197248293535772) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 141298384551958) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101266) (lf 78068681179150) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310257855) (lf 91266713272358) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447049751) (lf 9372080983420424912926) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 17248993330) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 111055640641556) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 1108016363505303622) (lf 3440925) (lf 3440925))) (node (node (lf 52228882882575) (lf 9371873833230728282170) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564270279) (lf 909801896485748744) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855944) (lf 90163309215766) (lf 136355549855944) (lf 136355549855944)) (lf 3424597))) (node (node (node (lf 1122313) (lf 6641539518842936737816) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 1157555955514064908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033618231379) (lf 693631315676971020) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363734) (lf 9003083049351756234778) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 87420906365063) (lf 8043681221830785957916) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802505322663) (lf 141297579343898) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 9224065669270903930894) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 9002956955159259398182) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 9372080991117006307372) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 141300801044554) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 1098968476816801812) (lf 14967038159) (lf 14967038159)) (node (lf 3506473) (lf 1126035160329830474) (lf 3506473) (lf 3506473))) (node (node (lf 1319065) (lf 8855401038958056620110) (lf 1319065) (lf 1319065)) (node (lf 181425459019851) (lf 9002704737087451774984) (lf 181425459019851) (lf 181425459019851)) (node (lf 1648386740367253550) (lf 1125991174495322134) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 7896134288639582126104) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384938639) (lf 1157533965415399438) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369429) (lf 8781397853597086302220) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827377979451) (lf 1098968476816916516) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 26939175854093) (lf 7600842271570151194654) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 891802894830452772) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 1107976777328017422) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 1098987168514752562) (lf 3211529) (lf 3211529))) (node (node (lf 120409073901723) (lf 7896026217641687826484) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 130852689133676) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 134148203626516) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 137455463252076) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 9298276037806919712880) (lf 161631833538599) (lf 161631833538599)) (node (lf 14832738445) (lf 8781397851398063046664) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712428351662) (lf 111057922768918) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3244411))) (node (node (node (lf 13624369291) (lf 7600770212876601507868) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 91270269943828) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 909804097791148044) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 945846088949710884) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14094123155) (lf 8855274911780210950174) (lf 14094123155) (lf 14094123155)) (node (lf 16845856923) (lf 141298385125414) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 9224281842053018107918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 1099009158747635762) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736280084) (lf 8043708257722201391158) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762757857351) (lf 630578717978099720) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1958119) (lf 1098993765584617492) (lf 1958119) (lf 1958119)) (lf 3162443)) (node (node (lf 10920724719606218129416) (lf 747686057956655112) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 131405532717255) (lf 945830695786921992) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 6125057707475405668378) (lf 68727597867093) (lf 68727597867093)) (lf 3539327)))) (node (node (node (node (lf 1409359877) (lf 7600977371862391160848) (lf 1409359877) (lf 1409359877)) (node (lf 11678351498) (lf 725164211797442572) (lf 11678351498) (lf 11678351498)) (node (lf 5436416017) (lf 76973061865484) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513849524) (lf 135250265391130) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 918828892453707914) (lf 7527091322972686172188) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134153036562613) (lf 10805411862) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 78072573493262) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 891803992932794406) (lf 2105473) (lf 2105473))) (node (node (lf 1252047979033116695) (lf 9372026945722454507560) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341807) (lf 945864784204152902) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 134148203397140) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 1126035160061395014) (lf 3178789) (lf 3178789))) (node (node (lf 122608365592731) (lf 9298140900131284402234) (lf 122608365592731) (lf 122608365592731)) (node (lf 14564270279) (lf 135249057185800) (lf 14564270279) (lf 14564270279)) (node (lf 136355549610152) (lf 90167201529878) (lf 136355549610152) (lf 136355549610152)) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 8043492068447412797464) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567662002190) (lf 1125988426924900364) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120410953392339) (lf 7305649320498383061004) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957162926262) (lf 7453232293481722200100) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 96217938911367) (lf 8855419025868775440412) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974287311014) (lf 88521021685786) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 7453223274187839537166) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 1098969576329019430) (lf 3285391) (lf 3285391))) (node (node (lf 1270046982769180699) (lf 9297996778346138517550) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 1157559258209747018) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 891803990382395412) (lf 14966972575) (lf 14966972575)) (node (lf 3162419) (lf 1126015363751706706) (lf 3162419) (lf 3162419))) (node (node (lf 2751766533) (lf 9298140911126400680014) (lf 2751766533) (lf 2751766533)) (node (lf 113263389532298) (lf 7305649318299359805448) (lf 113263389532298) (lf 113263389532298)) (node (lf 140203907735783) (lf 7248166934) (lf 140203907735783) (lf 140203907735783)) (lf 3539313))) (node (node (node (lf 900803498022609030) (lf 9371927857734559154200) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7583703085) (lf 88520216379406) (lf 7583703085) (lf 7583703085)) (node (lf 64327672045589) (lf 909804095509250060) (lf 64327672045589) (lf 64327672045589)) (node (lf 1702429936633724986) (lf 7748524313849688014884) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 82209907356971112272592904) (lf 6715425577628246376478) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622809) (lf 141298250907684) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 1071934784022134798) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 111057922768946) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263826) (lf 9298086853637220974644) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1515681) (lf 17248993388) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 108858899480596) (lf 1810593) (lf 1810593)) (lf 3473729)) (node (node (lf 127005338427527) (lf 88520216551438) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028331806795) (lf 891787497708077064) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194321) (lf 1098993765584617494) (lf 16175194321) (lf 16175194321)) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 8855148809891132719132) (lf 42333143965709) (lf 42333143965709)) (node (lf 168228903354419) (lf 108862456250388) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232641372183) (lf 1108000966449971212) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060609606975708) (lf 9224317882944665042980) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 46730922074117) (lf 8043681222930297585694) (lf 46730922074117) (lf 46730922074117)) (node (lf 8389107771) (lf 141303754309670) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 1071934784022609934) (lf 8389369947) (lf 8389369947)) (node (lf 3326231) (lf 1126034055449444402) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230797) (lf 8043744286519220420662) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 9002641686692668473352) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577847527) (lf 16509665300) (lf 16577847527) (lf 16577847527)) (lf 3293515)) (node (node (lf 11342766245) (lf 891801246032773128) (lf 11342766245) (lf 11342766245)) (node (lf 131405532717199) (lf 1098953083654602760) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 7748371185964799000602) (lf 66528305913909) (lf 66528305913909)) (lf 6862891436130552741904)))) (node (node (node (node (lf 2483200005) (lf 9372026932528314974224) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 88520081686540) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 76969169567756) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 9002920919765170602010) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43432789811215) (lf 7600896313666168111132) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 141303619682326) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 747675606019391502) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 9224263840848648126502) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210760) (lf 9371765739143089799212) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 1157555959406379078) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 84669643309076) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 9224317903835385970762) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619609742) (lf 9372081006510169096264) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270217) (lf 74770146312200) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 1125990074983677974) (lf 62129722466349) (lf 62129722466349)) (lf 3490145))) (node (node (node (lf 9740061028098951421956) (lf 7896017195049270280216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403519221927) (lf 141296773808142) (lf 131403519221927) (lf 131403519221927)) (node (lf 133604958691475) (lf 8781388846397831544844) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710125068344) (lf 9002758795676143108132) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6420178585566483398790) (lf 9372026939125384740892) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825541145) (lf 1157559254988521498) (lf 3825541145) (lf 3825541145)) (node (lf 51133398212635) (lf 9002749776382260445198) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 1108016361357819942) (lf 3350935) (lf 3350935))) (node (node (lf 87421711769747) (lf 7896134300734210031662) (lf 87421711769747) (lf 87421711769747)) (node (lf 466993) (lf 1071972167417741345) (lf 466993) (lf 466993)) (node (lf 761945) (lf 1071947978161569812) (lf 761945) (lf 761945)) (node (lf 3309875) (lf 1108019662845542482) (lf 3309875) (lf 3309875))) (node (node (lf 98967590600869) (lf 9298276019115222040654) (lf 98967590600869) (lf 98967590600869)) (node (lf 59928551710733) (lf 8781388844198808289288) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452495) (lf 909835981346619414) (lf 140203773452495) (lf 140203773452495)) (lf 3408249))) (node (node (node (lf 9597722763) (lf 6198817663272125448220) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 141303754113038) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 135249325867020) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052860663316666) (lf 1107994370990719012) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 79724190736521) (lf 7600878300367170224158) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450035) (lf 1157559255659610148) (lf 67624193450035) (lf 67624193450035)) (node (lf 122610245001371) (lf 7453376396575170412558) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457297) (lf 1126010965704917042) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 9298239976024551850036) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 141303754899566) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 1126008766681628692) (lf 2105553) (lf 2105553)) (lf 3211591)) (node (node (lf 1035927981128999046) (lf 725157614459142152) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 61028197556239) (lf 891787500258377736) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 16509665302) (lf 16846332147) (lf 16846332147)) (lf 3473789))) (node (node (node (lf 9887797112474236461060) (lf 6862945485923151052828) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638579237) (lf 10805411860) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 1125976880844734476) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609204125884) (lf 9003083054849314373668) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 46732801122309) (lf 8855364983772758523934) (lf 46732801122309) (lf 46732801122309)) (node (lf 8389107757) (lf 111061479538738) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1108016359747207182) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 9002920943954426413126) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 9298239977124063477814) (lf 1302559) (lf 1302559)) (node (lf 118211393151111) (lf 7748272096877392019464) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 135256305729556) (lf 16577781927) (lf 16577781927)) (lf 3490125)) (node (node (lf 97318121808009) (lf 1157540562082611208) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297862) (lf 9224470989938833129480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852433461) (lf 1107975678621679642) (lf 7852433461) (lf 7852433461)) (lf 7526983229984559317008)))) (node (node (node (node (lf 11208351879) (lf 6715317487938654404632) (lf 11208351879) (lf 11208351879)) (node (lf 11879686285) (lf 909815644810723340) (lf 11879686285) (lf 11879686285)) (node (lf 14027432081) (lf 135249325637644) (lf 14027432081) (lf 14027432081)) (node (lf 135805995245751) (lf 1108000967389495322) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1216014782356914191) (lf 8855274910680699322396) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 30239992635415) (lf 141304022384662) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 135249459855374) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 9002920926362240368678) (lf 2105585) (lf 2105585))) (node (node (lf 118759605141657) (lf 8043708252224643252268) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325111) (lf 141303754571846) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 909817289648668692) (lf 14967070935) (lf 14967070935)) (node (lf 3375401) (lf 1126010965705195594) (lf 3375401) (lf 3375401))) (node (node (lf 270361) (lf 9298276018015710412876) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 74774038626312) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 91266713174038) (lf 69826572574767) (lf 69826572574767)) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 9371765728147973521432) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819226767) (lf 747686058359308302) (lf 12819226767) (lf 12819226767)) (node (lf 1089988771796639890) (lf 747674507313201164) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130745) (lf 909817289648783396) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600842271574581174406) (lf 6862963501421172195358) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639145) (lf 747687708901818404) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 7453232281387094294542) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 909835981346619442) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558603) (lf 9298239972726016966702) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564849) (lf 135254024396882) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 111055640870932) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 135255903027308) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 9372026971011221946454) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 747672308289945608) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788341966) (lf 1098987168514752534) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506553))) (node (node (node (lf 10403045515) (lf 6715326497336932417564) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 88521021014036) (lf 11879686313) (lf 11879686313)) (node (lf 16443449557) (lf 8781541968785162420236) (lf 16443449557) (lf 16443449557)) (node (lf 68727732084845) (lf 8781559996377811468324) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7674638256168252850316) (lf 7600896314765679738910) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107355) (lf 909818394999078950) (lf 12685107355) (lf 12685107355)) (node (lf 138003407790235) (lf 9224263827654508593166) (lf 138003407790235) (lf 138003407790235)) (node (lf 3227925) (lf 130849266565170) (lf 3227925) (lf 3227925))) (node (node (lf 33537051025421) (lf 9297996782744185028662) (lf 33537051025421) (lf 33537051025421)) (node (lf 1671368) (lf 141304023400570) (lf 1671368) (lf 1671368)) (node (lf 1982694) (lf 1098989367538040852) (lf 1982694) (lf 1982694)) (lf 3342663)) (node (node (lf 22542605918217) (lf 88519813021704) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 909801898767892488) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 1126030756914511894) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 95118293049483) (lf 6715398554930970476572) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 141303619682324) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 9224470992137856385036) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093889002893577273406) (lf 9224471005331995918372) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10182981059645553156100) (lf 9150566932148176764958) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685107357) (lf 10805411890) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 90162369576980) (lf 16980353243) (lf 16980353243)) (node (lf 3277083) (lf 1098987168515063878) (lf 3277083) (lf 3277083))) (node (node (lf 34636696870927) (lf 8043681238323460374586) (lf 34636696870927) (lf 34636696870927)) (node (lf 1035945575865442438) (lf 738665108095533064) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712081609) (lf 747682203089190934) (lf 16712081609) (lf 16712081609)) (lf 3277139)) (node (node (lf 11342749833) (lf 1157559253780561928) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125265038) (lf 1107963583054069772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576181) (lf 7748380193164053757978) (lf 139104664576181) (lf 139104664576181)) (lf 7600842263873569800208))))) (node (node (node (node (node (lf 1204363) (lf 7600896307069098344464) (lf 1204363) (lf 1204363)) (node (lf 12550774923) (lf 88520081440780) (lf 12550774923) (lf 12550774923)) (node (lf 7583965261) (lf 891789696731086860) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982863572) (lf 891797393312727066) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 774704907479523466) (lf 8855247889082935050268) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702859460773) (lf 17247387670) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270019068102) (lf 891790796242714638) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099733975230) (lf 1098969576328544294) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1252030385236410391) (lf 9371765736944066543656) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12684992669) (lf 137449758998578) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 115454224023572) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 9224444002425929318470) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550798358) (lf 8043735281518988918842) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646791) (lf 945830694041583624) (lf 1646791) (lf 1646791)) (node (lf 136355549855912) (lf 891802890870751254) (lf 136355549855912) (lf 136355549855912)) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 6862900447727854010392) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 1098966829160628236) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 1107970180123934732) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372063017957968363702) (lf 1108019659087446042) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96216999387271) (lf 9371864809538799108124) (lf 96216999387271) (lf 96216999387271)) (node (lf 104465954168998) (lf 891801247240732698) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711885013) (lf 6125057700878335901710) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 1108000968194801702) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 7600869301964008489006) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 1071967772794011722) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 135250936365076) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 1071972167417954386) (lf 3391789) (lf 3391789))) (node (node (lf 1319057) (lf 9298122896727891165262) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 1107970179855499272) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648379043718479918) (lf 108856349179926) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 8043708241229526974488) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781505959783715618958) (lf 909815644944941070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995624981) (lf 9002758782482003574796) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727731871803) (lf 135250936479780) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 44531361898509) (lf 8043564129339985739806) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 1157533966891794468) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 891790796242960398) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178765) (lf 135253218345010) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 9371765743541136310324) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548449) (lf 141303216980076) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 16509190164) (lf 1810649) (lf 1810649)) (node (lf 3375425) (lf 1108019664724590702) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 9372063014101892137072) (lf 100617059377319) (lf 100617059377319)) (node (lf 990906280989769868) (lf 9002758780282980319240) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974385) (lf 1098989367538040854) (lf 1974385) (lf 1974385)) (lf 3277179))) (node (node (node (lf 1663115) (lf 7822131141761518780444) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 141298384551956) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 9002920912068589207564) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672121417788) (lf 8781596025174830497828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 9150422816960100646942) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065261210) (lf 1157555957258895398) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 945833994321805326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 135255903027250) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280076) (lf 8855364996966898057270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179225630408775) (lf 7305541231908302716936) (lf 179225630408775) (lf 179225630408775)) (node (lf 2023655) (lf 135254023749652) (lf 2023655) (lf 2023655)) (lf 3195211)) (node (node (lf 97318121824421) (lf 1157516372826439688) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813078204559) (lf 8781596009781667708936) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 738675004639838234) (lf 68727597867061) (lf 68727597867061)) (lf 7895891089861657165840)))) (node (node (node (node (lf 2483101701) (lf 9371864802941729341456) (lf 2483101701) (lf 2483101701)) (node (lf 12483657866) (lf 738678858970333196) (lf 12483657866) (lf 12483657866)) (node (lf 7583965201) (lf 1098955282677137420) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 891797395863027738) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 918828892453732493) (lf 8043600157037493141532) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134152768102564) (lf 17247862806) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401685) (lf 1071934784021889038) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 8781541983078813581350) (lf 1056895) (lf 1056895))) (node (node (lf 1253401) (lf 9372080988917983051816) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 108862456561734) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 16508960788) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 945866979670638666) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802187406) (lf 9371927876426256826426) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13490512009) (lf 1125974681820758024) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 1071946878649925654) (lf 8389533805) (lf 8389533805)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 8043555118842196099096) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 1157562552583929868) (lf 11879702695) (lf 11879702695)) (node (lf 118211795902611) (lf 7453223273088327909388) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372058511608756486326) (lf 7748380198661611896868) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 113810124955783) (lf 9150566931048665137180) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825655833) (lf 141297579819034) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 7748371179367729233934) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 135251071172646) (lf 3293443) (lf 3293443))) (node (node (lf 1270064574955225115) (lf 9371783754641110941742) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 516153) (lf 135253487525962) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 909818389160312852) (lf 17114587295) (lf 17114587295)) (node (lf 3195187) (lf 9003083080138081812562) (lf 3195187) (lf 3195187))) (node (node (lf 3557072901) (lf 9371927887421373104206) (lf 3557072901) (lf 3557072901)) (node (lf 119860459298954) (lf 7453223270889304653832) (lf 119860459298954) (lf 119860459298954)) (node (lf 140203907735759) (lf 134148203626518) (lf 140203907735759) (lf 140203907735759)) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 9298239960631389061144) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288670225) (lf 141296774512654) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632852) (lf 945832893065084940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138005018534075) (lf 891802893421166628) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 82209907429036952849072140) (lf 6862999530218191224862) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 1071946878649925665) (lf 1531963) (lf 1531963)) (node (lf 138003676356819) (lf 1098956382189010958) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375377) (lf 1071967769371164722) (lf 3375377) (lf 3375377))) (node (node (lf 8043618172539944263818) (lf 8043744285419708792884) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105529) (lf 137449758998636) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 1071965570347876372) (lf 1777873) (lf 1777873)) (lf 3506497)) (node (node (lf 819750800968704134) (lf 137449759055994) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 61028197556295) (lf 909801896485994504) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194289) (lf 135254023749654) (lf 16175194289) (lf 16175194289)) (lf 3391869))) (node (node (node (lf 42334217707533) (lf 9150296715071022415900) (lf 42334217707533) (lf 42334217707533)) (node (lf 168229171789875) (lf 141300532297748) (lf 168229171789875) (lf 168229171789875)) (node (lf 12617996333166656897046) (lf 1071933684510982156) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1153060609606975676) (lf 1071946878650515492) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 46732801155093) (lf 9371864810638310735902) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 1125991177113255974) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 1098956382189486094) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 137455463252018) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224602) (lf 9298122883533751631926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 113812943986823) (lf 1107962483273990152) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 137447141638164) (lf 16040911047) (lf 16040911047)) (lf 3342667)) (node (node (lf 11879653543) (lf 1157533965012746248) (lf 11879653543) (lf 11879653543)) (node (lf 131406606491847) (lf 135249057906696) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566549) (lf 738675008532152346) (lf 8389566549) (lf 8389566549)) (lf 7600761199080276983824)))) (node (node (node (node (lf 9597689991) (lf 9298275985030361579536) (lf 9597689991) (lf 9597689991)) (node (lf 11068316686594672459788) (lf 141296639819788) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448465) (lf 945832893064855564) (lf 14027448465) (lf 14027448465)) (node (lf 136905775440087) (lf 1107996569342918682) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 43433863553039) (lf 7822257242551085383708) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 16510099478) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 78068681195534) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 7748542329347709157414) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107194376) (lf 8043618180232095678508) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 1098987171535028294) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 747687700647411732) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 1071967769371443274) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 8855365009061525962828) (lf 1318945) (lf 1318945)) (node (lf 1646729) (lf 891787497707847688) (lf 1646729) (lf 1646729)) (node (lf 68726792233005) (lf 891803990382395414) (lf 68726792233005) (lf 68726792233005)) (lf 3514795))) (node (node (node (lf 9740205143287027277828) (lf 9297969744653746339864) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12819226791) (lf 725164211931660302) (lf 12819226791) (lf 12819226791)) (node (lf 133605361344659) (lf 9002749775282748817420) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130805) (lf 1107976778804412452) (lf 16712130805) (lf 16712130805))) (node (node (lf 7600770206283894702214) (lf 9372080982320913285148) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 135250736005146) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 1107975677816373262) (lf 67626206978075) (lf 67626206978075)) (node (lf 3416479) (lf 1108019659892752422) (lf 3416479) (lf 3416479))) (node (node (lf 102815008792731) (lf 8043708253324154880046) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 1071972168693039186) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 1098969576328445972) (lf 1056857) (lf 1056857)) (node (lf 3326259) (lf 9224471030620763357266) (lf 3326259) (lf 3326259))) (node (node (lf 11544101029) (lf 9372081009808703979598) (lf 11544101029) (lf 11544101029)) (node (lf 12249052440094493458444) (lf 9002749773083725561864) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203773452463) (lf 945864778902454294) (lf 140203773452463) (lf 140203773452463)) (lf 3424633))) (node (node (node (lf 10403029131) (lf 6346391615862070296604) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 1125988427059118094) (lf 11879702697) (lf 11879702697)) (node (lf 14832804051) (lf 1125976880844259340) (lf 14832804051) (lf 14832804051)) (node (lf 1135045111048782010) (lf 9224263839749136498724) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 114908697059469) (lf 8043600158137004769310) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624193450011) (lf 141303754293284) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003407855819) (lf 891790798793261070) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 115455969345586) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 9372026952319524274228) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 1157562559160598638) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 945866977925742612) (lf 1712289) (lf 1712289)) (lf 3227975)) (node (node (lf 1035927981531652230) (lf 1157503178686709768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61029271330887) (lf 9002902895471056437256) (lf 61029271330887) (lf 61029271330887)) (node (lf 16443662547) (lf 137447141638166) (lf 16443662547) (lf 16443662547)) (lf 3506557))) (node (node (node (lf 9887797121270329483268) (lf 8043537106642709839900) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538661834789) (lf 17247862804) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 9003083041655174840332) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 1108016361223602212) (lf 2089087) (lf 2089087))) (node (node (lf 10182836931263069331460) (lf 9371873817837565493278) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8389107741) (lf 141300800766002) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9224443971639603740686) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 1107996572295708742) (lf 3522841) (lf 3522841))) (node (node (lf 17044242358287) (lf 9372026953419035902006) (lf 17044242358287) (lf 17044242358287)) (node (lf 1035945575865450695) (lf 9002650693891923230728) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15503777959) (lf 1126034055449444372) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 11879653541) (lf 141296371859464) (lf 11879653541) (lf 11879653541)) (node (lf 8191291231262545068174) (lf 1126035155900645384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250435636) (lf 9224110711864247484442) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 8043492064049366286352)))) (node (node (node (node (lf 13355835527) (lf 6862891440528599253016) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 945844441829752844) (lf 12684992677) (lf 12684992677)) (node (lf 16174948553) (lf 6051225687487578062860) (lf 16174948553) (lf 16174948553)) (node (lf 140204310323415) (lf 1071941381092376602) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1216014783430656015) (lf 9150422815860589019164) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11437260579666835947542) (lf 738678859909857306) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14564384981) (lf 6051225688587089690638) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 1107996570148225062) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320454280) (lf 9298140892434703007788) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 1126008769299300422) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 945846087204503572) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 1108016363773739082) (lf 3408169) (lf 3408169))) (node (node (lf 270353) (lf 9372062994310682837068) (lf 270353) (lf 270353)) (node (lf 1486237360290627659) (lf 135249057202184) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129856700463) (lf 1071947978161569814) (lf 62129856700463) (lf 62129856700463)) (lf 3309935))) (node (node (node (lf 92919001325703) (lf 8043618169236979400728) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583343) (lf 1157516373229092878) (lf 16040583343) (lf 16040583343)) (node (lf 1089990970819895442) (lf 7305658327697637818380) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302812229816) (lf 945846087204618276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7600842271574514024582) (lf 8043555122140730982430) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639129) (lf 90170758414372) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 747675610717143054) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 945864778902454322) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 9372026949020989390894) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 141303754670162) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 115454224252948) (lf 1827033) (lf 1827033)) (node (lf 3359035) (lf 1126030756914511980) (lf 3359035) (lf 3359035))) (node (node (lf 1324087980348211239) (lf 9372081014206750490710) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14832738507) (lf 7305658325498614562824) (lf 14832738507) (lf 14832738507)) (node (lf 1144046262788341934) (lf 135253218344982) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3539321))) (node (node (node (lf 1171595) (lf 6862900449926877265948) (lf 1171595) (lf 1171595)) (node (lf 11879686289) (lf 141297579147284) (lf 11879686289) (lf 11879686289)) (node (lf 16443482325) (lf 9002902897670079692812) (lf 16443482325) (lf 16443482325)) (node (lf 68727732084829) (lf 9002920925262728740900) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 7674638256168252850312) (lf 7822257243650597011486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845873339) (lf 1157536166049300518) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675210) (lf 909805197302775822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 134148204101682) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069837) (lf 9371846809433940754486) (lf 51129237069837) (lf 51129237069837)) (node (lf 1736904) (lf 630578716099051528) (lf 1736904) (lf 1736904)) (node (lf 958573) (lf 135253486813204) (lf 958573) (lf 958573)) (lf 3424585)) (node (node (lf 26940786663433) (lf 141296371154952) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858300559) (lf 8781559980984648679432) (lf 114912858300559) (lf 114912858300559)) (node (lf 1126035163149394130) (lf 135256305729558) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3441023))) (node (node (node (lf 112710479093899) (lf 6862972507520915324956) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 16510099476) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 1126035156169080844) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186097745982) (lf 1126035157779693604) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 30238650343447) (lf 9298140884738121613342) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 17247862834) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 91262015422484) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 135253218656326) (lf 3293467) (lf 3293467))) (node (node (lf 52228882915343) (lf 7896134307331279798330) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 747672307484491784) (lf 1646665) (lf 1646665)) (node (lf 16712081577) (lf 84669643309078) (lf 16712081577) (lf 16712081577)) (lf 3293523)) (node (node (lf 12416524425) (lf 135250735857672) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092016033906830) (lf 76967290503180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 134706483601589) (lf 747682207786909722) (lf 134706483601589) (lf 134706483601589)) (lf 8043564121643404345360))))))
set_option maxRecDepth 524288 in
private def p29082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe141fb4ff186de00227f7c5bf07f918a6314855b0c593fb602b80869fd71afc3cc4889838e0a9a373c8890dcd3fa63198fe78d721eda7f2c2831fb61ce23cac7d10f051dd635e87950a751ca627a859704320ee439487970ee93f8e3a387db8fba1f6a7f0c7c30dcd3f7e73684bf1cc53f7614183370e721f443a44fdb8d6e1ed43184fd98ef61bee3d886fa9faf06947e1855106ad1cee2c186068e0b05a414187050f721cea7eac5d90ab93f4e2ea855c9fa306cc180828a8233069408c418f8342063a7e7c5070ce93a1e7438fcd8abe3a127e5c56b0ab93f2673e855f1ce5285e50b86e69f8f0ecc1d14fc58abe396a7e1c1a5023d1b2e36587c30ecd3f062ba8573004600227dfc9b50ef53ef62af8c509f773d443b34aa588d62a941b44fb981421c547dbc7b10d993ed62b6855c8d4b0d9c3aa86a50ece0e8239fc7dd0e7d3ece2b286830c5d3ec636686a90e2a0702340c68f0d013ebe3e887029f5b1a542e48fab866e1e9c3d4874c9f5301640444fa78bb61102356c1330dfa1ab47d2c76b07493e8e3bd87c58f621f127d0c38706ed3e7e02c8221010d1e1e3ee87869f3b016c1e080889f371c5c374c79d0dd126c634e86990d2e26dc2ce89b09f33150c1aa834102860642499c69d0d321a5c4a1893f0b2224ca3b2c5db0ec93e467c883669f2f1e2c3ad46b58e3610ac35a87808e231c343884f8d8022248c0008f7b0df53e1e0ba81328d5f000435886ae9f031ad438d4b2d8e360dac37cc6b50eb901be03781bd0df217642b687648ed31f0c36547319f0e071237cc06f0d3a1a5c59686f900de1a7434c869707923e3432a8651059e156c2ea85dd0b7e089c1018f95167e2ae458e8b5907ca2cc425f83a50ed21aa4398826f1f0209cc0dd8ad69f2b1a7434d85850b0e0dfc0ec836703823e463ad878b0e313e361e4806f0d3a1a6c2588f8d09ae0f941d38b1d167e3e44352875506ce0dfc7c9c5650b093e463bc84291f1f110c1b04f539ea60d9a7c6c06f0a96150c7ac84e09eeb1d54352876707491be603786f91ee717547a54f6594d60daa7acc5dd1e9715942ae4b2d8aca16f2569c36b154b10ac535c755142f1f0c3bc49b58f621da2037c6990d2e01bc59686508d430e1c1bd406f80de1a842ae85d50df126761e0836092cf2b4c2b08b468d4301bc35086f98df22c02389c157002201e237cc55f15fd1a862a585430d42138403784b10ab61a6434d860904e6181c22186970ca60d240338aa515f60b3c1a78a6b05121c4c113820d0442285c0ab8011026203f437c86db8f821b6a389c55b0d321a6c303844308521df435686ab0ef21a943898f4b038225060ec81b680df1a8425886990d2e3d642ad8653059e01bc3bf8f649247055c09845a18b4216744b3477f8ab61a6c34c877f0852110c30389228eff156c34d86990efe1ac439a826f04e61824491c56716b101be0378f72902f179c2f285eb84de28a421445e98f161dfa037c54b0a8613847b284b100de1cd4358877f0852110c34e869b0d321a5c2f485ef138a272c2cd89b501570e9c1b0406f86820b3c2a5854309c206f434e869b0d321a5c1a9826f1f0217c42f589c5139616742cd8941136a080c12380ab074e248c40b899d00de16545118f7515993e2e3ce877c9ecb159c59f4f598aba2cb62ea85d916592d4e1c38584965b2d642af8b4c95ef10ac1388a298efe1e2c39a488d84520712350c5dd0d421572444c7c30e5d21ee5aa83cf16391d9634d8697069e0d0415386268d43177426b887b15fe2a9425886a111123e0c2af8b008d432bdc34d8699142e0ed41d187650d421b6c2af8b010c0e1824221827314d6221e0ab801101f921ee2ee84d70d321a5c3298f6509622d4c43d8f590bba135c34c86970ca63d940de84b116a621ec4438889069e0d042b382a90a9615541e3834906aa05c42af8ab5165a28a453e83b502ae22327c4c1c31f0f1c4c352872f04e13e160778a7c9eb30a742af8a94964b3d443974ad584da1cbc35287130385244e14e8a9891131a6c34c834f069208840dd89130519221e7c1855f0ac22b5243dc87b16491c363e0870c90f70b3c34e86970a960d541a783491eb20ecc5578f851eea05c4511836108b62d2c53b828d02ae09fc0dd88871112080c2ce887a9eeb152c1aa834900b208847ba4f85959a3e0c2b18b4a9f071a6c34c834f06923d8614486089eb31a6c34c83a30ed21aa435387311eb23d845a5860904e609ba7b0c69b0d3209bc2f585f113393d660de85550a960d541a98349068205bc1e38a7700b23d641068087048e03547b089f69eb308847ac8acc9f0309f413746c78f821b1a5a9cb470d361a645a947338f3a1cca7bfc3a31efb00043b48f7b8f621a9a7bcc03d01bd3dde06a801700aa02e27bac16f01193dce2b38b549ee301547b64f6f879e24f63b683a492231a7434c893d12211db63c5876c9edb007c0044f6b879e3da61d28f6786d63d543b34f658d361a644894b538abe244c5a94f638abe2d4a49ec69d0d3216542cb893c9227116c3034911922616444884f61801a00027afc93916313d7602a8f5b802e00227acc01500013d5e02a80089eab1f0c3aa49398abe2c42493c69b0d32249c49c85e712753d4e1bf85849ea31f0c3894f4f879e0daa7a6c69d0d2e08ec2df4f4b844229ac50b80110001) (q (ReplayFast.packedGroup 6 0x40aa10ccb0115d20d3c1a08a95054e0862489c8430f19242e37887b90f21241e35d86d491df15442a18355069e0d047e180170329229e383818890871f74383480f884e28a413648058d361a5c2b986268f4b1c5c399826c8e7f07f40dc407b80f600222cbc69d0d321a5c2cb873f13911d2607088148e7f165449245978d3a1a5c2cb473986a60d3c1a4834100323f5a38fcb0512262bb2382c69d0d3616322cbc5910b2e2482368c34f06820aaa35fc2e7042113c62f38f84808b1a7434b899b0d3226842c78aff008a2b3434b84f1129609ec53b44f1869e0d241444283872e0d72128c69d0d3615ac0f9858684330a7412640478d2e1a744cd869913420d241a98045044a246c2c98acd069e29dc0238afe81031afc36c40498e7e1eca023c28904f6252a022c047036e0884022404786ba011403481a90d2e1a644d0869d133602040128047101e067c129840f01a61b4435b87270092252c0d9891b0b260bd410c40498d2e02040248843008e203c34d899f0d3226842f3828281031a5c34d899f0d3226841a78349010217842f3828d12950206022806903521a6c34b899f0d3226842aa855106aa0d4c1a784f1101e037c02a8081114e023427b82f70366252c159870501ce0942382c19b0e0902061aa80450d2e1a644d0869d133615441a780811236164c4fb812114ee210c0888a8e89e301142a583550692030427881b3011e022c02b816e89e31a5c2a88355069e252c12882838d2e0304022854b06aa0d2414180e7114e05bc02b822101150a0e34d8697133e1274159869913420bc434e899b081e094c0cf804500d206a4346854306aa0d0414187390d6e1b443778749019e044c19b809103060654477422b8aaa0d541a9804701c1011634b854b06aa0d2402284f102e6229a022c6970d36267c34c89a10bc61a7434d85870aca1a5c4cf890b056e163441e81a90d2e1a644d083490a960d540b988a705ee13dc0cd8551069e0114407822b004a00b4128c121108508ae34e86971336103c128869913421a341a9834103ca1c7c39086b70d721f3c369874b0f4a19a406883370b92024411582471265011634e86971336094434d899f0d1a15541aa835301c2009402281e510861c8c24e86bb0f7618d2278c697100a252c34c89a10d3a266c2aa835506a606cc0fe891b01c213c4407483d8d3a1a6c2b581ed0b0d201634d8697133e1a644d082730bce20145a58b4d0c11201634b869913421a742c7899a8fa31c0c3e886ee8fab1aec3d34761869e0d242f0829289e30554109859300d6023c51143b987021eec3d48760849b1a7434d86990d2e1a344bd897712f20ee44af840b09321f5448a824d0b26172c3d286b90ebe0e0427880690d2e406c41e83b912be15541aa8353004a00bc070880489e31a5c34e89770772257c205869b12f21a644bd87d5122a164c346824d0b961e8c35b872709e22d2c2f3894705ea0d3c1a48219112306a414947d58d2e13c434d897907721a644bd834f06921f542f3894705261a7434d81b30b191f5634b869b12f2406c41e82b909e21a744bb83b912be1264205869912f61a345a586350b221eec4b086bb0ec20e0434b901b107a0ee44af8025005e408c402477383fa06da278c6970d3a25dc34d89790772257c24c840b0d3225ec346855106aa0d3c2f084f1122a09342c985cb0f4a1ae43db86350572047441e44f18d361a6434e83b90b0a156c304858d069e0d247fd43b98d2e1a744bb84f112c2101c34c897b0b2213d434d89790d1a0d3c1a4889100d20ee43b887730d6e1aec3d187d50b960ccc12682510cd2245448385e10bce251c0d9829291231a5c278896113fa00942aa835506a60384448880489e313c44b58b4b06b21a6c34c8607169b174c5a6496b8d2e1a6c4bc869912f617941ac896a89e31a5c34e89770d3225ec2c98915203e27f4012869b12f21a342a8854b06aa0d3c1a4835912d6179424a84f10c6a1ed435b878308a2048441e80e92051224634b869d12ee1a644bd8591144601b480c8890a04b019400449fda03e40cc4fe501f8d2e1a6c4bc855106aa0d3c15c9035204927f634b869b12f225ac24a869912f6179434e8977206216444b08593122a1a341a983490c6a1edc35c86d3072e408c4fe880504a6183c303902f0ab6407c112502f80d2020c402819f205d40d615b82b9120e012441e50338d2e1a744bb869912f60d644b0859120630e5c4fb502f881e034a816c253081e172a815c2f10cd140a6448808502e5409e3e887cea04b048441e50238aaa0d541a9808301c11bde35f86f6a04309442e5501f8366161a80ecfaf0f69406e2a88355069e047280cc54b06aa0d240b947c188561df6000877d0f3a1aaa361c7c10d85405e1bf835c8df31c6c37c8368a02b0e1c1bc5013853a1cc2808c0e300ba0022807c4bd0851403634b852b0ab1402e12e81b304013fbe2a186971fdd04f61a08543032504e609e8139001140260d1816ea00f14ec7f48790a00b14ec33e87db0f19400e2ed90018ace15727ffc7b70c653ff63aa83689ff706cc144414f894a11820a6c14f000e0532055c41301553fce2ec82aa8157147c7fc8ff3015612942ac4ff989f213ec1b04ff7874e0fda7fac749066d3fce2098ff30ab13f8e7f183369f8318a47e086270bb600241b884829fe7) (ReplayFast.packedGroup 6 0x1a5c34e89c90d36271c05289570bce0bc401e868d00ae04e400489910276270427686470cc9032e34c86970d3a272434d89c7014a255c2f382ad120600f480d885105721274034868d069e0d0408080ff137a0934155861d0c621ed435b87030d7a22d435d80570012038c30480ca8d7b067427b80e702d11aee2a58355069205ba358c7a90e450296052834f069220f414446a98d361a6422d85d70c0d16963dc86f0855b00f42a18355068206547ab86970d3a0d042a183550322048c34d89c72036214415c849d033a01a434c89c90d1a0ab407188b5019613dc17b85e102ce407431840cb8d321a5c34e89c90d36271c2a8854b069e0d241468461019513c645a84f701ce05a43e8811287af1d2c19b42ad8a960d541a4813502dd085e1738990814b00f434b869d203621441a78349014a01640048217051a04de34e869b0d321a5c2a88543069e0d0409b82a70c0e093408189bd085e120c4028484842f1a7434d86990d2e255c10b86990d2e1a744e4869b138e179c10c42178c1204de34e86970aa2150c1a783410ba6175c156848512c1032e4dc84f112ad029605280a78d3a1a6c2b48b52814b1a5c34d869d138e406c42882b9093a067434c89c90d1a0d3c1a480a5004a045437a86bd0f7a251c31a40a580b21a5c34e854306820d540528195120628d45448a850aaa0d4c06f80a7102a089c12380950aca3e52052ca851512032c1138137014a088412081b7152207640e087150d521e6c2d24137812200f434b869b0d3a271c80d8851057212740ce8069004a035408a88150096013437881d906fe1ae40e086d30e32033435884030eb60d9a065c0550d2e1a7449f80a701221a5c34d869d138e406c42882b9093a0674034802501aa045440a86f104921ae436980ca814f0294110820c814b277c542869d0d2e0d4c1a7820115060774486403d8d2e1a7400181370076007c05380a91366170c01e8a8915220f3c545820d01060eb201ec6970d3a04dc80d885100760294481801d069e0d0407f82a7049900ee34d869d0aaa0d541a980df007a00ec2c641378d2e1a7434d83530682205410b8137004a005c00c8043132610341eb893f1f26091a1ebc6970d3a1a6c4e3901b10a20ae424e819d00d21a34124899e85eb1a7434b85551fde170a09bc6970d3a205480d885106e204dc4c9802f05ea0f5c27ac69d0d363e4a1ebc9d713de1a7434b85550a860ff44fd83d913650bd634e869b003a277c4b585670b0904de10b81370d2e1a7440a869b138e406c42882b9093a067434c89c90d1a152c1aa834f06920f5c048801d05ea26cc20186bb127e02b4481851909ea0cc412589212016255c2f380e70c6a22d43d9816f0d82048c45344f58d2e1a6c34e89c72036214415c849d033a01a434684f48d771a5c34d869d138e406c42882b9093a0674034868d049213d64cd80ce85eb0f5c00e8091042e1a5c34e901b10a2205409b869b138e0ae424e819d00d21a644e4868d015e02c4481893f062e092417a80cf019614cc2048111008a062c1ac870713721b042f287b30c690bd634b869b0d3a271c15c849d033a1a644e4868d069e1b4c36a86b90d761edc3a68635066e179c17a8957201624821ebc6970d3a406c4288815042e0dc42aa857b0006150c1a9834f12be0f5c1fb8fef07820724045822104010f5e10b86970d3a205434d89c72036214424e819d00d21a644e4868d136627dc49f85c3012e09245288a45019e0f5c1e786d514921aec1e08793008a13d429d49f78d3a1a5c1a98341039216f41234371800a000c34e86970d36150c1aa8341003e0654481856906e216144de8ff1020226cc04a8a34842f1a5c34e8815000a000c80d8851033a01a4486802d049e085c38289f70d721b4c06980cb080602444d98ff112bd27de34b869b0d3a271c15c849d0d1a3ffa10bc6970d3a2054486824f20362144016869b138e0ae424e819d00d21a3400b801b042e267e069899b9fd21b4a10bc6970d3a1a6c2aa8543080626cc1fe85650b0d04de34b869d102a1a6c4e3901b10a20ae424e819d0d1a04dc10b84090806103402289b31326267c486802d1335267e34e8697000600147f885550a86010c4af857b01620f042df83f4826f1a5c34d869d138e406c42882b9093a0674346824b124204dc4cdc1170e4f1bd435e87bd0c65085e34b869d102a000c34d89c72036214415c849d00d21a644e48353069e25e4012802f005a264c486899b040204dc490808b042e17941ac89b8842f1a6434b869d13920bd40d4869b138e406c42882b9093a01a434686350f6a1adc3938216826f00941a783530d2e1a74016890d133608040d4869b138e0ae424e869913921a3409b900b12ae179c7f2499b8d3a1a5c2a18355068200740e48a33032a24fc0498902826f1a6434b869d1392152c1aa834f06920bdc17882ed116a255c4c8816f201604dc00e81c9120628cc049893e92f3067408b80d312ef1bc43dc86d292d71a7434b85510a860d3c1a08489055a25864de810304990dd626189c086e31a7434b855506aa0d4c1ba801b06e226cc06f8993102a00bc04a89d692bf1a5c34e855506a60d5406f88150a86100c20489b3008a0f041fb494b80b2002239ec7dd0e79251e2f085e7051a255a499c46b1379246e3cb86f482d30bdc0b449158bce))) (q (q (ReplayFast.packedGroup 6 0xdca2e5c37312f5165e2e9900080e301c402244f187120d721b9c6990d2e0dcc4df4495960a2bdc59f444f8ba61572204c56906f90ede1c4805086e7040c54c40c9819222cc451812b10e5032606488eb024e263a156c6990d2e175432942178ad2157209cc3590c0d04de7d585ca81970e2402740c98252049448040a58ad24052023c38706bd00f634e86970a960d541a4803d008e05cc45a4047807a1a5c34e855506aa0d4c1a783490682029402380e11fae205442883b7008a01b44e98111141101c62cb8a22808f032401e85550a96011c1b9819b0d321a5c34e89c909ee0bdc012821713720ab406581672036214434d89c7093a0ae409c80e712ae029401e855506aa0d4c1a4806d00e2205449080dd002e089402f81b3001204dc11c81d306ea073a1b9c6990d2e1a744e484f705ee009410b89b9055a406c428869b138e127415c837302710ede2a580c9007a15541e34047878e011a065c6990d2e1a744e484f705ee009410b89b9055a406c428869b138e127415c8139019617841b9c0e712ae0d3c1a4828c81971c0c35b87b50d2e1a7480d88510d36271c24e82b9019504e60cd8138855b1a7434b85510a860d541a783410246064448181270c3a270210bc0c90d321a5c34e89c905ee13dc34d89c70d1a15442a5854306aa0d3c1a085e5092a085c09181911206049c4e084e509c2190421186650fa61ae43c2844f01d213c210bc6970d361a744e3869913920bdc27b855106aa0d3c278849503360ae40748139822e1f440b240c9855a085c34e86970192270426c8065014a04e434e86970aa2150c1aa834f0682002400b801b032a120c48189bd020213c209cc69d0d2e15441aa834f06823e6408e890302722142156c69d0d2e03244e080a506a60d3c1a483411fae21441568f99120604e607f8101049a26f4155837502710dc604a8a4e855b1a7434b82ad13721a6c1b8855b0b0a1a7434b82ad1372102434e8697042e048c34d89c706a60d041a4834f014a3f5c42882b9093a1a644e482f709ee066c346811102ca1c0c35b87b50c650ab634b869b0d3a271c1a9834106920d3c7eb88510572127434c89c90d1a17947ed82ac86e31a5c34e835306820d241a780a51fae21442aa8355007a038440a82170192270426c80650aa2150c00483b7081200b448683710af6120c1b989bd0202240a204c6970d3a15541a98355007a038440a89d300da0d6402343b78d2e1a741a9834106920d3c7eb88510aaa0d5401e80e1102a15442a18993005e0dc44fa8483126627ba064c21700ca1a5c34e85510a860d541a080c90a1a144428589b3120626f40ca80af07ce120c0718008819312c406443738a860d041aa81950d3a1a6c34b855111de007c00e8851090618944b540c9842e019409183b106e600f434e86970aa20d541a7811d141203244284373814a1a7434b85510a860d541a78349023a214407380e912ae26e414685ff0aba116c1ba824d020626f41b9848286eb0d3c1a082a70aea0aaa10bc0a50d3a1a6434b854306aa0d3c1a0819112060dd44e081272036214407f824d042e2aec7f98650842f1a6434b869d13920d241a086410c8e085a064c6970d361a744e382b9093a1a644e482f709ee066c01e868d0aaa0d541a981650e061adc377878f022e14ec01280c90e910dd634b869d0aa20d541a784f10d2e1a741db8375137203a452f43b78812019c1db461d86ea13c608e8850876f0edc00443758d2e1a741a08543014a0d540c889030aa2040407f89bd049a10b41ba848488131a5c34e83410a860d540c88903024a26441a482e709ae03921dbc6970d3a0d042a183550322240c0528177007a0edc502815714650ede34e869706a60d3c1a48341002e007c00e8fd710a2040407f896b137a09341bac567027318742ae40a5807a282c05286970d3a00f41a483530272089449082151505029634b869d0272029435b87cf0d32272417b84f70d36271c34689150cd21d844ab42b3802e0bc209cc139072e0aca178c05f00110ace09c81fd0e0904e634e8697014a1adc15689b90e060bc409c86970d3a0d541a785510242214407389570aaa0d4c01e80e1102a264c38282b3036601ac49042f18d2e1a742aa835306aa00f407088150d32272427b819b02d201b4023835913261a5c34e855506a60d5401e80e1102a15441a7812113b600bc42842ad8d2e1a743c18699139213dc34d89c70bca1254228869d0d2e15441aa834f01d20ab2159c6970d3a15541a98355007a038440a8551069e274c01782ad8242214209cc83d0d2e1a742aa835306aa00f40708815014a1adc3b887030d32272417b84f70336152c2a18359008a01b4204816714260edc091806f073628bc2728374814b1a6434b869d13920bdc0cd803d0d36271c2aa835506a61bbc3da80a512ae406c428849d05720454089802501d203844dc8815005a00bc4868993027206a40d9892100d6092c1ac804508121ca209cc68d069e0d2414985e10c69029637786970d3a1a6c4e380a520362142065c68d0c690296159819b093a039c089403d8d321a5c34e89c90d36271c034901b10a2067424e82b9014a255c06584f101961a5c34e82ad120600f480d8851033a152c1aa834902de048c02b813905e200244c887cd02760c3c36089c10e0e14440c342f18d32) (ReplayFast.packedGroup 6 0xee62ba8b30812f1a7434b840b012a025c464859b11950816033854b00c6150c272835500be04f402c83530aaa03741a0820507720f541e88ab116ae2c542618577048e10bc3fb80990ffd10be04a8097118d0ee652883cf148a15cc52a420580ce150c02f855507f6152c03184e506aa04f41a4805902e20d4c06e86990d2e08145588a2514a22d5c26189ad115226bc40888f30c8a01ac0498981123a080c49b420580ce152c031854309ca0d5402f813d069201640b883530aaa03741dc8a59157610bc10282070802102c40381250fdd10be51785550a960f1c5a883b50089102e20080931102049c49b44018d3a1a5c47b88f50b3a23121dcc0630772130c25e8aab0d522ad4200803b0cba2aba200c6990c92190c4d88983041224ea1dcc69d0d321a5c4d589ad135e16743228937041226021bac443201d0116022869d0d32265c2cd89190b2626621b9c56f07ed0dc60bb80a100023dec366436f833603a415a8116866717ec2ae42f58d2a408215bc25f01b908662088ff6819f062438387dd0d9e1c04067833302cd072e20c84fb0ab105ce34a85c882df1a6416386030c7d05960d18172829f0bdc333413b8a7a15041e34121894214942098558811f14ec489818a80ff066c175812902c9010e13e82811a75010615c849d0a76242c089403b8076017c01d83750d321a5c1aa8551069e0d240208009002e007408f8853051a0864021895904fe2a1c08889ea80fb1be40e140438d2e1a641aa834f0076154400b811f10a60074053869b1396150c1a082a712f6010c08189bf090612242b387648087127415c819d0d1a1c9c089404180fe0dd434c86970d36272c1aa8551069e0d240218a7d072e0484429807d137617b4020407f800a1a6434b83550aa2152c1a7834900860e5c090885300fa26ec07488b7011e05ca03ec3750aa2152c2308435085e18d42e5404386ea1a6434b869d0d360d542a8854b069e0d7c2c284610ace10bc2e5811d10a500f611c8210807700ec1c3803c807f0adc0f2403d80761a7434d85690b0900ee1ba86990d2e0d542aa85510a960d4c1a78349007e037c40c803b024205cc42988b7007a039c020c28d12b100f650489db018628ca01dc6990d2e0d542a1834100760654482403b8d321a5c01d80690aaa0d4c1aa803f01be206434d89cb007a15441a7812110a601f44ca807f005a243c2bd8043146629bc049809500823e5453d8f4d14cd01fe01f86970d3215541a9835501be206401d8551007a1a6c4e58069069e0484429807d132a1a744eb89ef13b6024c04a80410086250c4db89fb0b72161a03ec49d081e094c0cf802f01a60e0436c87530ec500ee01d86990d2e01fc09d890500fa002209dc3550a860d040ca407f8d321a5c0a789950aaa0d4c1aa803f01be20641ba86990d2e0d542a8854b0a860d3c1a4812102de214c071813b005e118424189c313ea26ec21289be80fb1a5c34c855506a60d5401f80df103200f42a1805b00fa01fc1fb8925134226dc2ca8370829f00ec01f85510aaa023c34b869906a60d5406f88190a860d3c1a0812113b628cc5378853005a01044878a7b032a296c2bd82f5120a03fc444897a811f0dd434c869706aa15442a5834f069204840b7885300ae0024071814f051a26ec077895880870dd434c8697069e0d2445b80e901ce26ec4ac8359052606cc047403f872e00fa020c6990d2e15542a1859907b20ff44db403f8d2e1a6480d8853132a009434c86970d36272c24c803d08161a3415c83b90c6500ee34c86970a860d040e58019003600f434d8041132a102c34e868d0aaa0d4c01d858d103200fc129885306de17242cc83fd048e010a1b7c6990d2e1a6c4e582b909321a3435d41cb8d321a5c020899506aa15542a8854306a60d3c1a080df1032072c010811f032a214c482802f13ae024c27a82471285072e34b86990aaa0d4c1aa80df1032010434e869b0a860d042c684f507fa010c0e4824680871a6434b89b7007a250c2cf840080831a7434c86970aaa150c1b9881903960f241b783f70cd201042b286b91fdd01060e586690b3200f434b869906e6206420782530d36272c34680430082243c42982b7093a172435dc7a70f521eec31946b9844e0dcc34e869b06a60d3c2c381c904021ae435d86bd1f2a279c0618a128d7b27bc0618a1a8d77000c11083c101151ae65228f95147d100634c8697136e1a744a185c3012e29420e5c6990d2e26dc20081cb06e6206434e83550aa2150c1a78341023e06544298905012a275c528802d0b86243c2bd89f68803072c01e84010d2e1a641b9881904a6067c34683550a860d040128195120a02542e480d10f561ade3cb86d686e70d542aa83531ef1072e00280030d321a5c01e869b0aa2150c1a983410b32167c4a182470e72072c00c802110a625ec7e083728cd315542a1836f07f91876129840f019d0dd61ba839706ea1a6434d869d069e0d242c6858503fa156c7b043758c3a0e1c34c869706aa0d3c2a8812110a61aa41ba46358d361a5c2b3862486eb15442a184830d361a5c1ba85cb0ba618922e5c6990d2e0d3c1a085ca8c3b1a6434b869b06aa0d3c2a8812110a61a742a183410b0a159c2b4856b055225ec1b9c48906e5172e15585ca8bff175c7c143758d361a6434b85510a86120c1ba897b0c52)) (q (ReplayFast.packedGroup 6 0x1afa037c03b027a019c03786c106920d0417385a1042101be1a0813d00ce00ec1a4806f09b20b9c10880b1086e0022037c5510a86122409e806700760ebc022869d0d360d241a0806f05ce038c21d83590b0901be1a0834f05521c7c0378b5c855b089c108424d8bae15720a3c699049a25a43218964827b15542de85430b9100ee01d813d0bb21b5209ec03b027a011449c8fd3163104f609e883d0e060ab40a383d9147615845274147855a150c0a380670aaa16f41fe83b109622cfc2e58ad2855b051c033803b027a011411c803d041a1c1c41e835306920ebc145c3c10449051e09e883d0a8600ec2a5828b09c20b941568146851716f409e803b0da21c0c35485550a860fd434c86970caa0b94382414796b2158c56b413d963a011434e869b15da16142c3837f03b2172c38f807c807716f434e86990aaa150c1a78349027a2c5459083b915e6120441e8ac7028e0ff42cb8b1905162c4413e865d007625542cd894c828f051c240c62d07732c7409ec5bd0aaa150c2408495028e0ff409e8067075a019c41e80450d3a1a6c34b85510a860d4c1a783490682120c314858711120f04115c225041904f62a5854309be15542de8481092a051c1fe80450d3a1a6c34b8551069e0d0424186290b0a161c1bf8889027a2d5c5a18a9d0d5211ac1dc413d8d361a5c2a88543090618a42aa83fd04561aa41dc813d06ce0b3c3aa87c30e5e1aac57d846b150d08ae5948a510c6a1ae20a3c83d0b7a011434e869b0aaa150c1a983490682017c11c801d007a0834173858504560fd411283c11eae051c1d7422b808a007411c81d300be1c8c05c81411eae08aa355c29504e112563168481892a12042de883d12ce172c37a448196ba16f45aa854b0a86137c2a884810b961aaa24acb5d06820d3c15485510a86120434c871f0b9609344b786450c861252391c05f0472007405f403d80be00f238dc06704211c561d88145017d1c1e327855c8e0b150c2a584e10aa212042e589a3167e2cc425f8ab88e0716f45aa47018bba157221bc045086e1572346c68d16611aa635483cf14911be6470897f012a2022346c68d06d612c47ba46f580ce150c2de85550da20ff41d884b1167e29541ec8ad28da3011436881708d5715542de854307ea1a341e78b30840b1aac0004171847200740eb413d827a081434c869702e11bc602f80be8db3030c04f45bd808a3d3436c85bd0b2e1bd22dec697008a1a742de83c90b7e089c36c86f10b2e3d7a316c0450d361a5c2a88543069e0d0415384830c591b660228f4d0db22bb237acae50abe2ba2378c0451f291b6602286970d3a16fc11385bd07923e5458e46d7898210a236ac0450ab91b3e260842a8d9b1c6c1d287450edd1a9e35380008d8313641d846bd89ae0b9a35dc79d0f8d1aa635d86a916291aee1ea83d916151ae61e8868c8d530f4459440458ad615a4022420781c6137a037c207040a1a6412682070c8a25c2022c0450ace1a5c2ad86990ca60b940378aec8d1b1a6434b89a71352190c4d146699f22071231acb3908d62a422cfc7b10f35165625e857b9efa0e9227ac4c3074901162b386990aa2150c1a783410552159458e857b09021c7c2ca896f06820d3c154824d16aa2d745768b05167e18d412680450d3a1a6c34c82270b3a08444ba8973059e190c27a457b963a15542a885430b3e038c244857b0b930fd42e446358c8a1cc22e4c341069e0aa438f824d0d322d745aa8aed160a2cc41e785c90c8a25a22cfc59f0b43089c38f85a08bff0f2424c45fb838a17b635787188b432d745768b0515720b64398459f86820d3c15480450aa2150c1a4821105ce038c244871f0af62d542aa854307ea093434e85a10b3d172e2ca8b1c8b931a742e443b98d3a1a5c1dc89348b931cc42d0824c8b87089c39845b988d612622cfc92910f62cc22cacb3f08d62a622bdc55b09b2110227ac8170efd12661b5840b80021d543e186a288031f0c7fe43b9935216744d24373965a0712104c46306d5081e34c824d12b6190c4ae42058c92191c01d4171827a26bc32289ac827b1a6434b8981130a190c4c14097922e191448f4071802201da022c5550a86017c033804506e60fea022c06700c6025c03780450ad62b7a022c6970ab61a6404b865304121a742e1805f00ce0164031806f040e08142aa854b078e0d5409e835301ba01140b883b914462894038891107aa167440943b980b20d4c1aa855500be0374031813d0d2e156c34c80970ca60824033854b040e0f1c0378205008a05c41da856b15c905c63fd880d01321fd2022c6970ab61a6404b865304121a742e1805f00ce0164031806f040e08142aa854b078e0d5409e81711446289402283d5081624420b8c6970ab61a6404b865304121a742e1805f00ce0164031806f040e08142aa854b078e150c32884e106aa04f41a4817101860ee40db849907aa1004049893100da220224ccae703d627ea1dcc69d0d2e170c1a783490bfe0a2c1dc8b4716960f54493840b812610021dcc3b51ec601161ea8044840b15542a583c70a8628145248a3f149e15c42bb83b507f6294452283cf0089025e2b280670a96018c2a184e506aa017c09e834900b205c41a9855501ba0d041fd82051552292459480970772091a04bc69d0d2e025c1dc8adf045220043fe859b1005) (ReplayFast.packedGroup 6 0xec45a475580761d523c6c03b0f19156601d87fe898f00ec26341cb8076072a090c03b024102ae01d80aa86af00ec2ac429180760d5a147c29106860a3a4c2c4b107920ec24c1c4b107fd25fe114873092f7259447f4975824e2282497c80104e124b6496892f0c8624aa48cc91902e525ce1e0828292e30f9c1d8485d8a360c6c802482190d203fc410481d90ba040440e48bf88c610aa45ec0e309b6052a42bc857117e04a445e496f81aa01324b5c2e5041d25a61e786a492cf0a7413640a786fe0d9a01dc0a7007525964c681251161258602f820c92bf12fc214495d804207524acc0172021255e00c800892ab019426c83ae928f019c107494380b60f041d6493f86fe24ee1e886a4927300841bd4937844206da065c01b019524d60f581b690a70764429493382ee0282498c2290381249e00d837a924b409c338492180c60b94108406f897a01ba48fc5ed0385247600586ae92331f543f049158b76168219ac19f0cea19cc48385a501a20cd408b491389f21392488c0610011096e12d85c8921f00840eb490d894a127c1bb490b88160d9a482c37f0b11240e12c80e092030f3c1d048f7879e126247ac665204e3fd2477c01102ae23ae03c86890d4d232e26d80e30f9923261098940918b0814346812e916f064405f48b5860209541ab48b38ade0de2453ca21143e0d5a451c55f1565222616288818952047243dc41b10e709842e4485384e606e240bc56b102d214633184ed06a920f628083c6903310541bc481783da074a40acfe30cfd204e0fd82850371204620e82b6901b07f41c785889013008400f8ca6900b3df42058804900f0ecc3e84805879e3d3c26783a490070e5c3ee48018e6608123ffc5dd087e10f423984c68ca3196432882ff0b791ff616085548dc70f4437147fb87460ecc1b047998872118c3cc46e38dc60d9a3fac55f1b211fbe09580a08fbb116c1af47d388b6011a267c4b108c61f32165c2cb0aa9131e26384cf0ab11f461c3835c8f9f116c1b047cd8bba11023e3c1f103a51f0e00682048f730f3c1d087671eaa3d3a3dbc41b0b911ec620a85c88f530e943d3cfbf08511e762af8cb48f3718fc3c08427088618fc3ae879986d21e5e1bf835e8f27110c3c447918abe394a3c7c56b046a07bc0e9478d8296068c0b685588f17112421346fd897e1bf23c4c77d084d1e1601086a08f070e5c1af477f87060de23b0c3cf1e9e1d5c4da876107411dc623186a18ad21a823b2c00f0d5d01be03783a28d731ae419b4763897e1b443bc877b1eaa26d41b4840107451d861d987448e831ae43a0475f8e520d7a3adc55f1c691d561af835d093e14042ac4753894615523a8c5611c551d3e13e826c8e9b0dfc221835e8e97004435745d1860a1742128c4bf04a11d260ec81d48e8f0f447b383a08e8b0d741b0837f08860da43a1ca6b084d1ce6088800d0e6f042c37482048e571abc39a826c8e53110c21347278c7e1c863b783a08e3f003431f4715857a0aaa385c28503d206e2383c26d01de109a382c7b5204e19921e2c3c506c101de06180768e070e9423183c906f91bfe25f837906f60f2423186fd874a3efc36846f5861216f2376c44904fe203a375c0c300161a9c34480768dcf1dd43f1469b8d3619b2371c3a108030dfc1d9835c81eb100431a40ed81ea03b413686e702151b861c4801b00991b7e1da83a08dab1acc3b746d1897e10aa364c7d50ce9033e0cd80ce8d8b019438a4041833a0102360c0650d810dbe24b836e829f1a440a74169833605a2319c6930c65059e0cd81668cfb1a3c33e467f8d1e19fa33dc68f0cf503360cf80cc8c631a4c31840d3833e034a08bc19d022d044e0ce8112822b067408a46658d221992333c6910ccd1afe3a987428d731e5c385463f8e8a18fa359c7450e6d1aae3a286ec8d531d1437146a38f161bfa34fc78b0dd51a763c586e08d371ea439546998f721e2234bc7b90ebd1a363ce86fc8d171e7436f46898f621b22343c7c30d8914ee3cc853a8ceb1e4c29d46738f2214ea338c78f0a7519be3c6853a866f1d3c19b466d8e9a0cda000c69f000118fe35980008c6b1a8c00041878332061a0c4c199031103460cf80d0831706640c542198a3e086215bc1a7056d18760cf861c80ff13bc03f462d8d2a40b2314c2c32015174634c8fce8b970b0c7e840e1834e038206dc1a701b5037e0d380de81bb069c06e4195834206520c8c1a10321172634e85d08237069408d411d834a04722dec6990ce9168634b868a8aab1a6c31f41938342064a2a8c6970d11152e34b86868a871a6433944958d3219c2240c6990cdd10de34c866c87ff019c1d843f983c60cdc3a583b98f721c821aac3370a763fac3a843538ac23c3a1a7c747066d0d2619b87530ea10d062b783f1003e0df2128c3a30852051e1d98f8e827b0e94037cfbf085501161ff854107f100ee03780450076047e2ed855c80df00ec0228701163a01bc08f80670076150c2aa85bd027a0ff41d68353107a0d241a086c105ce0a2c107411f869e0d04155806f0a8615542de813d07fa011434e869b06aa15441a08489032a2d543548b5d16622a64346811f09620e943b387c30eaa3d4a08fc3550aa20d3c0a38103020a094408f8828827b1b44037cb1d007616f42aa854306a60d241a0813d00ce01bc1fe82470d82)))) (q (q (q (ReplayFast.packedGroup 6 0x100c45685af11510fe62a683470c82150c0d081a3069e22c432f86610b2e2d221a7c12509ee23fa19ac1a103460694416812510450a8634982b9093a401a066c599034e06840cb81a3034a238c405898d113620fc4c5869109ee0ae424e86330f761ef43ea848b131216bc4c0851908061dd204bc54d068e19042a181a70342065c0d18557034a032434786450c86238c405898d113620fc28d84f705420d3c1258253049e092404b8989121224b4439857f0b0216cc4c5897d13021274017840d012a19d419a890702ae03321a7c1a3113615341a386410a86263427b82f70342238c28d831b034a20fc0d3880b0d1e065c1a783490f7e0fe44c485e3131615f44be840d09360d522f1c54d068e19042a1898d034a20fc24e85e30c610fe60cb83490f5a069c245880a869f0684471851b034a20fc0d3880b0d1e065c15a82b91212262c2bf8989081e160c0b9897d0f56126c3ba42a18a9a0d1c32085430342068c06486450c86155c1a885990b9226242ce82a11259034606889070cd90a862a683470c82150c32286430aae0d442cc85c91312069c40582530b3a068447181a31136263417b851b0636069441f868f032e0cfc35c8247037a0fe448481c712b603fc157834f0e7a0a821fcc253005a0ad41fc46b98b32069c405855706a217244c482530346226c17b81a5107e06844718197012208e435c858f15c61cc457e46b981fe0abc35c818a8c8b06840d186490c8a25ea321c1a10346190c4bac97511d12d2e1e08943075e299c055835c94ef29dc1ab4b47865a16dc12385750b412d0e12a822489ff13fc29c4b3f8472074a59cc54b1ee61682598c5290321021604285089653097c070445f88ba117c1ab4b2184820842297c3d5045214ba58ec37b08260df258cc30105112c561d7841107612c4627d83c6961708143458733160b03f4580c12904dd249e1c4892695ff0f542bd4afb847a08c414843ab87820eaa4ddc213059e083a4d1c31d037626ec0dc498f882217744c785dd0f9a268c21f4af388a60d7a576c4bd08523e8c3254ae986720b8c5198a288e83007c05b4189861e0b6c3a0818895cf15a41c3858895cb405c1b34749852a1d240d84adf859e09ba2e0c57104761702414c1a1034a20a408188f095af11ac14e86ec959b11ac14e8af6958f0dfc0ec858a9577157c5464ab99676157c5994ab58aa61534230835a9567069c0d08ab1803e0f9c05b4aaf9496136451b4a0d869a0d1c1a8833f114e13645064aab84f609ba554cacb0ac22cca54ec6370c112a6614e8ada952b15b408f4a918b4a0f5a547c2f70cc92a2e31b858a95131a1c31a40bd857e075205dc0bb000602f2543c14909fe0592542c38f00360de24bbc3d10931122e129840f02e5045615c849d022a25dc0684487891614fc2434a8381260c5c0c54a7d857218c253dc3c106b929de252849f06f529be27f84e294cf01841f383ac94bf15d47ea4a5b87da0eb252cc46b084d24d620d825a83d707ac00c856b102e06e449a832583aa0c9415d803a94ab0164110820e948b291452a83d507b23af252acecf07a23b0a528c4fd0a8528ee10d8a3a949f083c108821f0436292611b8290948b333466383cf199128fe0f682c7037128ee10f856b03da080c0e8831d03720aec14849fd844227f2160c2c1052128d62b38fd493fb0834107899113f928962838a2494670cb4191871a945f12ac253835e9453195432c85d50b79282603382c3037606dc10782f9141128964cc854305ff0bfc1074a2380ce284e50989e6944314741ab84a1093e0d7a50dc1210a4a0d7c24f835694270d841d7835d094a147c27c841306ad282e4f383ff06f20df44e5c51d139527f6110893713f627f40dd47a9897a1ea2492c9250cc92816001820f041a06dc0dd82c305f228124fec2f913f928264a3820d140b0c7c4fec257052114262848164858706ec16181b683f307e40dc49fb844224dc16181ba935300844d449f7803a15c412281d693eb06dc18081b893df07b40db49eb80420df24f3c0670759277e25e842a922b14ac48a490f8aee243a01cc111007104f625e813c937b017c11c801d0ae226f401e49db89ae1f324ebc21105f60832130c22f04ca09840e980030419274e2b885c4939712840e549c987aa0e924e3c23b12410b7e16f820e93870efc1c283569383019c2bb80210e3626f60e9820d063a26ee15e89b2937308444d9820c936f14a40ca452f874a1b2c0504193847615c42978193064f0c840ca4193847615c429789a704220c9c0c9452f8a5a14bc2e2419380c6064a4d9c25d05f60a424d8c1ed0ad6162a354c4290d521e02422c01d108926b60d381a5003226b24d7caa102ae29924d6c1eb009526ae0d381a1108b08e405a482b88d62b4a3f3c1a70342069442287e7012a20aa4d4c57706f1269e11d85710422000c0eb49a5821a0dac355875c9347127c4d0c52506ad267e2b686830c49258626b83ae828b0c842918145032123d614e891e8a730c1c80440db81c2036c12c8960885b127c21684848a6b14d429b85390c8a0c4447a499b8422083417d825f044926661848542895f12bc08e45798a8615e44cbcfd30b7917f62fe855c932b0e4c2c549938bb23ed24c8c059041a0c7c107498f89f6140421f48b5811a022412f80de8fff07c415181d48077) (ReplayFast.packedGroup 6 0x45401680270d5e21d438c866d038e06fc2d88aef0d060aa2020c1a10346033447180411312034418d83170192169449540d18346033444d81a111c6155c1a8804113121724089896505ee13dc2cc81a5107e03444c5849d057204940d3880b012e065c0ad80c90a3619fc3f187e50eea0d242018249130216cc495415b8aae0d442e481a71016068447181970b4a16bc495898104921464201835482b31c143184113868e15342a18f730b7901060d280cd107e03444c5849d057204940d1889b034e202c0d088e3032e0d1c2a68253081e01044b285430b7a17540ad811305de0bcc0ac815d1292245c4bc8025005a24247e5862882b7068447181a30636092c064411382de103c1298355066e056c0af86b7123618740bb811282df094c0b7404184a6127415c82f7008205be0c0817f02f60cdc35b891b053d010617b84f7081e094c24e82b906aa14ec0be8179010218740ab804081a3049406681a5107e068c44d81a7101606844718097032e0d1c2a6834f01a20ad415782b11212256c4a4857f0b1e2624064840f0a3605bc2de858312ca25f427b849b10b905be0d2883f0346226c0d088e3032e17843028603130e259427984971249049606681a111c6025c0d183470aae15341a886950d1e1a444e78989019225942e485ad132d0346066842f069e03440d2883f0346226c0d3880b0342238c04b8197068e15341a883371fea0f5c35b891b02de409c1dc897d066a2424016836f130e04942de89650afa13dc0a781e5131206a4207859301a6245c0348224866b0334217834f01a20cd2217c1a111c6068c18d83130192163c4ad434f8346033444d81a111c60d1c2a682ef05ee252430a8964866b069441f81a31136069c4058197066e05bc2c1897c82df246c35b849b0cc104962f0860112ca13dc33240d1834e202c1278253121215fc4c440cd812e069c0d0819703460cd4066812505d61fdc06885310a6e124c24d849d11f223b447e816f065e03241a7842f0692093c12988bb0b0223ea217c1a1056a160c45d434f8fca19f2197c5530a8a0d3419f861306172ce42aa416f8342068c185831111ae163c06440d18342033409281a70fee0bac19a8097069a065c0d1834702de22ec016824f056a0cbc06480d111f61a54207834f0616235c2c788fd085e25e406980e70da6234c7f383b90c6200fc2f08890885f0ad4127802d0342068c1a3835100d201ac0ab8857022e089437981a90d6200fa1a7c2b5049e00b419b86230d6e1912068c1a703421fdc0cb855706a217242d785a511e602ec4638403085e0c344e680d0865f0cd415a81a7034204943fb824f005a0bac0cb855706a21a3c188862306920cdc0ab87e50d6e034c299840f0cfe23ec2cc85c882df06840668125034e1fdc19a8097032e068c1a3854d0c86145c19782af05720ac446b88fd11a615fc47d840f0b1e03240b7861911f2144c33e87e30eea0d3c30ac6030b7905be2c7855302de19545ad458f8aa6151419f861516721ff228bc0cd024a068404b81a30a2e0c341858311118e235c06481c70b4a23ec33688ff0b62163c154c34d067e0aa22c7c6830b1e2d3a2d8c545067e16c2336c3470a9a172e12585bc8b6316842a885d90cad16962ab83510b62172228bc0cd024a190c0d381a10fee025c0cb81a3068e155c2a683510b4a092412988c711f617242c085990b6616c447688f3019228a420685170a8619fc1a786e68b4b03340928643034e06843fb82eb066a065c1eb83370b4a1adc33088ed0b96160c47e45cb819a04940d08335034e1fdc0cb864305d60f5c2d283370d6e1984476858111f60d243ec87bf068e15342e585bd0bc218c22e5c0cd05d6049404b81a103460d3c47f814f0cca179c2c985e111a6172c42b4661805e103432fc1170c8b055c069464383421a5434988fb0afe23f2311c02d049e2a4408b40cd83460334458854d068e150c2de85d50cb2092e2a2833f0b2e2ce2066c1a1034621ac187833505da033445782b9093a1a440d181a70fe2025c0d081970aae18cc3d987bf0fb60d24125824904a621e444188ad10e616c42cc867b0191033632d8335019a195404b81a3034e1fc40d0886b096e2804017802d114a160c43b44b7896e18461cb81a7034a013225bc01714ae05dc54d446f80a600b450040cd8cb6154c2a2834d067e03342a585550baa195a066c65b0342068c4358335012e184430a888f01fe195c54d40978a8a0cfc32080970a9615442b680cd0c22157216bc6730d3211ba066c0970a9a0d1c32085430342068c06682d7025604a4323887085af19042a2833f0aa2069c0d1851505ae12dc09387ed081e100c44e85af11290b5e16b83f88bc7069c0d087f304a6239228ac1a10346239c093889e897706840d18974896f069c0d087f3081e100c47285af11b90fe60d081a3034a207c093882685af12ec25b82d3832e0a8214fc61d02ae044a066c6410a8a0cfc04b854b0aa215341a385430342068c06682d905a60b5c1fc829f115e049447e429f866a069c0cb81a30d260ae424e86330f661eec3df873d0faa0d242f182a10c86049428c851502f61fc445488ab053e09242dd862310f9190e2cc81a703421fdc245824911f616c446345e38b32069c0d085e3024a1fdc245840311f616bc47945e38b32069c0d187f10916)) (q (ReplayFast.packedGroup 6 0x68c02080270256069c0d081290fd600b4436840f0d2a069440d8097068e153401f85bd10e213b403680c90caa0c445a7859110c6020424b849b10ce0d644304081832e4012036c54d068e16f42d8404b834606840d2881b09261274434832f10dd00fe01781a30082009c09581a7034204a43f5802d10da103c1298695034a206c04b81970bc200fc43884ed05da19943eb8775092e124c24e886710d221bc302832f10b603241588534807f15341a38fd30a8500be02080270256068c0d081290a8a0cfc285850f10d2032406681a30082009c094812b03421434432850f01920d1c2a685b5005e0bb4174887110b617f42de402f804e010409581290342068c28780c90a1a21942dd8859061a16640d2881b0a1621a4197886f0572069c3f5802d10da103c12981971f5900b60208027025204ac0d081a30aae0d442e4802d0a1e143406485af10c900b60208027025604a4036804b0342068c2ab83510b92044c43882ed09da1a440d387eb034a206c04b81970eea19cc3eb87250d2e19940168861005e0e02016c5e10342068c2ab83510b92044c43881a70fd6069440d834d068e15f42c0886f10aa179c016824f007e224442d406d834206940d1881b09361274430857d10dd012e01381a1008204ac09481a30aae0d442e4811310e20bb43488599034e1fac0d2881b012e065c2998403081a2194430808f0b6615f4064885910de0c4412482b91029009e0208097034e06840cb81a3068e155c2a6835107f2009c42f87f300da012c28a82b9010214cc2078403081a239446e88d90b92023c2d985790b32032446184bb0632092417b8814810301041fc804b0a2a127415c806d0342068c013885f09de069c3f98097032e155c1a880b10192143c3ba853b0fc6020437b81270b92166433f83310cc2049446c802d0b0222e2093c04107f2012c28a849d032e06840d1802710be13bc03680b10192143c3ba87ab0f7a0ae40d387f311ca18c42af862c816301041fc804b0a2a06840d1802710be13bc0cb80b10541049637b80810cbd03362d0861f0c361572058c0270342010428688dd011e142c4708545068e153419f80b10b42154430d85970b7a195a058c0270bc60684472804107f2012c28a849d0572068c42f84ef034e1fcc04b85990aca044c24584bb0f561e8c17b86b7204e05640a785e10bca179c2c8859311be233c46d812510ad023e2ab83510b5e1722025c06d0342009c02081a3019a012c047850b0a1e238419780c880db068401381a3068e153434786910192172c474404b8342009c0d1804107f2025c24b84930936237c47088d9065e0324036857d0bc60684472832f019a069c3f983470a9a0d4419f81a50b0622e401682b501a61b4c35b83b90f56078c0b981bd0b3216742cd88c311ba091c0588a2900962802036c1a1034e1fcc0d1885f00da0d6446d40cd8342069c3f9840f081a23942be88d8811f01040d081a3004e217c27781a70fe60fe40cb87750ce214ec3eb87251f5e1e5404086f7011e23942bf857d1172236412782b50cc1023e02081a10346009c42f84ef034e1fcc1fc80970aa60d341a3854d0b8e094c04785e10b7a155425d8567029e16442c988db10ae033446f8125119e0ac4330835911b104960d081a70fe60d341a3812500d2034c0168293036622e2092c34706a208940d983590b1103360d081a70fe6068c42f834706a203a42f98169119e01a411281a9036622e401682b503c9023e0d081a310be0d1c2a68a8f11d216f430088df01d21142013c3470a9a023c0138a290a85009e0d381a30082049c3f680cd113a103c12981a1011e032434780270a220fe404b8197097619542768b4f024a145415c849d06aa1dd433187bd0c6104960d381a30fda12dc500802f005a224c2c1887481a3246433f40cd8342068c04780c90d1e009c0d38041024e1fb428883f9012e155c1a881a50b921664089867f097619543ef87e30fca13b45a78fe7019a14542bf857d08de21d2066c1a703461fb40cb82b9093a18c43ba866308060d2444a82490b6621fa047c1a70346010409387ed012e06842ab8351011e22742e485a50b5e21fc05d809314ae1a0c529408f8346010409383f9012e154c2a2834d067e023c06685150b1e222c07f8a9b0d060c2a066c599034e068c09387ed081e094c34a851107f2065c24e80cd034613b408988a0811f010409381a3011e21fc01381a70fda14441fc8545068e153419f85a101a2145424e815b09da22842de85e1024a29f430f86210f6622644458843020a2a0a047c0270082144409383f90a8a068c1a3854d06a20cfc04785a101a2145424e815b09da22842de85e1024a29f430f8b470c421ecc44c80911116210c082818a82b701041fc81a70346049c3f6840f0a220b4a068c545067e16840d381a3024e1fb420782530d2a14441fc8197068e15342c7832f1116226407f82af151a124c31b85bd1526214425d408f834e068c09387ed081e1a5428883f9032e16642db85bb112a025409280d10a2a163c197888b113203fc249808e81a31274068412583460d1c2a684ed09d6228444b8115866616f2068c1a703461fb420782530d2a065c066c7750f5605ca013c1a70346010409387ed07f2025c0d08331063605f40bc83170626032443f888b0b4a163c44e8515081e) (ReplayFast.packedGroup 6 0x1c6449847eb897e0e92331c663041d1f960ec89048fc709cc0ec8ad487570ecc1d547df85b21e1a3ecc5ed11191f5e7ec89228f7f044408547a78bca03ea099c17702650eae25f87a707551e1e14e892e86070c0c14647038c7e1f043b7870288e31e1c23847bd897e15ea3ddc71f0f011ece09180e486230cfc2a6834705ce0c423d6c4cb02b11eae25e8afe861b09fc18647a3853a3a9a3c6c17706fb1e34102430b86f20c2c1be479589820b64338c1770ce208123c6c6e902191ae625886b88eeb0b9c01346f3800a1bca3a1ce370ba638d2396c5d30e591cf616c82708e5b18dc305430b83020f9c1858a668e4b09c4390c227059e1c6a312c1c310a609b21dbc22103750e3e31b862482df07f41c7816f076d182626183a2829f18dc0dd860b029e1822382c38b0b911bde1488afb05c2082a0b7c16f0b151bce0f6832503aa06e40db89f5067e155c1a6828d10e600fc15546f187ce05f2192c81703da06e419281b68ddf27f4110849c8dcf087c14381ba8da7196c139860c8d930a742fd46c58ae63f5235fc27f1ca51ae61d981588d6f0b3c13846b18d5e198234cc29d0e5519fe17c828c8cdb09fc13643418cda0d0233dc5ed126116b62d6827082bb0574027467589ba0eba2d4c6770b5119ce08282708ce31a34099466d800a062c12083f102821bc2332c3c90141198e10682cf0b85198614e85b48cbf0a7444643ad876219141d643178e321cd418b4341800a001c1f8818b0682090405f832116611606002800707da1602322c3a71352272c0bf4643842a1baa318c085029918b622484288c530f442bd462387a23da2310cd8b01c635ea30fc2e30421187623586d086e30f441b8461b8336067407b461981c6347a047c08f05b5185631f83d10e41184e3b789008c070b3c0c541918a5a0642300c6830cb10a061408ede8bfb0a0406845e78a2229ac52c45e58db61cb22f1c307041d172e0c5824107da1b122dac7190e6a16d22dbc44914b116d600383168b630a5428745af84ba089204ec769013916b609986a30e69169625284a912dd145e0038517076116861ec822906e1167626e83b08b370aec14445818b020ec22c9c533021a02640e24591893226143e0458f8546075a19ac75d0f020cd22c1c10f01f516060c58241028a02fa2bfc677037d15f613f80fa8af3001400383a7028602da29dc63f16161e042144539842614c20adc0d5000a056a29bc4bf05e5056e4b7815b009d145e002800701aa145c29180b68a2f001400385168a6b089c7bb453388d60daa298c241041914662358f6514b1145e06a8f77016e145619581908a2311ac1b4450f8476075a281c53d0a8e120a279c51f122513a632e8aec876f00141db449d8346069c043430386060c0424e834506060c0406f808689cf07c40e844bb83de0a4225bc65d0c9512be1968626893b023420e808689370c74148446f8a72022a228c3b1162a2682217c01903a910b64a288cd020220ca207c40311a203fc41a4403820a040c41243f9865606521dcc3b9192209ec66743d7852a074216fc05905bd0ef611d89d6877309f41408c84875712fc1d1436f942e042a1acc1f300a10d3e27c8501075d0d2613e8966866f016c1ee83bd07590cd61b5898508550cce11381c08663135c4b0898f07610b0602c81e305be0b040e3432f897e3dfa18cc6770c990c5e13881c5055b0b3c15643138792260a16fc22305bd0c462718026861b0b6426085ea8617272c1d842f788d61e2210ec21d04660832179c77d0851045634a8114824b067c09242ef80ae1e32169c05b16950b361c189c28573019c4cd4137882204da03bc00b00ed036e59480da856b2704487404b8ace012a01fc567007d0abe00e8b3e85530e4c57942a180c22ac214fc05b07550a4e4de89f684a71474216424b8ace1ffa124c05f135507ae02f884483c717647d941c78bb2267a0dfc23b13a506ce2b4880c832f006c1db4085860e02120c5c05f164106060308ab282ff15dc4f5417d8ad22a120bdc577127105e64d681ea82e7018c4b5416f859a12ba0b4c5071331057e0ea81d703d2079c524415d809a056e164811c82b3019c1d7414f8612140c2a1413788260d72093c4e90a7a139a08bc11708a21e54377412584a6103c09b4115881e1b243164113897e1f02068c8870db60002066c46b0df9032602d83ae816315d42ae40978cae19542ec8914811f1afc3ec40818ada113a036c3ed0761012e31b8584807f18dc2c3402f802a2972013c1a1034605340138aad114600bc01f855c80831d0c1b5403f8ace2ada017c5d3156d00b62da844e804f069c0d081a3012e0104013812b02521fac016886d04a6103c017803f0b32012c064831101a1012e01f8599005e068c02080270256069c0d081290fd600b4436840f0d2a065c1a3854d0096159424587ab0eea13b42758871022a219a01fc545067e01b401f85970b4100fe03685e1007e00bc0d18041004e04ac0d381a102521fac016886d081e094c34a81a51036025c0cb83470a9a032451483110a8621c427682ed0cca1f5c3ec856b0ad21dd41a48aef163e124c24d82b5055e01f2036c03f005e068c02080270256069c0d081290fd600b4436840f0d2a069440d80970aa60d341a3854d0b7a01b443880c909da0c44040849d0ace1554437403f805e))) (q (q (ReplayFast.packedGroup 6 0x20ec3c38aef1efe24660d081a3096212f40a580e315c1081e2a281a103461534013820702911ffe25e882a8db31b64353465b8cb61ffa2e1c0e30b85245e11d820c922b0dfc3ee48fd8ad23f4a451c5730ab920ee55d8a930b2e2a5a2e1c1a10346170a0f1c05f03c51b3613f88008b871364032814a8b5b15a47e985530a9a011c380846083c7078c00b8610841315a42a985450d4228d4380848483c728d40d381a103d6078c38c8735152e08241fac8af15d508260d381a103d608241678211044e0714575420984e22c0a0f1c1e3120a1aba0f1c9dd034216b40d381eb13ca15141a68557067e0a9c4f4829d041212c426b89f10b8627b436680bb07920fd47b4846303c627fa366c1a7034207ac4f28227048207144fc8f6f0e311ad62a281a70342155c05b88fd0169170e0d381a1003e02dc05a83c9044e1b340e2420993ba069c0d081eb13ca27a414e85ad004e0b3c138872f1eaa3d4410489ed003e170c05a4209834e06840e28227016a02ec00283c904121f322d6c9dd034e06840f589e5069a0cfc0d289f30d6a009c16782e5054e27a44f0829d04e21acc2d689f1030227b423583348b5b09c439a85e9097e1b442d6810110751ad60d381a103d627944ee84b10d6a137449089e913e22284120800513f2228c49e86608d6b12c44f981a7034207ac4f289dd0a8a1534270818113da1ad41678acd13d11ad64ee818113da11ac0d381a103d627942588211044e245435a81c4922b277414e89e892272a2401a4911834e068c7cf8ac30ac22c3a484c01513b12416005800f001a069c0d18a071f3e29822f6c5ed038123fe1ea87ea91fb09041fa48fb9472005451848c38342068c46148f3945a12f450f48f1801618fa3fcca4315b615140d381a10aae0d4419f8b13048e0ff411487f891db09ec39548e98bba3f2a473c5dd0ae21572472c1a10346018c0a548e393b2002c50348df9f62027a46ec2cf1001236e7ea83108d6f1f0435784b10e6a1adc01348d9946a0c4246bc4b1004d234e2b38fd291a30b3c01384b10f812006400826e8623151418848cf801a00444e848cd802218fa463caf514e209fc59548c380ba052a460c46b167922ee4f8811114e122e62a2855707ee068445287e712c603fc47848b183da15ac0e848af853a2c0a452c8af1612229458948af87a20f6459348ad86fe242a3fcc9290ff2025446048a9800a1a823a0c1a703420fc43a04829834220a446a48a5879e0f5452148a3834e06841e483d5016e2752450c5450342068c2a6814b02920b9426f489f94622bfc53c428b868e0d44145489d844e1b2244dc46b0f81226609180e3155e283437589f2912f07f402942458a8a069c0d08557003a02d405b824507e9225625882cf004d224e05a80bb003e0fd2448c0171221223e280846088b3120452884590a85223665e8cc1079e32ea282c05b001105960b285090a0a0d8208ec11d09520d7a445c2590419220e153881f055521962108864860f0c1c10541f5843607d40db46dd8d121b7243fc4430f0521f6282846090f329643a6851088b3116442f449b8576126a339c6730f811e9e224827f0f4e19b2354c4490d52221a186c44906190d0602f8341001110b6207842c846b08d40f781d0847f2c042144233847e08ca43bc57104c216fa43ac8711bee37b425e8dea90e33f7c26184c11cb121be73c8df109863972436c46b1ca9114653b83fc882b0d3c228425b882a16cc12d486989f60e9c272486380ce0832093c863024d178e03185e30291138e7fc84e290c7138c27d89e683cf079c4314867816a064405c41cf803a073a432c26701b9218e10d81b690c3175c00288510879217e2eb843e90bb022420b80a91169216e088800d01f521662eb845b0879114624f845089f313e424f851d06ad2146428835e90af2c5480683b090ab272c1df8121076121461b089cb087d2066163858a87170e2c40c8584908b1304338483584aa20d236ccfb70db1210e47a88530d311c9638c87350def1c940e2430b8ad20c2a0cfc05d0ded04560cf8114824b1a54092481780be205a0b7c56902dd00e6006803886b300641ac481f80be207a0cec5750339163e2ba858e8a1f15c4287421d80b2087233ac0650ce91676032859c852715a4493424985260074124404f81aa005c027483f83c2077c7ee483582a60cac123483384521b22413c4b102a50bc600e82f08fc711ac2c8471583761f8c0db42af847615c40e9417182e20abc01e881f063a1c52119c2330521207e2ba801d047209242c7881e8e4317b414e87870e42071220fc41f10e512ee16789a683e315ac157801d049206740f884ba82570a7423582050f8204ac3c3442f8ad63f4a0f9c56b03e610ba40bc56b102d1bbe02c86ee904b017c107481f855e08e40ce89b8903718dc0e3430b80c20f9c00f830a83f30a140fc47e59eaa3d441b387e50381205e1248239007a0abc10682e303e226ca121c2cf042104ae374812b02190676152824303ad06660cc819d020d205671b873f1791099620d8264901b12f41e7882a8c4b0a74312480b8b16099613285c88efb1df430e4313862610aa3ffc5d315390c962b583248ffb174c31b86068fef110c2e986d38e661aec369826e8fe7108c07246d38da6192a058c5d301611fc62b581f3055d16c62b885b08fdb) (ReplayFast.packedGroup 6 0x814345810308c604042be8429162e2c340718858830b024c0748a6d005e08143458103088615f42148b1708b62c320c1c09301d20404091892b0852024c074883b0202048c4958b1b005e29b42248b1703061a640588ada8307024c0748101024624ac58d8449162e174c22181030346069413980f304f618344118ac309ba06ec0b483608207024c0748101024600bc41d810315e2060c495863f0e561e0421480ef14d9060e04980e910762bc4081802f161218fc3578a6d0f021dbc39a866d03032c5c7e383610f9e110c2148b0c81d303a423180030d4104b623180ff8ad23e82074c46301d21a8408081a308c60684002814b0ad20e1c1bb83a706b903a608081a103461dc400288a10862052a04ac01f0d41024e08080930b86069c41d81a5025a1b8404a817f01fe060408880e8830300bc39b883a82ff00bc3e08af881ff0a5408080930b8604b40c080ff034a069c370809503463e74017883b0f820a7450f8b3d15c2030c2b9895d03b205fc088891282ff024c08085c301d104b604981010b8604b2049c10100c6068404981a3117a22540028209025b00bc3e08b0c820b00d40ec895c81cf00bc3e04095805e1f044f94093805e15142ab8093012a2c241fb8a430c7e1dbc3e583a5114a2c7c080802f1076018c1038af1059e19343c38677037e2b6a04ac06b0202038c04a8063040e0b3c01786af0e6a039c57a826f165e231c23e885881cf033c4da81a5034e1b84017883b074a0f2407389e90f0e27fc0bf89e481cf20ec08887390df6039c5208ad90fce11f445740e790760a741fa8a3d08fa1f9a04ac10100c6081c167802f107629c4534889f0d5e1e1c39a8a6504e200842d84093820201ac071883b034e06840d2805d01260254370801f1176184405b40cf805e1a9a04ac83b14da044415989ec8127040402e802f1076024c1228adb0e6e0a74578409380d6007c350810100ba069c0d0801f016e038c461847d04a60db41af406b8202048c2a98545069a069c0d081a3068e15341a8833f034a137c01382cf020a120c073882d10461fa40498091003e017405b80b50e820db4101855110823fb4417884d081a0d7c035831b0a36033c2218a1d145a229c27b8aec8127039c2a2854d09be03fc0d381a50fd20684416883b0a8a155c0c28183012a024c423883107f616642d985bb1096213434087e10faa122a07fc02f0f82292a073c1a5034e15142a9810509061b842a684df004e0b3c41d81a1034603a408880e713e627a443580ff15ed03a601787c114e5039e41d811101ce03a44ad41058a8a153426f8027059e20ec1a681a103460d1c19f81a5109223e445580ff12da0a9c082811101ce03a44a7895b135a0a22082ca7315ee29a2080c545068e153419f85ad093a04040d181a71f3a2adc1888b1b025a06840f581048b5b040455b81e30346069c2d68f9d020204b22d6c1010b5a25141d981e314a60c44080802f0c7e1dbc5978b1b07a20e822d6c101156e04040f1812d805e28ac5298a7f02ae04b2270c71b1686251a188c347067e0c4401385ad05cd0c462a2854d0622139427087f98bba085a1fac3f510750c462b483110a8a154c08084d7090a15742ea8387156a0e9c1bb4311862210c60238431042d1bee01080a48d7b11ac47b4611879200bc2bd4147865e051c29b412f879e13d208fc4bd0745040646c85db1f6a2364080811f0eea184435e81058346069c7ce802f10760d1c19f81e305ce009c412871b0962084c113812f020a2a843648aa2825f00bc41d8a150d922842082c34d067e0a9c017883b020a055c4d786c914d1041601786a70df61a2441d81a10346069409780790766279c1e48499020a207235ec02f10762bc43908ada8c231af430847758bb6228a35ec351067e091c2a283470aae0d8c1fe871b0d7a0ffa308c34d067e0a9c41d8af115321fe2080c34d067e047c153802f1076154c2a290030622078c7ea85d91f6a15cc2418101147a28dc5218a4b0256290208fc575023e236a0bfc47d02fd00be01788930032184224ec4e50ee9040645285450aae0fec41d81a5105222e40828100805f0d3419f82a7120a224c30880050346069c44b8f9d093a02442a28557034a1b841fb805911c620ec0d088d502ee00bc0a584b111f62af45618abf07a2188c14e8101820220e247dc0150ac229d246ac9050346069c44b8f9d093a02442a28557034a224c37083f711c620ec0d088fb002a299453688d514d1241647181a3034e225c7ce8ac9002a29c2017c8e3005e2a7a47dc83b03422af45618abf11ab0f4414e88d4893b238c24e88fb112e015412089491127238c482890913c5127644b81a3034e3e742a2854d12c6015424e81e31126080c013820709c9224e2a281a70342155c449496391f6238e44b81a3034e3e7a467c3d50741225e44b88cf0022004c53048cf912e283c00a8a06912f225c46788e2912f069c0d28397112d256e4f985eb13d1179e22185e6885b09fc21640f782221f0c34580f69293069c0d08017016904b641d82050d1a04b24a2c1a703463ea244ac1a10346018c45e88a0825b05dc0968895118924f625e8f7e9273130c7bf492d80c2296a495cb0d0b862a9a462c177118924a6539827f089e2cea48dc06312363df4492cb07074606840d184b1097a052c0718af89237)) (q (ReplayFast.packedGroup 6 0x116c013407b80361dcc0fe816f00f6032a1a8c3d10279009e013843c869b0d841af83b3127d0d1e00380050171009e01388508467009c119433f804e1052198c02710ad0c9601388608623009c24d42ef804e2152169c02708a10b360138324833f009c0cf42c1804e191215fc02707590ade0138330856b009c16042a1804e117a0afc02702bd0a4601382d28517009c5274289804e2bea129c027134509160138a3a8413009c4dc4207804e26ca101c027144107ce0138a0483d7009c50d41e3804e28220e5c0271445069e01382cc834b009c50541a3804e0ad20d0c027142500ee013803a830b009c3aa4183804e15620c0c027098d05fe01381ca8243009c09040ab804e02aa081c02706ad0406013829081cf009c07480a501fe000c07340e987060eec1ae40e789f20ec2067c1f306b20afc440406d80c201b2049c0831651021e1e8890a80d7037415b888a805f3ac42af8eb8804f155c0d181a1034e15142a9802f0202033c02b80890766009c07182ef096218fc3b783a3019e040402b81a7034602241d98f9d010e068401388bd005e038c31f876f02061abc39a8149059e08845388aab1591009e08081a3034e033c7ce805701120ecc017863f0ede01ac08182e5004e12c41d18af480d7039c0d181a7019e040402b8087044220ec0748093053a01ac532827b1579024e01786af0e6a039c41d86b704e211ac16788d7012501ae08081a3034e033c7ce8057010e02241d981a1052a09a40358093122212c44878203029903a608081a3034e033c02b8087005e1abc39a80e7069a088458c883b03420694395826f08062342073c1a3034e033c0808057010e088455440cf8202039c032854d019e155c1e3406b86c615142ab81010846228400286b507ee154c241883b08d600bc31f876f0d5e1cd40d081a3034a03a4172806b02060bdc35b826f104203cc53884bd1501040e081810081d300bc41d81a70342009c47086f9096219cc52040e78a9a033c2ab83c7107603a401786af0e6a1c6406783b30202069c0d081a30b8606041678027029212c42bc817f01ce251c109828b113218944d68ae0830304042e1883b005e06040c18ae10f0e2be20c1c0e9107611ac01780e7096217fc1ff41818202170c074818101622cf408085c3107623040178590830304042e1802f107618fc3ae85530a9a2ae423580e709620ffc1e484610f2e0d92074c0cf0aae153407483c68207249457a40e9820206840d180930962052c0718103019e0ecc091802f034e06940c0892b16661b8415089f301d2292c06186350dd6190c34382131596250401a4181820206840d180930962052c002802f0d5e18fc39a878107fe0604454846306da1d7a0c0c1a10346040404984b1029a0b3c017883b0a8a069c2ab8af104e21e1c14a8adb0a1e07ac1fe410589623dfa081c101005e20ec0d381a10346018c50a81030b86038c0c18a1c820700bc41d8a1f0302040c50e8a1f020206840d184b1097a05341728a2c8207040450a802f0342068c0818093143212c4357814d0e6a0b3c1378a07145609fc2b9844f144d040e0808a1f1076018c01787e2819f040409180cf0206024c082818501ce28320c2c101019e2854031802f1076069c0d081a3143a061445081838292060c1678a0303d61e1c5084185819e2874081809306c6040403180050d6a061450141058206024c067810100c606840d1814b01c6039c50f4103819e040403181a1034612c40a6814b02b20b9407188f31439033e08180cf012612c43e88104819f069c0d0810303d6078c067802f107615142a68363020a12c426f817f01ce1c8457041058202018c4618159000a1ad2073c83b08d6039a081c0cf005e20ec0818a4b030204040d081a3096205340ac82e5148e12f452b41038202033c017883b034e06840d181a502061abc31a87350d0e061404984b1029a0b3c1728207097a2c1c5408b1f0dc22d6c3c38271140215cc5778295018604440824207820206840d180930962053417282cf00c6033c017883b15f229cc5a0826f0f0e2cf413f891901622cea0c2c02f0c7e1d741e88ae482070404017883b02060b9433a8027164612c40c0c89b0125040e080802f107606840d18103012612c40a68159059e2bd4357873504de1e1c4638add01622cba081c02f10761abc31f87350f02040c258815916460d84235872882070d8c2a285570206279c1e483fd030205fe41d8af908d605fa0c0c02f093220ec460846b0ada24a4017883b04de1cac34c82cf052a269c570410390762c8c235806a819f0404031802f0342068c2e180e311ca052425882cf0d5e18fc06787350ede040c0c0818304de1f3c46341838202038c47284b1012600bc314418181262bd41e883a4819f069c0d081eb1076040407181a300c6052416785c3005e033c57a878715b9033e08080e311ca12c403180cf136a06840d188bd034e07ac0a482cf005e246c1da83a50202239425880930342069c1e483cf017609045a241038202038c47284b10b8600bc523863f0ede0e8c1da8a4c81d30404071883b14e604444f94093812603a4578802f0c7e024c074878114da060c584876f08c606140818207161a11240c0420794da040441d834d03420d1c19f81a501c610f442c85db162e0a34155842c8207024c0748a6d005e) (ReplayFast.packedGroup 6 0x11d22a9c99d078210cc0ac44759cd6349c6c9874b053a30e4336899d08b639ea087c379000a001c2b3856b1caa38dc6c98d271c8e11ac14e83350d563e0408587bf0386043c5dc81d90aa511564668c2887eb115423a843882330fd408540bd817a0462445c29d1c6d14ee006853a85930fa408140bd859202f243bc0151a79217625f84c11da920b61e08674905300441024817889217aa405c3b500220cba11fc23f01f91a06002800701aa20a419080b48b0b1f0c345885a82bf0a8c0af455194661542132c58b04ca1612333c80b0b090d0e1a58343044a17b6240820e898b1314081447788ee0dda27dc4fb027613922dec3c70a021e0a047c647011e199a247c10b1f36071202ac05504220b7c144436d924e0e241b64425891e109227ec4fd0b7902b626d80ac82f712ac0bd409d80160272191c21f06450d0600f83408a37000c42e417180be05c215ac21d0569144e07186808637146c18d438f8ba60e3a1f8c5dd0bd90c5618a8512845f08bc43b42358ad608d215ec01d102d00ce2b88032840f0af4103424987e220b20c9c249032520fe0ee883e8bfb00442fe478f8c6e174c30383050e591bce31585270c4d0de600282598ad20de2025c35d0ace14b402586370a82202a015cf5500560da20e9c005000e090405f40298f0200a431f41098ac23232019c005000e143c11d891703a61f1c103821080573d447f0810b0066070a014c7791fc211ac7aa878f11161444014810902ea0dac1ec8f4f1ea200aa05bc55f1cbd00ae015837f0792002c007800d004a02dc6448a7b17f102de1ae8005000e02fc05b822704b210740e080e114f634bc68e856b0de51e3e007800d000a001c44988970f1e349c28783bd0545225e4498895800a0b32449c77908d60034449800b1806003c3778d16912700347a88fe11eaa0014003836906d600ac01483c903860704084829d044e05d404c80bf1909222e007800d0ef21e043598f51000a350c69182cd0c4a34d2434c3b51279137e12c8991048d0e9e27d851f074e137c071886890d70f641e88f1690af09fc42b486788220ff423b810290c315845c443998732040a021c6bf1d8a010c71d485f983a0a7462a442589d6109242bc27b1ce921561a2900890a33b1c2358eda909b0764263484b9b463a4c2358ea68d7f1afc13d827d1aa11afe35f8d1a90933b5c2b08e3e908f15846d647cd8ac63c82337c5611e35182e2b08eae830306043e6447188e219ba264c6eb19250f6e28f84c907b6040a268c60b09a2040a0f5c1cb07760efc10181eb07fd210625f8afe85470a9415181009077135c1d446bb800a1aec1bd47d789821f5c36b483985061e0c1cb87730e7e07f404188319112014a417c24100be083404980b8905b007c4594829802e015406a886681ef003407b4823804215dc0e948218ad20e1c2c284a7008d19ae33583c68cab083c32a85070de9193e036864f03150de61c3837888431ff43968361060a108228ac0b70a2a02e23f4c00706ad02b603182e5124200240a980ad0fd1207610a83b500ed1fa619589b68cfb36446c2827f19f911462a28d00836b11440da45c99a3e359413e8d3e8843141c2a1431b863619f2133c42104ce15942e447e78942106423d87fd0a0e040a3f1c5410a9e120a3cbc3bb02051dc61ec85188ebf116c42f42b780c20ada305c441087e13fe23c83a588ae040a078c2d909860e943b5876f0d1a1ccc098826f01e218fa044c08909fe022a24bc55b0c15045e24b81168a5b0d7c025841b05410de61bd836d86da0de2059c52d01660fe23aac41b0309156602d85588e9b140408147418886011a394c4b10c451c1e5d9855f176d067600e819c8e0b3e5c3b686e2813b030c04e86348df701844b8431185f20c42191c21b02020c8c19682108df312ac2aa46e18ad2162c382858684af095c1a5833d04111aee29281848d6f0a4c3c184f102fa127c2808525026e040a35ac05b056d0e3e2b3838e8bcb0ba40c443ab88860eaa068c01101a116fe13685e510b5033e1cb80cf0f0515b62b685be8d0f06ec0db827303b2216c3a68038887b176c21f843d098a11d4081468189b20f041dd83bf00ca114c08182fd0ce714b436042fd82a6052c17e8508823b0474028464595d2025a308c2c304660832300c067056d0c9e0a5832702a117fe172818a8be70f242ce447d9b9211f46da45ed89ae10fa2f1c29f07820f2457245c38016081210cc21906c1144e289867c8b7f1a0c2df417b8a9e128c0bd83fc89030b9c18f820c85ff120418482fe8b77158471045b38ac63b12103c31d040d16c617d82e3020116b61c9835e884b109428582d681271074049459185f20c7c080457d8e663e2c35d826f085217cc325457988a6040a04bc59d1242137417280968ab30f040d044ad88a612b41af432588b60c922abc3d90452237a209c4130205154e1cb80508a9b0a745e44545853a343a27cce4709ef158477044f385b22002263c27b15a912762b08dd48937077400785ec891713241d7445f9aba09ec768428188be09ec140445f9a8209f46b54451868a0d2c1464431858a0462204c51f081110b60bb8fb8882b00440ab88c488070a740e28f9b02190fde16e85e287eb1cbc3bc8706875b1764300436d8a4a0d74208818486cb003c31f4359887a13cc22043578bae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c0188e7700021b6c7b98e7b1a4e055c13f844901f900c63538fb70c7e1e841ec867b0452242c04f8031049e079438e87db062a16aa4ccc983124a0ea44cd8998933f000c12c499b92921adc4c549998e42265e1d48991946a364a4c7c2171309263661a80111a45262e3498b61001a30024c4c00b1871261e8008e76930b28d472a4983875228d4723497b821e15724a4cc2d0022346a449c1230151137e04184de90ab2fa42cb8bea8e9b326c2cb8c9c8c9f33442d08ee687530ea409180a90752016c091864e8153016c1e08943026e032444980a90111193e1e08943026e032424583dd0c9e037e45a885501bd193e1e080c909a6016c24589488a2f145c7ae445187be0ffa1d4c3a90e99102e2b2864e87530ea422880610026102c4bd8981946a25f62b08f2a92f70ea40098a350bfa04ac24e45fd946a13da205c40b0bf925e62b08f3c92eb31542cb8c5292e335c42cb8d7288a30ea4228874c92df0054608474d946a1d32228c45112db28d44b5c56119e111460098a3500ce18fc102875d0d1611442fe89690ac63cd47b98f311ace1fb413d8beb10fe221a4b4ca351db517f626b85dd12c20e943cc44518026081434586af0e6a28d403385fd02561c94228827b04de221c167844304221e0c113849b173d259e2b08f408bfb28d46a389671dce3dcc77584490bf9259e00985a11b6125962b08cca92c715846a0474d8ac231ca328c5dd074b0eec28084d7074a001c3a645278ac235821d2c4d70ebe276c1d285270ca124463648eda89bf137c10643a992c624a448883a892c7256c494495d801e15845b5495b8a9e0f9445443a987b60ea24a4c39914f524a649489459fa625062b185611df924ae009892a927f159c2b28f04927b0e641ae492b8ac2316a494c567124f158477f479784aa091c19c8796924b29ec1e089430156032248dccc70fda2f3248cc5611d81244e2b08cd692230f8c26983fe921f158467349098ac23be228ac51511550bbe1af82ef0871104e2b18f02871b0e3420947ed83ba1d943f649058ac23b5a327c64f0ab914c602f85309207004c2bd48fb80b2255a340c68104211e963d281c489770a5425d437d8ba618dc1be406f80de100455248f98042096235ec0150d7923de2358350899f1264267857a91af0a8430344e586be11740ad4319859e0c621fac5db0a8e14fc27283f49047235c41185970b75208e46b8597104523ce00f825891cb15846bf48e3803e0292470c5611a29108622d842091bf09ec13646138c7e184a46ac29511a9235e3dc8df4917b0ecc141485b8f0622f414148218ac62e92165cae716a6208416548239be6157c6f7436d80360db23dcc5611c451dde7e985bb8ac616ea257c5611c31060e41d818288ff118c3dc438b8eee1b6c42d437d8aea092e31586f3030b1f8c1be818483df18dc2e9857500421e14411838b049611fc0f784af05421e3a411c021014a208c12d8ae6895f15d41518101095e243a432c283072e159c43d85888367235c2cb8e1680fb11ac14e807c814711ac14e880e80f707f40be807b0366032c0518864865318dc194838e91131cfc3c1888903fa0a0c1cb88390276156c20e80528a4322ac3ee87cf071e14840bf48db864a0b3246cc5db1f95235e70a855f1c2523567aa8f5106d22b1c0e143298c560ca440982a687330e541cc44a588b61f3c1af83b306fe25a2026c4a9094a01323a6c5dd078e116c22983310ca11046208874c91a32a1c0a948cd8a8a351a463c29d165a070a462c56117a90cfe2ed843f067e3e9a461c57d1f49230602388bd8766110c1d188bb9f7e403a45cc785014a118c1e4813c8cdb2c9433648b7868a091a21ec5db087a133421f43dd80b60222164c3dd05911d2e16c826e87bf0f7c3a5489391263d5a268c9e7015605621acc45709fe0604268835906ed22be1c2835a8af310cc1af455b8a0215e224bc55b092e22bc303430588a613120b4c1690a860c140dd48b39aaa344c16c8d3a915f0c142a148ab88b6175c21c45bf853a16fa454ca2f0fd119fe00d8008858706ec161867e914f0f0403280e305f90e9624f83a48413082410689d7067a08921c1c47908e60f6c453838306b9229e23c847307b613fc1b04077842601da452cdc717c204446ae48a38206115c1e2488f8d3e1efa2a4c5490a9e118441dc38306bd1fa62b483870ccd104e1ed84571076104c1ae47979686084228ac7e90f9e0bbc3ee40e18a2a0384481833d116d0f6e1df87968753279c1ed8158871b147429283a886f715a458e838d06f5188e23586228eaf10ac50b87be8d270044009800b16f9131626684c4871b0e3408143e5870e0d7c1f280e68aaf030c2ab46918d2a1a4434989c48b930d7c447835c8b231d5c3bd8878847b178413f85c8807708c411e803b0b222092394c8590ebe118c394442d845210b432f48a182ee227e235810c913312c47c6489784460164107481181062042184c309168517ee02e80be8907250c1ef889286fb1284241414580ce01b449683ed031609040a2820d012602ea04cc37d0c7e1d741b580990bf511d61ec890a821f043c23a85671c8d224e003899d14f6250c1a784a50e970fac081447588ea159c2b58e3688eb159c23a80071cd6349c6c9829d038a089c10882cf0aa630e4008878688eb1c6438b87330ace) (ReplayFast.packedGroup 6 0x2dc4154839706ba137c0ae426b8ac235a2121c8d50785076e1b18a45190a34046a18b81072e0d7411483b312661b2c48040d3819605f40c081c71eb2076c069823f052633d211fc3cf0c26100448540d38d5e1cd4003864101a6102c1b8829d0692089c4b8827b048609aa0edcf590d6a325c149864e819705f40c081c71eb2032c00a81db047e0bd446a8379190d0bd600282591a9d08fe00282591a05076e00282591a75032e06585dd042e0e92065cf590bba190435787350196034c0ed8349112625c20edc2171b75034e3538fb70c7e1dbc357879f04520f543f6867b119e028404f85a70b56076c18d84070fc2241c3ea80d30dbe0bd2065cf5901960de476140cb8d4e3edc11483d50fda19ec499809f03b22e540658da682fb06040e38f59006205f411f8015191234146ad882d1a7908fe0188181038e05f43848f59047e1f34149c5670e0108fe6d485a11d9d05f611f817d002a0de46a4423f8ff233520becf590d5e1a9c38c8fb702fa08fc3fc8ef2847f1fb432f8db5173211f4149417d9d7a08fc6d4817d1d9d10fe1e787ea882728d479843c3946a343a1acca351df505f60be8177045219920c0c43f0302003c2098359099e071a0c0c41306b2071c018881b002600545b88c8917f20a0c1548f5907660f0c647847f0301206e1ac8413038e10fc267c8050ac21abc39a8c99199633b41a48f7319dd10fe01883590e11104e0e3803106b2060c48943a5946a336a1acc3a506b2003c00a843f038e00c45c285630e522e2a1d2c031038e10fc1ac8015001e060c5c14359887e071c0188359099e3d642ee900111fd08fe11f8bce86b310fc0e3803106b2206c0c18f590c7e1dbc2ee841308c60e945cb87ed1b75206e0c1881a91ff2f8c3f68f1e90372f4c3f685631de63dcc77a4359838e00c440d81838ad217743ba83870306116c22982cb06b2106c3e8481b838e10fc7ac891b1d85104e22088590962272420945b388c6216221fc81b002a16cc21f81c70bba23fc46a8f4b200235ca47fd0011a1d23561ea842c903716cc21f881b038d224e13d86989037133c51a82050e66177440d8893074a0d242318293127e3f4c78448939e96376a40dc6351ea2197c10b8dbe8b6710fc0e380310bba16cc00980151812016433f8d491e96206a2d9c5b3146a1f3610287331b9216841a48f1f1ee63c822d9c5dd0b66085c6da45b38c6a3d4432f83a508c60a4c7ac8ef2887f071c018843f0bba16cc00a90011a8d16ce2678d3d002a36a42d08f591d9d133e1e884ce887f071c35b878308b616ca0e3c43f121e10fc0e3800f0f9a28d45bc47cd887e071c018801507563222368c55f199510fe0e3800f087e1b4438ec56117c91b463e6843f038e005401886d11aae0f44683842d0e3a358a43bc7050e311f360e3843f002a34fa38ec9931acd1b4600a86b71a9510fe0e386d1087e12fc38e86230816264c7b98ddf0abe375221fc031038e1f34007843e8f9b071c36880310f9a21dc7a587831ee617642218f211b9209f40514877802a00c440d482d87b210b240dcd5b07b210b468247cd806221dc0e346d18da21f34368881b038d187e119861f0201206e00788c507570a0c1d587828fcb157c76047db8d0617641d684fd0ca51f363e883ab008d1b4636881c7001e00c47a585d91dee1adc5f146d1838e003c00a80310da21c7451a8d4f0d6e2fc238ec8ff0ece3d440d689308da3003c2b083539de21adc5ee41c7838e243c38e8031038e0d4c35ac63f0c5f1d743b786e28b8f159c54541c78e3a071c01887090c7e1dbc3c0896b0fd60f3c2b185610da233bc67684631035071e018871d0e82071c51a87cc8b53158476641c78c6a17542e385670c6e16a435a8683038e189c23188d48b8f1f6c7b98f1e8b53159c357879f0c6a0f6411487d909321f9414a84630b8e16a431747db8b4237223a0c4bf0c511c763a0871c8f7315842b18f288197030406547978ac2158c677474180621d041c687968f3b264c7a047978ad200c47e9878d8ac2158c78c4741828e28d477b471d921215a42b08fd51e551c262b08cde8d6b158478b443f8ac22f721c6c7410a6d08fe3f68ece80c309ec11f403180620e3435a870100c2043a090c5dd09ae001c4b0812107610e9614e878c871b018401885dd09ae25ec220843f093e0e941c646ab87b21262257ce690753157c73242ef802e0512018c0610062025e51a8e6a80c301844168096815f0bf4057902480c31aac03082ef075200c425742ef89ae17744b083b1162a0fac2ad82ee8d57249404bc097075200c425786518bba135c1ff8159024319441df835f024210e2018c55900611a5e0558a7a87030e0434b87088063025c018459388d604ae14e83350e4a1aac7c08f970b2500c6018812b146a37d2205ca351bb50dce2b08db886130a7423583728257025c0188a350f71025e33a83bf09ba24840b98ae90612025a018c031112604ac21180310752102c4c5412b93061c740958996881722441418783072e102c08783bb077e199c7e98461894e118238ec03107521c741d4830b1ca91c762ec898e8063249401843158f3a32c2127cbb9001a349a018ca3500620ea461c80111a4d00c6492898313320ea40188a35196d00c651a803083cb08443cb820e80630ea4357863f0c8230e40338725066a)) (q (ReplayFast.packedGroup 6 0x2e321fdc00b001a30421f7cb91001a33f21f0cba9001a345a1d2c00f002a2e3a1bdc015001e2e321bbcd250abe34821b7cd6d0abe35d2156ce47106639da076c7d30ad21dd4076416f8f0e0ab436440ed82de0e1c07683a505961f441bb841b04f109ae2a3853f08e60dea115c9d7045505be165804702de17341b7416f85961734135407b82de006c03d80088707106c2de408f89da023a0a7c5d3029d03b61c180ec878713441ae43a58a9e22a21c6c52510cd0b2e2b482ca87030eec1b0436f88a613fa0b4c50702d10d6626c88a682f714fc0bd43538a3a102218dc569127d0bd61df8360809f06a402740ed8eea15a407682cb08f20bd2076c32501d90bd61c387550fa109e62b482cb0fd21ec41a5855484d703fc3e883ef0ab6011a12dc5611d6107fe403860881db1a84052845b08f220ec1fd40eb81da203c21380eb06dd07061f0877e82b700345d54119800a056a06ac7591eaa1ba408c40d384f20622056c0e3015902562218582810f017c1084035822200d202ac2e51045013e04380950636015417a8013002a003c06981ff01aa038c172804e81ab0a7406a8a35000e03947ac826b03821c640e2822718221a045c641c19f2e1db40e041ff802a096a06ac00506f207fc5c140d380aa025406980d50cc23e5c184c5e910f1034e02a82f50636025406a829d0612208c490822701a60712184c00f146a0de41d58bd881ab0bd400780150026025406a808685eb025451a805506360bd4184835906a6208c0718dce86b30254358805486a728d42b180010db6343c13d861b06a60d647ac840a86b33cd47b9841286a718fc3d0875d079e184c7a7857b1216101428584b509220b5c34a868f0b450c2604a837912510bd604a8a3500aa0c6c0438353028e208c17289210316089c1ac827b06120bd46ed43099242089c51a83cf061212721acca350a8a16d42b18f9712e20f0c1e7853286a7015404a831b06f20d4c13d814710462484113856105ea36e21a9c09506f2060217ac29d0f4903560028bff16f603543c183970b4a0572116c69b045907fe1ac8c0682b716940ad405583fe0c6c04a808700aa0aa41a98f590c7e1d743b781c105e9015602a8904809f302c5c38397009d0d4e0098015001e30141a98b8086b303543c18397009a056a1a9c39702b507061e7890108020d9a02aca35038201520ffc095146a0de476341c1946a0c6c7b988470382351c35e8ee6838323f451a8ec6812b28d404a8173124217f40ff8213044e0d4c00a827b0ac207045f743538ac235b20e0c1dd03821c440d841ff812a021c02ec05d1eb500fe2e3841f007d01562b18eea809f01540ff804e869300544798b82865b11ac3cd4223853a18d434c8f51035b06ac0e14183844e05d42fd4095810e02540c18015001e017c0d682b300120c942b18b8a835b017c0078f5b0e39060e01881ad030624a451a8f59063620144bc41ad812a2602065c5631ae1025641180870196025400781ad097e088c1d58a35173e11ac5668f6b059e062c5f8422391e6003c1d58222835b02540188087001e004c00a81ac812b208c18d832d012a18fc3b78561087e0d244c985631e810d2651a85631e8d0256043811308c602542b18333946a3c22196cf7310460c6c196863f0ede158421f88d31e790cb647e8928863700c418d42f58ac23b72121c46b0ec506b66048f5d1709032e04380cb002600540078c051eba2e02065c823019606b451a877d1b6106b651a838d1d8d061e1cb804a819700c451a8ed2814315a41c386fe810f25b401880cb104602840718087002a149c00a8963000a09640c3818107a206b41e14187802a28d46af40878062032c41180a1010e090c0718968810f00c406588230142021c1bc81868527004c00a8c0a848718fc3b7875d000a096407183590dc6370c44e8920810f00c40658823010e090c149418781c628d47698ec712ee21446d840a18142061c00a8108830f028401880cb1046061c17a8015015a28d46b342f5801e005418d83d105ea28d42b08bee85eb1e0c221851904b7158468441ad88d606b446341878142003c00a8187044615a47ea8b8c844728d45ec41878d6e060651a8d52814325b401880cb1046060417a8087014225dc23188cb146a248411389111b9d028601880cb104606f451a82231e25021e04c831b07a2021c35789770c6a1c6423284670ed2096c24d81c50142027c14d8187081a0e0218dca350cdd0bd617a82438196208c357871906361adc2b4856304863f547e98bf2863718fc3b786af0e32158c1218a3517b23c241418fd30766233c49f42f58196208c01882938d5e1c642b0824306a5096e113892084ab05d441340ad815a232a04cc29d0131090e0ee83331241088e26d8f5903b506064b280310196208c0c0800f002a34f45c08063124219fc1138d3b0e0a28d438c88cd038907962b08242830306042b08f73048506060c080310196208c0de806305ca24840b981e503b6095411184b1048e0cec196825b148a15ea12dc5690cfe23f427e82010ca6176437086f90ea6162412d83768487158c76f41db80c60b94490883502e5071e2b085631e75060601885a8813311ac04c417d8ac23532069c7170e6606bc13640cb830200140038031037a071c7ac817d0196034c0098015001e076c135824317f2) (ReplayFast.packedGroup 6 0x399c72180db1cba363c235812b19660d4473c8e7714be38cc14e809901d6348a095cd8f08d6390c048805f1eb62ed41788e33053a00ac397877904e209b430e89df08560ba46f88e790972062449082270805036e0208e671c86019c06d8cb31b1e11ac118812b1c6508c673b80b10a89036e03380411cce3d6c6c782311c6639dc01880da8463207c73b4041808206420f8ce631ce61b7c61d41919c8e165c32940978ed61fdc3d4404183e201040c880970322001c4c8859108d61d144da859f076608c41e7843f073e208c25882e51242089c2d5867704cb19542ea8658814f0f3c25f843f0ece1dac7aa8f8b0852110c053835e846328d473041918f66064472c8e6b1046186473283cf0abe16947348bb100960034456419183221a3c0c887391cb6157c0e0c5971cbd06466c687631b2501060f88191146a06441188339038206444bd85d3060e01020e0c1910462064440f8007067211ac06d83351f021acc0e082651c610706003846b066a3e042af897b0e860a740e081c303b2219219cc7650323364c0c88e6b07860f04003846b066a1acc19c888b048e09c416784e08673033c36c41919b26001c24181911cd6222c3934331863e0bfe5a182e7844a1c6c19e82e6832300140038239007a0ae405a834702820c840c841f183e20ce438e82ff0686396465783311c5e21dc32f434383e20bfc19c871d00ce32bc1ec8331048e38bc14e8229038225fc33482cf06fe1c6c53d8b42866302c425742ff83e20ce438e82ff0ea614cc3ae8f810d1e32b4204868f01621af217fca350eda010628c84430b2e1e0c0338307105612c418a8159077e0ffc1c682ff0a3211ac492820106620d0c2af80410bde39cc32489be868730dc5db800b0cc50c1e1ec831483e30ce40f8871c84cb0a7437b41f1946a07c4118c3a90b2e39a20f8c05f1eb6036c132882b10e221d429987590e6620ac258846b012207c4118880d097238e414e89a504e217941364231975e08c47164265879e017c7ad8baf04620bc4716423188d60a74015872f0ef209b452c82730bea110c3968e5e83e3017c11c81f105ba0c1c0a840db81b60f241f5882b096205641ed82018726099206dc81f00be250c4f383ff077612c406d8aa506fe0d141a181270a4602ec11889350402159c2c4434593ce1bfc132c5670c76099219cc7650e39091e0338339068a091c4eb464f8eea193c2af8bb319621dc46194041866a010435985f504dd1dd665a8e35186e2edc3b8c2290d291db61ec8cb10abe165c65a46398ba618e446b47659b1a1d8e2af85971b211d8634a8c1e8eab02c418a471d9b261c74735868f1cc11d4e1e783d919591ce673f880d1cc11c766c9871d1cd6222c033872788d60cd47c086b304e20b3c38d8227038a38da38ece6b00ce255c0b886d9996e1dc4221899d0db2198a0b8c56b02e11c46113821310c51c263d4870588860d3237fc9e707fe13541ed46f986ae1512311c4bf0c4501be23584bd00dd1b860068d228d370f3c34d46d993122ee2365c00d06591af67e28e5e8d631eec2db46a1801a08fa34dc0110801007600e90108d2b002c36c46938756208a332c66517751a3e23587608d0312f4461467b876a00443934401921610043934665801a34a22c1c2d90b05198e1ec85b88ca739142af8e408c9f157c718461b853a144423580d48bfb038c26c875e8bf7157c73745cd8b9a39c22f3c7f51b1917362af8e7a8b6b29ec4ce837f0bcd16962b383970506061c132863b0b91168e6938df51f1a30e22d0c0110f35160e2608f8c887b116c1c0843c8a8b39bc2af8e748a5f1d6c718451d897a1c0a27ec4fd047a1474292c00f09a1147635b8b8d002a09ec34c8b9e8a17403c25e84ff88861fea27ec6b711f22f2400784df847a134602384430fa20ecc31f87890ede118c1d083c901fd0d262f489de847b13441a480ed03fe39ac6c5829d0b2e39a411e872a89a303b40ff86b7083b13445d8434981da07fc47c8e2e83ff0d2427e80ed09be003c0ee87650ac618fc38787350ede07fc04088f51b9907fe27e804f01da3ce40ff8d67104609ec1378063137606c21a4c4fd01da10741a481dd09fe165c2b18dcd053a131c6b244ff81da25f21a4c6b701da0d8c5ba8349170e09ec34c8b9a883b03b427e86b7083a158c3f68f2f0b2e3cc227ec0ed09be003c47c82050dd213f41e4856301fe3a942318d9b0b2e1e8c3df8d3089fb137c007863f0ede201c1d044ed8ac23a8226fc6b70839136e39a8ade84ab027412a857a89a3003468f441d81da1c720aec2dd04150136026815c88370e2400d845d02ba107420d44818a9e10740ae40878512021a206c91f10a61caa13ec2d90fad03b63ba80ec84d7369439c8d3883830a7433140ed81da0d043e980ed003e09ac2b481c084f309f413d840c8383070413c80a48383007c0e0431f80ce218c4a3831f116e1202267c00b108504b61e4812c896b157c76644918df2161a23fc01508fb09ec27944099c7a38b432f8e5c880f1024203447982ee130c297415b82b62e040078d1882b700540ad44739806002c5bf441b81ba0d2c1318881032d104e4c5869312b9103613f8e3484fb345c13e8d368817102c5b9801516e1102e007800d19051026006801116bd101e5bd800b17fd10165e5800b18910fee1fd8b6f0022))) (q (q (ReplayFast.packedGroup 6 0x38ec06e80451c5602ac07681cf195603be11486c91b0d02ae0e7803d01da38ec06e80451c56395c0558de905b203bc72584c30c7e08143e587330c9608b43a540ef839e00f40768e3b008a38ac05580db839e03b402f8e4f0abe394c22d85d70312267407780da815703b40e78bad01ba02aa095c7911c9d02ae07181cf01da346c6c38699053a044435f85b30e6d025e03180ed0255011601e80ed039e2eb40b88cab01ba395c71d80451bd20b6410287330e961afc22d85d70da612c426181ef1c95011601e80ed039e2eb40b88cab01ba395c71d80e300c6025c725804515fe0f5435784b10e6a1d7c147804304de0b3c323825502a22534616816d02d6125204bc0ed09b207ba01ec0970d6e00f405581311c7e3464724815b032e32a46f38e3d098218fc3c086d70886267461584151b0904c60558097007a04c4411812702ae208c0e788f9034a068c0f0817a834b32b42058146834721040548d1c82af199465c88411cc504c60558097007a04c468f8e6d176232bc6f6800d05b20814353868d0d12055c1488c3082af00340ab80c312461ae403a40a985b2130431f86af040a1e0439a868d01521b5a098c03d012e02ac09881a305b20a4420981a51906211467e41a5861a0b642608583186e165c2d141a3807a025c0558ba1193e068c18f8de5042608a40d289e707921a541488c1e834b0ecc1e086eb183d068e03381a3057e0a4411383c90ec104c63328cb907360cfc1604127847a3962079c01f07ce1bec1a98126815723cc04b40a981e604c204bc03d039e346c71d8e571c9a37a405480ab19560c3472984c105b2069472589c907aa025c72a41a587860f040d240f381e61d2a055cde91c9a02ac02f8f5b1c9a346c24181a5985a21fc13e40ab8756392a054c1cf1c76346c72b8e4d007a37a45d680dd015232ac42085831c9630b453d8943015607ba054c1cf01ba38ec68d8e571c9a00f46f48583185a051c0548e4a807b00f435b803d039e395c72681a51292069c72581c119560f5443f87a8838301743c183970231069e1e081590996135449e41a5839e38ec0e780631b0e033c0b78e2a807b00f408781a502b6199411e84bd07de069c1f088f3081627247dd865e834f00f408781a502b608f4332802111710696087803d034a23cc0cb41a5807a137c087c1cf1c9e39542af82d0814b0f143fe878f0a8500f60e7803d02f6104c14880dc807b00f416a80a51c7a2eac65481a51c520a441148c2b0d2a0f244ad86fe814b0b5401e810f1cb2029471787211b15043e16a803d11f2043c68e8baf1c5a3624088829d03823982087c291048e03a40d382ad07920f8c08784cb14a2040c31c864e855b15cc37f838508ed069e71b8cb7055a364a087c3e301d2018c0ac81a70a120c9c08786ba858338e419c87d8834b00842bb80e90522068c0d283e301660bf426582c102060b4c45742fd87c603a4031815905fa069c35d433f804215dc65c8e6317760a440d181a51876089c1e4869483831e9c0e042d591e600f60e78e4b039e2eb47268d1b007a32ac0f784b109aa098c61688291f1618b472a82d18b2e394a131c943026e0ff20f7c15907fe0ecc1e083c9185a1bac3888694807b073c71d8bad1c9a00f471581ef09aa15446c38111053a1c943d3869f1ca61efc231838f10d907be031815907fe2c541df83eb144a040c6c38111053a1c943d3869f1ca61efc31c886c807b156401e41979c7e39243d58ca882f7392c68e86b7001a2eba06ecd1b001a2eb200dc01b01d20e24148835f06ba013420d80dd0b92098c2548196814b019401080e9070e0de43c280a50fd20f8c0bd848502060f6c0f784cb06b621f4193422d9caa09cc32d86be83c3102c1f0847907dd04be7be812e839f01040e7801d0bba261a00ec1cf05e2397472180411cf200740f080e31a4626346f88d8f001a0b640788bb507920f446598f77044e08e48098e3283c3073c37c804083bf1b845da401d839e390c73c82f11cba010400e80e31a4637c44378d8f05b218a40788787196608141e48e330d1a3e1c391401d839e007465982f11cba01043948e75039e17ea00ec1cf1c8639e41788041003a37c443782d9040a1ccc3a58d2310ae116c2eb86d2803b073c02f8f5b176a02447218e79159e2b4400e8e331b1e1b243c388f505a20b540ef81e104590bc602082f10bba25ec300433189620cfa178c1cf008208c42a2422b848e0cc201ec23900be00f411541cf8082073c1788351094a17741a34351867a34740068baf1cb60cf42af88031cbd0d1e80085cc85e301041789003094a17321a2c35f0687106458841cf8082073c2ee9001047e0104730833d8c02154c090418988b614542ae82f5070210f40c48578860f018c18341cf847e0bc201ec03d05c2017c11c820d0696097444181ce85e3010480182f0867338e414e8d94860f038c26c833e85e3398402085cd0463116c2eb851505ea0d7c1c0855d0313133408184ab092d04ae26c86c112aa2c541fe867306b103be002845b0f9e145417a835f07020e9c266839901c1036e22d85d70ebe216417a855d099a12242518496803b0074020c0411c86363c06d8e671cee28d472e806f1cf1036e06d80411cce363c07782311c6503be2358007053a198419a869f0bd21acc0858a5904da03bc69140db8082) (ReplayFast.packedGroup 6 0x7861d9809d0c8605dc6e541bf8d560f642cc85b9037e089c34a82470162306a0dfc6af0e6a1c6c43189d7059e089413881bf04ba0f5a0d3c1a7067a08c441081d78ac62fd423e8b8a834f0f642b181a717d202c45f541a78b72069a0c7c56119ce0cb464c41099e461d0479b40bd887e16e46e3409f8196063c08480bd013e0ea4287409f831e23842b580bd05b21abc39a8271052a063c0eb8227013d04961e884f4813f011435787350e9609dc13a86350ed218fc3d085611ad20f642d385ab013e19e4092418f831e02f20eac561194106c62618922831f08143998189104502f605e83a5017a07840c782290a1d063e05e80450362329467b8205000218fc34587330e1a1dbc2b5818f19ca0f3c480890b0af60ecc1bf835b08860d4a0d8c0bd008a15ac31a87690d5e1cd4387827b031e208c2b0872b04de0a540eb82271e3a0f443f78628831f09ec395826f052a0b3c0ea894703b2084c0d840bd817a032e00a800f10c102f60658109019602f42b585610e02339a094cce1100a33ca05ec56b084609ec065804506c61cac2b1829503ae08dc0c780bd14be3f4c2438c9b051e103a065c045019615c4103850f00ce0a5435788230e6a1d3c47681290e6a1d3c3a08fd31ab9032e2b580ca82df18d43b4837112660f6478f41298e023f4c6b240cb8196158c3808fd51fa63cd2065c04502de032c2b58776819715ac102868b0d5e1cd431f87810e820b3c06581291a0a01842248fd31b8d04a610286e908d6226c45086ab025209a45ef80f71ab5032e35787350e1e108c07289470e36084c11382ad0ac614147e98b8b0196303c1ec869482df0114357873504de05bc0dfc575037d05be7e9816e837f1abc39a826f04f6343c04dc46b0d5635ca022c09b008a00641d588f903dd026e1d588f91bd2011400c83891cae38ec01e809b02670164103409b85b200f41048e4b0986026a022c3ab11f203741d588f9008a393471d813300c61abc39a803d04760844167826f06721afa022c3ab11f20e2465580451c9604cc0318e5701ba007625e87ab0af61abc0df801c83df018c103803c82670eac1c488f91cae01147258e3b195637a416c84c31b0e05dc09986ad0d460f241ea87c9003a15fc326409b9a3600f47c6839f040d011647c83ab03de393402283071ca901161d588f903de39340338cab0712395c71d8de9013600146c380450555026e1d588f901350aae16c8671066239520f7c3ab11f22eb471d8389055637a404d800500ce32ac72b81ef011212c426a8c2d0016081472a80b11ca615f4167820f0e362d0c1fc83f685572eb46558e571b0e1e54044800b1859026e03382ab007901d625880010d8e18d43b480c30d2a026c1ce817500ea05540a6414b82aa052a0dfc7c9079208ec0df83190421046e256811a855f12f431f87810ede13fc807420784760abc2878917040e08421e2c8cf1e0d0d2e22d899c855708ec48b850f055e081c38d413f87822552044c05b0782250c09f80c912aa08641828417011104fe02d83c112860e9c4ab85050556032428d851f027e098c11d871a8557016c1e08943074e255c28280c90a36147c537423586960aac11a43ab8ac223e44a0859711f23bfa104c57100ce08ec15787c704110ea6411829505b224ba1ccc13117690e261c488f9073210bc76243998ac638ea1c4c39907120de4019803c83bf04c40ef43a7800e250c1e08697075d0e661c48398873f0164616439991f20e644748e4c873323e41cc8e4b1a3600f42b8823b1fa624840218e531bd2112425f853b0d522eb447d8c2c873323e401e80450ae208ec7e986af0e36010c26d438d8262348a1c4c8f90ad625121c2c4a51db90e0613d858486a709ec5824351923238ea1a3c00f171d0cfe2b185611e85007600e8e508673175c7e542f185e238ea193c5611e310c7e47381ce861b0aa445142fd826239ba16ac1311cb90b4e00a800f170d0b46009896e8583372421f8dda857f158c4b342bd879e1b7a15bc5711fa50ab613d874911bd0a462698450850304c4733427d826239e20e0c1c11cad091e2358c1c845b004c1964127824e38fa020c0411c9908a614a88ec83c315846b741c18ac23c020d3c561173906962b08dc4834711ac3ab41978ac23cb20c4c27b0e9500f601e8e5082f712442c4416f8ac20a020b6c5630ac2374a0b5c54f0c76055e1c986668263166401e412d801a2bfa089c4bd0af604b43e0404581ba252400c8504807b011407681cf007a1774077d0011ca9036e15b84830241011602286b7039e261401e4045808a00f447e80d38a9202ae1c380470b92129c3f44045807a073c71d80dd008a32ac05580ef1c5502ae0e78a5f1ca901160e78e3b1c9a03745d68d1b158a2b0401e805f057a38ac0188e4b008a37a43de81130a6e0f341e9816f088a111c23840458122346c32081231242089c6c3829d02221cc40e2848f0e321c5c234869f0e66041c069826c807b073c01e80ed1c76395c02280ab1bd20b6406d8cab019e38ac4bf829d1b0d036e0e7803d01da38ec05580450fe238ac0e780ed1cae37a416c8d1b01b6392c6c380f1053a1e1c1e487310a6a2522055c045039e00f40768e3b1a3602ac6558063026238ac07180ed06ae394c6c3865f053a19b2098c0e312ad02ae01e80e300ba01160e7803d01da)) (q (ReplayFast.packedGroup 6 0x16c04f85d701da03ba04fc05b01da04aa02dc01900b6027c01884d71c6214543ad409f839e016c1188a950b9902261e182a907760f6c262807387d20ffa02dc05b1cb6073c2af8e5f00cb175c7a5405b839e2a5402d85cc80c33d2c0e7405b88b60d32022c1311b1d00ce2b085631ad5007629181948033018400e8019008a073c04f8652803300740308e3f00ca00646c28ca9008a073c019805b1c7a04f431189c71bcd016e030801d1c7e019400c8bab0066002c615804506c6016c0444033808a018400e8e3f1b0a11ac654803312ee38f2019c04500c200740328d8508d6073c0018917042600645d58ca906c600cc0448c2b0dd61ae43e04033839e00cc7234065808a018400e8ca9039e032c0328e3d1046188c6c2401d80c200743aa8cb6803b033c00e405787a21c22019c5711fa9007600e8033008a01840e78a95049d00ce0228061039e02c402c8033003a015c1de845902660c94039828f02361ad45d78e631b12396c68e8e5f0222197413f8836816302c40308057003a038c02281cf0ae2064c11d806307ee245c108822505c2098411785c10a562a542a540b180e6208c02b8413008a01840e7823b0ae21abc31f87350ede02c416c81cd04e2000c14a83bd122e16bc0e840b19876398c0948e7280e700740228061039e0d8c03983c1066e250c0648305043101ce00e8057008a01840e7806701be08ec1de82e7122d015e00e804500c20c7a00ec061003a107402b801d00e602dc0228061039e016411d8211037e0b3c0068d1d07a20334058813d1b2a1a046c8413d87a211ac09e8664819b39fc3ff8d92816f24940394057803a018420e804500e6016c03081cf138e264c4118e6107a203346c9401d80e60074492804500c205da00ec07302de24940228061016e01640e783630e82007441180571cfd02de72d8e61016202da0dfcbbb175e23dc5c841778d6a39620b7c04500c2073c15b80bd9326173202dc04500c2073c1e0805b066e19d424580bc80e7104c039414b8856109c2588443018706fc1d7407380c201cc061816f1862011403086a7136a052a0b7c04507a2018435389b5073616540f840c3808a01cc03086a7136a030c618814b82523992061c073008a01840e789c70e82208a039c06102ee05bc7318e59185e2ebc48e80c30e6a0114353868900c2073c0198193039a000c48b8d8904261e5444d8073104612c40a541cd808a01840e780650a1e208c14a873c837f16b41d883e907b505de022806102de073c4c98e6082df018402281cf0d5e1cd42b8806704760ef448b871b044a0b3c12b83d704e104a61e886de8197019c1034061819e032c094806112c9015e02b857104760ef410e821105c205da032c063040d018602281cd00ca01840b781be839b01940948061037e17f42d441bf80ca04a402281bf010204a427b41bf920a158476e818f87b216e46d641778546139c080412982520194058896a82df038c394412980ca04a4030815981c60d5a094c12900ca15840588f2a8253011435a804500c2019421780630ac204a411d808104220b8478d8917077a01141b18089046a0892094c0630ac20d8c094866f10d60df46ac8dc5052a11ac06a8532825302c42b0863f066a11ac6ea40658f2e158c02280650d6a0c9a092c3d10b290196030806501bf136404b815903260d62032c7b90ac6011403080650ac218fc19a846b1ba5026e2b1809a80c3037c03080b109ed042619e823081bf01840f240bd81be11bc45a409f8ae2093204dc56117d901860658061013e0014022809b0212208c09283570772000c05e823b11ba0842092c1251902322c3be8c88824b0814399827b0006158c092872b031209bc14a82cf0422269c0e68fd319ed04966708ce90efa326a084c09b03aa027c04d8005008a063c19e8357077204a204dc061013e0014022809b104618fc3b7810906ae05bc2b18d711aba04944738d7682df00141ab847d04f61abc39a80030ac605dc395826f09763d22084c1090c7e1dbc3ae85610dc63562084c0030ac60424058847d04f61abc39a80030e5609bc14a82cf0422269c11381cd02de3f4c6ee410988fa04240bbc27b0d5e1cd4395826f14be0a541678211134e089c0b78dd88137026c2b085bb0b2e388a04dc09f000a158c04d833d06ae069c23e833e8137027c2b1800300c205dc04d81a78ac235aa04dc04501620f0c04d83c10476245c1de82b705cd026e6b1809b1a1505de13d847d02ee04a4058809c82ef10bc2b0879d038d02762b08f4480c3011404f8061013904a610287330e960cfa05ec00506ae0014102856302521ccc67d818919210276002818f06ae1e5a030c045013e0274411800500c202f41ab82050d1611d41bf863f0ede158c1af835d08860ecc46788a51aba117c07d40bd87b211d41bf863f0ede158c05e835f06ba110c1d988cf1aae0e046e140bd8b3202f42dc80b105810186002806106ae00142b181d7100a2f82030c2050d1611d41bf86af0e6a18fc3b7878106be0d7422183b3119e2e140308bda813b011404f8363034e06fc19e8231011216ec1ec856302da05dc04e8c0f08fa31f20dfc1bf07b2158c0f08e1b016238720f0c5b911c906fe2cc800306c618fc23a85630eba0dfc0df82630112134c2f141bf87b206fc1e1835f088607846058381182d) (ReplayFast.packedGroup 6 0x157c6dc408f832a3b02024c55f01a209fc05681b3049a08fc395863f040a200414d82970f021ebc317868b059e0a7c22485a10a6e0bcc17380fd08ca023c0b085f705b60124319429f9e4e062c673424d8abe31a456b8c18836700440068b6b074a16f414140d18abe3b84056855f18a23b5c0088449146a0bcc25e8ee2815b0a7c12680ad04421c5414e81be815b09340568c6700220a7c42181be815b093414f80ed04fe157c17685dd015a06cc0f883ad01a23192176c55f053e09fc1268f1d075a0bb427981b285db157c1268f1b01c6157c126888917ba0a7c2ed8027088606fc13f85be81a318fc068875d08860d7c1b083430f310936377824d066e03b4176839d062e0ccc11f8305063d0bb61268337053e03b41ce831710860c647858e1105b20bb218cc23f040a1a3418c83b1076a3d0c16c81b0876324e46f043199c4a2a54713431781da317c11f8c7b152a31da182c3b5047e18fc000875d0ede0c5c36386e30e260c1418c424d8abe0a7c19b80ed049a0eb41d88a3504c90ec611f8a351eb23cf21d6c011001a22245b5424d8abe09fc12683ad01da3c042798e0e849b157c13f83ad047e20041d88a9504990ec679f82d91c3d0eb6008800d18ea30945b588bd045d0cde14f80ed01920cdc1d68c5f0022210c6de43ad81da032419b829f075a157c1d7c8431b710eb6008835881930edc4fd80c905190cde14f8337075a0e7411f88431bb10eb619b829f152a0e744218dde873b22241ce4337853e0eb419b823f1086157c6e843ad853e09fc54a8337049b20043538635059e26d47aa818b0dc6093219bc889001a004419b429f853e0e5611081bb058627ec44b828c853f03b414f8ec518a600447688395047e3b921cac29f152a3baa182c2130586209214fc0ed0fca0a7c2af8ecd18a21a6c76e429f952a157c770413f82d60e1c2e440d7933a114c09f80b707820f7c14f830501ae0f7218fc31f1e810a8e0df82a307290c4e0f78f970bd221e418943ab8abe354216ecbcd05ba312a1d4c00d00222d9a1cec00d00222db20abc3a5020628bc0ab433186620e745c3411d823a0cf21c0c3c907fa0d9c29f8380874f1c7c4788c06874b153c1c885c8873f2f6c5b48be7057a2f92055c3e501d202aa1cec33100222da20cac0470fa2065441e41bf837e37121cacbe10abe2f721c5cd090abe3432189c3131ac90e26224838b0b6d0e061bf85c886fb00440058b8886e3157c634435b8022002c5c543598abe316a1a9c55f1e110cfe1b0835f072a0f6a01fc1fd007e1dca19ec1fd0ee61cfc1cb82830f06204441840eb853a11ac07543378abe2daa193c231064d0cc6006800b18150c9e22d83570f9e0d7c071841902760f1c27d854711561f9c244431f93263cea18cccf3132633e218bce251326389a18acdd91326377a189c55f1ac10c262af8d4085eb157c6ac42ed89863e32173c4bd0c590b767648ebf1d82074475e42c1876a184a15fc5d508b60d5c3e7835f024204ec20c8b11078e19ac45585470c0e0ade31b8488827305a409c42ad87b60aae15085ac81ab0a7423580d5061207ba151c29d08d6223c0f742919176047a13bc7b10f6e279a13ac29d1f110836031821f05ba083a0eac05f051208440ea820c84d3086c08040878b62021a131c53d04c508261048cd684cb3c242af8efe84c714fc1484261959a364a05ec29d01790976788855f1e1d093e2d8832309a60992126c55f19e108ce11985c483e307c477842479c2208d62af8e0e845f182436a874a83ef12d476841b5843607dc0da4153831a054a114c53f07d61bfa01dc03b041902f6392846b01790866005832c823b07f41cb80170239067e49b822103ee067a104c55f19b107fe0a28581056507c62af8ef483df1c6439a862483c32fdc3758c7e82a7019c26a82e102a5077e62f86eb17ad075e11980630c2208440eac21b05c204020e8c00b10d1073619185c4837f157c6e3416b8ace05aa079c0ed01e5006e378801a832b03b42a4408f85da023a04dc09b0e0d049e076812683271e5c18a4177867e3f220b8c2bf0b9905be1bd824e806b003401a414b9256252209ec483074d04ce0d484fc825706a40ff411b80b638ba05bc45705e9027e0d4801880b705c400c403d807a04c4659805b010232da02dc315007b016c01e809f1c9a0a041f28126807b027c00c803d026238cc715856f016e0db41f040b79c5604c471983e509a238b201ec09f016e046c01e80811ca9046e08d813102561adc0ef412b9c8604ac3908d8e8257134472e411b816e3dcc1f2811b016e0204730411b89a21adc0778664816f027c05b812a81a70b7c17287da816f02dc01886bd00b6034c05b805b0ade1adc1c387d1008e28d42e483b3121a0f241d0876f049e18fa067c4bd10b502de7e480cf016e03be25e88c10fa1037e0988e74819f1af405b83e50262151205bc12b013f016c04f80b70b2e39aa066c0811c6d02de00c80b7013e38dc04081ce816f027c05b80cd0b2e0f443848e7e819b175403040cb852a0c5a064c2dd112d02f62f48f9706260daa05bc09f0b2e391c04f85971cc202dc6c94055896212fc02a83ac813f027c05e81ce816f019c2c940b18a7e0fa437f409f803214bc329809f0162019c0e785e7053a11ac18b85e9029502c604f86bd00ae3f2204fc4af00b7)))) (q (q (q (ReplayFast.packedGroup 6 0xea409c814702fe0ed4434863f02ae1dbc36f81871fa628d418d83d519b5061e1e28cdc82ff01244098bfb184608340eb8c6118ba28d43d58c6282730ea402488130272058443488431b81058602f816082af165c7b98f0c827301242cb8c608197021c05680490196004409c815682c718142c64157908636da09cc5d70f9e116c154813b06be05fc15f8139056e22aa065cc5906ae175c3e7845b01c60ecc09d835f1846106458883c71156151c28384890c1a181c1398617045e3f4c6314087809202b403880cb010e03540ab416181f600ea0abc5971b9103ee10d8257036d021e02485971e2500ee02f803b043e021a065c071015a01240658011047e0ed435389b502520e8c1d0850d07920f2c07d8869065a055c07e8dda82af165c7b98de281f701244098011040a1a2c35389b5047e055c59b8b351e62012c0c38a3506fe0e7c0a78f3301ea133c13984b305ae109424980fa82af165c2b28ceb00be14c412081cc807700ec0dd40cb80e202b402488130196034408e813f81fa31e41fd823e81fb012440985d30096159c51a86370722053c09c828706c21d1415084630de60e3c14a868504d21c52068c0490b2e3dcc63f84bd00ae2ff40c582cf159a3072065c0490b2e31b205bc21f03a902b60248071015a02dc409811c816f312c75e83b51d7e01245e682dd074e1754405876f1c0e0e8c031817305ca12c432c8813064502b6056801100e202dc765832d1b5102de00880490196202c434823f0c7e1d743b786e3016e3b9c51a8ee8819701242cb8eda816f165c7778cd10bfe3832056c049015a02be0fe873f05061e0c1cb860507061632056cc4d00e2313c5b280af015a315a057c049097a30540d1859710bd01c602487cf08b604ec1af841916220f1c45585470a0e1ff42444049809202bc03840b180b20342038c6ef032a01261ca804900e2353402483ab00e301c402480b11a8a02dc6b280bd1a1902de60781cb077e02dc062853f099a0ffc1ef833c816f072c0f1821307662e2c37580b7192102c602480b10abe350405e8d08818f13245c640b183960efc0f580490162157c6b08d4101fa031468a853f00e613346b483ff07920f7c646842d1a11014e0fe873f072e047416382c50b1a162c1338052818b0eec2ad833e8163072c0f580490abe35846a08c0d06fa194407e8d6f1a2a0b643c38d0880e301c40248d51016222246a28313071502c60388049181e0d6c6a28843071501c6062807100920bd421180490abe02c42d2836e8163012406780b0818b01c42af804911123582038c04900e2157c5c48c0d099e3422058cd6f132635b2038c30900931bbc0388049015f0f940da827701da04fc16540898a46074a038c0710092072c0f183bf0766084c37a80b118be02240df88ef1c21022603880b11d8a317c0448f0b015e160c70840af80e202c477e804903c6084c0e583b3036a022421180af04ee07dc66c81df0b4a0d4a058c04903c6072c1df86f504260ecc0388089089202c43f2827f02ae03140df8246818b112402481e30426072c1d987e504fe055c11a8049036a108c057827703ee072c1d981e30426157c10486eb17aa169413240b180e20d6203ccf97019501c602480890396078c1d982130162063c47781b3017a3604024842303960ecc0f1821311de06cc05e8011077e1bd41d281b500ce06fc05787b703ee07ec31f8001081a1d7419a86c705360a5c1c0846708ca01e403886ff0336058c0b080c7018a28bc348835483f706d40e581e3077e1bd40df80af0f6e07dc3a641b383c6072c1df86f504260ecc21181b51c1606fc05787b703ee333c77586eb0b4a2f420c7c0490112314c05e8c1a816301240f1821303960ecc044844903660044477818f15ae157c6bf81e303960efc37a8423074a06d40df80af0f6e07dc31f82f30eba02c20c7c04903960ecc0f1821311de00441df86f5036a108c2af8e09037e02bc76e87b703ee063c36841f783c6087c0e5822903aa07c61ed81fb145e0e4c2c641b39f7a2b5c2af8c1882af1c4c36e8886816312c41c083fe811306cc0448c6b0092072c0f183bf0766084c37a88ef1c3606fc0578f3503c6084c0e583b3077e159c2d2885502ae1bac1148ce8815f3d2c05885de8113012480181f1011202bc0e581e30766084c4778e26816f072c05b82a90776131422840af80ce038c26c89550d8202bc04b408983fe02220f8d00318f507be17785ca836707bc02481cb03c60ecc109837111de157c70c81b303c6084c0e583b3077e02c410085a50dfe0f7c5f286eb19cd02c62b381e3043e072c0eb80b103f618f44ca83da83df012480181eb0396078c1d980fd042607bc477855f1c4507be2af8c72837f137432241b38abe3caa070c33f01c101ce266807281fb038c26c8513087503461db89fb060502b651a8c5480931bbc024408f897a17aa024c049011e02b40ca8ef4815b3b440568f111e42159c15183970e7e07f440c811c811f0124047819503e1023e056804903ee097456b81be8093012404780d101fa004442181951b7903f60ca8c5e81a30654762408f815a012404780d10022210c6e68dd3002208fc43483151bc1034663d8c6b146a31f460d846b069207ba047ced918a63b7c008823f10d23bac77289931dd9012605680490abe023c0d98843032a) (ReplayFast.packedGroup 6 0x3ae210ec7810302094407d41df80de064c0c080fb05ca05cc52a8213188e1bac1da8eac80eb060407d806f032615ec3de85951c063ae4172892114aa089c03a8c46824b060409280fa81a7060407d805501a62f1c35b8e91024b3adc03781931326015c75c40d380161bbc62340559d6e01540ef8c4700b2049475c821d067638d40378193030203ec06982b51c06118c37e83d11d221adc1b28bc680ab077c6238059024a3ae410e833b030203ec3c08eb700aa22fc15a41df824a3ae471a818101f601bc0c981df178e1adc74883d11206015475b41df9c6a004c0c080fb00de064c3538689103a3ab2092ce35030203ec0928e910d6e14945e34125830203ec037819303be0492037cda100de09747488257830203ec1328c471d663ab415e876f0487095c31f406f84ba3a440378e03030203ec13482431d4901be0c080fb04ba3a441338ea51b421a3c759818b05ca01bc75c426784ca311c4ac8bc7001618fc3b7826704d32a5475b426784ca311c12e8e91030203ec75982bd1d59099637780c484bb007c12e8c4706f23d5a12eceb7030203ec0768ea50d6e2f1c00585730e0612f43628eb883bf005469b4181830238d412e8bc70396078c1e081df0766086c62386eb032607fc13b81f71c06060471a86ef188e06d469b40c5818a3ab212ecead00a603120efc21303be078c71a4257802234da127cd37001a00445e38973188d03162b08e3480e701cc0ff80c50785052604f86ef1c5903ee0a48e988077017c07d8813007505260a485971d3d093607682be8293157c74e401d82a200740a4424984923a241ea8e8e84930f641e88e9a848f027c11f421d85be087430f423f839e38aa119c0490cfe2f02117c54f0aaa26c20c9c22f0042165c66241798abe0084063804911b608ca010c1930092330c0bc8b770042003464840218326012466182cd0042336464d832d19d2236467c423b8dde00f200cc8db003108d647482170467400c662422f8abe32fa10bc049009e00f210ac03d028a06b2108c9211c91082674b8049009e3962100c2cd003107ee03381ef80b6245c11d8245042102e61a78460802f005c02f824107da0ae405c41eb8dde19420efcead042a311a018c049006106b60988e3281a3012414e803d035a09b203cc0d1009e01240e780790aca3f4c0b84079809e01240e78565007a062c171805f0482275c29885d90d0615b42e285cf0792089430f82b50c7a118c313807906d503460ef81eb0092013c17e804f0abe23f406841eb809e012408781df8092013c2cc81df0092013c01e83410abe3dcc72941df807a393c1a08e6e813b0e1c0f581df0b2e02720eac01503a907ae02480d5049200f20f0c3410079077e024817683ab013c1a341cd9c0606fe2af8dfe836b078c0e58213036902ce33a84dd0b3a0b944908173016618c20dac3b311dd06ce1b18d9b1826212c2d08cfe8337165c099413f8dde304a06fcd970d6e03b46cd80df1b3213445c9800d19fd037e07483e51b3a157c09f8da0813f037c0cd881f013d068e5e1855f178d02ae2b9844f01da02aa0cdc0df0b2e06362b181818ac23ab209dc5611d1903867be88ce81bf06a402d860a81af00f407683411ccd0356024827c81a3012406f40c78ac200f205dc049095d02a606b80e3000a001c03683ed125a10cc26683bb01c1021e2f785f10b090126377804880e30fb428b4049810e01c402481cb01260eec06a4087827601c405480490176072c0f180870766084c04480c7182102a603880490276072c0f1808707660eec109821b043e021405d80930152022440980ff01aa040406888ef19461bac5d340bb83c6086c0e580671026093c07f40a980e2072c0f18085043e086c1dd8049010e04ec05d80930112204c07f80d5020203440248071010e078c10981cb07662ff41fd8c6d03c202a4613409383c6087c0e583bf0776019c40983230125058e1f280e9027f085c02385f90fd102ee024807103c6072c042821f0436204c08080ff01a2084c1d980490b2e02ec4778e0c81ff0eec15640bb809217844ba40938aca08cc1f482ab059102260f1821f0436204c08081cb077e0eec044828901aa1c6c049832101760fac15583de81fb078c10f81cb077608a40ea82a107b60a14517860e81a313540c682e1029902260a2889100da0fb40f7808909c5021e328823080e3021c03880490b2e357a038c6ef01fe021c0248071015f165c6b64071810e012403880d11a96301c0578b8303a206046aa40d180e2058c0438049015e066c068813f01fa0fec1608d72827f165c7b98b8d03a235e2068c0d1027d066e02485971acd058e0438d470277165c02440878dde021c07fc04901da011c1c387d108ba04ec2968485082203fa0abc52108f60c3206ac77303fa1cfc3c1839710e6058a043c6ef010d02b6409820d03ad021e05680870092165c78d40ad815a021c7608c5b00220eba056c0ad010e055c02480d5031f165c6ea41878b2e31ca0abc0490273165c77040ad810e02b409c80491df2316c1ab87cf0022038c1d98e0f1b7223d446488ee8273012409c80110c7e1d740ab817f8b2e3caa0abc0490bae1f3c22d83450f3104e66348065094a31ba056c0871d82012476b80650709021e0248087015a165c77b40cb8a62087c0eb40ad810e02b402480cb015e)) (q (ReplayFast.packedGroup 6 0x131c0ee81d904f6005413687350ac21a745f28051800a0e5c3c1809500a1031e2b083791df1010607b8040816b15840bf87b8815f11fc79640a99d9609ec6ab40a5807a0d0416a408f8fd61dac7c5870512bd02260bb85971e89020e2b080af006501be2b08ee10b2e079202ac01512c500ee01d8088809700f40ff810e808b0b3403a403f807e1fcc0028007009601141038d9d1b3600642af8054808b012c022809f039e02a4002806f059a03ec6cd8cff11121a845c9404b807e011402480e50032012c0b681ce809700fc0728045000a3d2c025843506c20d7c3c1834d07660dfc35283c9105e05e464c404b809202a40af8d88807f048c071803f1b96022c0d380490ac2188201fc0450152001401f8dc50096020c0e78049059a03ea041c0a9007e0692025c0a9000a001c1038d99009215846c4403f800a001c01f804b040e36740248d8d1baa02040b6404b807e36b4002804b1bae01e4118821c8097011401f8dd1079e001400384bd00ae375464c804b009236740f382390b1e06740ae8100809734246d680e3039e08740b6827b0b4a159c2e9863715a62e7423181dd0c560a5456a403f808a00fc025806f0092083a037c005013e367c16681ce809700140038207010601240258cff002202b42af806e8107001400380c70a62062c12085ff05f60b3c0a081d3016a04dc1f9825f044a020c1b08443054215846c28d950cfa023a025c049027d00fe01f8045079e166407180d51b66157c6d88daf0b4a012c5ca837f03a20d9c60a8759014a3e2c1ba40d5946a36c201fc0450b3200fc4908079013e073c06a82390076039a06ac6ef008a035419e862f080e18fa06ac005059a325201fc0450b32001401f80d500ae15840e782cd0092064a06ac59901be083a01fc599033e08e401f8da50ac2035201fc0450b3215842af81cf009201d46d1803f050e053a0cfc599008a001c2b0855f039e057406f803f8092166400282cd00ea368c409803f033e2e4c0e88c1281bf012400282cd1b49011600280450092037a0aec21f02b901160d9804503c2361a0d9c00504b20dca0afc0a90349037e16680de8197006403a40a98152057c6ea40a9800a032c2af813d02be02a402480df00ea00640d940a98abe07ec2b0803d1b2224b403680a901ca135407f4231859a36720fdc0050196057c0fd80491b4507ee0af81fb1ba9083e2b081ce83f71584022415f83f6083c11880050ace057c166823482bf36740f381e3043e057a11ac44f01cd08c602d8d82843b016c6ce41fb83f6083e2cb816c83f701243b241a79afa038c6cd41159b5603b46d340f783fe00f2019c03306ed030602480c10ac60dda060c049034e3492046c00d188220e45e0408b912a016a01ac08b011a03040aa803510a603da07ac1e700ce07ec13b89ef0ad607b42c38245147e0a2a043c14701f500e62af8e8c806f157c74680870ac6157c226844b0892110c2f0800d00021b0c3e1868b02220094107823f06be0d84343837f10f603d401c803708da076408a81b908621744427420f9d422a5475740d781ae39320e0c1c108e5080600c80e683e700640efc07503ab157c69941c1801a00445b141818abe3aaa0acc33d050604c41d9801501c1055e51f8586825f3a1c00cc0190c82175c22d80ed025e019408481570fba2164455836101c6027c0878169030213ea0abc7cf00ca04bc00c86410bae116c076815902ae14f42a087dd013e043c0b483c703031cec49b415989421f720abc15701da1222097c5d71e96055c00c845b01da05643c1818101da116c3c181590092043c0ab80190212208c0e0815b1da604bc77341c185b207040ee800f04ea37240978dda83832f8c1bd812f17e10606024810f0c8224640c081dd11890606024810f1b7e0a7413a84c71165055e00c86410841048618082f9041d036e0be8d1a80330ce400c40cb859a016a00cc0cb0032042407d40198736032c00c80ed08b60d5c3e7835f01c6106475d832707ea055a00cc0cb100624543e783b301b608d4090893b01da036c0c080191eb23a3a090c0db024207020c0c0db02420c940c080db046a0c94467876f040203b42528d2d0e3e2efa090c45b07e20d2c09041c1864a060610080fa81b70934377845b06be1f3c1d980db0302264c07681bb813e043a0c0c37f0bae03b402d80fb03021d743b783a3096210e42318f73047e0da409d418180b638dc31f8015001e2dfa065c0ed0092032c0278f59021d032e076804903821084065845b0f062fda065c0490196108473f40cb804a116c0ea842104621f3c1af83b306fe03d423188ab09623dfc79240b79d42032c05b8ea31a6203ec1da801111e6184c74540b7816e078a092c6ef18821a9c31f89b50eba04940dd81e304e603ec40082cf03e6209412c81930dc63a2a092c12501f606d469841259d42084c1da88ef1a61040e2af8ea081f3158c11f40e78abe01d2069c3e50ad20e1c02387d101d2199c1df84a702060f8c07340c58ea23a32042c155010a3e3c07c4075818a3a4435b8bc700de003469b406f80aa031474880ed1d4a027c71a818101f61adc5e3806f03263acc1ea8074818b095c02ac0c500aa3a940768e91030203ec03781930dde311c121862e80ab060407d805501a61a9c31f89b50f02049474886b7178e087470181df0a16) (ReplayFast.packedGroup 6 0x108c07285c904f20a3c091848d094e12a424f880f04de254420782990c6604d40a187b5110a253c7d784ef05d6059c03f801105ed00de029800504b20134045806b1c55001e0028259009a022c0368039000e38ac0298bbe800f022c026800700ea00dc036802d0056108c01f846b00fa03ec0468283072e1e0c02983bf0b9238c413c828f086e127c32e8952811b01340458039000e068a03ec03901160134003807501fa00dc067802a8073022c026800700ea00ac01f803908d600a43c581d48073022c026800700ea001412c8038800f001412c804d0116028c003807d1a5a3a4c042c03f0222003401584231026039400282590116023406f8463030a140c3f182030a520a5415387bf063a1b940a686c30db60214343407d805600fc0518025006e0134045846b0052277c07d85b500f9001e01b806d000a0964026808b005600fc715823f0052001a051c03700da001412c804d0116028c715823f007a2ea400383970f02139422a8d16814700dc0028259009a022c0158423007e204c08e8bbf01ca028c07d880d015a2f12051c03f009a022c0028259102604745df802b00a201f60e0832c806f01b4026808b1c7200dc038c053179500de045804d00e200fc015800504b23a5423580290f1601d4211826b006e3aea038c08b009a34e2003c03f005611ac026808b000e29644ef842b088603ec25880c280db013404f406b8116001412c804d0275014601585b5007d0136016802b00d600fc036861b000a096414e804d11be005413d8561098e1cd40ec81dd0d3a01445ea404d805a00ac035803f00da186c0028259009201c45d6839700960132038c049000a0964087802d005601ac01f806d0c360a74088800d0f4e394c7b98e5700e2165c4364071805a00fc14e804900561efc7f0877913be012c725406d80d600ac211803f01ca00b414e804900da11ac038807d06d22a943ac84eb0dd21ccc0cc889f021609b4138830f056217d40d582e9022e298c41f406d800a096402480da80d700ac211803f01ca001412c802d053a01241bf835f06ba110c038804d077601b413680430542135403588df02f901b6024800504b20dfc026802b06be110c39a842301ca01c453d814b0d5d01ae01e806d021d01360158423007e03941af844300e2001412c802d053a01240268d491c96237c00a827b0e6a16fc34e8bd3109a0142026c00504b201340354071805a00fc14e802b000a11ac52c85190ef21e041e48fe11ea21acc08681c503060342035c35d07660d7c221802b007e0124016829100d6028c196868f035e348c69489931a4d01ae0248d1b009e3552026c35d07660d7c221800504b200b401f829d009200ac148804d00d61cac00a80dd0296046401e406b805a09ec021810f1ee6395a026c02d005600fc075832c808b00fc116802a805b01bc0164037852a037a016c037000a0964016802b084600fc01e8e3b175611ac0e7802901ca1604120842b1c7a12f41084037800a096401683510f060e5c002802d000e013401b803d039e0904298811901b2275c11240378f060e5c0028283006e12042808561078e0a0c1d98783006e00fc015846b072e04647668747199500de14183bb027a00ac2118783072e001412c802d000e0394026806b03fe08a417882a103c900b601f802b0116012400282591d023a142af8075102634ac08e86cb177900ae0158037009200b40768045021e2a54723404581ee0112015c02b008b00dc024802d003200ca015c0f7005600de045802d03e602ec016809f01c603b401b8045021e2ea40388f591c7101c601e8de505b202cc07d807100da226461440b385b200f407884c307923e3461482411eed011602280b3018d048637780d6818f031c44481078dde0702063c0c701f6222431f876f000e2f0c3778b63076a04a415e88ef032614e45e240b3818e02cc08381eb17960b64400827320062052083c019049e03f62af8bc2816703f400880b30402310a059c019016503f606381fd0e7e09cc10089370ca213cc7584037817600b400c807501da09fc01b803e81af157c62140c78032038c0e64037806e161205dc02d011604ba059c007076e27ec090828c808b03b4022809584023a32022c0ed000a001c10382cd021d00b604a8045016600b405d40bf9c9a0124745402d811600b41bc8e8a817703940458d3100921862059c045018d02560458e831a7e012404a8e3e808b01140598e3f012a34fa059c0b3008a03942938618816700b4022808b1a62025408d408d8ba6159c1944045811601246988005059a3a8407380451d420234751836301ca02cc37781cb188205a400880fd03261aac2cb884a811b3a8c07d83cf080219ec0464045808a02b40724045800a01141668102808b0014022402d81ee00ae015813f017500ae01f829d009203dc09f8281028209c43978f5100562ec40e181d9072e171c735402b81ee012409880d7007e044414e82710e5e3f84083817500920a0401e8005000e1cc4113802b08c602fc735802d071d0506301803c827f01240768019021e04de54a817081ef025407b8137003200fc14e84c703ba076413d8015035209b439a869d00a2026a09bc0190352016c0c640f7812a035600c81e4812b241404a80d481bf159c1bc85d30c6e092a06ac1a900b613b204ac03f053a))) (q (q (ReplayFast.packedGroup 6 0x29c0c040278012063403a8027007a37940c58531059e008c07d84bf0abe00ec6148f8d1a2d009e0048075004603ec01381210016051c6ff88691c0a264c00940278012008c07d8027028e014c5d1402780a6041a004c07503aa0024034818d00ea00440008449003a00f402e8ba90d62360a00ec063004603ec17984b1097a004c0b982e5043e00e2004c07501ae01d40048449031a00041b1802301f6032411f803d1c62062c2ff82cf09d2004a004c18d0012032468b400981ae01d2000c0270002002401585610052007403a4029804e0004004802b004603ec0cd8e84803b009c00080090ac600aa004c01d00460004004882301f60284013400980c6002200ec001000b0094014811a8003009c35b802711e6064c0008025004603ec37780051a6207044208d110326008c07d83d50b3216540358afe800b009c00080251a62009c3778001004603ec69a81c1003a051c68840018dde008c07d800511e6064c02686b700b207043538001006a1a2436186db008e311409687ab00d712c403f8012808f008c07d80471d56367c1da80770d0d011e031802301f60f543d580470115016601188f30d6e064c02680fb00b201ac00880e1178901ae03d8b6280b3008c07d83b309e22f0c1da8b62806b008c07d800d0c7e1dbc01a8059076a31144208c2080b33aac4208dfe806b233c1978e00800b00940028c410022008c07d804d1d4623cc0c9863f07aa1dbc36f8ea0800b01340128ea3004603ec02c8221000a021400681930002366c36180e1076600d2026c06b068200942b286ef06da31045e08331009a004c0398025004603ec1da8ea080e7064c01286ef1882008c07d89390dd637f41098063041a1842026c6ef00460132035c6ef004603ec0778013009b3dcc0ca401d8dde008c07d834100c608340eb8165067603bc00e804785ca004a01cc165008d009e012802301f63a2c6968e8d004e004c2b08e2b0dde30fc0088868804f031474680251d1634b401180fb0dde30fc00883b5007237ec031817305ca009c082804680730044011832f01f5009e109815511d500960768095004e006403a8563009a009401180fb032600f40588038804f009c00c80750ac6157c0268025031614c4167803b1a663a140e086cc809b009c026806500ea157c0288bc2809b01342eb80750abe158c01e833d178501367a58026807708847184027804e032a016c3cf0af600b424c402781da03e401385db0abe3aba01cc0390c5d009e02980270886157c7428bc31a6609fc2c28d9c805b118c258804c802f05140358016804700b401d80ed0126091c01d80730045024e02980238126008c01686ef00520852049c03b005a024c621809f1bfe0c1c757409f805a00ec6998019036a01d42b18e30812700b4100803b804600b401d8559188100160028232803b001400e4091800a2342046c0051295022e002825480bb001402e4085800a3db203fc00503b501f60028f5a804f00140134071800a2242036c0051ee101ae0028f5c80a30014159404d800a1102004c0050011011e00281508077008c0168d31004600b403380470236013401d80511bfa06840f1821310f607dc0c986eb00a62f02028c023008e06d408d404d8046011c08d8023005a3a842af809300e9011e011802d09d9008e0168022808b07a42b58156805b03d402d4023805a011403a80231f990116002806703c6086c10f86ef0342008c61e881301fe04046958153036a37e2011c42300ce008c1f280e9008e1fa40b180b8804700b40118e8d01ce00140f1821b043e019c0d086ef187e204c07f81011a5a054c0da8dfa80770ecc0e54023800a00b401188910679008e002806700120d8c011802d00ce06840f183b3042600b40ff86ef00ce06840f1803b10f6304c0fb8d7d11de33fa01dc005007611ac1b18067005a00240f1821b03421bbc029802303fe09dc0fb804504c607c40b0404580ea004c0e682d909821b3c2be877b0f8a12dc62185c3178500ee0168423007600141b18067005a002419e8022805b027c01e81ff035900a62b1856100ea00647504013805a004c0148e94807f0924446403785a61072017c28b00b500ae40480910079004e7548da50056004c62488391a721b2c5e54013805e004c71c402f843201c2009c219179611ac00987930f0500a64cf802901a603ea014c005005203b4754867f080a1342016c019005d00ae75885611c7100a60028f7104b608ea003c2e50dde17543358656800b00dc0028259009a022c016802b084600fc0148075000e212c022805104fe1bb41c4854c80a3022c026802903bd001e51a8006805300dc0028259009a022c0148bbf1a5a011404280c4808b0134045800504b23a4a014c0071ee6013404580451d6a022c0038f73009a011469a8037178a00ac01f842301ca00a452c844301be1e3c39680850b350116015803f084603940038f7300522964221835f06fe013404585110eba011434780fa808b00dc026808b00a200e60e0863e805300fc015846b006e001c026808b0ef200a47aa8bc51e9e14cc2f980fa806f001c0028259009a022c0158423007e1e0c2218053006e11ac52c87791eaa00e47b9823f01ca14cc2b083c9008a310c755859d1e9e052201cc02b007e00b43c18443006e29643c086b308d6014c1cb804d0116) (ReplayFast.packedGroup 6 0x4027800b001212fc00680050c5218fc6688c8519a61e04173859700410036001801100010026000804f000e000c006800910ba2f3c43f82f2801300242b08ee101020792006c0010936089c003800b024616a4033892513ae003a005c00700060004027800d10ba002c3de83c911c600142b0889b1b59002e00685a88007000c00c80030002002c00d80490026034c05a80408037000c0008049052600dc028803c8027000c0058007000201240098079040a1a3400d8d1f050230c473681410361006e001800100f2065c001800700021abc39a81890446341a009c0030002001c02481bd1cb2082478a80a909e5002e0018001000e0124046800b000a034c35b801f024e004c01b8217003608f43ef8f148037000c00c400b80060004024884900060004024800b002e39aa005c0030002013c00380490ac202bc04140078016006c00381e48037001c000800b009200cc00a822302d9001e2cb80068017001c0008049007a017c03e8131001a005c0028341003e02940058573024e390c03c851d0139005e0018001009200f402f807d039e264c04084af0002012400d80171c9234a46ca8ad71cf9006e0008049007a003471e8d1d1b122b5c72f40178002012401e81cf03160b3c25e80171a322eac6c28e4508920e242f88aec802f0004024803d039e062c1678acd19fa364433e8816800f001c000804909f1001e00d8001003a0014011804f004a00a403480270002001c00a8d0f017a357a003c02b1b92001c00b402980020b44014849d0057000405e809919c500a60278223193a015c6f140278ac233c402b8f44804b008c000804900be01f40b782230939008e00e800500360004024803d026239dc6fa800d0bfe062c7308e7f059e12f4130401d8002012400e803d02620d0473b401d81a604cc337401b80060004024897d1cd5006600080491091005e000804902e1004e00180051b8604ac08a401182260272002c017003200242b08ef10026006c067801b003200040248013002e013c00880051e0e056466e401b8036005c2b08001003200145ea81dd098e0a746dc401b9232005a00cc0190102249c00b40199282005e0098001009200f40258e4b1c76043c68d818b00f20b3c72b84bd002e020402188171ca5005e00080491ca9004e0018001037a242405f401180ba1a4a006c1ff0011002e03684128007000c006801902d9000e00880130bb6000c006800b00323ed401681c68023004400640138002000c009869901aa0032009c003000200342b181ab11ea00647754003801a0054001400d8026175c000804900c20032009c0010092003409b81ce801b03b40008049021e393c2af80651ca5002e0008049001a004c005803d002e073a005c0130212108c0054013802600643c640138002012400c86bc801b000402480ed0026004401e800d0011004e0768e4b0ac6006477a401181da00644a0400d8002012400b8e4a8013002400680110ac61584185801a80230004024830b021d00360068001009200f40ee85610ac600140048011098e0a74009801b9dfa165c77f40138ac202ac6ea4011809201bc01e400d8012000402480130ab20044006401380e2004c2b0839880270c2c5ea401180120004024803d012e158c2b080110156165c77e40119dfe006c5f7400f80ce0004018804905fe17b2006c001006201240de822a8013003400480190002012405a81ce801b00240008049039e002e00080490f72400c0b84009800201240e78561001600240008049039e158c2ac8c708017002c0048001009207940e7400b8012108c0008049039e00c400285630ac205c40e381770b4a05ac2c1809b1c4207742ab86ff00420fac1ef83db0f5900260008049039e002405e8561031d00260008049039e158409c40078ab215840c34005800201241c685611ada000402485970065000e00c80c100030004004800f001a000c0f481b90576269c00240038012003c006821f0002079c0058003020208dc003400f80120004122800b05860022005c0010012079c385800f0022002c08082371161002e37380088007002c00181ef000100461888252801f0004004870b0016000c017400d8016000c0048001036e0724105400b80160022003c9ef11620a94003400b859a0002004c05b0001001e00281ed0ad605ec20f822f10e500160228a3f083e26c2000c00f0dde000400581c0800300140048001004603ec31f801d0ede110c1b0835f0766106408f8b11000e004a005c0090002018c0fa81f9001a004c10682e512420404195809080030014000800b00563802000c001000a008c0434001801e1bbc002800106c6008c07d800b038201440c9803f011d002e004800b1ee6004a007c0090016004c00083631ee606ea005c01100161bbc0e0800d800a0004011800f01f5002e0058005001200041b1802301f606ec006800f80a2015c0c9400d81022f22005c00900020d8c008800f0016003401280cd037500963778c028023001401182af01f500160128027002200146204011802234c2002c6ef0009009e0128e83000a009401180fb1d421bbc62083b5004a008c0928dfd000203ec01386150325009e01286ef1882002440980b680130094004810300e900260138075001200a2015c001004603ec3478d7c805306fc000802301f6)) (q (ReplayFast.packedGroup 2 0x2c01e800f021e062c1678005002e00240018007097e0982007c0010092002c479803c801b0004024800b007a001c091803103fe03cc087400b8ac20004004800b009e001c02486af0e6a02240c4808280170004024801501050026004805500120004024803d00be01f40ad4009800201240c880070006) (ReplayFast.packedGroup 0 0xd00020124005800f000a005c73080010092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29082 : (runProg 6 (evenMask 217) (s29082,get4 s29082 0) p29082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h66 h74 h75 h85 h89 h98 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29082 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4822,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1036,Z6026,Z1036,Z1036⟩,⟨(R u48 Z2038 48),(R Z6903 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,Z7419,Z2984,Z2984⟩⟩,⟨⟨Z287,Z5107,Z287,Z287⟩,⟨Z1327,(R Z6230 u74 74),Z1327,Z1327⟩,⟨Z2236,(R (R Z7037 u74 74) u75 75),Z2236,Z2236⟩,⟨(R Z3236 u59 59),(R Z7579 u89 89),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z519,Z5306,Z519,Z519⟩,⟨(R u96 Z1556 96),(R Z6524 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R Z7790 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6753 u74 74) u89 89),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2673 116),(R Z7304 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4915,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1127 85),Z6076,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2076 112),Z6933,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3043,(R Z7480 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5146,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1385 u59 59),Z6298,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2273 112),(R Z7077 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3318,(R Z7613 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z617 u74 74),Z5505,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z6600,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R (R Z7210 u74 74) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3510,(R Z7815 u59 59),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5816,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6779,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2807,(R Z7329 u75 75),Z2807,Z2807⟩,Z3825⟩⟩,⟨⟨⟨Z176,Z5016,Z176,Z176⟩,⟨(R u85 Z1190 85),(R Z6126 u89 89),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2135 u97 97),Z6964,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3105,(R (R Z7517 u89 89) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z353,Z5223,Z353,Z353⟩,⟨(R u96 Z1446 96),Z6365,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,Z7103,Z2314,Z2314⟩,⟨Z3341,(R (R Z7700 u89 89) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z656,Z5584,Z656,Z656⟩,⟨(R u96 Z1647 96),Z6650,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3595,(R (R Z7846 u59 59) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5865,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1957 98),Z6811,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2836 u117 117),(R Z7369 u75 75),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5063,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),(R Z6178 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2185 u74 74),(R Z7007 u59 59),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3166,(R Z7544 u59 59),Z3166,Z3166⟩⟩,⟨⟨Z405,Z5262,Z405,Z405⟩,⟨(R u85 Z1506 85),Z6422,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2343,Z7149,Z2343,Z2343⟩,⟨Z3418,(R (R (R Z7725 u59 59) u89 89) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z688,Z5679,Z688,Z688⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6717,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7273 u74 74) u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3656⟩,⟨⟨Z997,Z5970,Z997,Z997⟩,⟨Z2010,Z6860,Z2010,Z2010⟩,⟨Z2946,(R Z7396 u75 75),Z2946,Z2946⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4853,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u85 Z1082 85),(R Z6036 u74 74),(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R u48 Z2045 48),(R Z6909 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2994 u114 114),(R (R Z7439 u89 89) u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z295 u66 66),Z5126,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6260 u75 75),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2240 u75 75),(R Z7045 u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3261,Z7597,Z3261,Z3261⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5368,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z6570,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7183 u74 74) u75 75) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3463,(R Z7794 u59 59),Z3463,Z3463⟩⟩,⟨⟨Z748,Z5743,Z748,Z748⟩,⟨(R u98 Z1848 98),(R (R Z6759 u74 74) u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7312 u75 75),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3719⟩⟩,⟨⟨⟨Z156,Z4929,Z156,Z156⟩,⟨Z1167,Z6092,Z1167,Z1167⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6946,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3048,(R Z7490 u89 89),Z3048,Z3048⟩⟩,⟨⟨Z333,Z5167,Z333,Z333⟩,⟨(R Z1408 u89 89),Z6320,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2281 112),(R Z7084 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3322,Z7617,Z3322,Z3322⟩⟩,⟨⟨Z628,Z5524,Z628,Z628⟩,⟨(R u96 Z1605 96),Z6616,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R Z7214 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3533,(R Z7824 u118 118),Z3533,Z3533⟩⟩,⟨⟨Z883,Z5827,Z883,Z883⟩,⟨(R (R Z1918 u97 97) u117 117),Z6793,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2812 u51 51),(R (R Z7345 u75 75) u89 89),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3830⟩⟩,⟨⟨⟨Z187,Z5042,Z187,Z187⟩,⟨(R u32 Z1209 32),Z6140,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2146,Z6970,Z2146,Z2146⟩,⟨Z3121,(R Z7521 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z366,Z5231,Z366,Z366⟩,⟨(R u96 Z1456 96),Z6370,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2329,(R Z7120 u89 89),Z2329,Z2329⟩,⟨Z3375,(R Z7704 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z665,Z5603,Z665,Z665⟩,⟨(R u96 Z1651 96),(R Z6678 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R Z7257 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3615,Z7850,Z3615,Z3615⟩⟩,⟨⟨Z968,Z5871,Z968,Z968⟩,⟨Z1977,(R Z6816 u59 59),Z1977,Z1977⟩,⟨(R Z2865 u52 52),(R (R Z7375 u59 59) u75 75),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3871⟩⟩,⟨⟨⟨Z247,Z5067,Z247,Z247⟩,⟨Z1255,(R (R Z6190 u74 74) u89 89),Z1255,Z1255⟩,⟨Z2202,(R Z7017 u118 118),Z2202,Z2202⟩,⟨Z3184,Z7549,Z3184,Z3184⟩⟩,⟨⟨Z472,Z5266,Z472,Z472⟩,⟨(R u32 Z1520 32),Z6440,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2347,Z7155,Z2347,Z2347⟩,⟨Z3427,(R Z7729 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z697,Z5685,Z697,Z697⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6724,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7283 u74 74) u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3665⟩,⟨⟨Z1017,(R Z5986 u89 89),Z1017,Z1017⟩,⟨Z2017,Z6866,Z2017,Z2017⟩,⟨(R u50 Z2960 50),Z7402,(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z6050,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R u112 Z2058 112),(R (R Z6915 u59 59) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,Z7458,Z3026,Z3026⟩⟩,⟨⟨Z300,Z5137,Z300,Z300⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6280 u75 75),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R Z7050 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7602,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z567,Z5427,Z567,Z567⟩,⟨(R u32 Z1576 32),(R Z6584 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z7189 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3498,Z7800,Z3498,Z3498⟩⟩,⟨⟨(R Z773 u75 75),Z5749,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6765 u75 75),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2748,(R Z7317 u75 75),Z2748,Z2748⟩,Z3760⟩⟩,⟨⟨⟨Z160,Z4974,Z160,Z160⟩,⟨(R u85 Z1177 85),(R Z6102 u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2115,Z6952,Z2115,Z2115⟩,⟨(R Z3075 u59 59),(R Z7496 u118 118),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z345,Z5185,Z345,Z345⟩,⟨(R u32 Z1425 32),Z6336,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z7090 u118 118),Z2295,Z2295⟩,⟨Z3326,(R Z7626 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5551,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R Z6624 u59 59),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7220 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3557,(R Z7828 u59 59),Z3557,Z3557⟩⟩,⟨⟨(R Z904 u17 17),Z5833,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6799,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2822,(R (R (R Z7351 u59 59) u75 75) u89 89),Z2822,Z2822⟩,Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5053,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1219 32),Z6156,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2162 u34 34),(R (R Z6987 u89 89) u118 118),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3152 u117 117),Z7535,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z378,Z5241,Z378,Z378⟩,⟨Z1473,Z6387,Z1473,Z1473⟩,⟨Z2334,(R (R Z7126 u59 59) u89 89),Z2334,Z2334⟩,⟨Z3393,(R Z7709 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z669,Z5640,Z669,Z669⟩,⟨(R u96 Z1655 96),(R Z6688 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R Z7262 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3619⟩,⟨⟨(R Z984 u81 81),Z5954,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1990,(R Z6836 u89 89),Z1990,Z1990⟩,⟨(R Z2890 u118 118),(R (R Z7388 u75 75) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3875⟩⟩,⟨⟨⟨Z267,Z5071,Z267,Z267⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6202 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2214 u59 59),(R Z7028 u118 118),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3207,(R (R Z7559 u59 59) u118 118),Z3207,Z3207⟩⟩,⟨⟨Z476,Z5286,Z476,Z476⟩,⟨(R u32 Z1532 32),(R Z6498 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R (R Z7165 u59 59) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z7771 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z721,Z5700,Z721,Z721⟩,⟨Z1800,(R Z6731 u74 74),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z7287 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩,⟨⟨(R u116 Z1024 116),Z5998,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2022,(R Z6879 u59 59),Z2022,Z2022⟩,⟨(R u50 Z2964 50),Z7407,(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4903,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1121,Z6066,Z1121,Z1121⟩,⟨(R u112 Z2067 112),(R (R Z6927 u75 75) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R Z7469 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z320,Z5142,Z320,Z320⟩,⟨Z1363,(R (R Z6288 u59 59) u75 75),Z1363,Z1363⟩,⟨(R u48 Z2259 48),(R (R Z7063 u75 75) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7607 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5473,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1581 32),Z6592,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3505,(R Z7809 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5794,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1863 116),(R Z6771 u75 75),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2787,(R Z7324 u75 75),Z2787,Z2787⟩,Z3764⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4994,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u85 Z1186 85),Z6114,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2130 u97 97),(R Z6957 u59 59),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3081,Z7500,Z3081,Z3081⟩⟩,⟨⟨Z349,Z5197,Z349,Z349⟩,⟨(R u32 Z1432 32),(R Z6344 u59 59),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,Z7094,Z2306,Z2306⟩,⟨Z3333,Z7631,Z3333,Z3333⟩⟩,⟨⟨Z650,Z5563,Z650,Z650⟩,⟨(R u96 Z1643 96),Z6640,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),(R Z7226 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3564,(R Z7832 u59 59),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5849,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1950 u34 34),(R Z6804 u59 59),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2832,(R (R Z7365 u75 75) u118 118),Z2832,Z2832⟩,Z3861⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5059,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1235 96),Z6168,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2168,Z7002,Z2168,Z2168⟩,⟨(R Z3157 u117 117),Z7539,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z385,Z5258,Z385,Z385⟩,⟨Z1485,(R Z6406 u89 89),Z1485,Z1485⟩,⟨Z2339,Z7142,Z2339,Z2339⟩,⟨Z3399,(R Z7715 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z677,Z5652,Z677,Z677⟩,⟨(R u98 Z1749 98),(R Z6704 u59 59),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2487 112),(R (R Z7267 u74 74) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3647⟩,⟨⟨Z989,(R Z5962 u74 74),Z989,Z989⟩,⟨Z1996,(R Z6854 u59 59),Z1996,Z1996⟩,⟨(R u113 Z2930 113),(R Z7392 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3879⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5097,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1313,(R Z6218 u74 74),Z1313,Z1313⟩,⟨Z2226,(R Z7032 u59 59),Z2226,Z2226⟩,⟨Z3226,Z7563,Z3226,Z3226⟩⟩,⟨⟨(R Z481 u9 9),Z5298,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1546 96),(R Z6506 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z7170 u59 59),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3441,(R Z7777 u118 118),Z3441,Z3441⟩⟩,⟨⟨Z736,Z5706,Z736,Z736⟩,⟨(R Z1814 u97 97),(R Z6746 u59 59),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 Z2660 116),(R (R Z7292 u59 59) u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3699⟩,⟨⟨Z1029,Z6014,Z1029,Z1029⟩,⟨Z2026,(R Z6884 u74 74),Z2026,Z2026⟩,⟨Z2975,(R Z7412 u89 89),Z2975,Z2975⟩,Z4814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u85 Z1070 85),Z6030,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2039 48),(R Z6904 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,Z7420,Z2985,Z2985⟩⟩,⟨⟨Z289,Z5110,Z289,Z289⟩,⟨Z1333,(R Z6240 u75 75),Z1333,Z1333⟩,⟨(R Z2237 u75 75),(R Z7039 u74 74),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3248,(R Z7581 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z522,Z5309,Z522,Z522⟩,⟨(R u96 Z1557 96),(R (R Z6526 u59 59) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R (R Z7179 u74 74) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7791,Z3452,Z3452⟩⟩,⟨⟨Z741,Z5730,Z741,Z741⟩,⟨(R u98 Z1845 98),(R Z6755 u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2674 116),(R Z7307 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3708⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4916,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1129 85),(R Z6084 u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨Z3044,(R (R Z7481 u59 59) u118 118),Z3044,Z3044⟩⟩,⟨⟨Z330,Z5147,Z330,Z330⟩,⟨Z1395,(R Z6306 u89 89),Z1395,Z1395⟩,⟨(R u112 Z2274 112),(R Z7080 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3319,Z7614,Z3319,Z3319⟩⟩,⟨⟨Z618,Z5506,Z618,Z618⟩,⟨(R u96 Z1602 96),Z6602,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R Z7211 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3512,Z7816,Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5823,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6780,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7330 u59 59) u75 75),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3827⟩⟩,⟨⟨⟨Z177,Z5028,Z177,Z177⟩,⟨Z1191,Z6134,Z1191,Z1191⟩,⟨Z2136,(R Z6966 u118 118),Z2136,Z2136⟩,⟨Z3108,(R Z7518 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z354,Z5224,Z354,Z354⟩,⟨(R u96 Z1450 96),Z6366,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,Z7104,Z2315,Z2315⟩,⟨Z3351,(R Z7701 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z657,Z5586,Z657,Z657⟩,⟨(R u96 Z1648 96),Z6652,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3596,(R Z7847 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5868,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1963 98),(R Z6813 u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2837 u117 117),(R Z7370 u75 75),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5064,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u96 Z1244 96),(R Z6179 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,Z7008,Z2189,Z2189⟩,⟨Z3176,Z7545,Z3176,Z3176⟩⟩,⟨⟨(R u65 Z450 65),Z5263,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1507 85),(R Z6430 u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2344,(R Z7150 u59 59),Z2344,Z2344⟩,⟨Z3420,(R (R Z7726 u89 89) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z689,Z5681,Z689,Z689⟩,⟨Z1765,Z6718,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7274 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3660⟩,⟨⟨(R Z1014 u52 52),Z5974,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2014,(R Z6861 u59 59),Z2014,Z2014⟩,⟨(R u50 Z2957 50),(R (R Z7397 u59 59) u75 75),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R Z6040 u75 75),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u48 Z2047 48),(R Z6910 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2996 u114 114),(R Z7441 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z296 u66 66),Z5127,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1355 u89 89),(R Z6264 u75 75),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2241 u75 75),(R Z7046 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3262,Z7598,Z3262,Z3262⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5389,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z6572,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R (R Z7184 u74 74) u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3465,Z7795,Z3465,Z3465⟩⟩,⟨⟨Z749,Z5744,Z749,Z749⟩,⟨(R u116 Z1850 116),(R Z6761 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7313 u75 75),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3756⟩⟩,⟨⟨⟨Z157,Z4931,Z157,Z157⟩,⟨Z1168,(R Z6094 u59 59),Z1168,Z1168⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6948 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3049,Z7492,Z3049,Z3049⟩⟩,⟨⟨Z336,Z5178,Z336,Z336⟩,⟨(R (R Z1409 u75 75) u89 89),Z6324,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2285 112),Z7086,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3323,(R Z7623 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z634,Z5537,Z634,Z634⟩,⟨(R u96 Z1606 96),Z6618,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R (R Z7216 u74 74) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3540,(R (R Z7825 u59 59) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u50 Z898 50),Z5828,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1919 u97 97),(R Z6795 u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7346 u75 75) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3831⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5047,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1215 32),Z6142,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2152,(R Z6983 u89 89),Z2152,Z2152⟩,⟨(R (R Z3130 u53 53) u57 57),Z7531,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z374,Z5234,Z374,Z374⟩,⟨(R u96 Z1457 96),Z6374,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2330,(R (R Z7123 u89 89) u118 118),Z2330,Z2330⟩,⟨Z3384,(R Z7705 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z666,Z5624,Z666,Z666⟩,⟨(R u96 Z1652 96),(R Z6680 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),(R Z7258 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3616⟩,⟨⟨Z979,Z5872,Z979,Z979⟩,⟨Z1978,Z6817,Z1978,Z1978⟩,⟨(R Z2866 u52 52),(R (R Z7378 u75 75) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3872⟩⟩,⟨⟨⟨Z261,Z5068,Z261,Z261⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6192 u74 74) u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2204,Z7019,Z2204,Z2204⟩,⟨Z3190,(R Z7550 u59 59),Z3190,Z3190⟩⟩,⟨⟨Z473,Z5267,Z473,Z473⟩,⟨(R u32 Z1522 32),(R Z6442 u59 59),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),(R Z7156 u59 59),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,(R (R Z7730 u59 59) u89 89),Z3428,Z3428⟩⟩,⟨⟨Z705,Z5692,Z705,Z705⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6726 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7284 u74 74) u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3666⟩,⟨⟨Z1018,(R Z5988 u89 89),Z1018,Z1018⟩,⟨Z2018,(R Z6867 u59 59),Z2018,Z2018⟩,⟨(R u50 Z2961 50),Z7403,(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z6052,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z6919 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,(R Z7463 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z308,Z5138,Z308,Z308⟩,⟨(R Z1359 u74 74),(R Z6282 u75 75),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2249 48),(R (R Z7051 u59 59) u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7603 u59 59),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z588,Z5429,Z588,Z588⟩,⟨(R u32 Z1578 32),Z6586,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R Z7193 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,(R Z7801 u59 59),Z3500,Z3500⟩⟩,⟨⟨Z774,Z5785,Z774,Z774⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6766 u75 75),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z2749,(R (R Z7318 u59 59) u75 75),Z2749,Z2749⟩,Z3761⟩⟩,⟨⟨⟨Z161,Z4979,Z161,Z161⟩,⟨(R u85 Z1178 85),(R Z6104 u74 74),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2116,(R Z6954 u118 118),Z2116,Z2116⟩,⟨(R (R Z3077 u52 52) u59 59),Z7497,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z346,Z5186,Z346,Z346⟩,⟨(R u32 Z1426 32),Z6338,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2303,Z7091,Z2303,Z2303⟩,⟨Z3327,Z7627,Z3327,Z3327⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5558,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),(R Z6634 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2458 48),(R (R Z7222 u74 74) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3559,Z7829,Z3559,Z3559⟩⟩,⟨⟨Z920,Z5834,Z920,Z920⟩,⟨Z1924,(R Z6801 u118 118),Z1924,Z1924⟩,⟨Z2823,(R (R Z7352 u75 75) u89 89),Z2823,Z2823⟩,Z3858⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5056,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1221 32),(R Z6162 u59 59),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2164 98),(R Z6989 u89 89),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3153 u117 117),Z7536,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z379,Z5242,Z379,Z379⟩,⟨Z1476,Z6388,Z1476,Z1476⟩,⟨Z2335,(R Z7127 u89 89),Z2335,Z2335⟩,⟨Z3394,(R (R Z7710 u59 59) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z670,Z5641,Z670,Z670⟩,⟨(R u96 Z1656 96),Z6692,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),(R (R Z7263 u59 59) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3620⟩,⟨⟨(R Z985 u81 81),Z5956,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1991,Z6848,Z1991,Z1991⟩,⟨(R u113 Z2921 113),(R (R Z7389 u75 75) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5072,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1307,(R Z6206 u74 74),Z1307,Z1307⟩,⟨Z2217,(R (R Z7029 u59 59) u118 118),Z2217,Z2217⟩,⟨(R Z3208 u118 118),(R Z7560 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z478,Z5287,Z478,Z478⟩,⟨(R u32 Z1533 32),(R Z6500 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),Z7167,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,Z7772,Z3436,Z3436⟩⟩,⟨⟨(R Z723 u74 74),Z5702,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1808,Z6734,Z1808,Z1808⟩,⟨(R u113 Z2615 113),(R (R Z7288 u59 59) u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩,⟨⟨(R u116 Z1025 116),Z6002,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2023,(R Z6881 u59 59),Z2023,Z2023⟩,⟨Z2965,Z7408,Z2965,Z2965⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4904,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),Z6068,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2070 112),(R Z6929 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,Z7471,Z3037,Z3037⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5143,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1371,(R Z6290 u75 75),Z1371,Z1371⟩,⟨(R u48 Z2260 48),(R Z7065 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7608,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5480,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1582 32),(R Z6594 u59 59),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z7206 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,(R (R Z7810 u59 59) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5813,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,(R Z6772 u75 75),Z1871,Z1871⟩,⟨Z2795,(R Z7325 u75 75),Z2795,Z2795⟩,Z3821⟩⟩,⟨⟨⟨Z173,Z4997,Z173,Z173⟩,⟨(R u85 Z1187 85),Z6116,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2131 u97 97),Z6958,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u116 Z3086 116),(R Z7513 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z350,Z5203,Z350,Z350⟩,⟨(R u96 Z1440 96),Z6348,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,Z7098,Z2311,Z2311⟩,⟨Z3335,(R Z7632 u59 59),Z3335,Z3335⟩⟩,⟨⟨Z651,Z5564,Z651,Z651⟩,⟨(R u96 Z1644 96),Z6642,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3566,(R Z7843 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5852,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1951 98),Z6805,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2833,(R Z7366 u75 75),Z2833,Z2833⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5060,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),(R (R Z6172 u74 74) u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2170 98),(R Z7004 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3158,(R Z7541 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z401,Z5259,Z401,Z401⟩,⟨(R Z1490 u21 21),Z6414,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2340,(R Z7143 u59 59),Z2340,Z2340⟩,⟨Z3412,(R (R Z7716 u59 59) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z678,Z5658,Z678,Z678⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6710 u59 59),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),(R Z7268 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3649⟩,⟨⟨Z990,(R Z5964 u74 74),Z990,Z990⟩,⟨Z2004,Z6856,Z2004,Z2004⟩,⟨(R u113 Z2933 113),(R (R Z7393 u59 59) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3880⟩⟩,⟨⟨⟨Z276,Z5102,Z276,Z276⟩,⟨Z1315,(R Z6220 u74 74),Z1315,Z1315⟩,⟨Z2227,(R Z7034 u59 59),Z2227,Z2227⟩,⟨(R Z3233 u59 59),(R Z7564 u59 59),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R Z483 u9 9),Z5303,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1547 96),(R Z6508 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z7171,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3445,(R Z7780 u59 59),Z3445,Z3445⟩⟩,⟨⟨Z737,Z5707,Z737,Z737⟩,⟨(R Z1815 u97 97),(R (R Z6748 u74 74) u75 75),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 Z2664 116),(R Z7293 u75 75),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3701⟩,⟨⟨(R u116 Z1030 116),Z6016,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2027,Z6892,Z2027,Z2027⟩,⟨Z2978,Z7414,Z2978,Z2978⟩,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1071 85),Z6032,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R u48 Z2041 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,(R Z7421 u59 59),Z2988,Z2988⟩⟩,⟨⟨Z293,Z5121,Z293,Z293⟩,⟨Z1348,(R Z6244 u75 75),Z1348,Z1348⟩,⟨(R Z2238 u75 75),(R (R Z7042 u74 74) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3256,(R (R Z7583 u89 89) u118 118),Z3256,Z3256⟩⟩,⟨⟨Z531,Z5312,Z531,Z531⟩,⟨(R u96 Z1558 96),(R (R Z6528 u59 59) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R (R Z7180 u74 74) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R Z7792 u59 59),Z3454,Z3454⟩⟩,⟨⟨Z742,Z5731,Z742,Z742⟩,⟨(R u98 Z1846 98),(R Z6756 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R Z7309 u75 75) u89 89),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4924,Z141,Z141⟩,⟨(R Z1147 u118 118),Z6088,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2084,(R Z6941 u118 118),Z2084,Z2084⟩,⟨Z3046,Z7483,Z3046,Z3046⟩⟩,⟨⟨Z331,Z5152,Z331,Z331⟩,⟨Z1404,(R Z6308 u89 89),Z1404,Z1404⟩,⟨(R u112 Z2279 112),Z7081,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3320,Z7615,Z3320,Z3320⟩⟩,⟨⟨Z621,Z5508,Z621,Z621⟩,⟨(R u96 Z1603 96),(R Z6612 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R Z7212 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3514,(R Z7817 u59 59),Z3514,Z3514⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5824,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6790,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7331 u75 75),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3828⟩⟩,⟨⟨⟨Z185,Z5030,Z185,Z185⟩,⟨Z1193,Z6136,Z1193,Z1193⟩,⟨Z2140,Z6967,Z2140,Z2140⟩,⟨Z3109,(R Z7519 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z356,Z5227,Z356,Z356⟩,⟨(R u96 Z1451 96),Z6367,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,(R Z7105 u59 59),Z2326,Z2326⟩,⟨Z3352,(R Z7702 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z660,Z5592,Z660,Z660⟩,⟨(R u96 Z1649 96),(R Z6674 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3613,(R (R Z7848 u59 59) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5869,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1968 98),Z6814,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2839 u117 117),(R (R Z7372 u75 75) u118 118),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z3869⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5065,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1245 96),(R Z6182 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2191,(R Z7011 u118 118),Z2191,Z2191⟩,⟨Z3181,(R Z7547 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5264,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u85 Z1512 85),(R Z6432 u118 118),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2345,Z7151,Z2345,Z2345⟩,⟨Z3422,(R Z7727 u89 89),Z3422,Z3422⟩⟩,⟨⟨Z694,Z5682,Z694,Z694⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6720 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7275 u74 74),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3661⟩,⟨⟨(R Z1015 u52 52),Z5978,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2015,(R Z6864 u118 118),Z2015,Z2015⟩,⟨Z2958,Z7398,Z2958,Z2958⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z6042,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),(R (R Z6912 u74 74) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2997 u114 114),(R (R Z7442 u59 59) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z5129,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6274 u75 75) u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2242,(R (R Z7048 u74 74) u118 118),Z2242,Z2242⟩,⟨Z3264,(R Z7600 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5414,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z6574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R (R Z7185 u74 74) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3488,(R Z7796 u59 59),Z3488,Z3488⟩⟩,⟨⟨Z766,Z5745,Z766,Z766⟩,⟨(R u116 Z1852 116),(R (R Z6762 u59 59) u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7315 u75 75) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3758⟩⟩,⟨⟨⟨Z158,Z4932,Z158,Z158⟩,⟨(R Z1172 u21 21),Z6098,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2110,Z6950,Z2110,Z2110⟩,⟨Z3050,Z7493,Z3050,Z3050⟩⟩,⟨⟨Z343,Z5183,Z343,Z343⟩,⟨(R Z1411 u75 75),(R Z6330 u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2286 112),Z7087,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3324,(R Z7624 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5540,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z6620,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R Z7218 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3553,(R Z7826 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u50 Z899 50),Z5830,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6797,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2818,(R (R (R Z7348 u75 75) u89 89) u118 118),Z2818,Z2818⟩,Z3832⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5050,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1216 32),(R Z6150 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2155,(R Z6984 u89 89),Z2155,Z2155⟩,⟨(R (R Z3131 u53 53) u57 57),Z7532,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z375,Z5235,Z375,Z375⟩,⟨(R u96 Z1458 96),(R Z6384 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2332,(R Z7124 u89 89),Z2332,Z2332⟩,⟨Z3385,(R (R Z7707 u89 89) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z667,Z5630,Z667,Z667⟩,⟨(R u96 Z1653 96),(R (R Z6684 u59 59) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),(R (R Z7260 u74 74) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3617⟩,⟨⟨Z981,Z5883,Z981,Z981⟩,⟨Z1980,(R Z6830 u89 89),Z1980,Z1980⟩,⟨(R u116 Z2872 116),(R Z7380 u75 75),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3873⟩⟩,⟨⟨⟨Z262,Z5069,Z262,Z262⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6198 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2207,(R Z7020 u59 59),Z2207,Z2207⟩,⟨(R Z3205 u118 118),Z7551,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z474,Z5272,Z474,Z474⟩,⟨(R u32 Z1523 32),(R Z6444 u59 59),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),(R Z7163 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3430,(R Z7731 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z706,Z5693,Z706,Z706⟩,⟨Z1796,Z6728,Z1796,Z1796⟩,⟨(R u113 Z2612 113),(R (R (R Z7285 u59 59) u74 74) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3668⟩,⟨⟨(R u116 Z1019 116),Z5994,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2019,(R Z6875 u118 118),Z2019,Z2019⟩,⟨Z2962,Z7404,Z2962,Z2962⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4900,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z6058 u89 89),Z1114,Z1114⟩,⟨(R u112 Z2064 112),(R (R Z6921 u75 75) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,Z7465,Z3032,Z3032⟩⟩,⟨⟨Z309,Z5140,Z309,Z309⟩,⟨Z1360,(R Z6284 u75 75),Z1360,Z1360⟩,⟨(R u48 Z2254 48),(R Z7055 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7604,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z590,Z5453,Z590,Z590⟩,⟨(R u32 Z1579 32),Z6588,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),(R (R Z7197 u74 74) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,Z7802,Z3501,Z3501⟩⟩,⟨⟨(R Z775 u75 75),Z5788,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u98 Z1859 98),(R (R Z6768 u75 75) u89 89),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2750,(R Z7319 u75 75),Z2750,Z2750⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4985,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1181,(R Z6108 u75 75),Z1181,Z1181⟩,⟨Z2119,Z6955,Z2119,Z2119⟩,⟨(R Z3078 u52 52),Z7498,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z347,Z5189,Z347,Z347⟩,⟨(R u32 Z1430 32),Z6340,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2304,Z7092,Z2304,Z2304⟩,⟨Z3328,(R Z7628 u59 59),Z3328,Z3328⟩⟩,⟨⟨Z645,Z5560,Z645,Z645⟩,⟨(R u32 Z1636 32),Z6637,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),(R Z7223 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3560,(R Z7830 u59 59),Z3560,Z3560⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5835,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1934,Z6802,Z1934,Z1934⟩,⟨Z2830,(R Z7362 u75 75),Z2830,Z2830⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5057,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),(R Z6164 u59 59),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,(R (R Z6990 u59 59) u89 89),Z2165,Z2165⟩,⟨(R Z3155 u117 117),(R Z7537 u59 59),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z380,Z5250,Z380,Z380⟩,⟨Z1479,Z6392,Z1479,Z1479⟩,⟨Z2336,Z7137,Z2336,Z2336⟩,⟨Z3395,(R Z7711 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z671,Z5648,Z671,Z671⟩,⟨(R u96 Z1657 96),(R Z6696 u59 59),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R Z7264 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3644⟩,⟨⟨(R Z986 u81 81),Z5958,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1993,(R Z6851 u118 118),Z1993,Z1993⟩,⟨(R u113 Z2924 113),(R (R (R Z7390 u59 59) u75 75) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3877⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5077,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1309,(R (R Z6214 u74 74) u118 118),Z1309,Z1309⟩,⟨Z2218,(R Z7030 u118 118),Z2218,Z2218⟩,⟨(R Z3210 u118 118),Z7561,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z479,Z5288,Z479,Z479⟩,⟨(R u32 Z1534 32),(R Z6502 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z7168 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,Z7773,Z3437,Z3437⟩⟩,⟨⟨Z724,Z5703,Z724,Z724⟩,⟨Z1809,Z6741,Z1809,Z1809⟩,⟨(R u113 Z2616 113),(R (R Z7290 u59 59) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩,⟨⟨Z1027,Z6004,Z1027,Z1027⟩,⟨Z2024,Z6882,Z2024,Z2024⟩,⟨(R u50 Z2966 50),(R Z7409 u59 59),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4909,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1124 85),Z6070,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2071 112),(R (R Z6930 u59 59) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3041,(R Z7472 u59 59),Z3041,Z3041⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5144,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1374,(R Z6292 u75 75),Z1374,Z1374⟩,⟨(R u48 Z2261 48),(R (R Z7066 u59 59) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7609,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5483,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1599 96),(R Z6596 u59 59),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R Z7207 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3508,(R Z7811 u118 118),Z3508,Z3508⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5814,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,(R (R Z6774 u75 75) u118 118),Z1873,Z1873⟩,⟨Z2796,(R (R Z7327 u75 75) u118 118),Z2796,Z2796⟩,Z3823⟩⟩,⟨⟨⟨Z174,Z5001,Z174,Z174⟩,⟨(R u85 Z1188 85),Z6118,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2133 u97 97),(R Z6960 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u116 Z3087 116),(R Z7514 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z351,Z5211,Z351,Z351⟩,⟨(R u96 Z1444 96),Z6350,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,Z7099,Z2312,Z2312⟩,⟨Z3337,(R Z7697 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z652,Z5582,Z652,Z652⟩,⟨(R u96 Z1645 96),(R Z6646 u59 59),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,(R (R Z7844 u59 59) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z936,Z5859,Z936,Z936⟩,⟨Z1954,(R Z6807 u89 89),Z1954,Z1954⟩,⟨(R Z2834 u117 117),(R Z7367 u75 75),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5061,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),(R Z6174 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2176 98),Z7005,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3163,Z7542,Z3163,Z3163⟩⟩,⟨⟨Z403,Z5260,Z403,Z403⟩,⟨(R u85 Z1500 85),Z6418,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2341,Z7144,Z2341,Z2341⟩,⟨Z3415,(R (R Z7723 u89 89) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z679,Z5661,Z679,Z679⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6712 u59 59),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R Z7269 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3651⟩,⟨⟨Z992,(R Z5966 u75 75),Z992,Z992⟩,⟨Z2006,(R Z6858 u118 118),Z2006,Z2006⟩,⟨(R u113 Z2936 113),(R Z7394 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3881⟩⟩,⟨⟨⟨Z281,Z5103,Z281,Z281⟩,⟨Z1316,(R Z6224 u74 74),Z1316,Z1316⟩,⟨Z2229,Z7035,Z2229,Z2229⟩,⟨(R Z3234 u59 59),Z7565,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R Z484 u9 9),Z5304,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6514 u89 89) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R (R Z7174 u74 74) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3446,(R Z7788 u118 118),Z3446,Z3446⟩⟩,⟨⟨Z738,Z5712,Z738,Z738⟩,⟨(R Z1817 u97 97),(R Z6750 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 Z2671 116),(R Z7294 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3703⟩,⟨⟨(R u116 Z1031 116),Z6020,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2028,(R Z6899 u59 59),Z2028,Z2028⟩,⟨Z2979,Z7416,Z2979,Z2979⟩,Z4818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4851,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u85 Z1076 85),(R Z6034 u74 74),(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R u48 Z2044 48),(R Z6908 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2993 u114 114),(R Z7435 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z294 u66 66),Z5123,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1351,(R (R Z6252 u75 75) u89 89),Z1351,Z1351⟩,⟨(R Z2239 u75 75),(R Z7044 u74 74),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3260,(R Z7585 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5362,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6530 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),(R (R Z7181 u74 74) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3460,Z7793,Z3460,Z3460⟩⟩,⟨⟨Z747,Z5733,Z747,Z747⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6757 u74 74),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7311 u75 75),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3716⟩⟩,⟨⟨⟨Z152,Z4926,Z152,Z152⟩,⟨Z1148,Z6090,Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6944 u59 59),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3047,(R Z7486 u59 59),Z3047,Z3047⟩⟩,⟨⟨Z332,Z5164,Z332,Z332⟩,⟨(R (R Z1407 u75 75) u89 89),Z6314,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2280 112),Z7082,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3321,(R Z7616 u59 59),Z3321,Z3321⟩⟩,⟨⟨Z622,Z5513,Z622,Z622⟩,⟨(R u96 Z1604 96),Z6614,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R (R Z7213 u59 59) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3528,(R Z7823 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5826,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,(R Z6791 u59 59),Z1899,Z1899⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7344 u75 75) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3829⟩⟩,⟨⟨⟨Z186,Z5031,Z186,Z186⟩,⟨Z1199,Z6138,Z1199,Z1199⟩,⟨Z2143,Z6968,Z2143,Z2143⟩,⟨Z3115,(R (R Z7520 u59 59) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z357,Z5230,Z357,Z357⟩,⟨(R u96 Z1452 96),Z6368,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,(R Z7119 u89 89),Z2327,Z2327⟩,⟨Z3372,(R (R Z7703 u59 59) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z663,Z5597,Z663,Z663⟩,⟨(R u96 Z1650 96),(R Z6676 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7246 u59 59) u74 74) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3614,(R Z7849 u59 59),Z3614,Z3614⟩⟩,⟨⟨Z967,Z5870,Z967,Z967⟩,⟨(R Z1974 u118 118),Z6815,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2840,(R Z7374 u75 75),Z2840,Z2840⟩,Z3870⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5066,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u96 Z1247 96),(R Z6184 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2200,Z7013,Z2200,Z2200⟩,⟨Z3182,Z7548,Z3182,Z3182⟩⟩,⟨⟨Z471,Z5265,Z471,Z471⟩,⟨(R Z1515 u89 89),Z6436,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2346,(R Z7153 u118 118),Z2346,Z2346⟩,⟨Z3424,(R (R Z7728 u59 59) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z695,Z5683,Z695,Z695⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6722,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z7276 u59 59) u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3663⟩,⟨⟨Z1016,Z5980,Z1016,Z1016⟩,⟨Z2016,Z6865,Z2016,Z2016⟩,⟨Z2959,(R Z7400 u89 89),Z2959,Z2959⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z6046,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),(R Z6914 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2998 u114 114),(R Z7456 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z299 u66 66),Z5133,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6276 u75 75) u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),(R Z7049 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7601,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z565,Z5417,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z6582 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7186 u59 59) u74 74) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7798 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z771 u75 75),Z5746,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u116 Z1854 116),(R Z6763 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 Z2745 50),(R Z7316 u75 75),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3759⟩⟩,⟨⟨⟨Z159,Z4961,Z159,Z159⟩,⟨(R u85 Z1175 85),Z6100,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2113,Z6951,Z2113,Z2113⟩,⟨Z3051,Z7494,Z3051,Z3051⟩⟩,⟨⟨Z344,Z5184,Z344,Z344⟩,⟨(R u32 Z1419 32),(R Z6332 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),Z7088,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3325,(R (R Z7625 u59 59) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5541,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6622 u59 59),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R Z7219 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3555,Z7827,Z3555,Z3555⟩⟩,⟨⟨(R u50 Z903 50),Z5831,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6798,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2821,(R (R Z7350 u75 75) u89 89),Z2821,Z2821⟩,Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5052,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1218 32),(R Z6152 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2159,(R Z6985 u89 89),Z2159,Z2159⟩,⟨Z3150,(R Z7534 u118 118),Z3150,Z3150⟩⟩,⟨⟨Z377,Z5236,Z377,Z377⟩,⟨Z1466,Z6385,Z1466,Z1466⟩,⟨Z2333,(R Z7125 u89 89),Z2333,Z2333⟩,⟨Z3392,(R Z7708 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z668,Z5638,Z668,Z668⟩,⟨(R u96 Z1654 96),(R Z6686 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),(R Z7261 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3618⟩,⟨⟨(R Z983 u81 81),Z5951,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1989,(R Z6831 u89 89),Z1989,Z1989⟩,⟨(R u116 Z2873 116),(R (R Z7381 u59 59) u75 75),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3874⟩⟩,⟨⟨⟨Z263,Z5070,Z263,Z263⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6200 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2212 u59 59),(R Z7027 u118 118),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3206 u118 118),(R Z7557 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z475,Z5284,Z475,Z475⟩,⟨(R u32 Z1531 32),Z6446,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),(R Z7164 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R (R Z7732 u59 59) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R Z720 u74 74),Z5696,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1798,(R Z6729 u59 59),Z1798,Z1798⟩,⟨(R u113 Z2613 113),(R (R Z7286 u74 74) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3670⟩,⟨⟨(R u116 Z1022 116),Z5996,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2020,(R (R Z6876 u59 59) u118 118),Z2020,Z2020⟩,⟨(R u50 Z2963 50),(R Z7406 u118 118),(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4901,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u21 21),(R Z6060 u89 89),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2065 112),(R Z6925 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3033,(R Z7466 u59 59),Z3033,Z3033⟩⟩,⟨⟨Z310,Z5141,Z310,Z310⟩,⟨Z1362,(R (R Z6286 u59 59) u75 75),Z1362,Z1362⟩,⟨(R u48 Z2255 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7605,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z591,Z5459,Z591,Z591⟩,⟨(R u32 Z1580 32),Z6590,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z7202 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3503,(R Z7808 u118 118),Z3503,Z3503⟩⟩,⟨⟨Z777,Z5792,Z777,Z777⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6770 u75 75),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2754,(R Z7323 u75 75),Z2754,Z2754⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4989,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u85 Z1185 85),Z6110,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2128,Z6956,Z2128,Z2128⟩,⟨(R u116 Z3080 116),(R Z7499 u59 59),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z348,Z5192,Z348,Z348⟩,⟨(R u32 Z1431 32),(R Z6342 u59 59),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,(R Z7093 u59 59),Z2305,Z2305⟩,⟨Z3331,(R Z7630 u59 59),Z3331,Z3331⟩⟩,⟨⟨Z647,Z5561,Z647,Z647⟩,⟨(R u32 Z1642 32),Z6639,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R Z7224 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3561,Z7831,Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5837,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1946 u34 34),Z6803,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2831,(R Z7363 u75 75),Z2831,Z2831⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5058,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),Z6166,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2167 98),(R Z6991 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3156 u117 117),Z7538,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z383,Z5253,Z383,Z383⟩,⟨Z1482,(R Z6396 u59 59),Z1482,Z1482⟩,⟨Z2338,(R Z7140 u118 118),Z2338,Z2338⟩,⟨Z3397,(R (R Z7713 u89 89) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z676,Z5649,Z676,Z676⟩,⟨(R u96 Z1658 96),Z6700,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),(R Z7265 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3645⟩,⟨⟨(R Z988 u81 81),Z5960,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1994,Z6853,Z1994,Z1994⟩,⟨(R u113 Z2927 113),(R (R Z7391 u75 75) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5083,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1312,(R (R Z6216 u74 74) u118 118),Z1312,Z1312⟩,⟨Z2223,Z7031,Z2223,Z2223⟩,⟨Z3211,(R Z7562 u59 59),Z3211,Z3211⟩⟩,⟨⟨(R Z480 u9 9),Z5291,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1535 32),(R Z6504 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),Z7169,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,(R Z7774 u59 59),Z3439,Z3439⟩⟩,⟨⟨Z735,Z5704,Z735,Z735⟩,⟨(R Z1812 u97 97),Z6745,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2617 113),(R Z7291 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3697⟩,⟨⟨(R u116 Z1028 116),(R Z6012 u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2025,(R Z6883 u59 59),Z2025,Z2025⟩,⟨(R Z2969 u57 57),Z7410,(R Z2969 u57 57),(R Z2969 u57 57)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4910,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1126 85),Z6074,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2073 112),Z6932,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3042,(R Z7479 u118 118),Z3042,Z3042⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5145,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1383 u59 59),Z6294,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u112 Z2269 112),Z7068,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3317,(R Z7610 u59 59),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u75 75),Z5501,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1600 96),Z6598,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R Z7208 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3509,(R Z7813 u59 59),Z3509,Z3509⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5815,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6777 u59 59) u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2797,(R Z7328 u75 75),Z2797,Z2797⟩,Z3824⟩⟩,⟨⟨⟨Z175,Z5007,Z175,Z175⟩,⟨(R u85 Z1189 85),Z6120,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2134 u97 97),Z6962,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3101,(R Z7515 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z352,Z5217,Z352,Z352⟩,⟨(R u96 Z1445 96),(R Z6358 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z7102 u118 118),Z2313,Z2313⟩,⟨Z3339,(R Z7698 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z654,Z5583,Z654,Z654⟩,⟨(R u96 Z1646 96),(R Z6648 u59 59),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3589,(R Z7845 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5862,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u98 Z1955 98),Z6809,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2835 u117 117),(R (R Z7368 u59 59) u75 75),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5062,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1241 96),(R Z6176 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2179 98),Z7006,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3164,Z7543,Z3164,Z3164⟩⟩,⟨⟨Z404,Z5261,Z404,Z404⟩,⟨(R u85 Z1501 85),Z6420,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2342,(R Z7147 u118 118),Z2342,Z2342⟩,⟨Z3417,(R (R Z7724 u89 89) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z680,Z5671,Z680,Z680⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6715 u75 75),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7270 u59 59) u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3654⟩,⟨⟨Z995,(R Z5968 u75 75),Z995,Z995⟩,⟨Z2007,Z6859,Z2007,Z2007⟩,⟨(R Z2942 u89 89),(R (R Z7395 u59 59) u75 75),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3883⟩⟩,⟨⟨⟨Z282,Z5104,Z282,Z282⟩,⟨Z1317,(R (R Z6226 u59 59) u74 74),Z1317,Z1317⟩,⟨Z2232,(R Z7036 u59 59),Z2232,Z2232⟩,⟨Z3235,(R Z7566 u59 59),Z3235,Z3235⟩⟩,⟨⟨Z518,Z5305,Z518,Z518⟩,⟨(R u96 Z1549 96),(R (R Z6516 u89 89) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R (R Z7175 u74 74) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3447,(R (R Z7789 u59 59) u118 118),Z3447,Z3447⟩⟩,⟨⟨Z739,Z5726,Z739,Z739⟩,⟨Z1818,(R Z6751 u74 74),Z1818,Z1818⟩,⟨(R u116 Z2672 116),(R (R Z7302 u75 75) u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3704⟩,⟨⟨(R u116 Z1035 116),(R Z6022 u59 59),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2029,(R (R Z6901 u74 74) u75 75),Z2029,Z2029⟩,⟨Z2982,(R Z7418 u118 118),Z2982,Z2982⟩,Z4821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29082 ok29082)

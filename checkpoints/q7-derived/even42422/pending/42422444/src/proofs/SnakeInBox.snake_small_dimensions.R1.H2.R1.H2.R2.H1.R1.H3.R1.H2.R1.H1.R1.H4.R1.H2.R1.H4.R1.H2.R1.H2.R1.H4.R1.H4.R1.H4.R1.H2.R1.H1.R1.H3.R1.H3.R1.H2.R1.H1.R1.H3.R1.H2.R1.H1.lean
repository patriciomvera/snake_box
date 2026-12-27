import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39933 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3293511) (lf 7748380198661611896868) (lf 2113540)) (node (lf 1026919682631049348) (lf 9297933719155262193694) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485877768) (lf 88520216551438) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 693629117190586376) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403045515) (lf 3506557) (lf 9224317884044176670758) (lf 10403045515)) (node (lf 1062952877965025444) (lf 9298059825442386935848) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1071970524325265550) (lf 1157507577538592788) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856946257) (lf 693632415725469710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136316053) (lf 7379481334988652527632) (lf 9224434997425697816650) (lf 117110136316053)) (node (lf 12416639143) (lf 7600959373956556062766) (lf 12416639143) (lf 12416639143)) (node (lf 8120901705) (lf 90170758561828) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084797) (lf 8707610881700160389140) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 120409073885339) (lf 8043492070646436053020) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 927843786276061242) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 1044946175029739594) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 909809595886157846) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 8560181053094384680996) (lf 2483200005)) (node (lf 1035927981531652230) (lf 9297996769550045495326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 747686057956655112) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764565946570) (lf 8781397851398063046664) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 43433863553039) (lf 107214598553654) (lf 1126008766681628740) (lf 43433863553039)) (node (lf 131404458745999) (lf 1134999473530830888) (lf 131404458745999) (lf 131404458745999)) (node (lf 120410953392339) (lf 141297177231380) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131093) (lf 8560036925811680657422) (lf 8121131093) (lf 8121131093))) (node (node (lf 1252047979033116695) (lf 7600977371862391160848) (lf 1126027458379677800) (lf 1252047979033116695)) (node (lf 8120639529) (lf 9150548926545760272430) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 91270270189606) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 9224263830953043476500) (lf 1056895) (lf 1056895))) (node (node (lf 990879889489084564) (lf 6862972507520915324956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1548465) (lf 927851482857455688) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 1157562557281550418) (lf 1056857) (lf 1056857)) (node (lf 3490079) (lf 747682205102555162) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 128104984289445) (lf 981871588641816606) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241755211) (lf 141296371925000) (lf 6241755211) (lf 6241755211)) (node (lf 139104396091597) (lf 9224263824355973709832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600770206283894702214) (lf 5829873768000938803216) (lf 1071986461069115460) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 837764097147093036) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 1071945232067444758) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 8560235084195285319694) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 8855355988668131672116) (lf 16845873339) (lf 16845873339)) (node (lf 138003407855819) (lf 1157562554328760358) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 9224443974938138624020) (lf 3318163) (lf 3318163))) (node (node (lf 7010483411371519295630) (lf 7822257242551085383708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953868503918762827780) (lf 954875279644983372) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1876163) (lf 6051171642093026263048) (lf 1876163) (lf 1876163)) (node (lf 3506473) (lf 1125984577425801242) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92919001325703) (lf 3539313) (lf 7748524314949199642662) (lf 92919001325703)) (node (lf 19998916654) (lf 783718702595293224) (lf 19998916654) (lf 19998916654)) (node (lf 43435743043599) (lf 1157533965415399438) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648379043718479918) (lf 1071931485890396168) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1220629) (lf 7526983229984559317008) (lf 9224416980828165046342) (lf 1220629)) (node (lf 31339638464533) (lf 9150666019036560490540) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384967) (lf 945840589646340122) (lf 14564384967) (lf 14564384967)) (node (lf 68727731871803) (lf 7748326146669990330388) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7969822190145161576584) (lf 7822338305145354944536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 963870384271835190) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 141304022384708) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 9224110709665224228886) (lf 3211535) (lf 3211535))) (node (node (lf 1315075283132653572) (lf 8855364982673246896156) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 127007083520135) (lf 9298239993616737894484) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892551) (lf 8781316786604770230280) (lf 1892551) (lf 1892551)) (node (lf 3350935) (lf 8781596019677272358938) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 747687705881919524) (lf 1138823)) (node (lf 161631833489447) (lf 7895990176750040891422) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 141302814277665) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 7305649318299359805448) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1946296325) (lf 3441023) (lf 8781713119864653971494) (lf 1946296325)) (node (lf 3154436111) (lf 918826691416653864) (lf 3154436111) (lf 3154436111)) (node (lf 7583965263) (lf 1157516373631746068) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279994892218925104) (lf 7305649321597894688782) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 810733705035423876) (lf 8043564121643404345360) (lf 8707908153360427843666) (lf 810733705035423876)) (node (lf 12819292327) (lf 900815591442022446) (lf 12819292327) (lf 12819292327)) (node (lf 14564384969) (lf 909817295487451172) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 909808493555908628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 837756402579759242) (lf 711654511487467548) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819226783) (lf 9298140900131284402234) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1071967772794011722) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 1071939182471790614) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 9224263839749136498724) (lf 11074084997)) (node (lf 57727112241161) (lf 8043681222930297585694) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221707) (lf 891801246032773128) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 909801896486141960) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1216014783430656015) (lf 109964250038344) (lf 1071967769371164740) (lf 1216014783430656015)) (node (lf 1071961176731410574) (lf 8043564137036567134252) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 119861130453186) (lf 738678859641421846) (lf 119861130453186) (lf 119861130453186)) (node (lf 7852433461) (lf 891790796243107854) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834823) (lf 7822347307946563190800) (lf 1126030756914561134) (lf 100615582834823)) (node (lf 12416639129) (lf 9298140893534214635566) (lf 12416639129) (lf 12416639129)) (node (lf 104575551798932480008470554) (lf 909818394999078950) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105597) (lf 909808496374530068) (lf 2105597) (lf 2105597))) (node (node (lf 17044242358287) (lf 8043564128240474112028) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 9298122893429356281928) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 141302814376040) (lf 1827037) (lf 1827037)) (node (lf 3260709) (lf 8560036932408750424090) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133315338245) (lf 3342701) (lf 1071946879053185060) (lf 40133315338245)) (node (lf 128104984289417) (lf 6420241649148895789096) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315497029) (lf 1157506477624295438) (lf 7315497029) (lf 7315497029)) (node (lf 139104127393965) (lf 909801899304763400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600842271574514024582) (lf 7379400270195359711248) (lf 1126030756914511940) (lf 7600842271574514024582)) (node (lf 11879686313) (lf 8043699245025388494892) (lf 11879686313) (lf 11879686313)) (node (lf 990910679573217428) (lf 1125988427595989014) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872528070710125068344) (lf 9224317870850037137422) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 31337759285257) (lf 7379454317788934766616) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065261210) (lf 9150666023434607001652) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675210) (lf 141300800766020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7305604289999667413014) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843072142) (lf 9297996768450533867548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 9150666036628746534988) (lf 1630279) (lf 1630279)) (node (lf 128658297356482) (lf 7748272096877392019464) (lf 128658297356482) (lf 128658297356482)) (node (lf 3244331) (lf 8707755000186771390490) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110510650499205) (lf 3424633) (lf 891803993469665318) (lf 110510650499205)) (node (lf 7315234853) (lf 9150404808059149271080) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 1157540562485264398) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 666610814739972110) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 6346436645261274316816) (lf 1071965570750857286) (lf 46732801155093)) (node (lf 64324987297813) (lf 1116987274044571692) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 1044923634571608090) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 6125057704176870785044) (lf 8255135803) (lf 8255135803))) (node (node (lf 50029859676187) (lf 1080947481909264408) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 1135007170112225334) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 1157540566243360838) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 747680009300525078) (lf 3440913) (lf 3440913))) (node (node (lf 95119098552453) (lf 9298140883638609985564) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489772093634) (lf 1080981566769725526) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 675614715459846152) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 8781695098869074690074) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 945846087204765732) (lf 1089541)) (node (lf 100616656707719) (lf 8043591150937750011934) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556839325832) (lf 1157503178686709768) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579047833768) (lf 8707601867903835865096) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5167620101) (lf 900827137522073616) (lf 9224443984833743274022) (lf 5167620101)) (node (lf 61026049777679) (lf 8855392010868080934952) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 1157533965818052628) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856689) (lf 8707601871202370748430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087519248516) (lf 7822230214356251344912) (lf 8781713144053909782610) (lf 954862087519248516)) (node (lf 1499303) (lf 918829989951537198) (lf 1499303) (lf 1499303)) (node (lf 16711885013) (lf 1157552658589745188) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606779068) (lf 1071938082557165588) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 981886983952621706) (lf 6641602571436743295004) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 466993) (lf 1080966173606936634) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 1126010968322555978) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 7305649328194964455450) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 8781559996377811468324) (lf 10134560903)) (node (lf 89464347826477860678565896) (lf 8043708244528061857822) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8043708269824413548682) (lf 945844441561317384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441399271468) (lf 1071931485487398920) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113809185431687) (lf 136352529105016) (lf 1062964968028782660) (lf 113809185431687)) (node (lf 3288719401) (lf 7527082324569524437036) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158293) (lf 88520752922646) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 1071934784022282254) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 1134986279391297552) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711622837) (lf 1080959576537169966) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 1044926383820439590) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 8781596016378737475604) (lf 3187075) (lf 3187075))) (node (node (lf 52228882915343) (lf 7822230220953321111580) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 1135017065716875336) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 141303082811500) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 9224119719063502241818) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 909818389160558630) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 6862972514117985091624) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15839371466) (lf 1157509776159227918) (lf 15839371466) (lf 15839371466)) (node (lf 9298240007368015970476) (lf 8781596009781667708936) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435957263) (lf 8043483056850111528976) (lf 909835984165224518) (lf 5435957263)) (node (lf 16174686377) (lf 918828890439909420) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 747686059164614682) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 1062927585170522126) (lf 16712016057) (lf 16712016057))) (node (node (lf 84628054252200188107210772) (lf 7527082313574408159256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 1135006070600597556) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 141302814277700) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 738672806824542230) (lf 3383707) (lf 3383707))) (node (node (lf 270361) (lf 7822320292945868685340) (lf 270361) (lf 270361)) (node (lf 179225630408775) (lf 1117004866230616140) (lf 179225630408775) (lf 179225630408775)) (node (lf 129757943210148) (lf 5682263782215928414216) (lf 129757943210148) (lf 129757943210148)) (node (lf 3457327) (lf 7748542322750639390746) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 8707773021182350671910) (lf 110512261177481)) (node (lf 7315234853) (lf 8855274917277769089064) (lf 7315234853) (lf 7315234853)) (node (lf 131405532717255) (lf 1157554856136638478) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317913796814) (lf 6051225688587089690638) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981046451145187332) (lf 7379472327789397770256) (lf 8707809069770579001418) (lf 10182981046451145187332)) (node (lf 12416622757) (lf 819750798149206062) (lf 12416622757) (lf 12416622757)) (node (lf 14967038103) (lf 1071945232335880218) (lf 14967038103) (lf 14967038103)) (node (lf 138555311341786) (lf 7748371182666264117268) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 1270064574955225115) (lf 6346391615862070296604) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341791) (lf 9298059835337991585850) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 1071965573770756166) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 1071939182068793366) (lf 3178773) (lf 3178773))) (node (node (lf 125905424130181) (lf 1134992876461064220) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 1080983765792981082) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 6051225685288554807304) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178821) (lf 1062934182240288794) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 4630585349) (lf 3457359) (lf 90167738662948) (lf 4630585349)) (node (lf 819750800968704134) (lf 7527109338470707314718) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 50033081294923) (lf 725164211529007112) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 747672309497905160) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006484530167812) (lf 981891931620196380) (lf 1044943972181000260) (lf 1207006484530167812)) (node (lf 131403519221927) (lf 9150666016837537234984) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1044923634168954900) (lf 1728595) (lf 1728595)) (node (lf 1007733) (lf 747675608032788494) (lf 1007733) (lf 1007733))) (node (node (lf 47832447000599) (lf 8043618164838932889616) (lf 9224444009022999085138) (lf 47832447000599)) (node (lf 8120639543) (lf 9150512897748741242926) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 90170758955044) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577404478) (lf 7748524305053594992660) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 6241361947) (lf 7822194192156302082076) (lf 6241361947) (lf 6241361947)) (node (lf 1564849) (lf 9298077857433082495048) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 1157554860700041298) (lf 778329) (lf 778329)) (node (lf 3522845) (lf 8707601877799440515098) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 8707809048879858073636) (lf 11208351879)) (node (lf 128104984289447) (lf 8043744273325080887326) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 1157554855733985288) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 7748524298456525225992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113811198697611) (lf 7526956208386795044880) (lf 1062977062656868420) (lf 113811198697611)) (node (lf 7583703085) (lf 7600896322462261133356) (lf 7583703085) (lf 7583703085)) (node (lf 64327672045589) (lf 945844442500841494) (lf 64327672045589) (lf 64327672045589)) (node (lf 16644882614) (lf 891790799330131982) (lf 16644882614) (lf 16644882614))) (node (node (lf 963857191877664902) (lf 7526974227183351070744) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124059) (lf 8855274923874838855732) (lf 4094124059) (lf 4094124059)) (node (lf 122610245066955) (lf 1071947981584711718) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 1044916485195890708) (lf 3252619) (lf 3252619))) (node (node (lf 86440483642843358226989070) (lf 819740902544556060) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 9298086866831360507980) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 1126030759531855982) (lf 1777825) (lf 1777825)) (node (lf 3326247) (lf 1044919782925172762) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152083657170948) (lf 3441009) (lf 1071947978161815590) (lf 9740205152083657170948)) (node (lf 163831125229612) (lf 8043564134837543878696) (lf 163831125229612) (lf 163831125229612)) (node (lf 44535523139655) (lf 1157516373229092878) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574799) (lf 8781695088973470040072) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015049) (lf 6346391609265000529936) (lf 945864781184254022) (lf 97316511015049)) (node (lf 1491124) (lf 927836089694666796) (lf 1491124) (lf 1491124)) (node (lf 12617996333166656798742) (lf 891801247240732698) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827377979483) (lf 6051225691885624573972) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119307280507029) (lf 8855274908481676066840) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685107381) (lf 9150485880549023481910) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 141303216980036) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 8560027923010472411158) (lf 3326217) (lf 3326217))) (node (node (lf 1319065) (lf 8043699236229295472668) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 9298239990318203011150) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257831) (lf 7453151213295266594824) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 909811794909413402) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454313395251101828) (lf 3391869) (lf 8560235097389424853030) (lf 7379454313395251101828)) (node (lf 1062952877965025444) (lf 7896107275837910876200) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131405532684431) (lf 141296774578190) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317645164718) (lf 7748326143371455447054) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339658901) (lf 8043555114444149587984) (lf 8707908148962381332554) (lf 99516339658901)) (node (lf 12148056213) (lf 8855274920576303972398) (lf 12148056213) (lf 12148056213)) (node (lf 8120901719) (lf 1125988427864424474) (lf 8120901719) (lf 8120901719)) (node (lf 1135045110511911098) (lf 747678906567671828) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 102815008792731) (lf 7379409283991684235292) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341879) (lf 918836587021303866) (lf 8523341879) (lf 8523341879)) (node (lf 9298154428528259072156) (lf 1126008769299300422) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277079) (lf 8707754997987748134934) (lf 3277079) (lf 3277079))) (node (node (lf 810742502202318980) (lf 6420241643651337650206) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 1117024657439916144) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 7748326140072920563720) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 1125984577426194458) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 1106053) (lf 3342663) (lf 8560036937906308562980) (lf 1106053)) (node (lf 1368103) (lf 7379481342685233922078) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 88521021857818) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803241) (lf 9224065665972369047560) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 3539325) (lf 8707908129171172032550) (lf 13624270987)) (node (lf 1433647) (lf 900812292907139112) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 725164212334313492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946225) (lf 9224065669270903930894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670533) (lf 7527055287578597376016) (lf 1071967769774112842) (lf 117108525670533)) (node (lf 12416639127) (lf 7896107279136445759534) (lf 12416639127) (lf 12416639127)) (node (lf 5973286937) (lf 141298250580004) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 747678909788897300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 102815008776331) (lf 8855148809891132719132) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325087) (lf 8855401027962940342330) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 1157552661139882058) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 9224281846451064619030) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 8707755005684329529380) (lf 4630683653)) (node (lf 1384489) (lf 837756400565698590) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 1157516372826439688) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 747672312719130632) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 927851487487967304) (lf 945866977925742660) (lf 43433863667727)) (node (lf 855780697969049742) (lf 6862972516317008347180) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 981902380739748034) (lf 1125988427461771284) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8121131061) (lf 8707610878401625505806) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421443301511) (lf 7822338300747308433424) (lf 1071986461471785068) (lf 87421443301511)) (node (lf 8120639513) (lf 9298122879135705120814) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 141298384797734) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 7748542319452104507412) (lf 1056893) (lf 1056893))) (node (node (lf 990895282853224602) (lf 7527055294175667142684) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 954873080621727816) (lf 1548449) (lf 1548449)) (node (lf 1056849) (lf 1157554862176436328) (lf 1056849) (lf 1056849)) (node (lf 3178789) (lf 7305658335394219212826) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 1044925281288912932) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 1080950780444147742) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315497035) (lf 1125988426656464904) (lf 7315497035) (lf 7315497035)) (node (lf 139104396091565) (lf 7748542312855034740744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600842263877932630150) (lf 6346382602065745772560) (lf 129750157590596) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 7527172396562072010796) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 1157555956185153558) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077785) (lf 8707809036785230168078) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13745439023113) (lf 7379409281792660979736) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325083) (lf 9298077846437966217268) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 108862456250436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 1125981278891311124) (lf 3326211) (lf 3326211))) (node (node (lf 8191075032088930599054) (lf 8043618171436002656284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459208065542299652) (lf 8855419052257054507084) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1925351) (lf 6124958618387998687240) (lf 1925351) (lf 1925351)) (node (lf 3522857) (lf 7453376403172240179226) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 8560181054193896308774) (lf 110511187370119)) (node (lf 1417261) (lf 7379508369780556333096) (lf 1417261) (lf 1417261)) (node (lf 61029271330891) (lf 909815644944941070) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648386740299874350) (lf 9224443968341068857352) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 15944596496389) (lf 7600770206279531741200) (lf 8781713137456840015942) (lf 15944596496389)) (node (lf 64325255864357) (lf 9298239971626505338924) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 945844442769276954) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523833435) (lf 8559982885914686996500) (lf 8523833435) (lf 8523833435))) (node (node (lf 7969822190145161560200) (lf 8855355973274968883224) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058205) (lf 9150666024534118629430) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 909835987185123398) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 747680006079299606) (lf 3244303) (lf 3244303))) (node (node (lf 1315079681179164676) (lf 8043744272225569259548) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 127008023109831) (lf 1080980467258097748) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892519) (lf 666607519426314248) (lf 1892519) (lf 1892519)) (node (lf 3375425) (lf 945840591928442906) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 9224119724561060380708) (lf 1597575)) (node (lf 161631833538599) (lf 8043564129339985739806) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906121) (lf 141303216980001) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063144) (lf 7453223270889304653832) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3020136465) (lf 3473791) (lf 1062940779310055462) (lf 3020136465)) (node (lf 7449468967) (lf 8855364989270316662824) (lf 7449468967) (lf 7449468967)) (node (lf 5436465169) (lf 88520618704916) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 7453223274187839537166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954848893111279748) (lf 8855220860888101011472) (lf 8781695129655400267858) (lf 954848893111279748)) (node (lf 12819292311) (lf 7896125293534955274286) (lf 12819292311) (lf 12819292311)) (node (lf 16711885015) (lf 1157536165915082788) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 945837291111743508) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981871590655615114) (lf 6862945485923151052828) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516153) (lf 981886981804605498) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 1157555959674814538) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 1125982378402938902) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 7748542328248197529636) (lf 11074183301)) (node (lf 57727649128485) (lf 7600977379558972555294) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314800843) (lf 1157533965012746248) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 945830694041976840) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1216014783430770703) (lf 954875284275494988) (lf 111058459639876) (lf 1216014783430770703)) (node (lf 8781505959783715618958) (lf 8855220876281263800364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1157515274254319638) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 909805195021025294) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118207768879239) (lf 8043708236831480463376) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622839) (lf 981880384734838830) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1157536166049300518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105593) (lf 9224281845351552991252) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870935) (lf 8855220867485170778140) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105529) (lf 9298239987019668127816) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 1126027460996972648) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 8707610884998695272474) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134925950981) (lf 3211631) (lf 9224443983734231646244) (lf 40134925950981)) (node (lf 6789194545579406164104) (lf 7527046293573482151976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629963) (lf 725162012908371982) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368016167116) (lf 9224281838754483224584) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187857) (lf 7600761199080276983824) (lf 137447141703748) (lf 1187857)) (node (lf 11879686289) (lf 8855355984270085161004) (lf 11879686289) (lf 11879686289)) (node (lf 118761551708308) (lf 1157562553255018518) (lf 118761551708308) (lf 118761551708308)) (node (lf 13872528070709319761976) (lf 8707908115977032499214) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 48929945329673) (lf 7527046284777389129752) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124077) (lf 9298239976024551850036) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 115459526115396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 7453178242589612261398) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 837755301054070812) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 9298239989218691383372) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 8559928836122088685576) (lf 15906709733) (lf 15906709733)) (node (lf 3260715) (lf 8781541976481743814682) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 9224263840848648126502) (lf 110512261111941)) (node (lf 499757) (lf 819747499614322728) (lf 499757) (lf 499757)) (node (lf 100948774286038799349235726) (lf 1044923633766301710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 8559955861018387841038) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46731190509573) (lf 7379454313390888255504) (lf 9224444002425929318470) (lf 46731190509573)) (node (lf 11363716799950966136868) (lf 1135001672554086444) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 1157552657918656538) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067163835) (lf 738671707312914452) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 50031738724379) (lf 1116976278928293912) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 8043681238323460374586) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 1044943976006484038) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 9224119716864478986262) (lf 3457297) (lf 3457297))) (node (node (lf 125905692598437) (lf 981870489130188828) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1117010363788755030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 7305586267904576503816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 1044919783730774042) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 73733) (lf 3293515) (lf 1044925280483311652) (lf 73733)) (node (lf 127005875314855) (lf 6863008537417445982238) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296258696) (lf 725160912994074632) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052578913616040) (lf 8781388844198808289288) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5167751197) (lf 878288799225069596) (lf 1125991174495961126) (lf 5167751197)) (node (lf 61027123585039) (lf 8855401018067335692328) (lf 61027123585039) (lf 61027123585039)) (node (lf 7583965257) (lf 909815645347594260) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011731837104) (lf 8781388847497343172622) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1237015) (lf 7379517363785671557136) (lf 1062964968565866578) (lf 1237015)) (node (lf 1499287) (lf 7896134300734210031662) (lf 1499287) (lf 1499287)) (node (lf 14564368537) (lf 1062939682818326564) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513899808129212) (lf 81371645640724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 1116994970625966138) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 1157562556744679498) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 7453223280784909303834) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 909817292467552292) (lf 11208302727)) (node (lf 92919941079177) (lf 8855364983772758523934) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 1157540562082611208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873069) (lf 74774575874056) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113811198713999) (lf 138551552360572) (lf 1071972167417741380) (lf 113811198713999)) (node (lf 3288719377) (lf 8855247897879028072492) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610181) (lf 891801246972297238) (lf 64327403610181) (lf 64327403610181)) (node (lf 16711868599) (lf 78073110757390) (lf 16711868599) (lf 16711868599))) (node (node (lf 118209782210711) (lf 5829873772398985314328) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 1116988373556199470) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 1157552658723962918) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 945837293393559572) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431771) (lf 6863008536317934354460) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 8043708269816829296716) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 1126029660020228204) (lf 2105565) (lf 2105565)) (node (lf 3227943) (lf 891797393312874522) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 945847186716393510) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7379481348182792060968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129757137707210) (lf 738678859104550926) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298226494919463764140) (lf 945830696323792904) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288473609) (lf 9150287701274697891856) (lf 9224281872839343685702) (lf 3288473609)) (node (lf 16174686353) (lf 8855364991469339918380) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 1157516374034399258) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058409375531192) (lf 9224434964440348983310) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 84628054252200188107210760) (lf 7379517368183718068248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 8043618185729653817398) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 129753177489476) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 7305649325995941199894) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 900805695837372444) (lf 270353) (lf 270353)) (node (lf 179226167279687) (lf 1135019264740130892) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040927463) (lf 6051198663690790535176) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 8560199061995336056858) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 8781559997477323096102) (lf 110512261243017)) (node (lf 130304007577765) (lf 9150422822457658785832) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 1071945231530573838) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913796782) (lf 693632412504244238) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182981059645284720644) (lf 7527046280379342618640) (lf 8781596046065551425610) (lf 10182981059645284720644)) (node (lf 12416622741) (lf 7379535394676855488558) (lf 12416622741) (lf 12416622741)) (node (lf 14430036119) (lf 1157555956453589018) (lf 14430036119) (lf 14430036119)) (node (lf 138555311341754) (lf 8781388850795878055956) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 1270064576834273307) (lf 6420178592157042720796) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341883) (lf 900822188511789114) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1157555959406379078) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 82471157268502) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 6346436652957855711262) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 1117012562812010586) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598065704) (lf 693629113969360904) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195205) (lf 9224434971037418749978) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 172037) (lf 3227987) (lf 1125990074983940132) (lf 172037)) (node (lf 1035927981531660455) (lf 8043618172535514284062) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 181424653697099) (lf 1157509775756574728) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846282987) (lf 7453232278088559411208) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 878304192522305566) (lf 1062958370958917700) (lf 1171471)) (node (lf 131403519221903) (lf 9298239969427482083368) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 1157552657516003348) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7305658328797149446158) (lf 958547) (lf 958547))) (node (node (lf 47832447049751) (lf 7527172381168909221904) (lf 1126015363751772242) (lf 47832447049751)) (node (lf 3825639465) (lf 9298086850338686091310) (lf 3825639465) (lf 3825639465)) (node (lf 9150562459341049888920) (lf 141298250973220) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14093889002893577273406) (lf 8560181044298291658772) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736280084) (lf 8043555121041219354652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 918844283602698312) (lf 1564833) (lf 1564833)) (node (lf 778321) (lf 1157555960211685458) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 8781388854094412939290) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 8781596025174830497828) (lf 13355835527)) (node (lf 128105521160359) (lf 8855419026968287068190) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448843) (lf 1071945231127920648) (lf 5436448843) (lf 5436448843)) (node (lf 139104396091621) (lf 8707754990291166740488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124955783) (lf 7600743184681767469072) (lf 1071984262045827140) (lf 113810124955783)) (node (lf 3288670225) (lf 8043618180232095678508) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 1044923634303172630) (lf 64327135043605) (lf 64327135043605)) (node (lf 16644751542) (lf 9224263827654508593166) (lf 16644751542) (lf 16644751542))) (node (node (lf 963870386419859607) (lf 7822122132363240767512) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8254873627) (lf 7527172400960118521908) (lf 8254873627) (lf 8254873627)) (node (lf 138003676356819) (lf 1157555957258895398) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 9224416953340374351892) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798350) (lf 7379535384781250838556) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 927853681880711244) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153043565163249824) (lf 1157562559160598638) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3408169) (lf 1062934181703090202) (lf 3408169) (lf 3408169)))) (node (node (node (lf 84122371432583) (lf 3457393) (lf 91267250290726) (lf 84122371432583)) (node (lf 163831125229612) (lf 8855220874082240544808) (lf 163831125229612) (lf 163831125229612)) (node (lf 61028331806795) (lf 88520216051726) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574767) (lf 1044909888126124040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96767761850510) (lf 6420178585559972954128) (lf 9224317901636362715206) (lf 96767761850510)) (node (lf 1523892) (lf 8855392013067104190508) (lf 1523892) (lf 1523892)) (node (lf 119311441748167) (lf 1157533966220705818) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 693635711039127572) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280490633) (lf 7527172385566955733016) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107373) (lf 900819989488533558) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 10805477444) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 8707601875600417259542) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 8855355975473992138780) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 1080977168723214414) (lf 113812943986823) (lf 113812943986823)) (node (lf 1958119) (lf 7748299118475156291592) (lf 1958119) (lf 1958119)) (node (lf 3473723) (lf 9224281848650087874586) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7379454317793297612932) (lf 3416479) (lf 8707809049979369701414) (lf 7379454317793297612932)) (node (lf 129754184655012) (lf 8043681228427855724584) (lf 129754184655012) (lf 129754184655012)) (node (lf 131406606491791) (lf 1125988427059118094) (lf 131406606491791) (lf 131406606491791)) (node (lf 1076488969238724782) (lf 8559982882616152113166) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525703317) (lf 9297933711458680799248) (lf 1044946172009840714) (lf 117108525703317)) (node (lf 846777897163456660) (lf 9150422825756193669166) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5973385289) (lf 1157562553523453978) (lf 5973385289) (lf 5973385289)) (node (lf 138004414546106) (lf 7305658332095684329492) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 120407194837147) (lf 7526983236581629083676) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228243487) (lf 8043708259921224646714) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 1157562556476244038) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 8781541974282720559126) (lf 3375385) (lf 3375385))) (node (node (lf 1026919682631073957) (lf 6862963501421172195358) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57730333745221) (lf 1135039055949430896) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 8559982879317617229832) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 747687702660694052) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1138821) (lf 3424585) (lf 8707610890496253411364) (lf 1138821)) (node (lf 1324087980348211239) (lf 7600842271570151194654) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906183) (lf 10805583940) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 6125057697579801018376) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624369291) (lf 3359103) (lf 1044926380800540710) (lf 13624369291)) (node (lf 61026184060967) (lf 8855355982071061905448) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978770998018190) (lf 1157509776561881108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991998988336) (lf 6125057700878335901710) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117110136348821) (lf 7600842263873569800208) (lf 9224444004624952574026) (lf 117110136348821)) (node (lf 1515703) (lf 8855337970971087274030) (lf 1515703) (lf 1515703)) (node (lf 8120901657) (lf 891802896977936420) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 9224119715764967358484) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120409073901723) (lf 9150296715071022415900) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 8855419042361449857082) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1062960573539254346) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 8781596017478249103382) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 8781541981979301953572) (lf 4630814725)) (node (lf 22542605918217) (lf 7600959365160463040542) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455051) (lf 88519813398536) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 9224119709167897591816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1215997190170869775) (lf 954873085252239432) (lf 1044946171204288580) (lf 1215997190170869775)) (node (lf 1071961176731410598) (lf 7527055302971760164908) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 117661972979906) (lf 1157562553120800788) (lf 117661972979906) (lf 117661972979906)) (node (lf 8389566549) (lf 747675611254013966) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985504407) (lf 9298077826646756917264) (lf 9224444023316650246252) (lf 100615985504407)) (node (lf 12416639157) (lf 963865986225324078) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 891803996489564198) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 8560199058696801173524) (lf 1056889) (lf 1056889))) (node (node (lf 990895282853224596) (lf 7600842270470639566876) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 2105533) (lf 8855401035659521736776) (lf 2105533) (lf 2105533)) (node (lf 663585) (lf 1157555961688080488) (lf 663585) (lf 663585)) (node (lf 3195173) (lf 7453232287984164061210) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3244397) (lf 9224416962136467374116) (lf 1122313)) (node (lf 128105521160357) (lf 1116979577463177246) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448837) (lf 1157562552315494408) (lf 5436448837) (lf 5436448837)) (node (lf 132507057627309) (lf 8560199052099731406856) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7600842271574581174410) (lf 6420169578360718196752) (lf 1126029657402867780) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 7600977387255553949740) (lf 11879702673) (lf 11879702673)) (node (lf 120960776315090) (lf 88520753315862) (lf 120960776315090) (lf 120960776315090)) (node (lf 66528306077753) (lf 8781596013080202592270) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301653) (lf 7600770210677578252312) (lf 31337759301653) (lf 31337759301653)) (node (lf 16845889723) (lf 918833288486420532) (lf 16845889723) (lf 16845889723)) (node (lf 138003407855771) (lf 141300532297796) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 6051225692985136201750) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 8855274910680699322396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463588810756) (lf 9298140910026889052236) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1892547) (lf 639585918440816648) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 7748524308352129875994) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111943) (lf 3375481) (lf 8707755006783841157158) (lf 110512261111943)) (node (lf 401453) (lf 7379517376979811090472) (lf 401453) (lf 401453)) (node (lf 61028197556239) (lf 1157536164438687758) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 1125974681821544456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004497941) (lf 7895918111459421437968) (lf 1062958371496099910) (lf 29139004497941)) (node (lf 33538661720085) (lf 1080958477025542188) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 945840592800858138) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 8781343814799604269076) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 9298077831044803428376) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1080963974583681078) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 1157536168196784198) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 7453232285785140805654) (lf 3293455) (lf 3293455))) (node (node (lf 1315079681447600132) (lf 8855419025868775440412) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 118211393151111) (lf 1135023662786642004) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 9224038644374604775432) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 9224317877447106904090) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3195211) (lf 891802890871013412) (lf 1597579)) (node (lf 100617059377319) (lf 8855220868584682405918) (lf 100617059377319) (lf 100617059377319)) (node (lf 127557845983430) (lf 17247928353) (lf 127557845983430) (lf 127557845983430)) (node (lf 8855486620552901755048) (lf 7748371176069194350600) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167620113) (lf 3506559) (lf 9224434977634488516646) (lf 5167620113)) (node (lf 7449600047) (lf 9150512894450206359592) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 141297176838164) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107185) (lf 7748371179367729233934) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087519273109) (lf 783705508455759888) (lf 1044950570056351826) (lf 954862087519273109)) (node (lf 1564855) (lf 8855355985369596788782) (lf 1564855) (lf 1564855)) (node (lf 14564384921) (lf 945846092506480676) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 1044916484390289428) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981886983952629915) (lf 7379454319987958022172) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 9150666026733141884986) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 111061479882826) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 6125057707475405668378) (lf 3293467) (lf 3293467)))) (node (node (node (lf 90169886703749) (lf 3318163) (lf 8560199067492894195748) (lf 90169886703749)) (node (lf 57727112224777) (lf 8043699237328807100446) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439435) (lf 909815644542287880) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868428) (lf 1044909887320522760) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 87420906365067) (lf 112163273293900) (lf 1126010965704917060) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 9297942734051098345516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 747686058896179222) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 945833992576860174) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782161559) (lf 1080943083862753296) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622761) (lf 9150666020136072118318) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357895706) (lf 945847192018108454) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 8560235087493820203028) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915351) (lf 783712105525526556) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 1080973870188331080) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 1157562558757945448) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 8781397861293667696666) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 1125990074984333348) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 9150359772062875484200) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129757137707210) (lf 1157507577135939598) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007368016167084) (lf 8560235080896750436360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973577) (lf 7822122127965194256400) (lf 8560199086184591867974) (lf 1140973577)) (node (lf 16174686381) (lf 9150503889449974857772) (lf 16174686381) (lf 16174686381)) (node (lf 120960574963860) (lf 738678859909857306) (lf 120960574963860) (lf 120960574963860)) (node (lf 113643749955257345633878072) (lf 1044913186661007374) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846101) (lf 7600842268271616311320) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094124061) (lf 1080962875072053300) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 141301337702468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 8781343815899115896854) (lf 3514795) (lf 3514795))) (node (node (lf 270367) (lf 7527172387765978988572) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 1080976069211586636) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 639585921662042120) (lf 15638241445) (lf 15638241445)) (node (lf 3309867) (lf 891797396399898650) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 7748542329347709157414) (lf 92919001391241)) (node (lf 892973) (lf 7379535391378320605224) (lf 892973) (lf 892973)) (node (lf 100949364644900102929432590) (lf 1157552657113350158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407411798191) (lf 666610817961197582) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46732801187861) (lf 6420241635954756255760) (lf 1126008766682005574) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 810743598894448686) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14430134423) (lf 1062938033081122842) (lf 14430134423) (lf 14430134423)) (node (lf 139105067032763) (lf 7305649324896429572116) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50031738740763) (lf 1134990677437808664) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 8855337977568157040698) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1157552660871446598) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 891795194289618966) (lf 3490065) (lf 3490065))) (node (node (lf 99517145063557) (lf 1080949680932519964) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 1135024762298269782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 7453160220494521352200) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 9224416956638909235226) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1409359877) (lf 3342667) (lf 1062939679261229092) (lf 1409359877)) (node (lf 127004935774343) (lf 7379517371482252951582) (lf 127004935774343) (lf 127004935774343)) (node (lf 127557845983368) (lf 1157506477221642248) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040960235) (lf 738665113464373256) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206988891270283268) (lf 878304192388087836) (lf 909835981346619460) (lf 1206988891270283268)) (node (lf 91277957943850287122137102) (lf 9150548923247225389096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436416017) (lf 945844442366623764) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731804336) (lf 738668411999256590) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 30238650343447) (lf 819734305474789392) (lf 9224435001823744327762) (lf 30238650343447)) (node (lf 12282290327) (lf 8043708253324154880046) (lf 12282290327) (lf 12282290327)) (node (lf 16711885001) (lf 1157554857613033508) (lf 16711885001) (lf 16711885001)) (node (lf 1153060608667254972) (lf 1125981278890917908) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1946378261) (lf 7379472334386467536924) (lf 1946378261) (lf 1946378261)) (node (lf 1564861) (lf 8855355999663247949896) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 1044950573076250706) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 7748371185964799000602) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 9224281854147646013476) (lf 13355786375)) (node (lf 128104447402149) (lf 927828393113272350) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058123378647646346) (lf 1044923633363648520) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127639757) (lf 1125974681821151240) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 5756068777307456864272) (lf 115456506216516) (lf 96217938911371)) (node (lf 7583703087) (lf 819749698637578284) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045637) (lf 1157533965952270358) (lf 64327672045637) (lf 64327672045637)) (node (lf 15503909047) (lf 1125977980356034574) (lf 15503909047) (lf 15503909047))) (node (node (lf 118209782145159) (lf 6346382606463792283672) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622809) (lf 1135002772065714222) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139083) (lf 1062940782329954342) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 9224317874148572020756) (lf 3219847) (lf 3219847))) (node (node (lf 34636696838159) (lf 7822239228152575868956) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630403) (lf 8855365009061525962828) (lf 1630403) (lf 1630403)) (node (lf 1810593) (lf 1157562559026380908) (lf 1810593) (lf 1810593)) (node (lf 3260711) (lf 909811792090791962) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143287027277828) (lf 3375473) (lf 1044926379994939430) (lf 9740205143287027277828)) (node (lf 8560118009301034107016) (lf 7600842277067709333544) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15839494349) (lf 1157515273717448718) (lf 15839494349) (lf 15839494349)) (node (lf 9298240007367613317292) (lf 9224317867551502254088) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5435957257) (lf 702640715162943504) (lf 8707809067571555745862) (lf 5435957257)) (node (lf 12550856885) (lf 9150512896649229615148) (lf 12550856885) (lf 12550856885)) (node (lf 47834326425623) (lf 88521021358106) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 1071934784425279502) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107194376) (lf 819738703521300504) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 7896107283534492270646) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 141303082745924) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 7453223278585886048278) (lf 3211529) (lf 3211529))) (node (node (lf 1319071) (lf 7600977378459460927516) (lf 1319071) (lf 1319071)) (node (lf 179226167328839) (lf 8855392031758801862734) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908967) (lf 666607516205088776) (lf 1908967) (lf 1908967)) (node (lf 3424565) (lf 8707773014585280905242) (lf 3424565) (lf 3424565)))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 909818391979180070) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 7527172394363048755240) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 1157555955648282638) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 7305604285601620901902) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645553156100) (lf 7600833256674315042832) (lf 945866980207509578) (lf 10182981059645553156100)) (node (lf 12685058213) (lf 7600896323561772761134) (lf 12685058213) (lf 12685058213)) (node (lf 8191327264458147414166) (lf 88521021751322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555311210682) (lf 738671710534139924) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1270064576834289691) (lf 6641539521041959993372) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309039) (lf 8043699252721969889338) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 108862456627270) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 1125982378402545686) (lf 3326229) (lf 3326229))) (node (node (lf 125906229502117) (lf 7379454321087469649950) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1135026961321525338) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 7305604282303086018568) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 1071941381495046170) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 303109) (lf 3277139) (lf 7453376408669798318116) (lf 303109)) (node (lf 1035923583082487942) (lf 8855274911780210950174) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 181425459003467) (lf 738678858701897736) (lf 181425459003467) (lf 181425459003467)) (node (lf 16040943819) (lf 7748380183268449107976) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 900827138461597726) (lf 1071965570347876420) (lf 25840603766799)) (node (lf 131404458746023) (lf 1080956278002286632) (lf 131404458746023) (lf 131404458746023)) (node (lf 6107619411) (lf 1071945231933227028) (lf 6107619411) (lf 6107619411)) (node (lf 1007699) (lf 7453232281387094294542) (lf 1007699) (lf 1007699))) (node (node (lf 1252030385236410391) (lf 7600959357463881646096) (lf 1062977063193772136) (lf 1252030385236410391)) (node (lf 8120639541) (lf 927837189206294574) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1125990077601628196) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 8781541973183208931348) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386186389) (lf 9297933718055750565916) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105535) (lf 8855365006862502707272) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 115459526393938) (lf 761937) (lf 761937)) (node (lf 3408159) (lf 738675009069023258) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 945846089486581796) (lf 11208417415)) (node (lf 128104447402121) (lf 9150566932148176764958) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 1157555955245629448) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 8781541966586139164680) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113811198697607) (lf 7822104113566684741648) (lf 127551134302276) (lf 113811198697607)) (node (lf 7583703081) (lf 8855274919476792344620) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632852) (lf 1157552657650221078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136354878636214) (lf 909805197839646734) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 963870386017198214) (lf 8043483061248158040088) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11585104751533025091610) (lf 900818889976905780) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066907) (lf 141298385190950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 9224434967738883866644) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550765582) (lf 7527109337371195686940) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 42336097181701) (lf 8855392030659290234956) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892581) (lf 141304022384756) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 1071941381092048922) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92918464454791) (lf 3482023) (lf 1125991174495567910) (lf 92918464454791)) (node (lf 19998818348) (lf 9150368779262130241576) (lf 19998818348) (lf 19998818348)) (node (lf 52232104534087) (lf 141296774184974) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856700463) (lf 9224416946743304585224) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 792721505079378056) (lf 6862900443329807499280) (lf 8707908146763358076998) (lf 792721505079378056)) (node (lf 1523894) (lf 8855419034664868462636) (lf 1523894) (lf 1523894)) (node (lf 14564384979) (lf 909815645750247450) (lf 14564384979) (lf 14564384979)) (node (lf 8389615707) (lf 7305604288900155785236) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 7896107267041817853976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107357) (lf 918834387998048310) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 17247928388) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 8781388851895389683734) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 9298077833243826683932) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1117005965742243918) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 8560235090792355086362) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7379454317793767399558) (lf 3441021) (lf 8781596026274342125606) (lf 7379454317793767399558)) (node (lf 129754989985965) (lf 8855337967672552390696) (lf 129754989985965) (lf 129754989985965)) (node (lf 1071978770998051014) (lf 1157562552718147598) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 8707556835206096961550) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 774698309201002512) (lf 9224416983027188301898) (lf 99516071190661)) (node (lf 1499191) (lf 9297996778346138517550) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 747687708901818404) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 7453232284685629177876) (lf 2072701) (lf 2072701))) (node (node (lf 102814874558603) (lf 7600770212876601507868) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341855) (lf 8855364999165921312826) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 945866983227408458) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 891795197376643094) (lf 3408153) (lf 3408153))) (node (node (lf 1026915284316102788) (lf 7527046288075924013086) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259970569) (lf 1135043453995942008) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 8707556831907562078216) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 7305658340891777351716) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1597573) (lf 3457353) (lf 8781397866791225835556) (lf 1597573)) (node (lf 161631296618535) (lf 7822203200455068467230) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125705) (lf 111061479989322) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 738665110243147784) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 111061010333835) (lf 3383707) (lf 9224416963235979001894) (lf 111061010333835)) (node (lf 4228243495) (lf 9298077839840896450600) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 747686058761961492) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991730552880) (lf 738668408778031118) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136283269) (lf 7895990169053459496976) (lf 1126010965705261130) (lf 117110136283269)) (node (lf 12416639127) (lf 9150485876150976970798) (lf 12416639127) (lf 12416639127)) (node (lf 14564384981) (lf 1157533966891794468) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 891794094777991188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120409073868939) (lf 9297870667660967264284) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819292319) (lf 9150566947541339553850) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 1157554860163170378) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 8781695096670051434518) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 891802893958037540) (lf 10000343173)) (node (lf 57727112241189) (lf 7896107270340352737310) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 141296371531784) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 891787497708224520) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1216014782356914191) (lf 963880284506996808) (lf 1062960569982206020) (lf 1216014782356914191)) (node (lf 1071953480082833550) (lf 7600842279266732589100) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119860996235458) (lf 725164212468531222) (lf 119860996235458) (lf 119860996235458)) (node (lf 8389566517) (lf 9224119712466432475150) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 918813497277120528) (lf 1126029657402933356) (lf 118208171548823)) (node (lf 12416639145) (lf 8855419035764380090414) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 1157533967026012198) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 8781559987581718446100) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 7822203199355556839452) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 9150548940839411433544) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 127554154299496) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227941) (lf 7748380193164053757978) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3309933) (lf 1062939679798427684) (lf 13745036271621)) (node (lf 128104447385737) (lf 1134993975972691998) (lf 128104447385737) (lf 128104447385737)) (node (lf 6241755205) (lf 725160913396727822) (lf 6241755205) (lf 6241755205)) (node (lf 130307497500845) (lf 8781559980984648679432) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600842271574581174406) (lf 6862891436130552741904) (lf 130849669234756) (lf 7600842271574581174406)) (node (lf 16174686383) (lf 7822338316140471222316) (lf 16174686383) (lf 16174686383)) (node (lf 990910679573217428) (lf 141297311449110) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872528070710125199416) (lf 945833994858676238) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 48929945346069) (lf 8043492068447412797464) (lf 48929945346069) (lf 48929945346069)) (node (lf 16845856923) (lf 8855364995867386429492) (lf 16845856923) (lf 16845856923)) (node (lf 138003407790235) (lf 111061479538756) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 693636810550755350) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843104910) (lf 9150422815860589019164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459212463857246212) (lf 981896877409255500) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1925315) (lf 7305550239107557474312) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 8560181047596826542106) (lf 3195179) (lf 3195179)))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 8781541983078813581350) (lf 84122371432581)) (node (lf 368677) (lf 8855256902879259574312) (lf 368677) (lf 368677)) (node (lf 61029271330887) (lf 945844441963970574) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192058063) (lf 6051198666989325418510) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190542357) (lf 8043492064049366286352) (lf 9224434995226674561094) (lf 46731190542357)) (node (lf 64325524299813) (lf 9298276000423524368428) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609976631447) (lf 1157540563290570778) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243499579) (lf 693635714260353044) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 32437673631771) (lf 918817895323631640) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 1116992771602710582) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 945864784204152902) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 8707610882799672016918) (lf 3375377) (lf 3375377))) (node (node (lf 99517413531813) (lf 9150566931048665137180) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173319) (lf 9150666042126304673878) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 6051207670890045292552) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 8707908122574102265882) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 106661890015364) (lf 3244363) (lf 909817289648930852) (lf 106661890015364)) (node (lf 96218610196615) (lf 783713205037154334) (lf 96218610196615) (lf 96218610196615)) (node (lf 118760746303624) (lf 725157614459142152) (lf 118760746303624) (lf 118760746303624)) (node (lf 9150634525732254580904) (lf 8560027915313891016712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167751185) (lf 3539327) (lf 1071947978564812838) (lf 5167751185)) (node (lf 7449468943) (lf 9298086847040151207976) (lf 7449468943) (lf 7449468943)) (node (lf 7583965261) (lf 891801246838079508) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 8560027918612425900046) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087250813060) (lf 7527082309176361648144) (lf 9224416987425234813010) (lf 954862087250813060)) (node (lf 12282290327) (lf 9298077843139431333934) (lf 12282290327) (lf 12282290327)) (node (lf 14564368585) (lf 1044925284308811812) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606910140) (lf 1062930883168206868) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 981886983818403978) (lf 8043537106642709839900) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 499761) (lf 9298239979323086733370) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 141300801110090) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 738675005847797786) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 8707773020082839044132) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 8855355976573503766558) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058124478226456770) (lf 1157536164036034568) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639371844329504812) (lf 1062924286098440200) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 113809185431691) (lf 131954482593904) (lf 1044950569250865220) (lf 113809185431691)) (node (lf 3288719405) (lf 783720901618548780) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 1157516373765963798) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 1062927584633323534) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985488007) (lf 1116971880881782800) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 9298239972726016966702) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 1157540564095877158) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 8707809040083765051412) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870927) (lf 6862999529118679597084) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 1117002667207360584) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 1157555961956515948) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 747682208323780634) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 891803990382641190) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 9297933724652820332584) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14765629642) (lf 725164211931660302) (lf 14765629642) (lf 14765629642)) (node (lf 8855504637150434525356) (lf 8707809033486695284744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473615) (lf 7895909104260166680592) (lf 8781560015069509140550) (lf 3288473615)) (node (lf 11879653521) (lf 9298077842039919706156) (lf 11879653521) (lf 11879653521)) (node (lf 120960776315028) (lf 1157515274522755098) (lf 120960776315028) (lf 120960776315028)) (node (lf 16712016089) (lf 9224416950041839468558) (lf 16712016089) (lf 16712016089))) (node (node (lf 84626873552489231146975240) (lf 783709906502271000) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 1116991672091082804) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 127554154201156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 7600959364060951412764) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 9298276018015710412876) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906676901) (lf 9224011622776840503304) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 9224263834251578359834) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 8560199068592405823526) (lf 110511187435657)) (node (lf 3288703013) (lf 8043618178033072422952) (lf 3288703013) (lf 3288703013)) (node (lf 122609439695047) (lf 1062938032275816462) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 6051207674188580175886) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10182836931263069331460) (lf 6862963493724590800912) (lf 8560235117180634153034) (lf 10182836931263069331460)) (node (lf 93091568025198314593222676) (lf 7379517380278345973806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14967038151) (lf 1157554856941944858) (lf 14967038151) (lf 14967038151)) (node (lf 138004481663163) (lf 7453223277486374420500) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1270046982769180699) (lf 6198817663272125448220) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341807) (lf 9150485882748046737466) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 1157554859894734918) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 1044917583901917206) (lf 3522833) (lf 3522833))) (node (node (lf 125906229469349) (lf 1116978477951549468) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 9298239996915272777818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 8781325793804024987656) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 8781713113267584204826) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 2483101701) (lf 3359055) (lf 1071946878650187812) (lf 2483101701)) (node (lf 100617059360903) (lf 8043600158137004769310) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 725162012505718792) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 9224110701968642834440) (lf 16846266603) (lf 16846266603))) (node (node (lf 1207006484530069508) (lf 900827138327379996) (lf 945864778902454340) (lf 1207006484530069508)) (node (lf 97318524477583) (lf 9298122875837170237480) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 1157540562887917588) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011597586608) (lf 9224110705267177717774) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 47830836387863) (lf 7527109330774125920272) (lf 1071972167820623954) (lf 47830836387863)) (node (lf 3825655833) (lf 8855364992568851546158) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 1157555957124677668) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893577404510) (lf 7453376399873705295892) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 4093878299) (lf 7527046286976412385308) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 9150503904843137646664) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 1157552661676752978) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 8560027925209495666714) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 8560235096289913225252) (lf 10134610055)) (node (lf 97318121824393) (lf 8043735266125826129950) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478159274122) (lf 1157552656710696968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 7453376393276635529224) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955787) (lf 5829855753602429288464) (lf 1126015363751493700) (lf 113810124955787)) (node (lf 3288702993) (lf 7527109346167288709164) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 909815645481811990) (lf 51132995510293) (lf 51132995510293)) (node (lf 16644882646) (lf 8707754993589701623822) (lf 16644882646) (lf 16644882646))) (node (node (lf 819742003801809030) (lf 6862891440528599253016) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1531963) (lf 819754096684089396) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1157554857747251238) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 8781695095570539806740) (lf 3227907) (lf 3227907))) (node (node (lf 52228882882575) (lf 8043600157037493141532) (lf 52228882882575) (lf 52228882882575)) (node (lf 1663171) (lf 9150512914241415659596) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 141303217029230) (lf 2105561) (lf 2105561)) (node (lf 3309863) (lf 945840589646626842) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152083120300036) (lf 3408241) (lf 1062940778772856870) (lf 9740205152083120300036)) (node (lf 3959808045) (lf 7895990182247599030312) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 747686058359308302) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8707908112678497615880) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 6198817656675055681552) (lf 8781596043866528170054) (lf 82209907429036952849072136)) (node (lf 12483739828) (lf 9298086849239174463532) (lf 12483739828) (lf 12483739828)) (node (lf 103366625961301253300994070) (lf 141297579491354) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523849851) (lf 1125977980356427790) (lf 8523849851) (lf 8523849851))) (node (node (lf 84122774184073) (lf 8043618169236979400728) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 8855337975369133785142) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 130852689133636) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 7748371183765775745046) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 7822338307344378200092) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 9150666037728258162766) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 7305577260705321746440) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 8781559990880253329434) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379382255801213173892) (lf 3375485) (lf 9224281855247157641254) (lf 7379382255801213173892)) (node (lf 103365905588388) (lf 7600959370658021179432) (lf 103365905588388) (lf 103365905588388)) (node (lf 131406606491847) (lf 88520216444942) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080995317913600174) (lf 7453178238191565750286) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 86321931657349) (lf 7822194185559232315408) (lf 9224317903835385970762) (lf 86321931657349)) (node (lf 12685058197) (lf 8043618181331607306286) (lf 12685058197) (lf 12685058197)) (node (lf 5973401685) (lf 141297579884570) (lf 5973401685) (lf 5973401685)) (node (lf 1135045110511911098) (lf 9224110708565712601108) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 87421711769739) (lf 6862900449926877265948) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309023) (lf 8855355991966666555450) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 141300532674630) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 7453376400973216923670) (lf 3211543) (lf 3211543))) (node (node (lf 125906229436549) (lf 8043537107742221467678) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9298276037806919712880) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 7453178234893030866952) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293509) (lf 9224443978236673507354) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 565253) (lf 3391829) (lf 7748524313849688014884) (lf 565253)) (node (lf 1035927981128999046) (lf 9150422816960100646942) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 181425459019851) (lf 1157515273314795528) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250187) (lf 8707610875103090622472) (lf 16846250187) (lf 16846250187))) (node (node (lf 43432789811215) (lf 927848737299611694) (lf 108859436351556) (lf 43432789811215)) (node (lf 131403384938639) (lf 1116985075021316136) (lf 131403384938639) (lf 131403384938639)) (node (lf 1522266157846528083) (lf 1157555956050935828) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8389599349) (lf 7748380186566983991310) (lf 8389599349) (lf 8389599349))) (node (node (lf 1252047979033067543) (lf 900799098767605776) (lf 1071984262448529512) (lf 1252047979033067543)) (node (lf 3825541145) (lf 8855401021365870575662) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 1157562554194542628) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 891794097865015316) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228692) (lf 774704906270769180) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548473) (lf 9150512912042392404040) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 141301337981010) (lf 729169) (lf 729169)) (node (lf 3473695) (lf 9224110711864247484442) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 9224317882944665042980) (lf 13355901063)) (node (lf 97318121808009) (lf 9298140884738121613342) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996997) (lf 88519813791752) (lf 5167996997) (lf 5167996997)) (node (lf 132507057823917) (lf 891787500795248648) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6420178585566483398790) (lf 7895891089861657165840) (lf 1126027458379579460) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 9297996777246626889772) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400518164) (lf 1062938032812687382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15436791990) (lf 9224281842053018107918) (lf 15436791990) (lf 15436791990))) (node (node (lf 963870386419851398) (lf 6420178589958019465240) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107355) (lf 7822338320538517733428) (lf 12685107355) (lf 12685107355)) (node (lf 138003676356811) (lf 1125991177113255974) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 1071938082960162836) (lf 3293443) (lf 3293443))) (node (node (lf 87421577519247) (lf 7600896313666168111132) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857270853) (lf 9298113888429124780108) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925349) (lf 5682236760618164142088) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 84670180524058) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110510650499207) (lf 3506545) (lf 7453376409769309945894) (lf 110510650499207)) (node (lf 19998916652) (lf 9297942731852075089960) (lf 19998916652) (lf 19998916652)) (node (lf 61028197556295) (lf 891801246435426318) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 1062924286635638792) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96767761850504) (lf 7379409277394614468624) (lf 1044943972986585158) (lf 96767761850504)) (node (lf 1482805) (lf 9298140892434703007788) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1157536165243994138) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615675) (lf 7453178241490100633620) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576596) (lf 900803496814116888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 954863185017077814) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 137449758998596) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 738672810045767702) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447624741) (lf 918820094346887196) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118210990497927) (lf 1135020364251758670) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 8707809043382299934746) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7379454317793767399556) (lf 3473789) (lf 945847188998209574) (lf 7379454317793767399556)) (node (lf 129754989961380) (lf 9150485872852442087464) (lf 129754989961380) (lf 129754989961380)) (node (lf 999912930287337614) (lf 725162013311025172) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946281) (lf 8781343811501069385742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235077) (lf 6862972500923845558288) (lf 1062960570519355466) (lf 117108257235077)) (node (lf 1396149973036613654) (lf 837765196658720814) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 5973385241) (lf 1157516374705487908) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 7748380189865518874644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120407060603019) (lf 7822131141761518780444) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 9298086856935755857978) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 1157540566511796298) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 9224263832052555104278) (lf 3424537) (lf 3424537))) (node (node (lf 1026919682362613892) (lf 8043555122140730982430) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877828) (lf 88519813898248) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 8781343808202534502408) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227975) (lf 7453232293481722200100) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p39933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x347468f83b2a47b076491a85b7076548ee2e585c89913173c226415d83b205720e0c1d50381321e6438c890765482630d922a8e6b1cd490447cb8f16213c3e552398a2648d291bc2f90211468620d91a104bd48d60ec8160a46707541c181c0a43b17142f1921ca46302ac917d2270ffd48b630d9228a45717742e452298bb61722913c8630ec5489617c82d8a4470f443fe8735101a106a910c5db0d7d487e1da84e9095148762f08043001d486e1a482da8fb3221c3ec52198c3617221f4c3b507d1481617e9204a42f21ec3c947e98726216c42e87e8a42b169c4128887105d484e42a8887102d48463e2884390e6210a907d1a108394836144920ba2f248263e3825ca40f09743e28731108618c2316c731108618b2902c33705b91ed63da8779909e1de2901c72d0e522f7c32d8bd8a3d31cb43948b35166218945884a73875e0e7430e82a494e30ec41d780da94db1cb43958a7314da17a453840eb84061cb439485b30b5a0ebc1ce80eb0c361bc4379833723d219c43398283054602e405e84750a960ee4007801123f945968b283d0a40320b440051ffa366107a8fed1e704c11cde39b8000a3f70a2413051f9805e03028fbc20703c647d68dc87aea3e7006c8f8d1cf000247be8d68788a3db069c0ba4a638e5a1cac53147458e8a1f3a8f5c7450ff147a62ed80eaa3cf1f348f2c0010e7f1d0439f51e3883e47868d08260a3bf1d143dc51dd8f720f548edc74510051d8643a8760a3b300a40fe51d78e5a1cac304860b07e2088c1e8820722cb200441687b6a273174c3044be78056003a5b1c72d0e5617b42f78b6294c717b42f78be6901f218c40740eb8e5244e407586f08f9300940f240eba2721ca453180eb0de645948ea47398f92078439c87a6a3ab05cc6cd51d38e8a1eb28bdc7c70e6a1ec4395917b0d71459619b916495331a6c6d840eb94c644e41018729075e0e743798337054a03ac6cd828b22821f1c39a87b11b3e1cac2db8d4d22e217842ea8d69081a365c1fa82070bd62c1a075d1390e5203ac37947a38e621e8c0f2481b83ca1cf68dc87c481d703ac0b9c69b1b6d03ae19b85bd0a3a1cac34d8cf70baa0a2c8a087c70f921f2c39a87390e7a1ec439b881b0f16082c103800102e60bf41118a9900221aec0ff84d105f2127c0758ca0a2d300048b481e4a3a321cc3b851cf832a05ca8e6c107001d472e018800ea3930a2c12e51c789a21ada8e2c2910415298e89c87290a82298c37951c387ea0f428e0c195003603d28dfc02b022146f62de872d0e5616dc2eb840f0c2546ee2db85b30056133a8dcc8730f4546de439875aa36b10748d9c001101e46b64318736a277017c06e4a63866e1474396872914c616f489d8d8b235a192c6d791b184da46be12f87cd0e82204c221841ca35b362c2de872d0e5216cc21c841d10261d043e6825f04c61934229513b94c616f419b851d0e5a1ca489d864b235716cc22751a9804a078289dc203073a0ebc15285e10baa44ea8d3c69f17b144ee14591410f9a1d0440991a9227635b46b791a71aed46a66c38d8f1b06469e33f9170a2ef467c20f4aad8e5a1ca48bb8aac94c70cdc8b28a62a34b10748d1d187078546863e6919f905a204a8cecd0b044e360a8cdc43d083945c6396872b0e5245c28cccbcb23271a7c5e451798e6a1ec410351758076003a8b2c72b0d720bf48a64a999a36089c6d44a7f8e5a1cac54f8a990cb62972531c3b90b92080c1d783ab22ca173c2e58db71a2e09346d28227230636946ac872b0e5216dc6b9840d07ea29fc54086ad14c60b5435c51659b160cdc28e872b1b5e1ae417e82d508861074406880f10261cd439c87410f621cdc3e682090002459412f82230022098c0fc51398e52185c30f91390dea45d42d985ad0a9614742e191791b5e0a2c8c9841f101a465e39a87b1232b45ec16e519388be460c6b7519188be463e20f918d87aa462e8b0880ca31310741e391879016460643987f0a2f345d428e8203073a0ebc15285c30b7e45e48bf8443083a203439a87b12301461601183c6a3071cac27486b6a3030ebc396872b074a0824111860b1b4a089c1148d17187a00a413e81fca2ff0bf416e51798a3a45e416e517d84c609728bcc28b22f21cd43d8917b85fa082a8bcc7c7101a097420e91778e5a1ca4314862b165d45d62e1872b1b16361c14586b905fa082c3d887350f8e45ce136825c955b2ab43128aaaa273185c2e1872b22721ae28b8cb2d0d3e2cba8b7c037001d45b60f1916b800245a63d188730e5d459e017800ea2cb450412f82691a2d458e21e83c6a29f00840f25139866e170c2df82d505fa44e413082fd229144e639586b709a20a2c6d79139229e1d043db87cd0412097c111826304d207ec68b513985161cac6db86b709d21a6c89c516190ea1ff28afc8630f9145768a48260a2b735dc6c7845f1b6d456613684431591455e18984f4a2ab13ac2545151a2a235fa8a9c6290c562fba8a8c69b1b1d453e8a7914d1ae5453e400872d0e560f4c1f88609229a36941fa8d58a29b0a2c8a5d1412293082c8a3c7c7228b21d43d8514388be0f528a0c28b04c144fe145820aa27b0a2c6d2513b88be107a89cc72b226644de18891358bc61ae2899cd9b051634ba898c493057a17b4343512f875e0eac106824ca25b16dc895c3d70819) (ReplayFast.packedGroup 6 0x1cb45b2872b16ce22842f58a6b00e224549688b5d258303ec1d783a5011e4b0296fc1a325bb021400752d583ce0a02450c72916d21cb45b288a10c4a2d74968c0fb259716cc22a48a181f61cac5b3872d16ca1ca45b4871f1872228496588590e9221a496a92d116be1aac27e86cca5a31cac5b380fb18724b546d184090e5a2d9445092cb10b21d243de8d551ade0fc425592d109f214144aa807314d608c401292db87a64b661e292d7a3021fea96ac321064629ac0398954a5a303ec61c872d16ca228496588590e9221a43958b670e3e1b2a965c0fb0e5a2d9438f85b30d12123c4dcc45516b9228615e82bf14d601c448a428581c2133a07dc72b01f616f435c40fb8e562d9c2db85b3050a03ec27e88a081f70a14394872b16ce2da42db85b301f61aac450c4c516bd03ee96886230e562d9c3968b650e522da438f83b1075e03ec4dc856306ae207c385839106420c8c43c8a6b12aa1d1c42b86890926125c5ad891500e6037a07dc8a101c21cb496886230e562d9c5b2871f25961b34433886910de1d1c3a4874d10f221643c180fb12aa07440aa804516c22454969c2bf092e1a2207dc72916d21c7c07d80f916be2cdc2ad92cd86a61c2a965c323063a255407c8b3691430a142d983b1074a228496692d10c461cac5b3872d16ca1ca45b4871f0b6e0ec41d5856306ae1c2c40f887907220c84191874714d6255442b81630d1201cc2498b5a91431cac5b3872916d216dc2d986ab09922d7a40fc3570ac61b3438585a590ce167e43d8878850b1cb439492d10c461cac5b38b6516d21c7c2d983b1074a0a145358321057a167c07085a5103e1b3443388690e8e1d2443c88590d12167438583572599207e2cf80e10e562d9c2db85b309fa133c5af45a58e521cac5b3869f16d1167e3958b67050a29ac19084990e524b445b4871f0b6e0ec41d5881f16be4b4c96a859f0d9a1ab459b85a511422d8448a804d12aa46f6080816296c30ec41d780de91431cb43958c37237a182a2d2c72d16ca0af43958b6706424b44311871f008a08c43de87bf0e921d2c42c87810d121694249849702aa2d6c48a806f12a9167e38f872916d21cac5b392d109320a145358321103e4b4c3968b65057a4b2c31188a10b6e167c27c85010d122d845ad88590e9217243de83dd0462011420752d58e5a2d9415e872b16ce0c8496886230e3e0ec41d7886910da1d243a588590f7e1a241188497008a037c48a481f8d5613f42ad86cd097a207c43352d3850a1cb439492cb0c9610e4326826325a21cac5b38b6925a636a46a886ad258b009496283c6a5a71cac39685d50c154b3e6ae86991ac14b163fc91d303c947ae8fa820895e31eac2fbc82d0fed0a162fb828515e22cda3d6c0250f5a47ac1e34af18e524b2c396864d03ce4b12142c72b16ce2d6c280872d16ca124c39492d10c462da438f83af073a1ab418e8da90d9a18242ec85d310d234f46db874910b21a2414282a515e117de96588a1259e17dc2e452cfa5961ca4968872b16ce2da46d486ad259e2cda968c72d16ca1cac5b385e916b617ac53585e72596188c38f85b7075e0eac1d2839d05b24b3c2de85cf082a093417d804500e20194039822101c224544aa81d3057e125c191850502aa1dfc3a4876910b2035c342809b0cae0aa2967c72d0e52490c32647858e9e1e12966c1a5137149d630c85c30b7e1cb439587290c16079c93a8654a5971cac96352c982d61b8467d52c78b861ae2962c7290e5a16cc1d783a504ee193432a8619089d19e61338d148cef19e42e18676a58716dc1d883ab02be00c40b152c184fa2ad295fc61b0ded4af61a382dca57736bc1458d36a57335ec22f8dbaa56f02040c852b58e5a1ca430a864a903b000440e884f0e754ace2ed8670a5630d1c0c452af8bba4a42956c1bf03154aae2ed86b68ea721cc3a952a98e521bc42a280eaa54f1ee48edd1db07a54a961d7839d008200ec15152a3875e0e7401e803705454a862759290a53f36ec94ec6991b6d4a6e040800ea29f0ba48a752998d3a366a0bfc56b02fe068a0c1c3830306071a94bc6030da54a5616481e70495267694a834f0696267294ac99306aa2722949c4f90e4a0c641ba83930d9649743f35291876a0fba932c5ad24c94a3e933840ea51b0e742d681c6a51705f40075289865e0b62943c5a70e362214417528583ae068a941c36303ae15c493152478e56491a940c1d706ba0dfc1d9527f8b9a07fa93ec0a1013e24fa93dc2c104f949e6107824aa4ef16b42d783b2a4eb15b422746978e5a1a5a4a2c945013a2532939c7e5072549c61c282dca4df19fc33047cf8f9e476c1e84a258512081a501ca250142027c5014a25944a0274580526d8e3649469288392a4d7079c12a521da43a1ae2934c797067a1d343ee5267876a0f6c007526588fe121430e8672a4c704140d252618e9e20ea92fc6cb24bb1d24434525b865a0c9c16c52598c3a17222bac1d70ae9207e43d881e906f1d3441b85a6a4af075c2b881a28aeb15d40d152558b5611fa929c3db008549463f18885910e22123c3c7870eef21d43bb524f84a60104209524d90ce1b22925c2f924951e264318788a497064c0844d039a0634041d952498bca1722184c34506120b72923c6070da5491630b864ea4870b241b081e704ed49061ad82daa47f)) (q (ReplayFast.packedGroup 6 0x306a091c72b13de048c52292f90e9d048e2db85ad07620eac1ce8123246a00bc0e452f98b66113c004872b034e4bf40c5842117b91d3e2d9844f082e1cac97c8a4525fa2f742108bf302d2160466b819b095a1e64294874f10554bf639585b707620ebc1d583a5073a4bf420780df247a2ebc497812b006e027c5f583cb18c14bf6395872d17f2016c017806300c224bc5d78a9f0c26027c2f68c6ca5f316b41d8839d0246071297ac72b07764bdc4f7835724be22c42ad84ab01c21c7c2d9870b11021d343cb819b089e4be407e92fb25ea003a97dc1650e560ec4214808317e64a340b48a44a5f31cac2db8d5d1aee0444013840f18820fdc5d752f78e5622c42d983b1074a03dc07c8b4f0d624bd4007844f010a068a97acd771aba16dc97a8063081d4bd6396872b175e0fdc1fa8c411b520184309525f8e56073c0e889ef12d603e460688598d622d3a3cdc8870f350eee394872d0ca20ebc1d283bb10af173c13b44678d4a35721ddc7290e5a1944149872b0b5a192c95a85c30c3211f41dd86ab0d622f745a7885708ce35146ac845f1a91215e396872b2486182a1ddc5ad08fa16dc6bb8d5d1b6e363c1dd845f1742103420789271a7a0a2c8eb44d3a4be2162233c72b0b6e0eec2068bae85730ae41aa870b10f221f43a387491062215c41085a70d0a12f423384d307994bc639592f0a5e71cac2f086b8a5e313cc35b527582ae04f25e8c9b907fa2f425cdc72d0e522e6c93a8bfaa5df037c49652ed8bde2a72975c5eb1505257e2db84150e5a1cac4b4896b237a257a974c051186d4b9e394872b17fa1cb45fd85b7082a2ec42f4804f186d4b8e2d386cd24ba20ca93ac62915d5498e39483b1075e0e9406f82811262493e0478aea97371cb45cd51e9875e0eac1d2839d006600f491e51bd8bd226e46a88bd187ee35b25e6c72d0e5616dc2078613175e25ac54f805313712f06396872b0c262fe44b48a9d175a17bc0298c36973718943158ae496f31cb439585b7075e0eac125840f0bb218225a2c3150d752bc61e38a8995e2078a493c72d0e56176411e860a8edf1d3c3b746558d5a03946504293852619541d783a50502249a4efc2251a65259e0268c36924f0a4c32a872917a61cb45e68ad10c4e19e2175c7470fa60baa149c655075e0e9413e8292915b14140aa47bb8b6e0ebc1d58065249d0a4e149872d179a19543948bd315a2189c6d842938e562f443968bcd052617a45cd85eb15121b1c493872917a616cc1d883a50d5a1aac5a28bc103ce2b44045926313bd1b1e1d883af00e2037a149c6550e562f443948bd30e5a2f342d983b1074a1b1c5a2829303ce2de456889df0c4e06946d881050d562f02149c72b17a21ca45e9869f115a1cb42e6872b0c16174c5e88a890642184c58886c7168a077417c872917a60e942d983b1034a277c1ab8563039e16dc1d591bd124e0a4c022804d02c6259a149c72d179a125c15e872917a61c7c1d7839d04621eec3de87470e9221e43b487e710b21c2c06b83930d0e026c14982ab23d146f63968bcd057a1cac5e8871f07620ebc06f804500de08c44b387bf0a0a1d2c5ddc86d0d992de63638b45115a0ec41d781e7048e2b4406f808b124d2c462e6872d0e56176411a860a8d8f1ca45e9872b17a20c741a986ad03ba1c7c17587d30e8e219c36348ad8e522f4c3958bd10e031a7c6d446558e521cb432883af074a22b413b872b17a21ca45e986ab1782195439686510c462f3438f83af073a07740f381f51512192c95a8321057a17ac30b9275181236946d6870116f2011411887bd0e921f9c42c83930d120a34244849716222eec49380b305512de632a872d0e5219440fa864b24ea1cac5e88bcd03ce2a242f585b707620ebc1d580df186e249c02691bd12cd22b632a87290e5a19443958bd1179a4b840f381f51512192c2f585c30c1636a232ac6550e521cb4456872b17a22f4c1d883af168a1ab497085cf0c964ad40ff86170c3236f45bc92e30466037c6208927019a31e404092e58072003a971cdb7075e0e741528d3d05162c42970c7290e5a2d9c32852d18786459e57881e098731e4c43d877c978f1d2c42d4b798daa1ca45e985b30b5a0e941ce83490a9e2de43708bc68cab1ca43968c390ca319542df86509873188c3958bd10e522f4c3968bcd0e3e16dc2d983b107560e945b3802903e607a40158b451512058c0d286ad063a17ac4b389df0a0a207a5b3c3af074a09da5b2c3af074a0a025adc72d0e56182c0398608956b1cb43958da91a36091c309c6130b7a18424dccc2b184e0fd461b495590ba201a48ac3af0756093412988a18052459a07dc72d0e561ca438f85b70b662da45b28b6711422d6c24985010bd226e407d895503a20c8c61c8ab50572189c34488590e921dfc48a828502a94b0e396872b03ea079c3094b378e9e1f0a48ac0fb12aa22845ad8045009e2d8448a40fb987226e43968b650e562d9c07d872916d216dc2d98ab50c4e36c43568b370202133a960c24703f92d7e961800e93731ca45b48b5f0e5a2d944508b5b01f616cc4dc8625077635525aec65d1b5d22869688b5d114201141d883af01be4b0448a4c3981f629ae1d783a504f9228607d872b16ce1cb45b2872916d20ebc1d588a10bce17ac53592e1187209543138ab503ce2cdc3568c40a5c3) (q (ReplayFast.packedGroup 6 0x2fec2b181cf0e3e02d452185850b4e124459e8292816b1cb42d683b1024a03ec1b6837517222cc405a818283731cb41c68b4d10ce1f943948bfb06ae073c3958bf90e3e0ec41d78127025a290c07d831906ee0e4c0dc8b4f02ae040406f8be3125a13f415d82b70d9a2a7457285e70e9506e6396838d169a1e740e7872b17f216dc1d883af0756058c926925f125a01b406d92650c26026c64d81950371497e39682bb056e2a749218ae4a49b1cb40378073125a0aec54e438d8fca1e743be87290e5a2fec1ab81cf0e562fe438f83b1075e1ab418e925f12d249342cc84f90a022fa45d68cc7024e04b452180fb06ee0e4c0de809b01b624b439685b707560e3415d80cf153a06f40398a43024e48d2932c06d00de27ba926c72d0e562fe418e872917f61ab438f924ca4bf0c740e7850501ca054289bc72b226d1efe3c0885d0f7d47a6435877e8fcf1f9c1c951bd8b9a17228adc2d5169944f639692650ced335e396872b075e0eac2e986090b7e173493c867297e70ebc1ce820f05452fae026872b0e5a2fe4191850503a21c7c2db877f10d2054c0898bf317d6104a5f9c00900061cb42d683b1073a499c01d8bdb1822072404f8a4297d7179c3654bd18e521cb45fd872b17f204145a686ad12d216dc01d802f081e2eb40278c40979b2f8c0828b4c974716dc1d783ab04a6104c5e04b618b9a18225a7c7290e5a2fec3958bf90d561ab45f18101169904ae1478d3a82531cac094812b0d752cf639685b307620ebc1d2844f0852020c042842517e2036c0d1928d17b624b44f68a43013e05a46284a8390721e0a4e9c91f125e0fd44afd13d1a6524be693828b1ae5048e396872b0b6e103c09185cb125d247e6ac828b1a45048e2db840f02461cb439583b1075e04c45d68baf1746274c6d486ad167a04044af8b4f15061ac406f891e969f04c42db840f0e562ebc4e98da90d5a2cf43968729075e0eac12a874b0b9e2d3c32649d38b6616dc20781310e562ebc454872d0e520ebc1d589ef04aa094c01585cf13a62d3c325864d16c21d2c48f8b3d089e1ab40668c7901064b925a7c5b7081e1cac5d785ad0c2a186423e8ba1169e2cf4356915a969f1cb439485b303ce2916227865093a71cac5d78c410d5a0be459e49b98bda4ba24b5c72d0bbe0a7c33949678e561ae240fcd6d1b06117c6d2474196122c741e58b248e631cb43958bf9175e2f745f58b33079619746b943bb825a48d215cc6ad25990abe18e86cc82632f444dc8d4507f23542091c4ab0776048c3558131055e16dc207872d075e0eac6208d5d1aee0fdc5d682b90e622a0c12a85cb16f11cc6396872b044617ac3098da8857322a40158731001d0abe098812309fa1aac1dd8439095616dc01382af081a30346d48d5d1aee27bc1fa88a9001e0ae468d873185f216cc1d2811125f215d215cc72d175a088c013855b0956038438f802507861fc43fb87310e821fec3d581e303c20b7c15c810f092e01b448f42af8b9610e46ae8d770baa249c69e8c0d0bce1cb439586090c160fc411182471a3600941e187f10fee1cc43a087af0ff61eac104820707a6078c0f082af06a64a4a098c1230d5612ac396872b0262207c2e585d511631824032860a903f16dc206881f13de36a240fc03300060ebc1d58061049a13fe17c810e826313fc09186ab0e5a16dc2d683b1075e0eac1ce840f01ba207c0988c411b5231e46ae83fd13de247c1298215041e00f493281c91405207e1d783b109fe03742db840f024613f435583bb09561c7c1d58647116247a491a812901f60c644b3825312d603e44f78d6d1aa230dc40f83f713a527be39689ef0bd24bb24f7c72d25d62eb24b5c3ab075e094c2db840f000607fc6208da91aba35dc69e8d1b044a0fd454149678e5a1cac497c5d50c1122c62db840f00061cb4395810f1162184c9618b78916316dc207895f0e962f048de891f0d622a0a3a5c3af075649aa358c5eb12cd13fe00181230d560eec255872d0e5616dc2d983b1075e0eac1d2839d006e00bc01c840f247a043c22780df0c3213fc94a8bc10c2646f448f8a830bd630dc026895e89ff16dc207872d0e520ebc1d581310c9a094c2e78bc1188234f468d91bd044a2a0a098c72d0e561ca42e586090b861932091c3bb0ab612ac395925f024625ac27f86b10006042c08789ef00121cac458871f0b660ec41d783a5089e068c30c8165169e04c406d843717ba24bc0bd8181148a2e4c2c4809f06e2169c0dd879b105d04c6395872d17f21c7c2d683b1073a10845f980b1125e0afc24286570d0a216c3a588350b4e15ec2c08beb148a04c40e44b4f80121cac458872d0e520eac0178039179a245494a85cb0c9902c61d883af016127be395872d17f20ec41d78489092e2f7449780b18162036a358c3bb0d62009c39588b1095616cc22785b307620e9496f810a90b3169c3a7c77f10d620ca358c72b12d61cb41dd87290b6e16cc1d883af081e2f345d7844f01be1864497804f1372172c3268b7918824b0c42c4123a4be1cac45883bb0ab603842d992f713de0d5c97a86b1169e03f4091800f19ae29143a785b30b5a0ec41ce8157038a4be6042844e99af1cac2d983b1075e113c04292fb084a020c6288bdd01b6027c4974c1b8e961daa3a7c44f0e5616dc2078baf010a4bec66b8cdb07ee) (ReplayFast.packedGroup 6 0x1e5c3a4874d1042220425f870b089e112414940b1816a044c394872d17f60d5c2b1872b17f216dc1d883ab0162059418c804501aa2f8c363896906da057a363c4fd039e0c8c073852982aa30e40cd436d8e561cb45fc80d517c613f43948bfb0d560c64058808502ca0d5c2b181cf032622bc38f80e1004e066c007810b0f2601840318747153a27bc43383210d990c66396831901aa2f8a18cc72b0e5a2fe41d7839d074a0eac05a8113247a25a419185050762037c496872917f6073c38f85b70d56039c18c87470efa219c0aa86cd009e179c20a8bac81ab1cb405880d517e2150c176c5b70b66131206ac0b1010a02d408987290e5a2fec1ab8193115e1cac5fc871f0b6e16b41d883af07560e941ce851d01aa16642be85810af62f6c5218be9039202ec23984f5031e003c253913706da48f44b48ba30646179c2ea86cb0d72219c16a8747169a1f4c35680e505d90db62db85b3020f009c26740d58162059405a81130e5a16dc2d983b10756041c0af80d512d2039c2678be2824709dc32641078a3a02c404281930316059420b80b50e521cb45fd83570ac6073c45785b3075e0e94070819b0f221e5c3a8874d104a22042948499020e09f457281230b860db4007802b08aa205a1b6c5ad02260e741d881c90e5616dc01d84f50d6d048e05880850e5a22bc2d984550869041e394872d17f60d5c2b1872b17f21c7c2db85b30c461c2c35584c517c503fe311812281ab02d4089872d0b6e0ec41d5815f01aa25a207dc15f12d102c605a81130e5a1ca42d683b1073a071452180b117e205a42c080ff12d2045407d80d501ca2d340838cfb0c3e1bc2083c7290e5a2fec370836c81ab1cac3968bf9064614143948bfb06ae158c0e7871f07620ebc0cd87930e8e1df441881550b4e011406a92ee81ff1cb41ce85ad016a044c1d881c5148605a42db83ab020d02c605a81130e5a16dc1d883ab016203fc4b4810782be2d3c67b40ff81621cb41ce85ad016a044c1d881c514861ca45fd872b17f216cc08b8be9020e03fc5f184a10a9a187c37941078e5a1cac5fc80b10e522fec2d28be301ff1aac67b40b18e5a0e742d680b502260ec40e28a43074a06b40b38b9101622f8c083896901ce03fa083c72d01622f8c1ce85ad016a044c1d881c51486059c5c881ad0b6e0eac1d2815f01c203fe36386d5069102c6396839d0b5a02d408983b1038a290c0b38b910b6e0eac2d2896902be1cb41ce85ad016a044c1d881c51486059c5c885a512d206a45a780ff0162020c63c40b18e5a0e742d680b502260ec40e28a4302ce2e4408388af0162003a2d2c72d073a16b405a811307620714521872917f61cac5fc871f0b6614141918117022a2fa407d84a10a9a1b542d286ad22b516961ab85630e0e169436446c78e521cb45fd83570ac6073c3958bf90e3e0ec41d786ab09fa1c1c43c887d0e8e1d243be88311042169c25f8445052610845ed848b090e24b45d680df0d8e01bc0228a9d12d20c840aa4b3d8942131240bc3a5075e09dc3968729052619445cd8678820f0e941ce861f069102c6396839d0b5a02d408983b1038a290c4578817020e0a4c21980b1011a24b2083c4170e5a10840838bda902f02d40d48817032a312459e8b4f18f12cf605a81a9032a3124001924a902f044c39688af075e0eac1d2839d005e00ec01c923d174613e62e6846b8baa1722083c72d073a16b405a8113076207145218167172206b40d483af07560e94083887710f221f43a887470e92205c418846b005e00e406f923d049624b44b48a9d17d62f02235c7290e5a2fec2b181cf0e562fe438f83b1075e036c62a892d003a122c00085a708d61d0c27c850123b5041e396839d0b5a02d408983b1038a290c2d981070c461152083c0b50e521cb45fd83570ac61cac5fc871f07560e9415c870b169a0bec16a8b4f01f604544b440b58e5a0ebc1d28b5f016a09dc57240b58e521cb45fd8563016a1d1c1d58b5f0e3e1cac5fc8879249a188c15c8b4d074a0d5c38582fb0d562f8c0838cc7115e0ec41d7808b125a036c06f802f167a003a926d24d0e5a0e941d78b5f050209b4572524d8e5a0e941d78b5f050219e45724cc796be1cb41d783a50526331c140809315c9331e9708b5f8e5a1ca45fd872b17f20d5c05a874710f2158c38f8b5f0c461c2c3558be305722d342db85b305f2133a5afc5b308aa0a4c39683af074a024c13e8ae48fcb188c2d983af074a021413e874b88a62e6c149438d89da0c4c35d42ef8d5a0c7417743758b6e16cc14243198e5a0ebc1d880df125a21e43948bfb06ae158c3958bf90e3e16cc355870b0c46023422a82928373023414940b58e5a073c3958bf907620ebc3be838d169a02d44b485050646054c0a8804501c2037c496804d153a06e40f3808b15c906e61d583a505f502d62db83b1075602d40af8b4f198d02d6433872b0e5a2fe438f83b1075e06e45f484f9016a24b406f926500da2a7419086ca816b1cac3968bf903722fa427c88310f3a1ca45fd8563039e1c7c05a838b063203ec0928a430b0a169c06881bc816b219c396838d169a1cac5fc81b917d213e438f80b5169e1b221b6c2d5172102d63f281cf0e521cb45fd83570e3e497c1c988310b6e0ec41d583a502c602d401482fa816b1cb44578b5f0e561cb45fc84f90e52)))) (q (q (ReplayFast.packedGroup 6 0xe94309823d048e01b417d893116a20afc18e84b90cae1a1c42d885d00c62eea25cc5ad075e0e7426940638e521cac5fe85b70b660eac1d282fb099e2d443578be480c31ca43958bfd0e3e0c8c5d88501008a017408981d102a6017e3c1883910de1b2a02ec729176201141d885ad073a0724523805d12da01846d48c6d00be32f2030c72900ba25b45d8804500b61cb43958613048e018c030802714e201da030c7290b6e16cc1d583a505f62d440308ca101d20f6a031c72900ba25b42d6839d076207245238bb1008a2ad4655805f18a9018639485ad073a0ec40e48a4705d23204624805f836e12e202ec7290b5a0e741d881c9148e07340588bb109260114396872b0e3e16dc1d5815f004e0174309823d048e01b449882bf00be035c3b6883910be018431192d280c331543948b6515d609c4638405f8e520ebc1ce809d05462cd202ec7290b5a0e741d881c9148e016c4598c6d1ada32f40d48ceb001e021443c405b8e521cac5fe80b10e3e0ec42d6839d00be2ec424985e90a02018c022803500620724523805d1b5231b465e81b7097225b402d806112622a8415f809f06422f7c2428657115d12e60e687290e562ff428080b10bd2124c38f85b70b660c8c365886910de21ac41c88330f06169c0aa84b901c20f6e2678be480bb1ca42d6839d00c600cc01a80b10e562ff402f8bb10bd2124c396871f075e0174309893100c20afc4b683db0d0e195c269c48505561f4a1edc7290e562ff41918501016217a438f84d280c702c4394872b17fa017c5d885e9076216dc2d683af07560e7406e893107b6010401f8161039225b4523804f182230dc04e80630fab0aac59a43db8faa0f6a43ccd8308fe11845ef47d58e520ebc1d880dd1262017c396872b0b5a0e743098063090a1f4c10782aa8fa71ca45ef80b1166a197443c43db8e520ebc1d880dd126202c43958bfd00be2ec42f48c6d019a30da031c72d0e56335c309405f8fa60f6c43387d300be195c05887290faa24c424b82bf0e562ff438f806500c62a844b685eb06421414457c4d30d0d219e2db840e8fa71ca43ea893117be1f4c43392a310f31ca45ef872d166a19dc0508c7490cf1ca45ef88670fa61f54498872d076216dc2d683ab073a05840e4896d148e027c6088c75009a19dc5f98aa090cf1f4c05884890e521f5449882bf03a61cac5fe871f076216b41ce8045006201940e48aa1148e17ac04f868701ae208642f87e990721db23eac3b1075e44ea3e9c00300121ca4058872b075e0e7432b865d166a0aac10b803d0066487202fc5ad07b6121202ec72d0e560ec41d780dd00be017430947978e56175435b46b192621ac45504795889211545e9479386420c8c550807312d91e46396872b0b5a120c23f85d307b618223a8c0b10e5216dc1d783ab04aa104c55089b917611d361348d108e9720e43cb47498e5a1cac2eb860a8e8f1cb439485bd0b8617942eb85dd0c9a34ec699867f1a6d12fe25f89eb139605b44c444bf897e288c0b48b8a8e1733cc33f8cea8def33ac0ca8c9a8d8f0ed48aa45a582da33ea07fc72901fd14a639485b30b5a153c30b86f281f71cb439482930ca203ea27fc7e90d1112fe0b58167148106e60dc89ac897b350466983758676097a1b6c72d05df177433841b98e522cd459592c915fd04a60b58cfa81f70ebc1d2827d016b02d446a809311f902d6046808f133d02c605a80fb07621cb42d683af073a02c401780330062036c63c81c9125a290c04e82a3166102c61d285b307621cb405889ed034a02d401380fb03461ca45fd88af001e4a2c3f2817f172236c45f886e11b7a03fe30b86f6816b02d439683af0762037c49680fb0b660e9405889ed034622bc2db8c41019a31e404080ff12d2013c5d681290006113c22a840f0c3211cc21b817b018104a639683af0762037c49680fb188216cc1d280b113da068c04080ff12d2013454e81a5115e0eac007803917a213fc12540ff8e5a02c44f683a50b660ec40d288af0b6e0eac07f40b58e5a0ebc1d880df125a03ec2d983a5016227b40d181a5115e16dc1d58c41019a31e405a8081153a01344b480ffa46a03dc094800e81f70e942d983b10e5a02c44f681a50e522fec3958bf90d561ab45e640d5810245d205ac72d075e0ec406f892d016a0e942d980b113da06940d1872917f622bc3958bf924862d343568c41019a31e404080d501fe00ec007802b04ed03561498db10892357205ac2930e5a023c57240b18e5a0ec41d780b501be24b40dc80b1235502d6394872d17f6158c1ab804501aa2f8c07d80b512d21cac5fc850506460dd417743198886337a177c1cf0a5102d607d80b1016a044c394872d17f60d5c2b181cf0e562fe438f85b70b660ec41d783ab074a057c5a7810101c22d340cd87950f2e1d243a687d511020bbc38581dd0c460a043a540fb816202d4089872d0b6e16cc2d683b107560e740b281c51486059c0b48b9117e216944b4815f169e35746c7844f087e0a4a06ac0b1016a044c394872d17f60d5c2b1872b17f21c7c2db85b30b5a0ec41d5839d0d5613f406a8165038a290c0b48bf10a9e152c36a84990e0e21f43a48821097a038407380fa81ab1cac3968bf909fa1ca45fd86ab016202d408983570ac6073c38f85b70b660ec41d586c712d2057c070819b0f2a) (q (ReplayFast.packedGroup 6 0x17e394872b17fa0c8c604871f00be055207cc3db00ba0f24394872b17fa02c45d884930bd214041f78401100e21743c082af18120af407080f912da0c8c0aa40f98e520c745a883db01621cac5fe8bb10bd20fbc15782bd181230dc249850100ba0f24200880510d620cc38f83b10b5a0e740ab810101f2072465e8be513e2291c0db855d0b4d0c761f780b10e521cac5fe8bb10bd20abc61b83db057a03846048da91a22124c280805d07921004403885d0f02202441c87eb0e3e0ec42d683af073a0c74173815512da055c0e48cbd148e06d406d8393057e24c215ecda91a221ca41d583a505790abe05887291762124c3958bfd0a0201741e485e90802202441c886f07b61c7c1d583a509b20bec03182af16a11366395872d00ba175c30485cb00b61ca445983eb07da02c45d8849317fa14041e485e90802202441c885f10de13a41ed805b0e521cac5fe88b301621c7c2d6885b004e1b2c1c886890d0e003c5b28b9b0cae2f4c212848287df1ca41d883af008a1f0a1edc05d0e521cac5fe80b107620ebc36280dd12621efc1ed8bb10dee17a426c43db8b0a05043df83db00ba1ca43958bfd0e5a0fc41f785d70b9a182c11187d318f2317400c80590eb21f843fc83c50d5e0be45a847d38e521efc1d783b10d8a1f0e06e80cd12610fbe1f787290f7e0ebc1d886c501ba24c43958bfd01620eac1298aa10bd613660668c6c87df161426c805d0e560fbc1eb87c3024b049435d47c380b613643bfc315027d0fbe02e85e509b21ca402d88b309e60fba2c2c7290f7e0ebc1d886c501ba24c44b6804d1542161411a92e68b0b1ca41d783b10d8a037449881d307b6038426c81130e562ff4282832302a21e0c41c885f0f7e0134550805b005602c424b82bf0e3e0eac12985e70efd13663df8729075e0ec436280dd1262074c1ed80e100ba0f242db85ad07560e740b081c912da291c027804d17622a8426c83d717be1f4c04f8c4d022a2da410682a289b31ca43958bfd0a0a0c8c5f681170b0a05443bd8887104613623dfc6c500ba1ca43958bfd076216dc1d587c302c225b428283230f7d1f0e3e1885b09d61e5a42dcc2718821ca42db85b318661f5626284ad17c91f0e394872b17fa02c41d783ab186e17ac550825309e62d123dfc729075e0ec436280dd1262074c1ed80e102aa1e0c41c885f0f7e179c97347bf81621ca41d783b10d8a03744988497057e0f6c015805b0e3e1dfe3ca86888d8b0f6c07081dd0e521cac5fe80b1008a21e403086c500e201bc550896d0bd60c8445781d10a0a1efc0aa46c590f22354030804507b600ac070805b0e521cac5fe80b10e3e0ebc1ce893103a61f0c2f58aa100e608cc4b686c51a7a0c8c282815518f21e0c3ca883910be21a434246c58e5221e43958bfd01621f0c2f58aa100e625b4119893103a62354030804507b600ac070805b0e3e0ebc1ce86c50d8605543c1877f107221ac42f876901ae1e54342865705560a3c59a47958e5222cc2d986230f2a11544f8808d17a51f0e394893103a621e446a8061008a0f6c07081dd0e562ff4058871f0faa195c343885b10c221743f787810f8622bc550807312da0c8c45648af864208c23eac05d10f2102402d83af073a1f5411985e5055208723eacda518da1ca41d7839d0faa34ca43cc04507b600ac02e83c900b61ca43958bfd01621c7c1d7839d1762124c2f485010802202441c885f0dee31b4538893100f20afc11986871a6621a632b87d585221f5237bc72d0e561bda1edc72907620ebc1ed88ae8def175c5b043db80ba1ca43958bfd01620ec42db85b3074a0f6c0d289f10dee1024267886917ca36a465080ed0bd6022c5a88aa103ce2baa37bc729074a16cc1d883db005206944f880450162125c065805d0792016c3958bfd11661c7c5d880790bd2140412386f70802202400788390fca217c96948698e5216dc2d984cf17ca21e425888691a9a25a62f0918290f3328464684ad0bc2460c64b43db8e520ec41d585b702c625b42d983a5034a21e44f880e707b512e62e9860a80bb1ca41d783b100ba0374498872d0e5616dc2078751176204c458885cd227212e23a8c5b7081e1cb439587290b661d443098b790b96115447ed26317a521e660a80cd1891017639480b10e562ff402e85e9176216dc2f3840c8f2b0ec42d983a503461f940074793875e0eac269d13704990176394872b17fa01743c9805d00c2134c46a872914e224c40e9804511fa20e43b680d70f2a21843f787c310b6217443687830e562ff438f8969154201cc123896d0a0a055436680e100c51e5605887290e3e16cc343868910f2188c3ca8d4492d3088c396872b0e5216cc1d783a5045e08c410181dd0972174c30585cb08aa0a04496d24f17a523f63948a711262017426988d500c201143958bfd01621c7c3e0885f0d0e195c25c8203047a2a84190822e91ab1ca405883b1075e125c457c0db1261134e2db840d00b90af664d82fb05d22d42030c0b10e520af415f8aa100e224c202ec0450e521cac5fe80b10e3e2ec4249850100ba01844b6815709a636a46368d6d193621a420188091072217c43c868722620afc550806d126121e639485ad0cae11a42428bde90d31ca42db85b309760f6a269c05d0e5201844b681570e562ff45d885010162124c396871f0756) (ReplayFast.packedGroup 6 0x107c49886590cbe2aaa4b6c4431b5d24c60588b9b16ba2aba3cac5db0b660e941d88081034616f42e1872d0e52193420b84530b5a0ebc1ce83490a9e24c44b688510f2a20cc09447958b7a170c39687290c9a105c2d9845305261e543e1496d85261cb45e18b75176619644034931882e16cc2d6854f074a0ec40d187e511660cec29389c301262aea496d20f04c1242655b86e7159123f620b85b30b5a153c2298cfb1b6a45641368ab702da27f246ac9c301162462459c31919dd22b655d86db15bd1f962218db48fa71d6c20b83af073a1d8c1548c750b7a170c39687290c9a31c420b85b30fca114c145826d08862a923adc5db04c6170c2de872d0e520ebc1d2827d0c9610e43e9875b0de61bc419b851d10f3483c12f475b875e176c1ce875b1067178c152475b8b6602042d683a5073a0d241d881a30e5a16f439485c3075e09f4325843904ee176c131800910d2204c405882d10e61f343ad825f1066071416d82f9018e032c43c801b012d21e6642833b194921a620b85b30b5a153c20e841b10a204a6094885b8cbe197405841298e5a06e432c8af913561b9c094485199e6149c6dd4833874a0e741a4825d04be0b741878823897a0a2c403ccf3067636ea3e9cc75100e1f4c20d4807902620b43e6825d0516178c62c48059206248405188e08fcb16cc2de85c30e5a1ca432684530b5a319462c8c710bbe1794221848318ea318422f876c8fab1f5447380a312111f5604f80a114151f4e22f85e118c11f0e2e185bd0e5a1ca42d9864d08a636d4221876c8f7f1cb451a8a330cb628123cac6d917711e0e2e187290de6061c378478185f246fa3bdcbc51786189c564476d85261cb43948bb50ed71964562862717711d8e2e185ad00fe177423f475196022e8432d8b9c8e9f179415246c594062472358c1a90d0f02ac342c001235a1d8a03fc72d075e0e7433b86710bbe0a8a03ec07f000601f22c2c661083615ee8cf885089b3451c12d430b86160b741c1813689af159c2dd44d38e4e1a1a249c56f0e2106960eb81a4891f0b2c13e43ef87660bc413b43db86ae1c221b6c037017d0abe015927e824b00048f7816e82470c8c28285a70e9e0542039c02f01b208fc03c4063804e003a02dc729075e0e94091805b0052009c13b806315d6099c68d405b8b6601cc227805b0106048c01787291166003a039c05b024600bc39488b3076216cc1d783a517a601cc13e8aeb102e024c01489f12536068a039c0b10e522f4c24781230e562ff439683af074a0e74311865104ee173c32592b50b8618640398931024a01c4123823317620a942f4895f16690496394872b17fa02c43968aa10c1617ac18e40738246011402d809b0e521cac5fe80b10e3e0ec42d983a503a60afc06b876d0ed620e442e885f0f024b4c2f485eb17622a84039924312da2d44191850502aa038407281a513e1048e394872b17fa02c439683b10b6e0ebc1d280df1262048c5e982af04fa09dc09285cf082a192c5d886190bd20c766c182bd887e3542157c72912590496394812317a60ebc39683a5073a19442e582770c964ad45888619054a2cd448f843f1a560a2c6c54123875e0ec406f805b0e5222cc39685b70b660e941ce844f08aa020c30c8125007611cc061836d054a17941f584150b962c4409141258c4602c439483af0762037c4988497057e074c02d809b0e562ff4396871f0b6e0e7420787511762173c2f481310c124b4c58885d310be0a9441c8b350eda247c49783f701ad03fe2d983af074a09f422980fa81f34a9c104406f8a5203fa02ec30f05b1016e02e896900b501868b383c480b7016c62e8c790e5216dc2d987d518d1017e13b8a4480b7017439583b10b6e0eac07c805f081201840b0805b024e049202dc3db00ba03e402f840907620eac39483af01ba24c42d9839d148e027404f8b3517be016c12582ab0e9211c42e5844d11f9016e3948a4701f201741d783b100be102406e8931013e2f7c1eb83ab0b6e01840b0805b0efd018639483af0762017407c805f0812037449883db075625b4030885b009a2a8489b824a80c31ca43958bfd12da141419183db00ba03e402f840900c2038405883af076203744988497057e074c2eb85e70792016c38f85ad073a1264037811309d64a840a88bed02721dec3c181c7110e20e4411885f09ae1a1c2bd865717ea150c241406f8e520ebc1d8805d01f2017c20480dd126216b41ce81c9148e027c5ef83d70f2d018639483b10b6e16cc1d583a505f6058c03184cf16a225b40308ca080bf0f6c394872b17fa02c41d783ab00be0af42f584d3154101860748be480bf03e41ed805d0e521cac5fe80b1076216b41d783ab073a017c2f58aa104aa01c449880610392291c04e809f166a2f7c89783d70d750186058805b07b60ebc1d5825500d6017439480711262038403088d5008a1cac5fe807312da141419187950e3e074c0aa87831072217c3428657049a17941ce830f0552088202fc0e107b61ca41d783ab1a22017c4b6806f186e095489b89df1541017e394872b17fa141402f406f81f20f6c02e87290e5a0ec42d985ad075e0e941ce802700de055c49881c9197a291c0d4809f19d62f7c93380850fca09dc22786511b45017e157804500bd0abe1ed87290e562ff405883b1075e0eac06e82550d61))) (q (ReplayFast.packedGroup 6 0x176c6dd828b0bc6350203fc6d7171101be2e185bd0e5a1ca41d885b30b5a0ebc1d2839d016a026c03f82a9016e1bcc3788783030601bc216842901b6068c325827d01f623f405b878301d601fc456406f816e1e0c07585c30e521bcc19b83af016a026c1ce807f055201bc396872b0eb6362c695828f0bb217941308d831aca1f1c2348875162e2c643fe85e907a102de03785a5016d1fde02d8b2b0dc22bfa2d2c0850373364c094c6991b1d02de1d780b501360e7403f82a90b8616f43968729076216cc2d683a50692169432688ff01b6068c0948485084a10b42f280fb104602dc14788d5016a01fc2d6809b0b4a16f42e1872d0e52193447f8129090a17941d7839d0552109421683a506920ec406d85b3034603ec05b87c310460a3c22b82dd05fa1fdc8e241298b660e941d881a301360ebc06d839d06924a34154872d122e10a44c4828f025206e448588b2931316cc1d283b1034633cc4038931132627ec0b48aba922f16cc1d283b10346026c1d780db073a0d2494682a90e5a03ec41188fd851e22cc47e890b920a022c4d248fd8cb2242c04f8a0c91672aac32c8aa6904716cc1d283b10346201c4988ab71326023447745a5816a026c2e185bd0e5a1ca41d783a50b4a1d6c21288228b4b23f41d2839d06920ec405a809b251a0ebc03f82a90e5216cc0d188b30372245c09487bf16362c542d28af4922f1ca46dd8807102d04a60dc872d0252196459348b380fe22cc05a48ff816a026c04348fd8b8616f439687290b6616b41d783a50a9e10a4411c64b04f901fe05a809b0b8616f43968729076216cc1d783a5073a177c3b1807f0cde0214212842d01b6068c32586f104fa0d2407d80b70f860a2441188d59342022c47f4823816a177c04d87630e5a16f439485c300fe1094325866f010a10b437883af074a09f41ce83490762036c2d981a301f602dc3e1828908ae0b7417e820b0fef1edc4168765015202ac3fb816d0dce33ea3fbc08b13511f0e1368d36816f0ec404d928d016e0a245528aa913f22a8c556816d19dd02de3948d41016e334a037c0b50136170c2de872d0e520ebc1ce841700de1d8c15487f70f0623f446a864d10462424498828f0f862c7458d86d9162924264848ad891ab02d404d84170ec6170c2de872d0e520ebc1d2826304fa192c21c891711aa106a48bc0b50136105c3b1846508c217846b948fd816a026c1d783b10fee036c3c1839d082e1d8c154806f0b8616f43968729074a05fc0c388fd0c9a03fc411890912621f0c48b828f15e9245e12b86db1635242620b85b308a61cb45628ad3154e196c4b64823882e16cc2de85c30e5a1ca43268453075e02d404d839d0ec60aa4232882312da24c41448aa491fb105c28e80b501361d8c2e185bd0e5a1ca41d783a504c609f43258439083a2356409882d0f9a0974459c28f051222b23fbc0b50136105c3b1806f0b861ca43fb80eb0de61bc419b851d1046107c409882d0f9a098414788ad8bc634ea411c46508c234ec2f28d728fef0ebc04d839d0552105c2d985ad074a0d242a787f710462bd45bd828f10a1208e20b85b30b5a153c1d8809b251a11944288a1b01462bda3fbc4170b6616b42a783b101364a343948807051e11943df8b1d16362c542d2c6db0b491f4e2d685df0bca11f205ac7d3010602d42d685db0bc211f23e9c0b500de170c2de872d0e520ec42d983af074a0e746328085084a10b406d81a318a2192c378827d18e231f41a480fb04da02de19d88ad0db22afa037c4570b8616f439687290b6616b420b875b010202bc05b80b90bb611f42f2806f0c9a114c3e980eb1a4634dc3a3843f04da2b2a037c4170b8616f43968729075e0e94131827d0c9610e420d8813105a1f3412f825d066e01bc41147d3882e16cc1d283b1034603fc22985ad073a0d242a787f70fa623544598917011626f2459c4171166149c3f247d38fee105c2d984530e52095c3e98b0f0db623f23fbc4170b6616b42a787290fee22cc3f2852711591fde20b85b30b5a153c229890911f91f4e20b88b306761f923adc5ad0ec6120a05ac75b016a020c04087d30fee03ac2f18d2a8fef020c6c580810b660e941d881a3075e0e741a4883319be364c19d85b30b5a153c39487f70bc634ac145881795ee1b6457e47f7816206e432e8b808fa7337c39683a5073a177c33b8d2b050603ac1a48d93067609848cb87c6816b1d6c2e185bd0e5a1ca41d885b3075e0e941ce807f055231d4632808501b6068c3e9864d18e209b405a87f70de210a407d876b15951fde62883a5073a31f41a4833b15462b0432f8ab8816b1cb405a8aad0cbe196c56947d3810a31441d285c30b7a1cb439483af04c609f4325843908523174378801f18fa0cec12f87cd105a17542f087f718da31843cac3f507851d6e2e185bd0e5a1ca42d984170eb619343e9808108a6176c3ca80eb0de61bc419b851d102e0a4c20e8813105a1f3412f82611262197c32d8bb4926309b46d748178b660e941d881a30b7a170c39687290c9a0ebc1ce896d102e0a0c15291e30bca117c2218d6e902f16f42e1872d0e5219344b684171262205c4c491e30cb2024c4d549898e5a197c32d809313c1205e2de85c30e5a1ca432685b308a600141d883af01fe2e6c40b80df1a6e08cc0fe49318e5a097c3e6882d1026) (q (ReplayFast.packedGroup 6 0x214622b82830ced208e1a380ea879701bc2e2872d097a24541e5870b0cb61dc23dcc70b0e5a1cac2ba86db14da2e342f78b6c8aeb1cb439587290ae9019e2f180668ee32a4c5318ba48e171cac05889ef115a17b45d740b5804e0bea033c5e1075e0e742ed82a50e1602d403785c50baa267c48a84bd00ce0bf418986b513121dc4411929910a20f2c3a0c69d1ad10f2e40b872d10021ee422b83cb0e8219645824801995e135469747b984161edc3dc882d0fc2200442983d10cc217a42f68a7e902f1cb4395881690a31cb43948d6d197a365c26a8b25163e2c8c32c86db01f5208e6bd8ccb104613546d0477190a2058634e913280cf175425e85c500de24541d7839d054a170c396872b0b6e16b435d82dd05b2019c268833709ea150c21b8435094e115c41181610ee203ec3f889ab16591fc62f585ed160d03ee2e185bd0e5a1ca46b683d50ffa21d43e3825b04c6193407d47718e52298452f86d914b10586255845705be01bc2e283af07560e941ce895f125e058414583d50ff621cc3b887f11142003c05d802f0316308c0c98105190e005407a48a18872004448b891e82c324bc22b84bd0b8a01bc48a83b10b6e0eac69d8cc311420f543fd88730fe226e400780bb005e062c0b08c3d020a0fe464f8143129126e621c80111ab2245e4e983c290471cb43958dbb10a235ec6d68823122e26b65968a5b135717bc582499f80de17142e185ad18fa121421b85430d3a31a24c4c5c50a8612a2033c06f037e00dc033836c92b306fc09f49178b8616f439687290cb219fc1ea8db50ff6192c43984391ac21fc41fa8869803e0f0a411cdad0e5616dc0588b330bd21034584470b8bc61c2a40bcb2114ae17ac58f470b902e179c1d2839d0692176c03785c50e5a1cac1d783ab054a208c05b886915f62be42f585e914a22bcc032c24d04a6019438548698bb6205c2f08823074a0e741a482dd016e16b41d88313038a1ad42e2872d0b6e0eac4978917051621a4657865b1706287426a81171a5e2564252815f02020b6a48bcc751a76179c03785c5122a12f416d88a114d921a62f3872b0b6e02c45c985e9081a2dca425c85b0e5a2df432d8b8090470ebc1ce82a5074a0d242e185bd0e5a1ca46dd8d4110a20b7417e820b0f6221d43e3825d04c619346da867f22e236f240bc5e3074a0e741a485db0e5a1cac1d782a50baa17846d68da519d6257c6998d6d067609843988aff15f21f1c17e865910ea1aec3fe85a490270f5439ac0010ffa21d4399442d8e5a1cac2168b6316ae17ac5ac47319b5a33ac19d915c885b1cb43958a6714d217a453240fd8052472a033c5c500de003c1d885b707560b6409b80fd00ce058a05ac0b518ca178c2ed8d8b00de1714396872b075e0e741528d2b051617542f08d83122a12f439a8a5314b617a452e40b5816a176c03785c5076216dc2d683af07560e742ea85e30bc20a9423e842d1026205c48a84bd1096242c40f882308be349c398833704c21f1c43a87b10416081c17e822704520b64683886918551cc62f0872d0e520b7435a87310cb22be436d8b2e904717542f084bd0b8a01bc2f189151ae634ec411833704c21f1c43a87b10416081c17e88a105b1242e3948b1d163623fe36d86d923c5205e2ea85e30bc210b403785c50e5a1cac4af8851122a12f494e885b102e23f632d8a8b17ae17bc5ce48d595162a342f48a76915b1cac4f78a9e9047178c69d85d50bc212f42e2806f122a1ca416d82dd0d6a1cc44508a6d0db62a3c41183cb150122861d885b70756089c1148d17187a21a617c802f0052057c03d48519b760a2c6a0442d875e0e74152872d0e5231f463a8c6d18b23184145845f163a2c6c58b86db0cfe10b4638484b9b5a4ae4419c72d0e562c6458b85e91601208e3948a9714c62ea2398c9ef0e61205e39589ef17b9204e01b81bf01911f4e05b82608f0721d4425475b88ae107a3a7d1dd04151d1e2f48a948e6b360c03785c5233a08a44508c2e8e1700a400745a589a20f522bacbf7153617bc5d544bd8b6e1032216c5c30b7a1cb4394864b0c9a10e413191a083471b9c370805a81f709b46d140b78dca1b7c02d40b5816a16cc2d6854f074a0e741a487290bb602dc6c98cdf067603ec40b87f681f70ebc1ce8832816f176c1d2839d0692170c2de872d0e520ebc07d80b70c96193421c857504c609743e6882d1026106c20e886910a2149c152845f0bca336a05bc5e101f6176c2d985ad0a9e0e941ce834908fa02dc0d142579b5e117c6b741a3875e0e742f182a515ee1b8c57f40b7900e0cec6778cdb08be02dc2ea870a81f7176c1d2839d0692170c2de872d0e520ebc07d8db50c96193421c857504c609743e6882d1026106c434874f257103ee2ed85e11b7616b423e92b9016e19fc2ea8dac816f1cb439486610b0a2f64425862b0e6902d614183a5073a0d242e185bd0e5a1ca42ed80b7016a192c32684390aea098c4348813105a1f3412f88070516178c25e40b78b6616b42a78d9319be362c19d828b10b634ac3e980fa816b176c2d985ad0a9e0e941ce83490e5a29ac05a80b703460a2c42d80fb08fa1f4c3a38cd30a4e2e120d1c72d0e5236bc4288abb170a189c5c440fb8e522dec5c086d916fd02de396880704ae0cec1458cef19a617642f287d30e16336c22f8ad2816b) (ReplayFast.packedGroup 6 0x29de30f821289271ca42494a6d86b649ea039c02900e529a639392d294cf01945ad4a65807e4a82531c0652279297e03292f082ff075c0bf418383aa060a52dc85b2405037e0ed80de81bb076c06e40db83b6036a0d0c1d70341067e0eb819e88670edc21941c983aa07220e2c1d503891a5639686948d271cb434944a587721292251c3b909450fb61da83ec87d70ed41f544a78772129a254c3b9095110be1db842e886f0edc21b416383b2058a0afc1d902bd10c61db8430886b0edc21a47158e521c52369c72b0da5070e0ea81c2838f07540e347138e521c4a388c7290e211c3e394870e92cf01944b3486b806249d23dec86b0f79295637e86f88fdb0e4c2d392610fd91f8e1c9833d0fb21f8a51ac3930fde1fb2504c1bf01810ab60df92b6854f0a9c1cc82ac93df2c44032872d0e56182c4938b788ee3172c3b88d6e931306a45024959a2c21e9248bc0650e561ada3bfc03d0efd1efe39580b117ba17a45d047b187aa14743b14765a5ae0f4a3b1d18b083d1cee39d80008e831a7c3538b488e631cac03286b70d7216dc2d691568c234b641e845c5804a0f121f0c20905fa0b621eec69d1afd0efe34f8dbc87630fe407c438d8d32367a10ac0650b91084e3948740820f0fd41df40fd80ca1cac35c86b701f70bf4268874e816b20b43b2406f80ca1cb439585b7075e0eac125840f0c21019e01391ca80cb03ec03785c5075e0eac1d280650bb20854109800f05b207b405a825480cb03ec03785c5075e0eac03285d7141101962ed80fd00ce026c03785c50b8616b4242806513e2256452d8a5d13f20b7417e83dc80cb019c2ed812b0b5a026c242839d075e0aac07e80fb00de17142e183ab020e29741f085e700ca20ca083c0670bb604ac2d6809b090a1ca41ce83af05562c6c58e85c30b7a1cb41d2810706922bd41c686db0c9a2a9c5218db4871b0e941ce80670bb604ac083834905b603ec0f38b66820f03f42e187290de61bc49548a5b076103ee2f185e1020e03f4033809b00de17142e185ad01f612141c68a5d07c316b4033809b090a0ebc1ce82a3025627c458e8729163617543df8d3287bb019c095895904161ec443a87c707ba35ec2348dba87bb0f74403833b08d2336a1eec12b04c10ec619b851d23c634aa1c6c06701f604ac04d83af073a0a8c1d840fb81fa041c1d7839d00ce026c151872d0ba619dc3b18d33146a115c52d838d131213444f7920501f50e364fc917f0e61041e2f383af073a019c04d82a301fa01bc2e285b70b660e342ee812b020d0e3607e83af073a019c04d82a300de17142e185ad071a176c242812b14be29521c6c5e7075e0e74033809b0546176c095838c820f23541f083dd001e041c25248019ae619fc6b747fd8e5a20043fe85ef0bd62e723fec72d0e562f5c2f68b9e8f7f019c4f880fd0b864aa43958d6d1b4a36b46c186d9083e203443a87fd0f620f548e284d105fa1aea1d8c5d5071b16b4033809b090a0ec494680fd0e5612f446a8da5122e33ac3df81a9071a32f2530c2290411297e4f88a5d8a8610da52dc0fd0b86296639485410de1295e01283c681fb178407e4a558e5a1cac52a8b190bd62c5a528c9b91b5929162a380ea941309341298029006a003a07ec5e301f927ae019800e922f35b42348da4920f27ac6d648d58e56245a400c72d0e5623523a0c5470de110b6395842d14d903f603385b70b5a176c2ea880109a21ad427a82dd01fa0cdc483895913f20d1c3a049599a4e11a469d47418e82019c2348d9b0d3a36ea483c0670256026c1ce83af055616b4242872d0e562c5c58c8a550bd603ea400c0670bb604ac04d839d075e0aac2d684850baa170c395872907621aec17e83130392241c400820b0f6221d43e38a090de629144ac8740948b1cb43958729162e2c7458c8b1b15ea1b6c6bd8dad0bd226aa504c067066e47ea4acc46912b127e61d2839d01d60d22400c8011a4d241e04d872d0e560ec41d78b13163e2c945908a090cb2027c6d28907102e17a406e8071160527c64fc89f11ae5245e48b87f114ba17a45294a438e5a1ca458b8627163504ae144812a81fb01bc2e283af0756093407e825293df019c6b68d33146a1d3a3a3c72b0e8e27ba51ac2891a6528ce1ea8a0da2c21f1a4fcc46508d235923b8c6ff1aed1d1e395877114c61d1a4f8c4611b1527be3b88ba70bd629e2083c107082927b6396872901622fbc36d8b8493d71a746cb49e19af61a646bb49df87aa198442687fe93971a646d849b98d3236a23a0c7411af526b622b88128ea31cb43a849aba2ca082a4cfcda10d3636f24accd9b09aa330a426c863109925268a287f2923f189414949178e5a1cac4d648fd84161cfe000873f0f6d1f5e00e81e0885b17ac5b743cb806e25621bcc19502490bfe5ee8b190cb62f5a033c5c30e52019c37983af073a176c2f182a5068e03ac62c85db0baa178c2f088fd0b861ca4379834701d634ec6938d3305fe0bf418986b510020f2a17fc5d50bc212f42f18d330b8a01bc48a870b1a4e1b54395871f0b6e16b435d842d09a213d41bc8113006e0bfc00787d700221fbc447871b0b0e204a47ec5c30e521bcc1a380eb1a76349c69986f10a3a0cdc03785c50e5a1cac2d6854108fa34ac48a84bd08be1c2c47e91e28ee31cb43b848ad89aa204a450c8231a75))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac39680650b96182c30485b7081e091c02f49d384221ae2459ca0d04b921a639688b2885b3694032872d043a34ec6df80eb13f229f4403842c830f1ca458d8b1d074a0e7436d86d915ea2c541a48187001d20ce42d872d0e562cb432c8b32857b35a42d6885708fa16dc20688690ea20af43dfcd831aca0fd46a442bd90d21efc557845f057a16dc2068d690b5a215c23e88690ea204c452889d310652abe21f8d448f7f16dc2068d690b5a215c23e88690ea21efc4f0861710d235a42d6885708fa1cb439485b3089e2abc584c5cf0c9527866bd8d6107ea36b23dfcd690b5a215c23e88690e5a16cc3df8b0913c2242c2278293187b196458649e18b6e10346b485ad10ae11f44348d6d14a21d4409889d393c2274a584c5b7081a35a42d6885708fa21a43a8813108be0fd4485895f16122786119805e8f7f16dc2068d451aa2117c41987bf0dae296a434c8571ad235646c58d731b4a0fd421f88690e521fd4407841d0a3a1b746dd86170de11b7636e86e300b5017e39687290b660ebc1d2805e90af35a4032872d0e520ebc1d289e110ae44ec2e782770ca210e45578da51a2e452c113822d044634ec5828c3c955f0e941d782770b6e1034396875122aa099c459cad911662aba8aac3af07560e941ce8d111a060fd46834ad990b61cb4569865b15b1452e6ac8d731b4a345c133802507ea4b42584c0650262274c582c0330439294646a885b0ff91d46396875110b62c1432c8b0893c31864032872d0e561ca42db83af074a172c304864d0c16103c123827690af115c30c872d0e520ebc1d288572276173c13b865108421bc44f08a5122aa00748a592cea2ab0ebc1d583a5073a340c00f914b87ea019439583c30fe644f68b091c7079944ee1db8619042944e601c8914a267007c898c3f5078644be96b83d09ba7173c2e44dbf987a36941148d3a90af18643968729075e0e9421c865110ae192a61bcdbf186e089c6114dbf844a08b46994d6980ca1cb430a867299ef185433847498b961d220d0c1a1250a0d8c0874ce78ae20d749424ce38aca153a66fc083001d336e020822099af143c28383e898bb316c62e85ba999715142534cc78e6a0f4265ec3f10c1932ee16d82d9066e0bf48a54cab858a037a64fc45f083532365bc87fe990b32f465d83b2990314340b14c79887a31a61e3841d18a312ac626c51d094d31268f3825e9873065404c8c338eba1cda60ac2f905b530262688bfd895612925fdc5d30b912fe62a284a895f7098c57d4bf588ae0f525f9c3b925352fc639d878b02e12fb6040818e97d707140644be986c20b041d94be58bba0faa5f1c6fb0de615a45bf4bdf99ce338c1d94bdda3ce09725edc4ad1e052f4e17a8ab497a300048c09162979b0b343494bbb8bb22eea5e2ce7307ee36fa5e1d2150a552f061fb8dfa977708d410e4bb3a4a21c725d8c3fd154d2ebe407841c975b0cb41294a9d80462c4c54e4ba9804612ec8b14ba784da025a5d2c5cd048e10243064ba385160a3c5d18e8900723ff25d1c04100763a125a8cb5110292e8600c8e04973f175c1f54b9b8a3a12a25c9c4eb07da12a42028b6297231cdc5af880f153d2e2e5c58019002a3baa5c5ce070046374a5c1d16b03c10d7e37d86f106be1c525c0c553078d2dfe1b2871496fb1e9c5bcd15f04bd2dce19b86fa96df12ac5b6cb13078d2da626184a6953f0fc454f4b678a3a2d9626884a896c714c429d85ba96c3008477c4b5f96260f0a5aec0150e752d6e33f85f096b302d43e64b57a346106a5a8c74504b92d3e19187ec952b089454a4b4d851e09725a2c45f07991e863d08392966b147420f4b318512082a592d14904b92c8e39e825c9643055c013807a963f461c20d4b13a3020002587c01b23c92c1e28e841c96070a2412e4b0187f20f4a57dc22303f92bce1fe8df495d711848c6841a95cb050c00a811f823e1de439d4ab9802a1d0a55ac34105b515de28c810e86d715dc1b581a495570e1c0e44aa9802a4792553c43d00320f0a551c0cd012d2a5e1348a969543379c00c8f50953f21d41f54a9d887a12bc8c24a97845a2a5600b81e095271cdc000915f23722a3e12f81e5151b0cdc41e4a818ebe1f3252ec0cd00261cdc3ae8096928b097411182830439221e41b888c90f709b4221863090eb115c20d4873868e0b6a431c08122dd2176399916107a5213e01a8076908b110c20d483d85be0b6a41dc46107a920e65e3882e87df0d841f7412383a2048a416d27d1289202603291d68fdf021452e43db8e460f6a15cc72505711b3639592968d971c9436641cf8e4a1b2a0cdc1cf03351c6e390871a8e3b1c8438e47178e421c5a38cc7210e311b2639286c88d131c9c344415583a205520a8c1d102a1053e0e8814e82a707440a947078e461c1a384c7230e111f7e3f787de8f331fbc3cc47e1907220223d0c8390f411d0e3f087428f1f1f843c747758fc21dd23acc7e10eb11e36416878c8ebf20b43af4757905a1d5a40cc85d10311f4642e87d0904f21ec4134825910e20923c5c84f0f151dce4278772906b218c422475d90c61d723aac8750ea920c6439883c8b4f20ec2d3482f906a169a3f5c8310b4d1cbe41785a687271fac1c940018e5e00023a1c74300011cce399800094f31cb40328670837707340dd40d783a6035a0dec1cd0379) (ReplayFast.packedGroup 6 0x2c14398805f1ade019439583b90d720bf41e9880323be1a646da91370b9234dc30d92bb04152c16032872b238d29d621e8a0f8e5a1ca45ca86271731228614186728f7f4b5453a43cd879a115c6b281290f7e019439586b709a20f4a3dfc0650e5a1cac40191df0d720bf489b8d2b04160a0c14586771b150f366b2805f1b0e04a42f380650e5a1cac2db85ad0f7e11f46c5867f173a104c35b84d1079a1fec3ff8831109a2d6c937822305060a2c5828d2a8f7f35942d687bf08fe298c53c82830c360f446c98a0f0ffd1efe0dc861b12d634ac17fd2a9161104a669781290f7e019439485ad075e0e748c183b90b92186c23e913722ea0a9437a82ff1141460e094873096131ca42d985ad161134be09491ac8fe344dc6a0412982521fc40f44b1980820fb23f8ca7f12d247543df87f112d244dc33f872d0e560ebc1ce82a5165a0a2c697869b1a7929fe03283b5243124560958c748fe344dc3df83f100be34dc07583b50bce1cac1d7839d168e0a946d792bb23061fc453f8b19010224525a3c0650e5a186c5a38670a307017c396872b075e0e7415292bb16591efe89b87bf233a04a40f4851d0e521bd44118969068e03ac66985231a5d208e4118d2a968f019439683af073a11e430d82a30ce52a2e02f83af07560e941ce8db504d248fa33cc26d0cf11efe8c187bf1aee0fd46ae47bfa35a16b4394919d0a3a1bc430d847d0bd21efc6b291ab234e1cb4394841923451efe2d691ad0e52467428e86f10c3611f42f785e90bce0fd43df805f0e5a1ca41d783a52356463420c8bd915161ab43158b4725aa2b4a8c6c72d231a2ed28d3c72d0e52469a8d6c5e7025227828ced19d0bce04a44f0919d0bd21cb43948731226e45d437a8bef068e1a7c0758d3ca2eb04a42a280eb22ea0fd4693519da33a45464b49150a3471a7c5e5519d876a17a48ce812900be019439687290b660bb422681e9226e172430d8b0d0d3e1a863508be0961b0ebc1ce82a50e5a357469e8db7087a0a2c58642ed92d20bb28cec05f23062a664b48a991b31460e02f91831add463622f8d58a30b364c21e8d60825304a405886d70252179c1f885750e521cb48c280b7171d461639580650d72017c1d783ab074a44dc16a824d04a600a413e820095d31b5c058412980be04a457489caa307017c1fa8d5495d317a4313805f0e560ebc1d286d704fa2ba2594c9691b3104a609485e9165245fe02f89ca96531cac394805f0b662ca42268bce965310f48bf485196521cb412e8851083d45fe34c8d5ca2eb348c0758d60a2b71ca48ad5171a3c2106a8b3c227040d45761878136a2b71bc4379851d066e478a8acc01323cd368617481e29b2f01a46d449ef93de35144048d229ae70f0c6b4d1810f891d2601292d080d325a43a4405f80d2017a64bc45723c52d461dc8dd280d301a41d7839d0c2a2cf689b82a49657477c4204b2785fa0b7c16c4b098de61bc41a3854a95ff2d4420d405f95fe1cb439485b3089e2c2402f4b1d9b4a0fd46b94aff80d2186489b8afd80ca1cb41d7839d054a0a8c23a867095db06a40554a77844646a2507d15f0fa50af61d7839d007601041554069857a01a430c8a0f0e5225a46cf869d226e36f469e86f314ee27e2507c0690c320af4394869b0d3214a43788541148a27b689b8d2e929f1a6c6a6490d844e0822483c5b70b662cf23fbc291040d1d2634d8d968e170f5c35b406980d2017a37bc9690a9514a634d89691b4101a603482bd076a01942e785c90c2e07a64b4899e82c346a43d58c970f4d01a60348d6902c20af20c3d19f083905864b4929880d31b5415e8d690e5a1ca42d985ad00d2058401d8041090629f429486d50e5216cc2d68b1b12d21b642a48b1482c307a40b08187226e29f20c3c2bd00d216b436a872d0e5216cc0c385298cb22cbc36c8529164d061e15e80651ad216b40f4816109060fac36a83b50e16061a294c9690a9107a603486d50e5a1ca41d2839d069214a40f481a30db22e3c32d8afc83d31ca44f6865b15fe2bda0b0c6d5057a0ed4032872d0e561ca42d98081001e0584061896925e61adc18883d7089e017c32886f703d2241c8aa88d5051634f20b0c3af00be00a406f4069857a25a436a839d074a05841a482bd1ad2019439585b70b5a0ebc1d5896705aa01a401d803f006a010424181c9246a037453e86b7163a283c4a7890d07be027c3a8804f182101a62d985ad0a920af41da80650fee0204007806907da1c2e39687290b6e16cc227805f0e921942034c2bd076a0204007806907ae0af439687290b66113c02f86510dee07a4385890680d30af41da8081001e01941d783eb10ae01a406f47f780b635a42d985ad09060bfc1888a7d16562bb458e844f0d5a0a4c20c8d8e82c30b746b486d5057a16cc2d68969062215240b087f695ff196c57f4833a2ee1f3217fc8330e5a1cac17f4b1990661cac2d6848314fa2c628abc6991b59455634c869b1b41452e32c8b2e992f467c8af841f1653068c12f4aff8db62ca257ccaf91b3e12bc6504af9895a12ec64b4af595ea1cb457c8afe8e9307a4014874908292be632c8af894a3010412548578b5a0e7406180c7010204cc0e242bd90ae294415e513b8e7e08226dfc26723721f5a630c45f24452cce0098742955f119422f8c6094fb0a3c1458c5894a3)) (q (ReplayFast.packedGroup 6 0x245c396872910de117c95c8d0704d211743b8c05b0cb22b8a22ec06f03ea245c3b8845d103d21be05883a5075e017c13c806f0b5a11f40fa89170b6621bc56c8a5b139718ac485c44d0ed921be05883a5075e017c13c806f0b5a11f40fa872d0e5221bc5458ad715a6189457f486f8dba02dc8f141f580be01bc48b85bf0b5a0ebc1ce8d8703ea11f412b886f22b636d459e890a90df017c0328283051e4aec63887fd80720872364c02507e20f1234fc4ad078911661418c9683eb017c54c40b180be01bc2e680b11b622ca402f8da31b0e16dc2d6847d081a095c3fe40b180de16cc64485cd122e1cb439580b11b1e360c33f84590d9218ac34f86a715c207d45a446c99b06363c6a4872d0e5216dc2d98575081a25a46bf84c5095a2f8222cc72d0e56464c2f540b18b9a245c05880699b52354421e806900de16cc64485cd1b521cac39485ad08fa207c5dc869f176d02c6037872d0e5216cc2d6867f016210f46ae84590d9225a42f78d4d1ac215242908bee8d9310f46ae806f0dfe46142f7c5bf00de25a458440b18cfe02c403785b319121734032872d0e561c7c2db85eb17922a1419085ef172a10344e58c0d05da2ef427e855b0d921adc437912d176a161c22d883693971cb4395919293731cb43958bc90d562ef22f5c72d0e561ca45e58a870bd62f3a48bc5bf122e36da4cfca0f1585245e34d86991b3636ec89b92a91a75212e1d783ab006a2942403c51d085d1d3602f874d1b451fbe3138ae88427016c396872922962c6a037c06f04261fbc1c647f1906a18ba3f7c69d04251e1e058862500b5084e39485bf04261bc43c3421384261e1e037899e84271cac03286b905fa1adc268851d00de16fc39485b70b5a0e743798a4504260cdc3f784f5038a44dc57e8cd3195e1e1c62c8473010600ec0644787835205d43c381208fdf019439587b986261ae2109c5bf042501be02f806f0b7e29643a8c9cb1b6908460178bf280df16fc02f85b30fde0844037867f0b7e29643dc87f1100e196c33f884b0d32346c13087511ab9212e2e689b8900f16fc52c806f0f720e741d2834900be0ebc02d862704fa2b023f8c39d074a0d2402f83af1b5a201c2e6865b04f22a2c56047b98b7e2964108806f0cfe02dc403828b0fe101be03785bf14b20e941ce884b0692245c21087b9016e01bc2df8a59042225a422b80650e5635ec35b913709a2350414589de8f73017c396872b0e5216dc1d783a5171e2e345bb862b157a09e40f585cd03ea2ce43568dbd1b521ee44b4840c922f25a42df82110cae01bc02f85b30b5a121404184550869212e2df805f0b661fbe22a87ee900f36b42e68d611516347c12e8751804a479a22ec67f15d108461d783a500be09f42df8a59073a1d443f7834900ca1cb43948211226e2bf43398daf126211723f7c0850a8610d23a8c05f259510b65ac80aa84230194396913715fa19cc40341f78db2288a037c5bf14b217041d2839d0fde0d2442582db05ba25a42df8a590b821fbc53c8807085a0ebc1ce81f714d6245c03781310ea2085c152406f8e5a1cac2e6806f0422184a48bca6b0b7e29e4403805f075e0e941ce802f00660aa453e875113c209e448b886893c317340f789e111aa0cec675491780be245a535c5bf14f2201c02f85b7075e0e941ce840d081e17340178279055221a448bca8b067633bc1348cce83ef16fc53c85c100be16dc1d783ab074a0e740fb840d081e173417d8279004e003c04182a90cf221a20fbc05f03ee29ac2df8a7900be16cc1d7839d08aa10cc00280830552036c434807903de19e20fbc39d0b7e29e402f85b70b660ebc1d583a5246a115413e843301060aa443481f70cf1212e48b884b073a16fc53c805f0b660ebc154808308aa10ca48bc5bf14f2296424c8dbb0e2e356402f8daf122e345c13480251891245e6ac805f1b5e1ca42db85cd1b6e103458e86ff16e1212e4258af488bb2af455f8625156d10b6276891683ef16fc53c85b70b9a07bc0fb840d00f604c43a8842c88b319fc32b85b3082e116459d845f172e322422e4b9780be1cb43958729075e0e9413c8d0704d22b8c34f8ae09677195c20b85ad08fa19fc5cb4b2980be1a6c5944ad58e561ca456a869f15ad24b602f83af074a09f4136890891430ebc1d2805f04fa119449888f301422a9238bc9691b351b0e2309222879b11644968b9d079a04a402f80650e5a16cc229871708ae2cec361844304da186c4508afe9677110c59d471780be019439686710c361c5c34c87e48e2f0ebc1d2805f04fa1cac38b826d10031a7c5664717875e0e9402f827d0e521c0e1368ace8d870ebc1d2805f04fa1ca46bd826d08861bfc5674459925a2e741e6812900be16cc2d6847d08a6116422ec4431001116669783af074a017c13e872b0e521c7c4b68c0b167609b4149845908ba2b3c56686ff0e061b0c44387169003017c396872b0e5220048cc4b978e5a1cac5cb4b3b80ca1cac59d4d2f8e5a1cac33f845f172f469c5eb492d879a2e74094805f0e5a16cc2d68d77172e24b423e8db70cfe117c2298bb4972f0f342218b9c925b35dc032872b125a115c59dc41b227a2032496c0650e5a19dc33882830c3636f405b86dd12591efe02f872d0e561ca41d783a5172a2e645cb8a0f0d5a17ac56187bf16752e76094805f1b62) (q (ReplayFast.packedGroup 6 0xf4440191df04120bf435c41f19a56016c032872d0e5645440dccd65079a360c305860904460fc410387b724020f4c26887968167119c353406f9712059c4f4405b816601bc39485bf03721bcc6c9805b12d20f7202dc06f016616fc396806500b619cc141867108ae16b423f8d6512d603f469541b9816616fc02d806f037207c4632896b104507c6059806f0b7e0194396805b0ce216b404d915108fd06e603780b3037107be1348a92817b017c8c28db48173189c5de40b38b7e0194396805b0ce2115c339828322b6017c3a880b90b6616b403780b30a9e017c22981ef017a1b740f540bd817202f20f7c05f0b7e1cb4032805b0ce60e9493d41eb8e5a1ca43bd40b980be02e2059c05f016602e63f28699088636c2059c05f016601bc2d9845303d602e405e41eb80be0e941d782810e5203fe33c8ace817301bc02f85b308a61b5c14940b380de017c2d984530b9a01a414980b3017236a46de86d70bd502e605c80b300de017c2d9845300d20a4c2df872d00ca016c33982830ce2115c2f588ff017b16fc396806500b619cc141867108ae017c6da826d15fd02e62e69156816701a42e6806f00be16cc229872903d602cc6d18da91b5a1bfc38140b383de07ac2e6806f00be16cc22985b701fe02cc11984150d3202e2034c44300d102e602f87e51b6a11743df85e908c502ce0f885cd0b7e1cb4032805b0ce619c42e085b7075e0eac129832108f202f443180b9016610345f3815f00ed0c861d785bf0e5a019402d8673073a0a8a07fc2230b7e1cb4032805b0ce60a0c338845700be36c46ae843d08362034405914523022ec46208233040e34f2034c05f087e355202dc06900b6019439585b70bfe1034385832100b616dc03485ff082a08cc1d7839d054a01c420681ef0f76019494880ff10ae0b6207fc5b700d2016c2ff840d00de16fc4b48b09253e017c034805b0b6e17fc190841500e201bc2e081f10f760ffc0f78233081a0e7416d928b01fe16fc4b48b09075e0a9453e91550bde084a1ffc06900b617fc19087bb03e201bc2e08087001d0c86034805b0bfe1e4a058c43d0e9101a602d805f075e0e9403481eb04f101a6037805f00d2361c6c5805b016217340f78d8f1b0619fc1ff42ed8b5a0ebc1ce8483055221a2058c05f00de01a46c38d0b04d2016c1118d491b1e46a43d3915f0ee201bc6c585bf0e5216b423e8ad904b60cdc05b86f31b2501a602d822300de017c2d985ad075e0e941ce80690b9a1134190827905da02c4425847d0cf221a410782a485db0e941d7805f04f21cac3948db71a2e356421e8269159e123456640b180d217341d283af00be09e4190806f0b66113402d822300ca02c421e82ed07d6115c22d8d1b04ce46a420d919f0f55116e21e85cd074a0ebc02f827900de16cc226845b00be173433c42ed85261cb439485ad08fa1db43b582ed121502c603485cd074a0ebc02f8279064201bc2d683ab073a340c6ae8269016211f46a2845f15a914a61388ace864301a42e6805f075e0e9413c83208a0308f4152432180de017c02d822300d217342d9844d1b620c846aa448d804a1ab43558af088b71cac3948801159d0c8602f8d15004a1cac3948679235210fc3d58acf159a17dc35583c680d3017c190845b00d2368a231c72b0e522f3c3138acc88bb1cb4395872917962f243568b4088b7016c19081ef00de16cc64485bf00be245c89b845b1b6219fc586445b80be1a6434d83ff0cfe36d46cc92a91a6d0ffe396872b0e52116c5a586a317ed0c863c9805a83eb00846d0405b83ea016c22e886f087a02c66ae869908c5016e058805b08ba01943958729064214a43858bb886431cb43958613122e07d4190867f1b2e1172190c0b100b611741e481f500de0194396872b0e522fdc5ec8a9b06421adc1eb8613175615d42808d83039e21b44aa83ff0a522f2a1ffc48d087a0ffa294c06f235502c602d845d03ea02c448b806f00be1cb439585b3089a21bc2e886130a520194396872b0b6e16cc35b896907ae13145eb8bb517aa10f43558d5c8bdf1b5c6de45298c4e189403785b300be113414984fd8cb62bfa233c69d1b25118e2f7852888b71cb4395874080b7017c058805b0ba10bb61348aca857b00941e1405b80de16cc02f844d10de11740fa80b1122e179c02d891f08b6118c03785b300be113439682ed057a2a14548843d08cd0af602f872d075e0e9415e8bbd0c5609e456d42bd8e5a1cac38f855b08ce10f45e489b9064213f460692e280b7216c22b80650e5a1cac394805b0426196415e8bf717964a4421e84191aba2fbc48386a0923f196448f486f80de454422e47718d361a9e4b48d7e88bb07d4058805f00de245c2df8729075e0e9413c845d0de21bcc28e833710de216c48582690ee2096c3e687c5233e46e44e58d49004a07943538d8e93970e941d7805f04f201bc48582690ee2117c20e8625172e35da485cd0b08be341a437c0b1074a0ebc02f827900de16b423e81f50e5a1ca42d9886f15ae2f64314844d177121be05883a5075e017c13c806f0b5a11f40fa89170b66272c05883a5075e017c13c806f0b5a11f40fa89170e5a16cc56986251215117605883a5075e017c13c806f0b5a11f40fa8917073a11746858269167a21a23b8c72d0e521dc222ec0b1074a0ebc02f827903ea) (ReplayFast.packedGroup 6 0xf1c61341a3822616b41ce81c50392020405c805f0b66114c09a83af07560e9414081a305f602c44398dbc83471cb41d583a50d5a0bec0d18ab30c562d020d1c6250c4e2ac205cc05f0b66114c2b1819302ca02c403583b501ba02cc1d783a501c22f9c0cd82810e96220438386ab0d5a02e40d18109004e037c034890f01162ac20d1c06b076a03748e640b980be16cc229813501661cb403480b9158d061e02f85b3026a114c098416180d60ed406e800e826b017c54c806a82631e1c149412b8e5a1ca40958ac915be189456e412b84c61cb4394915303d502c603589690d3a0e32035c05b00ca1cb439583cd0162080c0358d6d02560a0c4af867708ae04c44069161034504c6396812b050602c4101805b079a01ac4af867708ae02cc18e841a825702c4095805b079a01ac09887d31b5904ae032917a80e30cec130406b80e20ffc03540718162080c059872d0b5a0ebc1ce847f054619dc095406b874a0ebc02f82790162080c02d83cd01660194396872b0b660eac04d806b026a182c038824b008a11340348679154a23cc1498acb056a196c24b84d31042035a09ac06b00b60f34396874d026a115c33b881e826b016c1e681311b5a02cc05b831d234101ae09880b100b60f34059828300d604d407e8d6c826b016c02f80650e5a1cac3058809044635bc6838d7b04d205844f7406b8e620a0c098805b079a02cc035874d1b5a0c7412e87cd0dba061a035c1310162080c06e805b00ca1cb439585b30b5a0ebc1d5860b0c12092c0358bf313f2153c1d283af00be09e405882030166016c032872d0e561ca438f85b30756182c038824b14ce1134034867911e6252c5648293156e2b345678acb03a6122c15f8505064615f42ab8373069e1fb2098c0b10262186c17f4131841e04c405880eb0102080c02d83cd01ba16b41d7839d08fa0a9406180710e9a04d2038c05b00ca1cb439583af0756182c30480710495083e05880b30b5a11fc1f2812b841e095c10183af073a0a8c02d805f0e5a1ca422e8809162e2c6c6b786270255095e0598aaf13e231d2107c0b104060ebc1ce82a30b5a11fc02d83cd0166017c6d1881f12be290c12b4131816203ac1ff808100b60f3406e831d0262003c5f985c7161104c602f85b3075e0e9425e802908a609f4098820f15850ffe02d80650e5a1cac2db860b08b61822058d13700b61cb4032872b01620ffa22dc247081d0ffe02d83cd226e34ca12bcda500be368c1d7839d18da0aa4147825687cb186c53c420f8b6e104c02f805b079a368c05985b3089a35440988a748163182c05980b1048e219c30440b180be34dc02d872d00ca1cac30483f10c16088c67f82690162348a0f8c4d105fa03e20d1d1c707a903761d783a500be09f406e4135841e02cc02d83cd026a0194396872b0e5216b423e825712be24bc305860904460fc40f883d10ffe457c407825f083e0cdc28e81a30dea350212bc72d0e5204ac58d420f80b60f3405980650e5a1cac22b8677103e182c304822307e2083c693892f2415083e22f83fe826b017c3968da31ade04d422b867704ad04d602d872d00ca1cac30483f100be34dc40483d125761ffc339861b22be203c4288db482572bfc3128b1681bb000c02d805f0b5a037422d812b00820f3423f813503fa2c441078c6d1b46298c4f88da5051e290a09ac05b025601041e680dd00ca1cb4395874d13a6182a095cb05026a116c06e805b00ca1cb439583e5079a04ac458874c87cb0ebc1ce82a30e5a00fc01a884b0256118c22e867707ca494c3a3446391aa0f7c40b445d94fa245209ac45b075e0e7415180dd000602cc02d805f00ca1cb439585b3075607f409a803504a618243c883df089a19dc03489310f860a2c585413580b6000c0fe845b075e0e7415180b300be0f345318135048e31b46d18d6d12be2ab4575413580ca1cac35b845b008604d44b3445b81ba002c001800900b60194396872b007200ec01b802f079a04ac0fe8201044644e4582860907e21ae417c82fd08b504ae02d80650e5a1cac1d783ab0e9a092c30540dd825600bc01d805b0e5a0194395800b0012000c06e81fd227218241f880370072088c10086b90d6e0be417e84d108b7116c07c8cb518562b94648445b875e0eac1d2839d195e308c5728c8687ff34ec0f8cb0501f20bf44b3412b80b6000c06e81fd0166017c39685b3075e0eac0f88041254a00d41298791089a19dc4348c75025625b455240dd80b60194396872b01ba0ffc0f88c5500824a9401a884b19fe307c30582891a2208a452443ff80b60194396872b075e0eac01c803b005e0f34125860b1a21037602d80650e5a1cac39483af0756037401c803b005e0f34125860b186e293c3808a4c81bb016c032872d0e5616b41d7839d03e2010401f92a5006a212c0e480dd0c1630dc4f988e91492027462c8c1107bb2a5410bc01722d507c6032872b075e0e740f88a630546085c35c41f18b5a11fc059805f075e0e7417682a918ea27c448440b380b6454405983cd1b06249c6178b111a16005c39680650e56182c111805f1b0e09a45c141b980b629fa059c1f1075e0e7415281b9168e02ca0dcc1f1050634ac02d80650e5a1cac0dc4321810228220f8cd2b00b60194396872b03e245446b283cd1b060a2c30586091b16088c1f8867708ae)))) (q (q (ReplayFast.packedGroup 6 0x1a56287850707d909d635f86b909c21b4a139c27504e601a22c2c43d0b09083e107929089270d9424946798c32374a332c08308e610ca32dc61d08ea10ca32ac7750ff11936338862b8cf618a616386968bff159406e412b8b1a04aa2f7c43f078517ae21f85bb963e0f1a2dbc571034916ce100832d03f9090e014824303fd16b61fe83c28aeb1e3c40a431d80820c72294c0cd00ad0c661b283188a33145436944fd8072177c14f822086c307f41b081fe89af13cc09e44bd846a17640fe8003043d1236020929088cf1ae435f850b0da5118e3ac87f888bb0fdc1e1445b8bca336a1ffc14300b10cce19985f287df150425440db85a6036a095c50902550f96232841e879b0cac3694133870e04cc2ca81c8877f0b241ad8068876712ec1e243af87ae11fa1d5cca9182e08ce0ed81d9006600a411943a5832a304a119c23300e90e7601581d703b248da1c6c1d703b2042a199d201107d0c762f283ea8633170c2de86950c990bfe28382ed8b260372149c541086909e621e841a80c30094030425b8106187c21a425786c2490210ac4ed0949084e1999246841f031c061859502660e1c04081c483e7146419a816283e307c4046809311e107c64ca808f119107ae31986650d25060e2ca818283d309b45d38a8104b906e628c86d2834717340fd41878a82129a0bfc5d30d1619d20bdc5670ada129a0bcc68b0c9d05ce30b923a80b7016c5f4413580b62e4a098c05b16c504ae02d84d68253016c1f740fd80b64a0206ec05b0b7501a602d83b280bf2c4c1e2405b80d2017c30f83b700b6085205bc43908ae10ca059c06f147d01960b489c880bf017c39580650d720bf405b869d0d3201a41db805b226e1724539861d22fe367c69e8db712d20a2c6bb820b01fa1ecc22b915f04261fbc12d405f816636b402f8db500d20edc02d80650e5a1cac39491370b923504539861d1b7619fc1458b2f077e2cb2059c05b00ca1cb4395860b0c12088c1f881e91af644dc35b86b903e23502035c02515120f12034c1292356017c1d783a504fa083c09a826d026a1cb4565813100d201ac05981b914be03746614069826a017c396872b0e520ebc1d28069025605cc5fb862904fa2b9a0b9c135025601a402f872d0e560ebc1d286250c5609f457041618b160df4943412b8b66017c22980b3026a04c4034872d0e562f243948bcf0c4e04a402d806b14fe03740b981a281bb196427e40b18ef20472034c0b300d202c4008806b12d2019405980dd1722253c6ae40eb8b160df43f640b18162058205cc9d9145a059c5ba40b180d6061c05c8179016203ac0408a7100b6083c53f83af074a017c13e81350b5a0e7424182a9025631d413682ec8257017c2d98453026a02cc450892c81d716cc03587290b5a03ac37b86f481ff2adc4cb816713f903ae0bf80eb075e01ac1da805b00ca0e742e486ef167a0ebc1d2805f04fa04d42d9845302560cdc03580b301fe148c4b489ec81ff017c2d98453026a02cc679831904da05ec8d040b181fe02c402f80b30fca16cc2d6854f19f6114c09a83af074a0e7413e8349025609b40e9816d156d074e4b889ff02d627ea0bfc1b900d505f6250854a82f30e940bc816102fe05f20d1c71700d505f639485b3074a1bd40be928482f71cb442d8c3c82f316cc1d292850172058407fc135016202cc02f85b3075e0e94040827d08a6036c3f28c7d04da27f447980bd813e027457f40b982261ca42d6839d0392071404080b901fe05e40bd86f5016216cc1d291ab017a074c0d240ff8346044c2d6839d038a072404081610b66017c22680b9022616b41ce81c50392020409a80b10e5216dc1d5801101fe02f46b081d302be32944b280e702860f1c62287f5005220d468f82710c61074e09a80b100d60ed406e872917ce07ac2948d1e81ff16cc02f844d0172044c2d6839d038a0724040806b076a0374059872903a62f9c0f5806901fd074e2db83ab0226057c2d9805f089a02e42d6839d038a1ca41d7820f12ca074c01480df124a095c5a181f301162b3a12bc7290b6e16cc0728ca1099e1abc5df420f80d202ca0d1c0b90166017c39485b3089a01a44ee40b981720d5c0d140b98172068a0f5c06b076a037402f83af074a2f9c14041a3822616b41ce81c50e5204a40d1817902f61bd20d1c129022616b41ce81c9038a02040b091ab034612ac3558ccb03d62be46ae41eb826a01ac1da80dd0166017c1d783a517ce01a41408d1b04e2265a0d1c1350166017c39683af074a068c034828113b6189c4cb41d387560e9417d8872834746ec03489d6825302c40f4806a8173044c2d6839d038a0724040806b076a03742db83af07560e9405c923d00c6057a05cc563022616b41ce81c502ca07240408135016202cc02f872d0b660ebc1d2845301721aac38388810e96066c07380ed0886258c4a886271296074c14040b9822616b41ce81c50392020405c805f0b66114c05985b7025201a42678b3f0caa2582094c1a3022616b41ce81c50392020405c805f0b66114c09481d383e60582094c1350166016c032872d0e5616dc22181eb03da00a40e9860b19361054094899e83d7044c2d6839d038a0724040816083a7006c059813508860b7c03580dd00b60194396872b0b6e07b4014860b082a0fac22b841b101647448c080f30286) (q (ReplayFast.packedGroup 6 0x75c03781690332271403f80650dea36cc3128917137906ce30d86fa833307540eb84bf0e4206640ed806f02d2231c2c0890900fe0eb40ec86930d2e195c2f385870e3a019437a8889111a223c2ab8db324ba06cc48588e90c02243c4c541b383b6075c46381cb0646141436588370e0a122c51a89bf056619ac4d0419983ae0754493406f83aa075c0e78a1b124e075c0e789c303aa286c1d68199170a1a4c2c3806f06ae158c32b81d912ae07ac5c3850506460a040ed891900fe072c25f858b0e3a22344478837146a122c1598b7b0cd62bda0ccc1d9039e255c0f58b870502075c4e181db1232075450d81cb074616d4091888682a306643f64123857e14141918357024606cc0d6839315060542091c3570ac6125c15f850506461fb40d58195024507ae14081cf03b2255c0eb89c303b624640ea8a1b00fe16e40e583a30b6a07ac18f8a6f11d22e1425f84970e2a084c0378b6b0ac6140c0b04281839e075450d81d7074616d4391888683d7073c496891f03d607644ab81d71386076c48c81d5143601fc2dc83a903960e8c2da83ad072649cc3f385a10b3e1ef45b5887114de013438a86d300de179c300856307b608c45c281dd0c4e0a0455d4871839e24b448f81eb10e124b60ea8a1b03ae249e1be84be923f075c0e789c303aa286c1d185b506ae221e38a806e90e307644ab81d71386076c48c85b903960e4c2d0821316d51686541850310e107ae0ed891905760afc53788e91709073e03f81db03aa072c0eb88f1039e059c1a688e703d616642d085030a0a28a451e838b097e1c644328a3505760afc4fb8915147521962dc81d5063e084c4fb4719911e1c6a1c5c1d503ae221a0f5c1d5039e059c0eb81eb13ee12fc478831f03b607540b388e7069a072c3908373032a1c620f5c1d5039e059c0ed88e711e201fc0e581d7074616d443281eb07160c5c1918a17147a23a451d8497097e1acc51c85830e36223441b871511fd07ae0ea81d703d6221e1b984be8b0f0e8c2da871483d7073c0b3886503b60754473807f0396075c1d185b5075a247c15b82b3057e074c5058a3b03d61a4c48a86570cd628a451884bf0df612542c387130e3a23fc443491f839e059c43281db03aa239c1a688f10b72072c3f391e910e228a448f82131479247e0e7816703aa23c40ed88e7039621941a687e723d221c45148915147628d444183a30b6a1c540e7834d02ce01fc0ea81d707460eb447f8a3f07b61c1c356862714224b540e94915875a181434b4871809e06540aa486583aa1c9c3928a3b11d228f23a5c61f0b91073e0eb83a30b6a073c38a89e88e33013415d874b02a9073e0ea81d713020dc447886fd069e24544f383230a0a1bd439181d703b6234403f81d50396247c2f381cf10ca21c44428a35056e0afc4cd89e5179a195c38c491f80fe36cc39181d703b623440ea81cb075a1a5c6d589e50cfe0afc51a888f0e331c6425f49158dfa23c42dc83a90dea1b4c03f8db303ae075448a89e50c4a02e448bc5b508a924560eb81db11a207644748601131e243e03e804d1885242e0ea81d7143e05a44e3406583aa075c032490983aa075c0ec893702d225020a8c19502a1241e4f38167147923fe0b38563147d23c60ea81d703b2251c0b3893c91d30eb4301869680ff07540eb84bf0b6a0e8c36a871311ca13f403f48e583aa075c37386db016513f60ea81d70db201960328a20866333742218cec85af0c4416c83110c360b5c2ef86b924420cc447288d50de20d1427e858d0662142c2ef821f0436000c0058041007a0a642e484f500d21284369838d0b9a0bea472c5df0c360c4491088d5068a0b5c35c850b0da613f410f821b00160a640b980690b6a2dfa27ec5df06221ae4910850b0da6186c46a834505ae13f42fe86cd047217249599277076e0ed423f48d586220b7216bc3410e3e0d9416b40ed804603b41e348c991923bd42579018919312b42588eea917f0cfc16d48b19c1a228634d8e1490df099c0f0486d805e4a6a080c32f0202144c0b14869800246dc04a486786621b4a42dd2af02562f9240dc81b04bd215e1b482c104ed214630b86fa90974b641e7442d885a098222ec01908b920fe40a841e904712ac0884821800a4ab217fc17b09520bfc253481f8c3a10da40bc34510130c3416e48018a8e1fbe34e8d5e8fcb076c0ea83ad07360314060803905491f4e0ea81d9007a45723e1c3f10446183a3dfc5b50b92172c22a47bb83b607548fc479783b6075401d847301811e4e6338543189d1e4601a85b903b60764206874d00f91e3e63d869918ed1e1e67c869919e91dee37f8cf48eeb47d40f047718dbe18c23b6ccd907ee30623b5cd910d3236323a8c5b90b5e16d462e84af18cd1d361d483ad04aa00cc126474ba3d21f9a3a3c43916bd1d06442871a8e630d5c383472d8eaa1cca395c311043d1ca61fe83f518511c7e1a086f2855f0cb4192821e82fb0be415740c78aca16340be40c5818a00240634717831215ac0d2470b881200d41f5470391ca045445f470185b209fe1ac82dc84f709ec1d0827e8def172c5fd46dd874e0e7c19281ff03f2173c13e46d780f6142406e46af88d2470a353c2bf092e134a351c3270586083412946a1806204fa1c3c38705ba48cc1c181c709ce1a821c3c3870266071c350c5910951) (ReplayFast.packedGroup 6 0x52a0a8c1d70246270c05981d5029605440fb438b83aa075c0a580b3024605444e141f783ae048c4e1834f03aa26041b8814b00de188c3848877110a12fc2c5871a8173075c09189c303aa26041b881d9127a076c468814b00de188c2dc81cb0b4616742488497017216843228641016626740fb8709110628d418f83170646263c4db844d0c060f320fbc14b03aa075c0a8c6db097d048e0a581230b0607dc1c5815083ef076c0ea814b0246059c473806f0e4e1c8c2d08a3f0c8207da2c1c1db03aa052c091816711ce0afc2d0806f03ae0adc0e9864503ed05460ea814b0246059c1a688f10396075c1d185b502a216642828503089a28a443284bf146a1c6436a871111c905460ea814b0246059c478806f0c46075c0a883170646285c22684bf0d5602cc47f88e507b621dc442871b0b061acc51c46ab80de0e8c2da866b90a21c420fbc08d145905460e58123069a19ac51a888303b607540a5816711ce01bc31181d702a2165c045808d03a602e432480b303ee1c22335c1db03aa052c091816711ce01bc0eb8491092e02e42d086598c8a022c0e9462d8baa05ca0cbc6b50b91048e0ed89190246022c55d412383b624640378123057e065a091c6590166076c48c806f0246065e5c286450c59048e2b1872303b624640ec895703aa286c0a5806f0c4616e41d481cb03ae048c24b844d0da624b42f38a6910c22f1c0cb8a6f04262dac25f85030b1620ba32cc1db123201bc324862d811a2dd227fc2bf092e13fa313c1d703b623444e1814b00de0adc15f899b0c861682312c497107229a22d0c1d503ae27940b38a3a832f0c7c0cb8a348b371854914444d829611345c340b3829607540eb80b28b0f0dcc38d452da3824744000444d83aa075c4834423829607540eb8b53142605a44d94419881a01da0a5c06f10a2052a198c1db03aa28c4495809d1629096e30a868b0ba619ca0f5c6150ded053623a881e829707540eb818d0f0d033e0ed81d5019d03461d6839b0546177c15440cf801a002c06040bd8a0a2d3a03fc7d9067901be03f806f03aa075c0c68ced03b60e8c2da83ad04fa09b405e8453066223ca05ec1d503ae0634037807f075a0e8c13e8ced04da076c47788f9017a1b54461834d0ab207ac2c08371082e14b441587df067902f60ed83a30b6a1c4c67c86e111f501fe03781d503ae0634676807f0892335203fc1d503ae06340378ced04da16d403f845307460eb413e81d503ae063403781eb019e02f412f89930f9a02248f240cf83ae266c04480cf01a22f72067c1d713360224627809d17b902f60f5858106e2105c0ea81d7031a01bc67680bd189e06ec3ce8827019e481c068c08303b6075414180c5017e11d401c8cf105163342067c5570dc214b205ec06f03aa075c0c681eb19da027412e87c5108618c437080bd0c3e33e205ec1d503ae063452a8cf880ff01bc0ea81d7031a07ac6768c0303960e8c1d681d904fa265c4a58ac9156e02242ac858106e20d3403f8cdd017a1b5412d852d189e20ac41380cf01a21e6451a87eb029a066a05ec3a30b6a1c4c67c86e1159d01fe60181cb017a06ec3ce879f0f36485c60d819b06ae122c03f872f04ba052c3e280d710860afc3174357a366106a140c3fd19d107ae2da83a30e2a0a040f581d503ae06340378ced0df2187c13683570c4a07541d185b5075a114c13e89fc872711941478afe86af07541d183ad04fa28020fbc1f70dc21b6c52041f783ee286a140c1d503ae06340378cf919da1dec0ea81d7031a01bc67c85b507461c4c1ab407f8506076c0ea845700fd07ae03781d503ae06341d185b503d61c4c67c828106af28fc51086e7148d0a060ea81eb00de075c0c68cf90ef633b20f5c1eb00de07540eb818d0df61bd430f86fd19ba33b4198841b0c5a202a0f5c06f03aa075c0c685b5075a06cc37d86930c3e07ac51d407f818a01fa0f5ccdd0832114c5174199807602fa03fc0a1189d01be2dc83a903b607540e581d7074616d40ec807f00de06640b6816b126623040f589830e4e0afc24b828106ae195c25f81b306e61c4c38e8987111622142ab8bc70e5e134c28285e70da626121abc3570b86075c037819902da07540b581eb130601fc1d185b50e2a1be46d98db90cfe17546d543578502075c037819902da076c0ea816b118207ac4c184970e4e224c0ec893300fe0e8c2da8715130e155c25f86f506e636cc6dc86250cb219fc4bd897d1b560a14281850512f226142fd844d08461722142c1cb250d0a0603781cf83ae07540e741eb80de07540eb81cf00de06640b6816b06ae0a040ea81d7075a1a4c2c38987069e155c39181db11820764499807f039620dc2d388810f821e1438381eb12f2013c142898511d201f495f8c42850b07540ec81d7126616e42da83230d560554142897e83d70d5c0ea81d7075a1a5c2c389870bce076c46081d912660ea41d181eb122a26144b783230d5a013415d88af12ea05540ee80e105f50d5e0ea81d903ae24cc281850512f207ac4c2428183320754037816d02d6075c1d686930b0e261c1a787230cae076c46081d9126601fc0e5859b091612544be89790cd607ac25f8973130a0dcc15983231765073e2bf84be833306640ea81db11ba075c4bb85b5011a073a0f5c3ad0c021a5a0e7c455143106661d185b50e2a))) (q (ReplayFast.packedGroup 6 0x75c0b68933064614140ed88c10e4a01bc31181cb0dce15fc1b980d3130e155c1a787091102220c41b8a350922125c15b897b130619140e940d380ca0dcc059857f0dce02e40a5816b03aa07640eb816d12660c8c0ed88c10e4a01bc0e580d30aaa25ec32086491306074c15f834b24d9034e037814b016601940b5816d01a60dcc2bf86e7017207540ec81d712661414392828481a7075c0ed81d51182124424b897b0c82260a032c0b9029602cc48483230a0a1c9403781db0396075c091858102d2231c06989c5057e125c070899301d607dc2ab855500ca19244de40eb83ae02cc0a5812302d203844c981db118e034c4e288950b0202e448485050e4a01bc31185b90752072c1d68045009a013c4c589bb01d6019431b8649137a155431285e702a103ae059814b024605a40eb890903b6231c026898b008a03844c980d3138a125c15f858101720c8c282872500de188c1d481cb075a155c31285a701d6179c51a825506a6079c4d740e180de052c05980e10aae0194091816903ae15544de8635074616d437d871081c3076c0eb80b30296048c0b488c701a6271424b82bf112a160405c890906461414392806f0c4616e41d481cb074616d41d682130c4a169c4c585e70bd21dbc4dd80e100ca1c4430b814f008a05420a7c1b101ad03ae05c814b0166242428281db03ae048c0b488c701a6271424b87250b02072c2d3876f00de188c31285e70646084c4c582bf035e0dec1bb80d71342108c02286a281c302e428281cb0e4a0c8c0a581d503ae0d5407584be81a7075c059814b024605a42c080b912121414392806f03aa072c11781531316034c2d388370f0a22040708993055626f4320814f04620192070c22f03b6075c46389090646141431183a907460eb43218065057226bc0f382fb01c20554022804f04aa18144dd42ab83b6075c04788c6829f08bc31181d70c8a19044ce870900c9034e059814b024605a40eb81db118e02e448483230e4a01bc0ea8491137a19144c982b7097e0df4069814e82a701bc0a580b302d208bc0ed81d7118e160405c89090646141439281d50396084c24889bd0c8201940a982318db212fa0a9c16903ae076c46381cb121216041178213092226f432080650c8a267402682bb0c46053c38481ab10fa47a40a9422f83ae155c2aa80650c8226f2109c04d057607de0d881978b4e1dbc06b414f83b6075c46386230396167424889bd0c8a19044ce8065146a220c3844123829601bc0ed81d503ae23744bb81230922125c50c86591439048e0a580b303aa075c25f80d30afe25dc2ac80b912121414392806f0c46072c1d185b5106e22041ed866b00c9034e1d185b50daa1c4427e40b9829602cc05c816b03aa05a40ed88dd143e226c03785b90752075c36985d5011602340e98a190c721efa05cc0b3029601bc31185b90752076c0eb80d30da602e40918909118e053c0cb8497092a271430089ba832f076c0eb88c71316013415d819701ad053e0ed81d7118e262c02682bb063e07544bb83a90b721b4c2f3862303960e8c04d81a9013a027c0d789a1137e07dc4e2872714d213fc42f886115062cdc0a7823101c2077417282fb135d07de2ea85af03b60eb41cd81d90c021a2c03e82ab090a305c2798b18832f076c0eb88c71316013415d831f03aa25dc2c083a90b721b4c2f381cb0b6a07643b487e90ede47a442f8689138a180403e89bb17fe140c2d381550aa6038426789c082470ea42dc80b30da6179c0a5806f03b607540eb83a303b205b44608933024625bc18f82bb009a065c4c186010d1601f44bc8c3b187e140c24a81f70f8208c411781dd0426035c3b491e902aa038417482fb12e9084e10181d503ae0eb41cd809b05220aac4b941f783ae076c0ea88c1092a076449985030b5e1fa43f080d70802026c1e48469090a25f20cbc1d503ae052c059816d03b62304037862314d2215444284bf0dce161a05cc14b0166034c1d485b90da6179c03786230172084c0cb81db03aa072c0eb8909118e25dc4e289bb0b021c9c24b8a690a06013c42f87e1106e100c2aa8553039f007c5b64197875216e405986d30bce052c037862303b607540e581d703b205b44608933130625e4393849714d2140c027885f178e1f84201801f0e861fe4091882f0aaa2e02091c0b3039e052a069c1d503ae242c0b68984817316e41d481d701721b344e340b98166052c2dc83a903aa075c0b686cd130902ce0a585b90752076c0eb81231386234405c82bb057e263c2d080b30d9a1132059c06f024602e40a581d71386076c46882bf0b42034c15b899b0c7e18cc1c881d51302076449e88990a0a02cc0a98115022e26dc0cb89e28167048c05c86270166075c0ed88d1056e266c037814b13860afc2d0864513b2157c1c786230efa167c1c58708836306a40d8885902a5034e0eb81db01a623420a8c41304a609542f28dd281731aac05c81d70246270c0a581d513020dc40ed88d1016605442cb855f03ee12fc37a83170b06035c3a087668b0707640eb893d03b62344027804716be357a18bc1d7024607544c081db11a202744d4809b029612fc0a881f70b2e270c059834f0e460dc40ec893d113201bc2dc83a903960eb41cd871b111e28d418f83170646263c4db844d041a1b4c0f582aa83ef075c09189c30676) (q (ReplayFast.packedGroup 6 0xa2c76a49a19292060a4cfc4550861134e23892ae847b176411e84d2933b48d42d892849337091c01481fe8257020c239803b025525ae4b5896e932f0b7c8b4496fa2c245141e8896f040d265621f8b6c911f187c447471b8c3e1c6a4c9c1a905221cba4c7c3f5044e03e226cc1ff0402088c13184d9040d262e30782d10d25261e00f8742930b0bf44ab476d87e207640ed80770ed9260e232864292f345e439949778a46107a4bac68b0c1925be1118cbc92db0a24762496b8cfa198239fc73f238925a600c91e492cf06a40ba4965887e099c43c4963a3d60782282c50503c1258614588dc92bf0cec8fd495783521de63bc873a82570fac0959290880f06a4203873a92ab41d430e908e92a3007c8f247798ef20482498c61f086d199634e8f9e88c70a2c8f287b70f9a24c2095c1d308e604ac33243ff80460ff4114818308c60ffa4a7c69d128b1a6c7a149418d363cfa49ec01f0ef524de145893184ba2bec103492f86762452496c5270839108e30e84229257181479a492790860002300c6012231247e87b869921e9246623288c6922b479c8a0490fa04e173486f490b8a464622484c43d2311241e257818315721fe247fc5bd09e61af247dd1e723f502ae14880aa91f30064479c3fd16bd23c625d859c91df0fc425583c491d302344d848e785060bf422d48e5a42218ba38cc8990e312376134825c91a309e48c39162918f0a3c3584899887a2262461c28f04c122be27492909137099c40d48998bee467c54f82bc912b10742ba817491271a6c7f8488f8a8e10d2446c62b078d0da61b486f291171a6c736488984d2221e1478bdc880f1e2c0ba43ed89c2101c1f64885870a0a8a441c3f9028608a402c48818452081a43ec69b1e2521c6291919a8b170fd4291843d0b1521be011805e90cb110c19a4861803e0cd242fc6ab1f29216e344902a904f1a6c4134859887a215601184bb16d9162e20e918b0b15214634d8fd890731afc1e686b6906f0e0c0e2482f8b7e070a3a0c461231d1b6636c85cd0e81070e0e192330df51fc63f885cf0b96410a415cf9d0b9a3faa413d0330b9a43ea40ec3f50b151fc682385cd22391fae3f885cf0fd51fc687c85cd205d1fae2e5902c8cab11248e08655078d1f9e3a188030d5d1f8600f87df87ea2d7a3eccf8f0b9e3eea3e0c26d01311ef6136825e8f3f40f42e791128f3740f42e6910c8f33007413391688b4b115c2d24797844e0ada3c2c01d00363baa3bac2270eea459a3bec267229d1dee2248b6c8edf007c00d8f0e8ed3007c00d8f148ecf0b3434b47418db2173c85c473188921e52397d23107a11c9e12981f88e4b00940118ee88e4700940118ef48e3b11a414781a908591c6e2a384368e3309a43d587cd128a46a2389d1e50f9a2c0a385c46910251c1636085f28dfb430c2e590bc8def16fc2de864c8dcf050407946dd844601d236dc69b20111b6680985cb20291416282862e8d9b12642c146cb8d36409a356c01507ee0eca2cbc3f7095e165a355c69b1f391a2634d90328cd70fdc1e846598d363ca2324c69b1bc5190e29191fe8c831a6c7af463f8d36406231bc4d510b918d60ae80748c67436c34c90d88c571fc43fa4627867631220a9c3f5225e054a312c3f70c21048e330812322cd181634c8f328c031a6488b45e9804a08b40a183fd0306118c02c45a7802e00846ea45a38b7e16f431582848b4313541ea459f85162f722cecb1303050e261c481c48b3310f45d787f4893f148c40e849e8b2f0f1496b858b89aa0f4a2c3ceb30d363ab22c1ce950d363a3228bce9f0d363a920aec15d02be145c03c458180d249dc2dc84f48aff163c6714563844e08946e5455f886e10cc2c685670a9915661fa885c8aaf0cbc286923480d70ff4116806a8aab141c267423b8476086a2a9c3110435141641a87a68a070c4c95e44ff87ee2d7a26dc5bd09b61a5425242ed85da10da27ec5a90b56133a269c033043d13362df85bd0ce218ec37841c38b22070a265c5bf0b7a19c431d86f2897f16fc2de868d0ce112f6194815e891b129424684a8892307640eb8108891b1594267444d8a461072211c471086e216c219440586220b62201c28b22cd10060a180f087b70cec8a04391807e101427183ec871f15942b68434871716fc2de85f90ce10df61fa83d286ef050402c437389be12921b8c54104620bfe17f843686ab2cd425443538d824aaa1a5c03508120fb219ac52323690c8e279803f07d90c7e26685b1099503f608882d905b60c1407e431792920f12172c1d903ae043462342bf87ee0894035412b825610da15dc1092472044215cc8350fe90ad621c827587e22d7a0e8c28b197502f60e880bc839b178413a4161839a058209ac5d70269083e01d820e81730ad405c42b7803a21ba155c3270db90a4e0098aa284a3158c398424f84a20e9c12742858c364aca0bfc61502fd08c630f8292845f173425e42138bae2e920fbc51110cd074e04187968373175c38541b18bca2c620d7c3350371060e00c83fd078905561da924882a70fd415e415186b20bea0a7c46905221d3a0a5c00902ae21ac0c18136824721343d940eb86260b62070c2c10545034e15a84d28173197426940b38b720ea41d68253091a104a037c5e1091901960ea81d7029612fc05c814b016601940b581d503b2) (ReplayFast.packedGroup 6 0x75c032833704be1f340c5919f0332313c30d844d18ce1c4e1dc80918bb629aa044c26303b607540eb808908c2349458182890f9a467c41688db118a024420e851d02d2062c66c409184c60244389482d851211840ea81d703b220b404f89730e26038c1ce8c8e8113238c4be8a310836203c0448736946302344bec1d503ae269404e897c91c7098c0ed81d503ae241447188cb051228c421f8d20946307540eb91a1066e059c0c48cd0913f176c33a40478b5e02cc23e87e5075a0e6c152826303b6075c0238a3114ea35c469c8c7308c20a2444f4a7594620eb41cd82a503b6075c5338a7518ae0a2c44f4a75875a0e6c15281db03ae0a3c44fc9a5011a2412023c5af08fa358c6948d8918c611a4148889f008d28c65188c5f072635c2023c1db03aa075c0ec8d631a52318c23482910e2626944a68905140a2c940718047022a324c6168067196d02ce1d183ad016609f236ec3b5241102ce3ea80b3033209661da8258833316bc1d185b507361b72059c0b3076a1f541d183ad14ea29e40cc4a7581660ed43ea83a3075a29d453c8d3894eb1f541ce80b304c629f453a4a77940629da53ec7d5076a0e8c1d68a798bc229ca53bc3a3075a09f253acc9d0e26008c6ab4a7384fa280e30a8dd28333076c0ea83ad07360a946398081033102ce1da87d50b5e0e8c2da83ad0736280c059808104fa17846e986170dbb0d242a7806484b3185c2f08dd28167098c05987d5073a096436e4a0384c602cc3ea839d04b20eb41cd8657054a076c0ea80bf0dbb315c303cc47051609743e391450f9a076c0ec8aa90b3e239460780110db9096601a803b181e315c62380150b3d02ce1d683b5074617840598a6b0c2e09f2059c5e10b5e195c04d8483076a1f540ea81d70b6a096427483e925221afc35b84a90012000c01a854f14d606242df82d503fe181c0594259873616bc147826303aa075c1d185b50a92019419b8349031600140048a0305fa09643e387cd228a47948e2801f1a41280e3ea839d051e098c0ed81d905b2079c03a825d0f9a47945018c8b15523092538c27d14df185c6e94a6b8faa0e8c1d68dd304f929a62d785b50a960d1c2a447d587460eb413b433183b607543ea833094cf117c2328c5e906720cc12e4a63a2be278e4f1825e94bf0a243ba4a5b866e31223d6d14f09761eb252cc02503b607645af800107e246e453b807c94ab11a41ea4a5185be1242527c5b5089d29362ea860c948b08b41148cfc82a7307461a815318510f9e2d783e70bb61212362c5af0bae174c24242e588720b94323c01f16bd18e60ed81d50d890b961d183ad04fa191c52282e50b6a113c31c83b70e52291e2f085c8948b16d422783a3075a09f431c83b704ee17546e942e5887229141724a2d876e28b2512c47505490b962dc85b5099e007c1d683a304ee0b9413a802903b6076403b807d006a091c5b6874309761fe46ba87951b4d0b9611980290752076c1d183ad073607646438b5f23ca0fc43db807700fa00bc11181e7144a0b92522c3ad0746290e1ce8276948312bc5b64a3f8b72075c2da81d9098a042a394c729186a0fdc6b54a038032008c60946c594061b1448080a311bd1b160ed81d50d890a7e2d781db03aa00e405f80c1053e11f251ec51d066e019251dc3b5245528e61fb9222946328c46398c57146b0a2c22f8afe946311841c98aff051234e226bc03f09ad266e2e6899a945f091c3074a2d805e337a4e9cc8113a528a617882d88aef14442bb4a2387ea4b6a510c43f2311287e359860a8597173412082ca943b14340af427f862209fc20245538bc6154a50dc5e306220b0a387c70f0e2a14c42b784a68193020c0644a198a22129250bc22100660952161c21f05860882286c50d0a261292509d135138e28462858866941f14248954a0b859e037a504c5cd258122ae283856f01b9158601881368abb15842ae88aa94030edc96e49ff858a19da0e3c5cf03f905de0bb81c693f7067c01389e480ff01fc43b49f9a516339a165c2cb03f927de16582cf03f127ce16a84a9094e04140c6818f010204ca4f8c18d06c70d8c2db43bb86520eea4f7c02513db0fd466349e980361cca472c28b040d0bce18282f305b11d5e472825c80b31d5c2fb8059078a0504255810e93cf0c5401e821e93cb042492b810e93c70cdc16d49e18d36441a4efc27314d927762eb85c8877714341dd49db95ca2d7417e877305b2276616f89bc8533005c11291f684730a6411c821a93a700f409b49cb8aaa129a4e4c4e509510e3e16881fc85db0e3c17646a185e20c1416c4101842a13b418980eb0d42040409d49c1860200f44e082d8938f0c442f186be938b2f8c16d49c39d2a3d7c0d48f9c8963270c829905b09623be24e1c9c317b63bfa4e1c4bb095e41fa4e0c303065e04da1c2c385058e01a24dfc5dd08ee19c24dec143002a03ca271c03f09c6058c09b42ff8b860bfc21a42ed8a0e0bb24ddc61b0de126e61fc8cc6936f1594283858d01b926ce21f841c8a4b149420349b18d3a3b5a4d7c69b1da9220e13387128cab007c32a4731802a220a390c01f0e61165e011859682c31c840b04135807e04d23a5c3b70e950dc630f837087db17841f64785803e1e1205cc4890171223e042888e8e37021438d43918bae0e421a5c5d706950c8e2f083229353)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326442a8da682a716e4048803f00620edc2158009053e01941cd83a303aa075c0c583490c3e10d421b863908260ea43e983ad04a6115c21c82a301c2054c0b484f7148a34c20b4c1d503ae27d44c68a7b0cde05a4627415382a63092337c1db03aa294c4fa809d11d518e636287be8a971b148de44f7844a08a4687442b83b607541d6839b006e020c1b680c108ea1f4c152429f83b607541d6839b0fa613dc14f803701060db451280c0853f0754080829e884f479c038429f83aa076414f84d1062604ea14fc29f000602421f3c0cd04ce23b214fc7d309ee07540ec842705fa04ec09b856109e60a7c61080130e6a34941d6839b054600242a583e717ea10aa1f3ca551a710a7e3e984f703b2075421382fd0ac204ec2798137075a0e6c15180090a960b7419b83e7185218e41ea845708560a7a31cc7ff22be47ea1f3c7d309ee07642dc81d5084e0bf42b0813b09e604dc07583ad07360a8c2a581db051203341f3840f12010f9e1d6839b05460fc41f3454b981e317c009885d181e0fdc62d4427875a0e6c3e982a309ee07540ec831301d6024426b856105ba002419b842718ae303c62f80131026115c215914d18e510ae1db83ad0c3a176c2e484330cea1efc31e8696884f16e420783ad07360a8c31c83e780120edc21380e107ce10ac2a585c88c73076c0ea891315de027450a454b8b720ea41d185b50b9a13141c682fa884f0e8c1d6863901c217542138433009e186413e4427876e109c3df404f83b607540eb804f100a152c552808b1345152e04e80a1145513de2d785b509ee152c28185488cdb147420e841f08ae013a322c80d102a4514314c7450b032cc490291fa8abb008c3a144f783aa0402226c44d23f5122e01281e288fb08b447541f183b6075c0f889cd1236022c561429f981e11a461d421f895e304c1fe8c9882c333542918d4681c702140c440cf887e215204fc311142502460ea81d9012102266c68c9310aa351a027c1db03aa013c044809f0126236405188ec813f076c0ea81d7118a028c460408983aa075c047809f011a25c2027ca3103b6075c47a80931195011e3ea80470bc6087c02780cf01120a7a067c0cf008e178c2df85c114d5033e067821f0b5e11fc02780470faa05840cc8235009e011c2f180e2846b16bc0ea81d70b6a00341dc8549031505862dc82330826178c1d481db03aa075c1d185b5075a0e6c36a922d0c360a1400383b90fa619ec3148a3f098e03842c086451146224444b889d114a22a4453855d091613dc0b040cf808e178c3ea82350e561f5402780470bc60e8c1d6800b14e5013e10f80470faa16bc1d6839b08fa013c15480cf046a154a067c3ad073616bc10f847d009e0aa43ea8047046616e420980cf01c218e2067c5b90faa011c119821f082616bc23e804f03b6075c6318c0f18d631cc62f8a6707f2488c48e808d139d013e02385e30faa076c0ea83a3075a00e406080cf009d087e02380410bc61f54188821f03ce1012334c67f0ead04660ea81d90232254c4a1811b12b9046608c8b55022e285208cc119022a289a303c08125611366040818a81c303843948d42893f312c6078ae5188d086e11a85d90435013e0408a710331011e3ea839d009e176c023800d01c729dc3ea40e18e52353c1fc8c2481670d1c2a28064809f011c0598263001203840ea81d9009e04e424f84d11a5234e4692883b051e22ca027c1db03aa16bc23e83ad07360a94062800901c21364071804f05120a3c69c404f801200140ed81d503b209744a68905140a1f1c8b083d107aa0fc4027811700ee305a071c3ad07360a940eb81d91ae20a3c64789a5129a038c44344d989b2358c5338d7089b311842348d88893f07540ec813705fa2c0c226d147166103860ed81d50b5e11f41d6839b054a031462b860718e502260068a76808f07540ec8089008e00dc048c313026d011e04887d504c60ea40ea81d707460eb41cd839d190e011c2268198808f0244656839b07460eb41d487d5073a321c0598d2501c2011c0ea81d70c364ac466885db14d60ee4690849f1a5911360c4833704be2c3c3e6409181120384023844d0016136404881d503ae062419b851d0faa098c0ed83a3075a21e412f84390f9a467c13e841f0b9e185422b80c50cda192c3348a6a8cdb0e8c2da86ed0e210246226800b0122011a26cc00b008e07540eb818b0123066430d8090889b02cc04480470faa0ea40ed81d507460eb41cd80bf01820a0c337866d089a019419b8a6b0b82001c1dc858109b20b54910449f80461354257849e889b16bc2da8713089a152a389c1d503ae0624534844d877229aa070c089008e02cc3ea81db03aa358c0708283018a02fc22b802f185a11341ce8c92889b002c00a89b91b021734916876a81c3022469487d522fa1f1c3e69145040e088c1ce8c9303b6076455491e5185a00440178074811302246318d290512098c12e808918c634a414480b31ac616bc23f839b01c2011c3ea83a3075a1f1c8b091451662081c111844d185a08a46c0817f04f911360ed81d503b200a403e807507e200c41e98cb70232046c49f4089816616bc23f839b01c21f54044844d087e316a226c7d50166011c1cd80e10b5e11fc04482630b6a113428e8879066e20b40cc854b0c361c4a416c1d503ae0622226c26303aa) (ReplayFast.packedGroup 6 0x76c0ea808303a61b1414180c5017e115c23a8039005e103c376828b187635c4388c3f7198d1bb66928c2107ee07c41e8826319191b1600f91fc8a5b098c62444f7851e47f2106c027021505c619b806501c60b7429681e709ee14740b8820d003e1dac8d989b2841b011c17e809d0b720eb46808c5b1a8e0e74645848d003613443a18ae5102a30943368233110905c619b80650a3a038c0b88005001214b40f384f7008e0b7416d83b90b72076c1d6839b03b219d462d8d47003a099c362841d083e19b4221845708c2221410682a91aa6350c18e807503d61052362c2df0f46202a34bc615245519d6012866f84ce2a4a296c33700ca05c42d785b50a9e1364041833705b60b7c032851d013a1e1c19d8c7b003e138c0ca8ca3073a1e64296417183aa075c19b818902e20e7429682db0a930b7c3cc452d9a3a0cec6664171866e07540eb818902e2136666a833b1abd05c619b82dd03aa075c0c4817106221362271c1a917e11366668833b1a7d05c600f809d066e01940ea81d701c6062400091d10e6e1e242d785b50a9e0b7417e82db05be147426c8cf9194606548e0817101de12ac0d48143022e129463d8c4309d21eec4d68d7889b347943db84d904160cec1458cf089b31874219847506762cc462740e380ca16bc0ea81d70b6a15340718548899307540eb818a88fb009c4f5429f8956462207fc7cd108e1dc412f40e584ce097204ec091198a024414f8cb701ca027416f81d503ae0e8c2da83ad0d321a6c6648cb9073a02cc13b8ca91962113c6538267003a10fc22980fe853f024404e82df053e32a400e86990d36332465c85410cea0192229c33710350a7e1ce80e581220394625809d05be31fc229847d053e19bc362447d812214b2229c09118fe16e40ed81d70b6a32dc65884cf089e12ec21f892313ae022c0238ac681cb138c0488c7f0a5a024404e82df053e1b141d1809d07520ee417d847d01ca02440ed85b503ce02cc65b8cc90e2211842328cb3198217745018cbf08a6110c37f892488fb027416f85b90b6a136425584e3099211f4059829e88fb024423e46858d0a02a2271c39d0122138c654801d132e027226cc09d05be024426c8799195119d619b889a89b3024433a84d904c60394048801b0d2e329c0ca88688d2f024402381e70d8919d6072809103b6075c0ec839d18fe19d446588bb01ce24a233ac09101ca0e7463f81db03aa075c2da86970cea065447b8ca70126248c227842108251a5e07281db03ae23341ce8675812231fc296c4bb196113661ce8c7e81cb039426c839d09c702441338ca889b30244072809d05be12441ce8ca8892300748b4447d8d3233221d5c01f132903962dc85b5099e039214fc09118fe006c29641e783aa075c26c40e58122033460b8c7f0036075c65884bb01ca1d0c3fc83c7011a073e047899881cb024463f84bb075202741d182fb03b607640f3807d07e2017a04ec0910b7207540eb85b5075a0e6c33a86971896073c14f81dd08fa124426780e5011a03344bf83ab013a0a8c4d340e5812216e42da8c7f099e039223ec0910b7216d4015802918fe133c271429f839e1bb40488cb1089232fc30c84390d2e312c2dc83a903b6075c1d185b5075a0e6c0ec8ca90e26043426287d5092200140138231182e1c4406686530b96321412a8415053e11f2389c091039e19d42dc81d70b6a31fc26782e911d20392376c091196210fc65b41cf812219d40e78cb08d8b1a6c65c4697812232c433a86c50d2e215463f46c5812232c433a86970b7216d426783a3073610fc65b869b197219bc0c3921a8d2f0244658801f03b6075424880050006009c0608c1708ae1a5c21f8cb703a618946594697803e02441e387f30fea4584407866b1966074c20d8cb68ceb024465881d703b212ac25d810d18fd13de0ea81d709ed19be2a1813a8a5b14b465346398efa099c5be44f781020622271cc17019a039226cc543082702140c540e583b6075c0ec8911119a039445e43e78122335462d840719610a7e04883a907460eb41cd8c17190a0ff465842538752076c1d681d904a6093401a802900ed092e3a1851d107d054e1ce842a80af1cb402b4137a54e082a048c137006e024209dc1d503ae136209bc13702a6011c14f8065066e076c2da83ad0736113c3e982a30276092c027845709c6104c6948c2d07ce3422209c43f0825138e0ed8d21184a34041f3c28907cd104e0ed841319fa307414480cd1205104e13391a084970eb41d4824b0b6a113c0238c0f18a6315c6318c5b04ce089421f8a4a826f1f4c09b813b8062024209bc153008e0a7c2dc85af03aa075c2da83ad073604dc0c5819902760e741e4840f0122000c0058037054611fc22781f101c217340b4804f082504de0a98047053e01941d481d5075a07640028009026e0b5410081f90b9a094a09dc0eb053e01941cd8153073a16e42d783a903aa16d41d681d905aa04ec09b84e3099e00dc23f8d6318be336425382a30662148c6b3442b832a323a209cc57181e311c63981c7802a118a0b4c5d32431054e14f806503aa075c1d1839b076e10ac3e980910012000c01f803103160d2430f8435086e18e40a9839d0b72104c1d483ad04a610e40ea81d703160e6c15180e102d213dc0e38d21045230920e3c5b505ca071c22a44f79a9e)) (q (ReplayFast.packedGroup 6 0x232059c0e1009e351c0ea81d7075a0e6c9588347001a0204023806518b60dec3a191e5102a1f34336828301a20aa4296825c8113027439d878b02dd013e00f804f01120eb41d1809d016606a4046827704fa173c39b878912a21edc11580e10c3e0ea41cd839d0e960454217851d12ce138c19b819505ba0bf44438b31193a177c6434115875a0e8c13b827d0b9e1d2c04e87330ec206a404d861f076e16bc22b854b0d62029c0668115245a121208ac1db03b211c40aa83d904a60a24147807d1c4102ce070804f111e187c1db80b3046215040c384a9000a002421784ab0e861fe40ed81d90ef60f1467683f10eda01dc1f18c1902e60a02059c0e1009e223c1cd83a307520eb45ef869b19e90226070804f111e02741d483a3075a0e6c0448c4f0106074c0f881710462336422b88ad17bd0226070804f013a076c0ea81cb03ae0eb41cd81d9011200140048083180202cc08d81cf0216045462382a3032a233449d897f13ae269c0a38143035a111422382b3032d073e2dc85b50989045604e81d503ae07640858c47032a24ec4bf8115062226d208dc1d703b212ac3a8810b188d02ce30f80910b5e0ea40ed81d7075a0e6c0ec854107de019421784d1066e02cc2f182d70552121411083d705fa0b5403b82bb093d02ce22b8c57122a31cc238881318bd0226070804f0c3e076c0ea83ad07360764118843308ae022463381d303e2359c3a1880307a20fc41fb83f518623654017807d0a0202fa044c04f01c2187c21983ad073602240e98471055231cc22d80a5922a0a2c3998337232d0226027809d01c208c404885b90b5e13d404484d518be07c46b88733228a271c692859f051608ac08d820a8113013c070861f0866115c409869b1ae9013602680a4809f013c0e780b30e861cdc40a915f0112337420e851d00ca0cdc12f839d04ce3332044c0b301c202245b78cca8113013c04480e08167013c0e780e1087e337405980898b7207540eb85b503b2131408580052561013e0e780e10b7216d4027843f19ba133c6c68ccb0d3635f2027c1cf01c2013c044885519ea07540eb8606811b08ac046438d83ae07641fd8938811307540eb86071905013e1c68743102a011c044841b083a115c28e804f00ca17d614184ad866e47f21fdc1db03b2252c04588b8871b311c42a8c7682df06a40b78a3d09c50b8e255838c8457076c0ea81d7045625ec04588e08457076c0ea81d70126023c46041cf808e16e42da822b099e0b8c2dc85b5099e076c0eb8c931b1a02240ca84bb039e2332171c987102a10fc4d9851d0a46129c64a88551b3908ae4c3881503ae0764115810d05be0e743cc8d09132a34642568d0d094e342428e89b28457011c07085b90b6a12ac262893d077208ac33785e716da10fc6848d850fd600ac30b8a6f0bea07f2115c93d008e261c3fc822b132a34246c28d810056173c1e2859d07ea07f41f88c2d1ac608cc129422b808e02744a887ab130e1fe40e58a57078a10fc2228447180e36346c082670f320adc1fd808d05ce0b8c11581ad03561fb2395c39d099d1c4e19b88d48ddb17640b9465f8bc629ba2fac5f50c9d196e16f8490880f149c2034589887e10744c3881483e3020c32d4199804e28b20b8c0830fc9051612a85528277357c34c8d5a81c303840b8837b028a06646a381f118b604ec28e823583b607543a191fd102a0a0c20f8457018907c60a28199046a03841bd817103e102360ed81d503ae27f44b8808d11b114b6133826d1a02280c6a9414581c205c40a28c5b076e0dec0f8d1fd051e07c46ab437b80360074645839d1a0107c639b915f04be099c1368d011aa606ee2e7859a828b076c0ea8145007200bc6908c25002647f4141828b018a11d46ab414583a6350c04181db03aa0eb41cd80c1017e115c23a8283054a09843e3916107aa13444e340e182e2076c0ea80e1008e066411a81f1028a318c04081bb253602fc14182610f9a1f148dc852d06f630b2296c01f005219bc684437b803e2aa4649839d1a12099c0f28a9505be101469441bb8b7200ec0178d63081e1cac61641458332011c00f843f18920514296865e828b10fc0b2801f03b6075422b81450276031428e828323c226ca0a2d1fd180202740ed81d503960764133826504d6314c1ce8c470376022c45c814511c106ee04e81d50396075c0ec897b127205161bd8589037605143d0465f83b6075c4908ac501162752296c45706ad07c60708047003e05c42d7809b0d8a0a0c144804f08ae11fc24185dd03e210fc1ab41f1808e16e46948041043a088c2968d0904662eec6168d81082a0ff40f8452d84ce2df415b40e1803e05c48fe82830dda007c0b883a3075a0e6c070852d0e26038c1a480850866187430c8c7304fa31bc1368449158a197c568471387460e6c24c81e70692019428e879323ca47c43e68c4704be0e741338c528a5b14b402740e18506007c0b887130e6a0a24070876a8e9b359c0f38cd881c305c400f861d08e214b437683b723ca1f3412f826704da177c0708d130aa60c440f5874d044103862dc8233081e07c42a580e08ed718741db91e50f9a097c133826d19fa34d42e792288e6b1bb43c7472b87ee07c2389c2830dda16bc2428713051e0a2c22dc45b18ad1c4e1418c73051234e422dc31108b51bb600f81710b72) (q (ReplayFast.packedGroup 6 0x234045c5d50113019404483b7008e1efc2da806503aa075c02980850316079c2dc81d90166131408580110006009c04540b3809e007c03285b5008e1154029808903ce0edc21c80b3140247945af8b6d011a1eac02080350b92087c2e78d951a1a1e5c69640b380ca011c0ea81d700a602140c58421009e10e4001808d014f09d41f5408d80ca014c0f38165009e011c21c8b5f16da02342578d9507ea1d32046cc9907ea323a045c04700ca108402784390b7210545af83eb0e51022603280470b6a186422a405380ca0edc023808d0166186402985d70f7d014e0738065011a074c027808b18d6007c04481951932014c053802707e2045a053c04f0e8e011a029c04f013a039c032808d03a6022c635801f0e6e489c0d485b903b607540ec8415186a033446f88b7014e014c22b88d7063a094a045c0e700ca011c04681d3009e10e447c80e907e2022c08b8c0f003e02241d2808b01d9045e0ed81d9109d03b602780470872007c1718b6c8117039c0278047087223e4032808d03a6075c0ec80110116303c5b6808909560654609802b021a152460e408b802203a41f8809d01ce02340ed81d900fa00a4013822304a60c740d8845709a2022c35888e712ad022e0238065084202340e9804f0872311c629808b0f5617dc52b84ab094e1d42074c047009e10e432340e7809e0194023801f013a02340e98c4f180610e40ed81d50396075c0ec874323ca1fe43d580e7183200d408b807d00ee088c0148027199a320c15e8a5703c6296427d84b706a20b8407480ed04de24cc45a81b7036a12543f64117809e011c08ac01f0569039e046804f008e10e447c8ce90bae01940598619076e1efa059c917008d023602385b5011a1152047c14316ba1dcc077408d811a011c059808f009e10e408a804f003e011c17285b903b607640708029081a01dc0178c5f02a60222046c04f008e02cc04782e50752076c0eb83a303b234140738117023602343c88077004e323c2158d7505f6099c174899082370ea41d6808d04a9045e07380b3009e011c21c81db03b201f408acc2911f202346b540e78b72023420640e180522822059c065011e02cc068c5cb0c3202f61db846a8167013c00f8047009e10e43a187f90f2a2d7c02787370f12011c21c81d703b21ca45b684ab01663654257820d193102ce0328047013a129c28e8429084215043dd8dab18d60cec4b3408f809e011c21c85b519b21154046801f0fbe33a2046c065008e18641db85d50f7d022e0fa8c76809f0dec046851d03aa075c027841300cb293c023404f808e16d42278cd5009e115c046851d00ca0e8c1cd83490c3e10dc002808318b602240ca8c8b073a3404133808e809f16d4023844f011a14740ea81d70e86200c04580b31a96104c04e804f18b6074c2d08d42809f013c66a40b3811616d4023844f03ce33540598c5b009f02240ca804e816716d4023844f011a14740e98d4316ca204a045c5b5008e113c3a18803011a147404e80b30116074c6a188130b4213442548d4a8167023428e81d503ae104a045cc5b1a021cdc91380012372027466a8089035206540538c8b01160334612802714a20792047c3a303b2196c4f2408d86f602346a585b5008e113c0f3808f1a86074c1f3833709b21504032408f827602346a585b5008e113c0f384550c3215041f7806509a20cdc1f38083135a10da046c04703b607542da844f011a098c04781d31a860dec8f280bd0f9a0314141825c811f02cc02385b5089e023462d843904c62974612808f01c102ce023808d0872098c1d183ad19aa0dec61c8a431915023e1d183ad07361094214833104ee08cc151408d8b6a011c2278499013a03440468085010610a466a8c5b035202cc047408d81a216d4023844f013a126404885b90b5e076c0ea81d9011a074c6a184f509aa039c08a8c25017a0304062803905061d0c3998d21100645144bc83d30416014438140bd817a027208ac09d0b6a011c22781d31a8613544d687ba81cf16d4023844f03a616e40ed81d9003a004c6808c25005e282420c408d86f6316c068849901c233540448195011903862da8047089e132421085b5008e113c38d87ee81a316d4023844f03aa075c00280d11002062a068c011008e10e466a80d118b602240ca8c8b004e00ac6128d0104ce2972068c003000a00442da8047089e02740ed81d503a603046a180bd88ae22b2059c499147d023e0eb81d5130207644a385b90b6a322c26380e7146d023651f8c8a809f0e746454047813a013c0708047111e33540478c5b035202341d183ad01661474032833704ee0e741bd8379191502ce027808f18b60384023888f19aa0234131837b01120f9c0ca833719160e7416d89971a01023e027804701c2023c04e408d809e0384023888f19aa027404681a918b6023e04181d303e205c41188d4308ae352c26a837b1025011e05981150a3a013c0ed81d701a2316c023837b013a335404681ab035a351c60281d5046a1d0c8f283370672059c40a87cd05ba046c20e841f022e10ec2208457018a0a0c12e8265011e02f446786b311a5045602780d118b60dec6a380b30b7216d40328337022a05846a584a723ca1f3412f82670e56340208dc1db03ae07641c68935011e22d208ac065066e08d2068c09d009e02cc66a81a9008e) (ReplayFast.packedGroup 6 0xea62ed83a889ff006427f41398c3e04e2382c61f147514b600f85ea82cb0e040b24065876e019211cc5d904710bfe19382fe87db11e438242e18a1e0b8218dc03507d90b9e2f085d508210ac601181430a59079601282690f561f348d481e504be097418d82b105ce0dbc3f147979f821a647df469384e22a52169c2d30d251ce6133873883d311240f447938b2619c23c8c28b1d611e3e27080dc8f0f099c36142538512094a3bec13109511dee1c0805a8ee3189471682271c311db613682928ed7178427483e88ec70c4c27684208d77101418885e30501108616c84a50d761afc2ea81f6852f0c4c210421987ee0f4a0cec30f007a02040df89c103120b741a1806904320a5c16780be8313067419f818886e30dc42524761804e08423adc0190ea30fdc1c6c74310ba1fe41c6474d8076178445747478c3e1504217473984da3a42237c46f01ba14441f14735810600ec0b0472d84c60382395c3f70e53117c66347258e4a2d847fd471b908a004c22180cd101646dc5d3470580762f92381c7f923a61fcc8a286e384121b86593848a8daf0fd45ad408f802a023a361c8e5228e47221c4c7c70f061b8c331407782ae01da060c0c10712030a358c3b90b3519b68db918101320f1c0c988228cb71fa406b464f942e093203bc00500ed193680886478d3a406a318c2d104991896703901304523fea303cffb20060fd47fe45ff9c62378425d8e608b7300f418782c28b6b187c21745af87ea0eca2b6c56d18291646113839a89c70ee4955859b04ee48821e6c03f09c50b0e14082d8855f14e42d48351095218642c9899e84eb174c13a42778b961acc50c83cc84430b0c11082af04ed0bde17b8ab48b1f173401581468aff020c0b140e381c612922b6c2f90aaf051c16c454b8266064212ac5e104a9128e1fa838d06f90f3e1fb8019079e107c268851d078a12ac251454982ae158229bc5090949069617182ad06ba0692296c72d00a907ce277813d03e61af2289c7050d7911de23b80dc8a030d8413e42c78c360a1433d82c7110913ee16d82d9066e0bf422644ef85f203aa271c4f309a5136e70b86991c29136672086991c7d13266f286991bc5131e12081fc898b0c3403444b7877205a224fc01f0036004c6ea4495892a38ac00a8f0a892b008c00c8dda89131224865869d2169122634c869b216d11f68508699213d116e34d9102889f26bc76244478d363efa222c469118d0c061808a28827f069c268813e88830bcc01984050bc60c4450d82dd04ee088221dc0030857178427484a9084b1294211d2910b1e159434a80dc8843178435f441989d2123218cc0690b7a054c18c820088270ed44ee414786fe08040ff8327028d102628892aa84330a5c10c43fb943a144c25e928885470e541d082a28663176c19843e7889209b431843b380460eca1f1c4a7094a14bc1ecc4dd01b90dce260837287af2d3423487ce8783112422e43bf88ca0eb621f841a8753186c326436d94160db21d2c3a507ea2f021d2caf31f8d0e8e0188b20873b00c4013815707210e6e8f581e28723103403d41c9831607240c7438d89a22ff41e2429f894a147414f4385887a1b0a1c1c1a703150dee113848a86f348042fb83d1016e0f0a0b8c54302e212a208bc117095106860d0810a86e3155c08541718b7e150c042817086cf0fd43b2872086b3163c29b80dc86a312a40b8c171094d04060c2838702010ce6168832700d10cc630d8672825f04bc55540b98912197405c921308d90cae1a286fa8653163c241431d8c96215c327413988e210dc21780090272112c31e92af17ca26fc28480dc85ff0dfc0a342ed85a627fa172c26704da3e620e4c38303910b8e410886285c315b406e428184420b0c15782dd04ef0d641c0806884eb1a2c67b427384da21ec370825e84df117c14591e284cb174c2e5897484ab13bc9484253844a005c4bc4235803a2f72119c8c9202240f425d8ef0845700948b1421fa156148c7df420d8a8a4af44f9887280df01bc2c780dc83cf00140ab810906ce27ea09cc00d2411038e09c813f0a26038a0edc037037e04e20c2c10109da03a40c284a883b3175c53286c709d604d41c8858f03a6075e29980dc83ab16442ca84a88243082c3da812083a712942bf84a8839f1ce412f41cb877205ca0dbc409006a01e20dac289085906c68ee8206835b001c2e441ab80321892023c0471155065e023838482e3011c176416f808e0bfa0b3c047136d059602389de82c7011c1b84161808e108a0a9c04704e5053602386d6828f011c1df405b808e016a09ac047026904c602381308253011c09440dd808e0372034c04700d104ee1fa876307a1046e0c180191625046602385650b7a03742c786bf013a0fa419585fb0da5045e02385bd2522163c25284db0bfd043628881af0da60c1c09e40ed803e288a074c31305b9039e041814c81c70ca40b140b3887221d204ec5e10d6d024639b880f0eb50236230841a8117175c0b94077801201da044c28323f901962ed925880a7119420d404fa33e327a023c0890bc2011c00f804e808f022c023808d00a6019404283b707520eb41ce825508fa0932023c5b90116103404885af00ca014c0f384f5008e07540eb80852562038c0278439013a076c0ec807d0e52046416a80b3021a12ac58983c08167)))) (q (q (ReplayFast.packedGroup 6 0x26c2053c01f043a11c430e80a7010a10cc21c8161006a044409c85dd076e00048db869b0d3a280c893876d1cc90876088869d003e044409c869b0cde4132053c1110272029c10e82358d363fe210ec69d0221029e00f80a6822b1a6c76b40a7822204e423885dd0c3a1cd41db80a7086600241f584d307e2134434d869d046a08747c58ed712ae0bf408a42358d3a1a6c3e79126814f11c42ee8439046a159c40f8009014d08d60888499027211c42ee82350b56153440f800907d6142426942358222126409c84710bba187411a81610abe00d41f4845504ea105211ac4710bba18741db800909a61c1406e87930c7a17220cbc33b0a49044629f84710222207c00f861d085e177400482b507d504462ee83b70222280c08884710bba18741db85c90b9a1bda0bfc01f089217c208ac701032d044609c8115010a14fc170800909a616342a685650ad611c42ee83eb07e208d430e83c904ae044433e82ee8223007c28a817f04ce10a47ef911306760dd431c87c51e5e46e408882df0f91145600f90390a2a09b43154429889218aa12bc1150012095c10e84d308e218741db81978bba0fac28485c90546065c17742a385b2219c35c4197860a065c41f42578272045404282e10012134c2c6854d08e217742b484290c3a1cd412b86530cf622741514515889240e208ac11508e2187428a84328c5718ac1e1477590aa3cb2270ce550d32394a08ac5dd08e21874219853f02c200d410e87750896138408a83e88eeb16ac2c6841507d116b600c89490b5915ce29c87d28a7f0b8409c848885c311c430e82e10866002427484d285c311c42ee84e909a60fa4004881f0a720b841f145158ace11521efc87d1e1504e62388139001224c429a853f01ba15cc1ef8515255515ce23885dd07d211c409c8009126214d429f878e8273187423884d3027208742ee83eb0a121c1429a842f0ae626ea382c0dd08aa1634217413988e2177438283b7027229bc2d146978d3638ca09cc70508e217741f584d30a12174409c853f0a6a0372349c26d04ce411a2f8cd7322e5167e00e80131c0d131e01280191c1911ce1128624863b08a42f842b7898e01a2149c225091508d6002800302c1077e1348b2303bd08762e583b70d2d05fe86d821d2102099c00e823502fe443c3ba8a5f05163b2439a911882ff0874840826703ba175c0dc8e5508e6089454a91150d861eac30c85cb22321d7c095868b02fe3b2418e8439052508d6238859f2231087610e8223056d087613380410bca08741418234856f00748b582b688e7456446b826704ba0a0c00e84730f561a4c7648c33052511ce133825f066e0974141801d0ebe17dc8cf809701320a4c06581931d921a4c23990f7083a14740b588d48d27099c54b86930fae443c84082230bb21ff2239c25d05061e9c41a862f0cfa11cc30e8475113d11ce041825d050644648e490810072030c23990db078242da46bc449216d23565f68fe491a70a2444041e1851645248e440e584ce10fc0f080e4919f0f1c96287f505be298a0f0c01d0f9a1f143af85f72372025c15e805103c104860d48289024123362df8be2919716fc1a289c48a3317ec28c483783aa20da448d25b1121077e13481de80df010403748c9a3a6477c370c2270dc22432462c035022d1c7e386871e8f331e644ac8b0090db00cc35d44a18942271a289c5bf06ca1bc20bbc4d10a2502b6013886c80f7055c018807700f60b3c056824d072e0cb40bb810889af0bf44b141af89ae06bc47f4703844e0094371c6e30e061c3e40184a286cb1c3c1b28ab4868306cc4dd83410e1d230626883ca8df30d1c37c808111810d8e25382dd05b6063c4f983628df308341a385450df20dac0c745c182e201921cec4691466230a1b9c3730739043e00480050b820be408782db13f20422436c5c110d9230625384a905ba0b6c09989f313e122f62a0921e822f13a408b483d8d321bf2266c4e309ba04c426647f18e86205420f8b671025078e8f291fd0f560cdc41e81e28dfb1fc433a86fc917714748f944ad851247943db820b05fa12b416e46e3a3be474c37148b98d3a449a45bc2670f920b7c4f142218072088245ac5bd01d60c4c44d48b3804a22be39b8743101e22ae3fc8c78816705fc05981798c2a172c0bc48a987fa14a2453c8a72042172c81148a78b9e173486e48a588ca0a3c8f147798a3a259a051c7790e86200c1ea80a311f9228e136875686bf16fc1af489d8b7a1eea44dd22114221ae23e0c443032a006c3e0489785ba1be416d8365064a01a221ac4350897112c06e4891849201a2447c69d2089221611488e490eb1a6c82448698d363eba42bcec70d323b22427c01b0e7520fe2df85bd0cf520b6829869b20b5208e23c85a2900b40642e790c2900340342e7909a866b110c00d83348fdf428c34d90aa842f085c3cc47eda2d607d23f4c403228e2582248c27109211f9619b851d03651f8e5ae877313791f7e0d48a068fab1a6c8634609931618223c8c7d50f223a623eac289051e41621b8c37102211f4e29780dc8f9f11245af47bf8bc21eee02087b5880a0c4414044b98d1e12e234ac24100d10ebe2c983ae80df159434a806e8aaf155c16d42ff8056173417c8c1502fa0b6417f82008f4710fc47c410787ea041c3d0cc0907a51e66116801703c5) (q (ReplayFast.packedGroup 6 0x39225ec1cb1f1e12f42df8f9906ca144c379851d066e46c2172c2e5146912f60e58f99087a0ee490c8f9b051612f47c8845f193e01ec40644bd887a13a41a5829f003237c2229c73d1529102e7dd8fc91fde009420544259f7a3ecc145845f11ba01ec3e3440b88be0a2c399807b8f0625aa03bc0770a9221ac2ca807a87c3135c10941238cfe117c145812287130a2c22f83890dca1ba4331857b083d0e2622f828b04de0e24130408d887a02321e6c57d01710dde16e915f066e0982193ce790f5600ec44c42cf887e1f8215fc43d004a1d0c1e641df887a327c170880b09a246040ef84a4852f09a451a4179887205e2109c2d905ba0b7c22941df895608aa0dccdf31f1e3e847dd822505160b6416f81de818f214406341b7827a088c1bb417984c605e206dc4f3052d02be01482470372084c0db80af01b501de03b83a3059e0c9c12641f58bc60c5435f40c787c23b7c7e880c708420c3415f86a108163f4c2128fd9094a12a42b281f51f863ed427e84cf0b5e338c25e84d30fe62f4c955916100d23f5c35780731ced10967e880c7094a12ac2548df70842128417e8fa508163f4c3348fb488173f4406382bf094a12a42b285d505fe13f425e86b687370b7c3f1437b805615b215fcf93018e07d47e18fd1094a12a425584a11f4a108417e82bf1fa6089c1bd8fb4857f3ed42ea8fd1018e108417e8f931fb21d8c15f84a5095212847d28565004a0f8476f83fb09fa12341748ce3097a102c1cd81cb2556088c30982d385a601f21f0cfd1018e12947ec84c10d321df47ed42bf9fa2031c25284a909423e4c6fb8fd1018e129425581f51f863e947da8225045e0afc3f982df228a0f821bdc025062d08be1fb85c4818f031c18880c705b20b741bd830105f23f6476f821b1fa63ed40fa8fc309a20fd43b285ae8437086c3bd822e86f73e4c16c82df018e13440fa8fc306f63f4c3cc886d1bed0dee7ec82dd066e0b6406385d9044239dc33380c709a207d47e182d7073a3f5a0f0c4ab25b5057e25383710dde15ac2a740c782be031c7e98fa509a20dec7c98fb503ea3f0c0f08fd907ea0df43fd918107663b7c17c85570b9e0d9c7ea437b89a23e940638fd302be07d47e1898f1f6907860148df71f6a0ff411480f882bf031c7e981f51f863e9426882fd05b23ed416f837d0ff646e48c0837b1f260be47ec85af1dbd031e7da8fa5018e17540f085cd1fb213440fa8fc302be1acc17f8edf084a1fcc35683b31bee0fc45174425a2c245141e987c30411078617e815f9fb23f4416c82f91dbe12ec01182f10e0207d47e184d109da13740af869925b63f6c1f883f7102e37dc0348029048e0b2c03e40c79f4a3f4429b8f931fb20ee40f08fd703d6109406383410ccd10967e884dd084a129a333c6991fb514de7c982fd05b20b7416f83370a6d10967e88fd90d3204c47ed41f59f6a3f440fa842500dd07d60fa8fd11f4a10942f086668cd3268453046679fa6129425484ab084600d401d8df71cee13ae1448182884b13a47e8418383062524440403f89d600fc21286c683eb3ed47e881f504ae3e920facfd103ea3e4c329c2ff09d2487c25284fd0aca12f404e429389fa338a0facfd103b23d2c10185d709d2487c1a584a51bee12ac2b28423044a07d401d84c11cee194c7eb87f70f5e46e414982df09f5194e1dc81eb08ee3f543b583f104d201820facedf1f4a3f440fa87730cce194c55487b68ccf0bf425282d909562762329c225041107d67d282250f5207d47ec447387fa11ca312c6230fb23e7434d86991f2a3e7c31284e283ef07dc6f8464b87ea18f600f87ce8c730fd41c24629887a0a7a312c4dd09a2179c0fb8df10c4a3e443148131094d18a625580ec8277179c0fb8df10c4a3e441dc922d1f3604ec2688629094e12ac0768f8e8c5314742a091911f2504ee1dc922d1f3612a41f7851d1f26117c09d8f8e8c4b1784274831b107115360fb886d1be107de42f854d1f1a07dc26884a9094212920fbc54d1f1a07dc7c88b010ffe457c2af85f19f3e159e34c8f9c8abf0c4416e83370d7600e473882d711863e6a2a6c1f71f220fe42a684d116021fec401883123be0c74440867d05063e7434c8f9f066222147cd454d894a07dc7c885e71f3a1a647cf83ef1f2614fc1f28f9a8a7f176c955851110710f9622f828b050107de2f382570bc213a490f8f8d094a108c28e803b1ce23e7434c8f9f07de3e4c27d864503ee0f949558f9a8a6f099c00e881a862f08241fa83168a4b099c00e8c4883c3099c0f04509a3ba0822140c3f922ca22020b5c09902d6107202ec5fd142100f618885e3007a0a0402e43e387c614e425344d38a1e14da190c037064112f606e850b143111ce33f847288df178423786b6893709b4133903888e72204595831c839f09a40e740df890a1d1a060c0c101be32ac1cc8bea88e30a2c33444358c3215cc21a442f867601c43e589668853175c0e5415f897a4a240af43eb8c96199c2e443cd902a1fe420e849b22c50b8664f918b22850ad640a88aa853f13a414f921e80df1794252806f0951095e2f1921f09d201bc252422da3be18a20b7c0850a8605ba053c3cd014d05860b08770843b1edc44041618c4a11cc116905482731a747e040a7814e14fa088cf631bd208a47b740a78e6a04e408880a70d36) (ReplayFast.packedGroup 6 0x77e0ef807b004a022618882d905ba0b7c19b916d044602242a941df828a19940ef814500f60c442dc82d70f6a0b747a28f9b00720cdc26a839d1ce1077e03d814503be1eec19341df83be009403d81f50f6a01040f78fc883eb01ec0ef83110f6a0b64005803300820b7c0b98df5042e3f1a0efcf9102bf1eec03d4145828a3edc03d8f9502be3f7406381df1f8a0fd4012827505ae1ca47f041df9f2a111c7ef82750c2e055644e815482bf09d40638311047a37e416b8fe1004a057c3958fc482bf0ed422381731fbd05160ef879703be057c03d83110d7609fc16e803306920e5c1cc83810289057e0ef807b04ae057c10581f489172d9c8a142b588be1fc2105c0c70622101435d827f08420b7411e82df007213441a483810aa6088c24587a522c220ec5e283d282bf057c7c841f5818e00941dc83110d76082c16e803903d60cdc73a84f71f95057e03d81f50772031c18884050d7609fc21082dd047a000c01c84d109ca0d246f8801f1ce21ae41cb838107ee11842a982fb0bfa172442584ab02bd077e03d81df06220b5c35d842105ba3ef412b803909a20cdc7d9839d1ce5077e03d81df013e10120efc0c700f60ad412b83b902e6077a25ec45f0847450c5b3841e83bf031c18882d70d76082c21082dd084600e4268833703be0e7473e41f589da07d215ac2b50a9a3e5a15ac3b902e63e642af8745003e0ad2259c53116d1111e0208718884b005c6f9442391663fba1d6c415018d01ee03d83ad07bb3ec434c8fae875b0eb403d8868875b01ec7d3807b1f1a0eb47d080c711663eac01283b90c2e172406383dd1f46105422b845f099a3eb220ac3f508170f4430887ff0956203c59a84a687bb031c14fc43f053d0eb603d8fa9075a21a47d343ad80f63e340638fa1039622cc7d54207a28a458430d8209040e0bf414192210b4a19ea1bbc49d22ed0c9e34e8fce86473fb434c8fea863714fc252431788c20c1e322841e846b2d9c41d40e584ce0f7203dc07b01ca1a7411a4279866e465203dc07b01ca1e5a03dc0e504ea01ec07285f1004a031c4578ff30d323fc2105c8b31f9101ee07285f100f6082c13a80250c4609e435882bf060e089c3714307907a3fb213cc0c704f209dc07d42799fda3fa41c48fc6841709d408bc4e9022d01ee07285f10416172c03d86b104e901ee0638279018e0afc03d80fb9fee1a647fa407b851601ec22f87c7101a107c130851d066e12a407d82dc857f3f3c34c8fcc84f33f947f083891f89082e1da85cb0b36082c13acfe50d323f8a105c4e9084212940e982fd09561d343b583f10b8a1fcc3fa914522be082c2c0828b1cfd045e25484a503a6108c3b58cd7006a1052072c0e5022e111a12dc8230db9073616f80ea822f045c07281cd0d5506be2798323035e4aac1838518839b1a6c0128feb0e6600048a291b90dc1045e07286ab018e045c15f8892824714744dd407b8516117c03d41178c2e172c20980c70d363f3412d82791fe90396063811701ca3edc7ca81231f8a3f741158fe11fba3f8c0dc82fd11360b620dcc227004a0c5c354859082473f7411380c702463f7c13491a9241a0c9a091c3b50c2e17247f18fdd044e009413b8fe102461fb477041239fba0bcc17b81cd05fa0c342c8806905be12fc27d84791cf1039608b80c70372039409182751f7217441138fb306360d5614b8fbc8637138c26684d109ba115c0d882e5057b0a0c1984297844e0a2c22f840303621edc268919f06a909d606381170372039413a829711661c0c7e4429791663f9a13ac0c7024609d427184d1099a115c15e829685cb16fc31d81310de10af6464881507590a5e7e383d50ffe203c1d6427584ea089c01282770dc63f2a13bc28b044e00940f14275818e3fa47e382670815048e1dc92190b92185c13a8fbb1f663ee40918fbc84eb009413a843d04ee089c13487490a0a0fd433f8fca84ef3fa414b8fc684eb3f9c7f78fc90457117c4f740e5818e045c0dc84e901ca08ac0dc85d101c908ae21082770d6d03961dc92190b92185c0728fbb1f721fa47de40e589d2133c072831b0ef906e67c78f9703723e6421e822b1f220fd42e883b9243231847cd422b89d2129425484ab084600d408d8df083730ee430b85c903723e441fa86251f360a2c22f83d113561ffc17e8376837323140fb41178daa031c08b8fb71f2a33846728fe304563f140dc825b04f23f8212dc5cb0d1609d412d8457050625bc3e3880d04c21f9420f42798b96185c145845f00f61f1c40682612392106c20f833704c610e428e924506561a4444b422b99ca338436a80c7076a05cc0dcc1b91fbd079627983230bf64aaa0dcc43d03ca17dc8cf822b057a09e420e84b3096a121c2be8bc2822f031c0e584bd022e06e417280c70b7e22cc7d98269018e0d942058fbd06821bcc28e8337235d102e14591c9164a1f1c17e9161084213448a142e59f7616fc063836505ca26ec28e86f3066e2592172cfc9018e3fbc21f82e483730ee490c81b9116610920dcc1cb077248642054117818e12f4274834b0372045c01d8513099e37cc739845384d20a2422988dc8a27487c2988117007613a41a581cb01ca488495582c70d9e11da0dcc4e90696072c25e83b9243203942678fbd04d20a2c59282fd0371133e012862881cb3eec7f78dfd0516))) (q (ReplayFast.packedGroup 6 0x14748ff845707160fa20f2c61507d506be00f88a882cf07940d7411982ce04622b4c5a90ad116e61dc92188b4b0ee4007459f803e167a287c5e313cd101e00f866c80b3006402c42c78bb60b1a0f9c31303e5092e00c872a83b312ec07a41b984ae06e48438699210906e612b841703b2143c742900b1e9e101c12581b88a1f105c0ec85d704ae092c0dc84e9094a074c25583e90a1e0fc458985c48a1f3d8c82e84071d31092e287845709d2092c254450f89d2075e2eb84a509520fa4287853d03ad15a62b48047094d144e7188f1115ca3dc2203c33b080d0ec611483b08997132c1aa801f2021132e1aa84cb014a40ea265c513003e0d5426584ad1d19132e2d285e708f21b742ee861b04b619ec2fa84ca8b4b0d54808801f0b49169e034829b0d1a0cc22d2c355203e40442cac3f50b2310fc5af42078452081a266d1e50f9a1ef210ac8e516562d6a09ec4ed042a04f425586e6834b13343584103820606922c1c4d1063515c652d80e885c7392434d8e428207218c08182e2834b0b8c2b881a48af702942af456d887e2e42248c4d105fa117c145874e86ef0ddc64f442388be09e4900919f08450a1624886a91279085e14286dc8427085c62882128acb1d0c40a843f136631445b643e184d20f822afc69b1cc1156634783308a9f0a6c03442858bf20a12109c9b3101620548dc87450425028e138844901450e0e28e838283231c5c0c843698c360da40d9417988c21a2c2e985cb051225bc3e3880d04ba05e420d453f8c360c961a38be310e50bee2a28873257a0d1c10686f5064a0bec386836489cf117c4bb422f87ee005c3a1885d0ff213445fe822e8817117c205441989d20c6a0b6c46502d91026274841908121292194c4e9243e1064252832919ad043601884ed042a0434955448b866e06ca219c4610fe10e8e46682da870317540e542e988be0ba413c4377a33e09e20d9c61b03661bcc2b48714862f1a6c89142e9a33e25da0b6c28923fe14fc0b691fc8243115c42240a385d20002045c3b5011501de219857f08660d5403b80a302c6021400f8f8e80ef122c1e484330a820d5410180a30a6a1e1425484a702c613442838317003e167c0a780771ea20e040904317886615041aa80a30952134429a848b076e0ddc00f80a389160d54219854109ce0c5c74384a909a2053c1d18f510702028a1d1c35509160c5c2198e870a8212a4268828923ca204c3e6845722e60e8c80a4317862e10ca273c48b086615041aa83b7095213442738e8706ef053c1bb90168a9b15041a044e788660c5c245c35509ce40341aa848a89cf22f421940b7803e02da26fc01f0ab1112e4d6874687470fbc3a384df09ce112a0a7c14f240a0e7205ec61f0179092612483a28a8f151c30f83470df514fe1448686836b12b4740413f88d20e7409f81b48a6b007c743451989a20df2279c5e10e95133e74480a71d2510ce1aa84cf08664042267c4f3086710cc28c84cf01060d5430f801f0a6a40dc05bc3f5016e1f8229ac43306aa133c1db852d207607c407381eb0a6a11521bcc3f706f110ce28c84cf01060d5430f83b7003e1d0c8f282790a7e018c21988a08a7f1fe443a81f1087208cc1e34519899e0d5428c9011099e13cc28cc3550a32407c29bc61f052d146628c83550a5a14dc05388748a6f14dc04183b7204a007c0f8843911e638240318a411dd914de81080a7208114b600f80a48a330d5430f8519203e0d5430f85190bce0edc235869b121d14662eb812a87030bf41c0451386aa40421c0c381202d1416357920104f1133e1aa84cf2022133c279c3550c7d133e1aa801f095a160a25fc01b1dd9122e744847592a20c8a05bc0b7198d10ce38884570866111e21c84fe884b02947284403851209e423483dd816a2bb21a9c3530be5081e2ed82070e650eb601285a687530bf41c0c38105b109e63e687b7051609e48a040c38506030a1c0c5db113501f60a08095019601f21bbc1eb06810d5600e866e85d30ba48b4432789a212ac51143238f9a1edc2c043178a82129c25584a909a2204c5b6845708721d1a174c2df0cd90a5e2f0812a84eb1a6c76642678d36447a11ec4750751018e017806281bf05ec06f4077800a103403b422b803a220a0f7c26714bd06c61058139036207bc34d85db1fe907be2ed8fe08363082c0f78139047a1a6c0d885e31f5d06c6063813903de08ac105823d036209d213bc45f044f204c24e91fe83631a6c22f8feb044e0a2c20181b106ee1eda13ac13903de082c355823d9f2a08f42f18fa6847b3f741138786845704e4115869b0bc23f32115c20b027217847e24213803a099c547420b827604e42f183dd041604e42ed85e1037204ec06382bf052e03ea105c13b0be106e60f78323027704ec0f78139018e082c2f185db03723ee41aa8fa08373031c09c85db0bc6082c09d8025047a09d406380250bb608ac7fa81b905fa099c10942759f5a117c1d6423d8276009406381390bb6082c0f782b51fd1085e0128267087e233a105c13b03de04e42f185e10bb63e8c7e38fcb04ee3eca09dc1ef1f2e04e42de813a83eb117c29684ab02bd07be2ea813883bf08b418b88030915057e25284a709a214748c8414585d21f8a09cc0c703be051403d815f1f663e3c09c85b905ae3d1c7de84d508be1ed440980330849) (q (ReplayFast.packedGroup 6 0x8ae11580770523412c34c90488457120c018822b049b3e3c7a884031d0d041e1fa80770446496c126863107320e84164834905b60b7417e820901f21edc3d784d1240217dc41884a5020e1abc36b849308721944748422b87ea01dc241803104563a5c7cf84e91ec108ae018822b07ea11a4148872f0d32270a274c4691325133e1fa838c808b0114241c10100850a0623482910501102603b840908e7411434c9042881300bc2048e13202e17d4237c3f907191026017840900ee136a204c02f00ee0c7400c84090d32406218ec22907f21d0c66389791082197418e442f9ffe10bc239846e88ef0fe442e44738afe114a237c6db2001114e805843b8d324022217cffd085e401a21ac5a10ffe489c1478aec885f3a142348ffd0c0e3fec00f8cc688571124144826d02fe1d5c2f6920c885340242e7908a83b306540ec442180a6467c08e441989960d5481b44138cfe228a1f4c01f0bdd0d2e22b917085870a2c239416182c2404c80a8215202d005e00b803b08550a660ca808e84f7149c19d91f284af149c19d91b084a7149c19d91ce813b007c04e424f8b5a29820f7c011001d078e22b83f1173d075e00f856482db29844b487b68233007c51040ab847e476204ec43f2349024661987c0802f005c2f0809080df17342094061a15a1a6485540178156005a026c1350b8610a201fc33b1185005e1e4803f002e01342678e8709d2095c215809d094a3a1401a8ba31d1e12ac0c18dc0809b0134101803f014e0a9c00b85e109d210ac90f809d094a002401a852f0a7212ac127856308de1dac66b83f1086a1ce413d80610f222922026c017007e13a412b842b013a129474c80351d4212ac08d8dc2802f00fc037803f002e013408c816d014e02943088f9a82db046401f804d00ee005c05380a52095046601f85e109d210ac04e803507d20eb2026c017007e04643df804d1ff504660b6842a822f007c80d4017807e005c04ec5d7012313a490f84a50a5e11bc66b8572802f005c012804d007d01be2a1921e80d70cec27b404d8bc213a490f87430a5e1fe423782c28043150c0428350802f1efc026803f002e029c3c8806b084e10ac90f80350a8637cc1298fa0802f005c010842b006a37542f084e907d101ae82e81ef217d013645e803f809a01bc2ee803f00d63a2c7aa8119206a1efc7ff8091243e1474144842f013a082a048c7bf1ffe403c81684e90856129401a84ab09d6382a035c04d0bf2013403781190f7e01ac0488117013b13a490f84a503ae14cc23b85110139045e2ee80250e8613a43fc841881230ed40f59051214e13a41a584531c5101ae08c85dd007e0a64012811700d60a240f7842b006a391411281e280d73d9483784e9087610ac90f84a5006a12ac70d806b0bd20b7c77e82db05e6024208bc5dd022d0a6682890a50bfa07ba037c101009a01bc17d8299065340d434c9032853301bc17d804d0c26013414c842b006a391c3df825320e50a663df804d05323d94215803504a637b214cc06f05f61efc14c804d065210ac01a82530d323922194c04d00de1efc21085e109d210ac90f80350a7a386c194848303ad0ca625284ab07d241bc2f48efc8533013483b85e1087610ac90f8291006a392c14c82df05b20b6c194830501211086828842b006a094c714406f809a082c1aa90311d163d54807806f1ffe13a42158421006a0bf470580190e7d01be2f285fd00dd184e75f86991d79184614484268bfb007c00e900e8bf70d547aa45f986aa3a2a0c6c2dd02660632026c417015601342fc859e852712a414984a48bf300d421545f5a02e006470945f380363be22f8d01700463bca2dcc01d1ff514d600f8e19002a3be21d6c3ad1715102680d80171c690e2e00f80131c310a7e00f801b1cd1081600e8534837306e46e080251b8906e600b80191d0d05b6020803517423fea09dc527085d04763db87cd126d013620b804d0157194c1c5409183020aea03dc4bb0fc5013603d8355009a06e40528e92809b06e402680ab01220bec20b807b02da04ea055c3550ec63d72026c41700f6024417d813b03720d540d491e50e6e1ccc3db92270eee02ac274842108560bf401a811d1c260a2402682048157119405541b9812204662ee85b909d2487c20484a509820462048c09103721612115c6991d2906e604881b9028b3ad434c8eb28123024414f85c481230244080807b028a0a7c0f78f6e828b024403d81b909d21294255842b006a080c0b081ef1c5a42f411581451e1908ae27484a50bc20bcc26086d30d7a0bf414482051b7e1eba048c22b0122171680c86992035024627484170bc2487c28e809103a61d0c3fc82c2812302440eb45a9a18e1a6486445859d2a1a6474b441983a60b0a115c22b00f7105c03d838b883213a425285e107160ca2214c5450df10fae33f8584826b0bec537813487d312941c5c4c110710b0e25288ef07d106e6274921f094a147425591ff0e86115c3fc86c90ed504d62a2834706ca1bd203dc65300f502be1da8035005202bc007407b8f7e01ea037c04100de0b0c268898480f7179c0dc8429026a01ec7b18f6711663d3a03dc5e7037210a41f584170bce06e42eb842905f601ec1c585a911663a6444490588b53422448c8ea28717179c0dc84e907150fae80288af1ff50e2e2eb85b90952) (ReplayFast.packedGroup 6 0x29480440499eaa21b47a7807701ed01167a884d5008a403c34e91912286406c29188031f1e477c95e82fd227e21b47fd40459ea213544368ffb029e3a1c1878a2c805b00b48088045007a4004024902b08be09e41bb920107a20ef40524049a0020a2c7ca8077003e109c81f4045805a4044022803d200201247468645077d012622f804b0ffe1ecc8a18159227d0116016800f00620f248158a01004e00f40a88044805b00b420b800f007a01240d884e70a46202c40880eb062603a48e8878b05be0cdc17481751ff6069c2a485611dd21c940a084af01e50126007802d007a00c4024813f02ae117c01883c9037e020405a804b03b606242a487ff09a20c2c1818b4500d20fc41248606809300f402485030d3a3bdc0118276816b055c0df81db09221522016c02d007a3ffc14580e9066e17f48fe402d801e0edc1e4803d062603a408b8151004e019c516814a801f003c80b8e1307ee17d481d87430ff21a7c824400f801e00b405a845f049638346f380b7803e22b205ac45f20223d442cf88ac805b00b4007824b1161012e8af880f083e14741568337068e098414590010a42402a016c00f08be105c8088e07005a06c42738643101a45848a283d100962394190402d801e032401680499ff6404428180e920360cdc290826e805b06fc22f802d0b3e204a016c4d10efd003e016800f009202d48158e0b033a3d5205ac0b51c1a131c7ca83f709b63a342b9900100ee24bc81f40b5836e02dc00c8aa1037202d46f840b7816e0a9431b80b503df0fdc6e040b7816e37c20dbc57303de00641fb86370a7102de1fb86371e890126807901100923fec03b8646809340442b980b6801f00b4007900f1c1600641fb84db10ba1ccc74584d10eaa00dc0db80a51ffd003e00780490592012418a803d03df07bc702431587ee006401e8cc708d2029474240498c9a01dc190400f876e020c01b800f002201246f8803d1c0a479403b828b0f9a01c470b404980920edc0418037001e00441e483f7007a045c42e84d10626175435f41b7862a06dc2874049876e020c01b800f00223e3c8f287cd00920c8601e8ffa809301dc1ed901a805b216c0168048854b2a8415242c99c1a3a342638160854b379c737816187ee136a05bce071d0e10bc7a840498a8e0b242a38049016e05840cec01907ee18da0b0c54701ef1a747b040498a8e191a016c547005a012407b8161016e38320b0c0190e2103de23480f68093381c743803d1ff6012405240f782c23a32064ce071d0e11a41478532805b0edc431819d005a03dc01b81bf01920c8416282a5068649c20acc2fd118103de1db88630022115c40984d103b603dc0ac8359104116861448a048ae700e435d456790ea40ea2b1ce8507123a5a29ec45f083e20348a2826f240a44fa1e5c33706c504fe18980e90a060cdc1e5826f027e148474b430f802202920cec19d061d14e60528f4e886b053c74b43cb9d0a402c29088a4861f0c3c0df83cb1382274a05ac469086902a691780a8809311a4145822d0646200c05a83d1009202a2299c013019a1a1228cd1590f7911de00984768a23120c16441518baa1ee407580e90da20542282c0a51dd24014587826d0f9a0dd48054493851612fa239cf8d020e3b62217c469002622b2204c00902c50c9e25383270951045e08b901d08e63ff208bc42f022e216c816900f07ea0ee47ff85db08120bcc8198699206a205c18d922d05ee01a423384d10ba21a3409bc2fd06620a0c09b4409a05a403c1fa8eef00460e3208bc4090db6045a204c493022f045c2049002822f045c80086071ff60e3400f8ffa863b0d442b984c107c5045e18e8077022d13ae03b85c4822f17141fa81170b8913a600885a4885f0114217868889b711a466344bf961e1f348b9442f885e0114249c07709071a6c34e904c83df01dc05b41618d3a3a5a05bc69d1c2d01162178045016e05840f741838516060c44284ab0f6e1294900851883df0bec1944161808a10bc05b8543094e12ac0b09021204a0a2c0f7900d030638243b08281897e02920f7c543010a27240c284a71d12072494184fa82c3150c25484d100ee05840f79041029e3a3a0f7c585029e405c140837c82c3150c25484d1094e12ac0b09013208207bc70783f700324b6a0b0c5430952134425384ab02c2405c5118011145a17d20b0c0850a860d4430c84a7095601dc0f7828b02c2060c26d41619c0e0fe40b041ef810a0ee401781ef014902de80f902b207640dc80883f5010a0a2c0bf90390c3202da022c0452056407481681f7201d0116217804508e701dc201d02906e71a648134045885e011418ec077059340fc102c69920790116022842e8187115c06580c2820f2c3c13c4045808a041c80b904103ef0fd408bc01f0719041e0838f971d1e100c0808f58820f01dc083901b022e133a083c1f7040a041c080824c820f0fd408382c906e61e141c642c98a0a39ba102c113049a0fd410285051ce10a069008322840b24bc274820483ef07dc080824d05020fd4274820507190a0673782811bcd011602283b701060b24820901707ea0c72164c2c9081301dc23942c980ee0b2480d83f5076e0114041831d801e00441c642c9876e0114041800f002224bc2b3422b80260c72022c409008a08ac7078f9720823a3c01884031eb1))))) (q (q (q (ReplayFast.packedGroup 6 0xc4443682dd003e0cdc0d780b393da02ca0d7c01f06220b740498461001e178c8f289ed0f9a082c81b4093801e0f240d7809300ba08d2049c1af001e0b5c81a80c7067606a4436801f1c16189c092809309fd06be007886d035e170470683f710da383418882dd066e007c8fe82830aa6088c02b41afa05621b43ad8e0a81ef022436680f7001e06bc00783110d760b74020801f066e065e27b902481ef0b5c32380f7032e12641e48235003e1d0c401881d044d08d6188870105ba0b5c01e85e306921ae44e3839707320a74285855309ea193c2c986030ced089e00f91e50f9a0c4416e83370e020b6416b834304c20a0c2a9832d00d208e4447420b8472082a07bc2d7007a03da0cbc227032e06be3df900c832f0b5c18886bb10da0b6416e87010082382400f83372052065c7c8800123fa0d0c3a982830aa6088c1968069047206bc8104227807a1efc7a9420b866e0cfc1a1826100d20a0c11d41df9d761a6475c41b79d6a133c767405d86220b7416b827f080a077c0db8349053a271c89a805d0aa5022600e808883df118411340b3801e1d0c62491fd06ae20540248263050610f470780b31c21076e0ed84a683c31fe438740a3804e028a0efc171036d076e4dd856f06bd072e30e8619224506e61e082b907cd06de1db85df24b1067672983f72169063e72e83f7217d062629391ce82eb1124147841280af033402b40a3803a028a064c543019100ce019902482e7186c339871f0671058621f84fe82bf00cc81d41598d3639920a8c44909fd04ee30c84368163050c0588b5c82070cec28c40b587ea0fdc72240338206005c32b800f00660a047fe40338cae003c081801702a20bec7c883090ae63a241c3828f027640742408465007a3d4c48c81a9002202d4502803305520b141d382370c6904ee00b8eed030e12ac09d41558b322ec20a8c103002e195c0078402829f005c1b9411b832a473c546808e8207040c0ac900102c23bc2081c1030f0a0292081c657029e057c0aa811b02ea05440b98ffb0e4a040c74284650bd505d60a881731ff61c940818a210a3a148c0d88081068e063c1b586f482e700d435d4151806a1aec7ff411b82360eb4052411b82aa195c0af814f02a21efc7fd81031c0a046c0ba808b200505460aa865702be053c2f08189075a0ed40a88ffb0206381408d8bd1200605cc80241898f7e3ffa029c323233e014a0bace851ffe381480284650e35056632b815882ab195c0af814f0a8e01dc29b81551d0a40047c682a702060a3c06d84f31e9e20bc0d4831f140d055632b814f02be187c0aa4161a022008c052415f89063bc40ac8107200105663df814e82a300ec35d414f801e04fe365901e827700f4188886d1ea60b641cd8e08823f149c4d98575239d0416136902e82073ba42578ffa816b3bb400a8e08808b050c08f8c090fc500fe21f8c60801f0f24007803f008a0bec7cd87631eba02d474983870352040c818848108c210cc2f885f50882401c15385a0820701dc0b1900700121aea05ad017003e15fc8188565202d01ae1168307100608d2024c803102a1fe41e74045852200fe00783c9007e105c22f806b0902012402282fb04160e1c2118105051e02d415389891e9d02d6007803f00d601240228105082e0bec1058423016a040c00f89188207057c255845f003e10544688f5902063d6a082c4231d0a0ad443681b8816b3d447fd8e870e261c72022c06b009200fc0078045016a158c0ef843a808b01140fa828f02be12ac22f84171ea2406c09d820b10da1aec20283111c0e002416f82dd0fc60cdc77588a5085a04141c140459d0e21b400f80451b81040e2ec81ca816b402c05a8b670a7901ae01f845f001e15cc2118ffb003e1fc2022c3f7081500fe022803f0bfa01ac74581611c1602944368ffe80d702942b98ffe807f011400f8045001e0ee409f803f00ee187c2a0818707de12ac26880b71d0a137c49e8e8f0dda3a4201fc13f001e012401f810302ea0544234806b118e053c26884a9094a12840528f8c829f053c4368f8c80d705d40358f4482a339c4497886d1d09040e042854305f612a426881590b0900fe024813f008a003c01f861f0a820fbc26880b702a100fe0818175007e062423488c70e2237c20c4c7511b8100fe6f38f451cde11a401f8a0d0cd505d67cf8e97088a3d82081c0850a86129c25484ab09a2040c0acc39d066e152c16e4103820637020a8c1ef10b904fe0248045001e0ee41e480830afe04fc0a8806310da045c23980d10a09054600780450ae602943a88e04827f020c1dc83c902e205bc2a18021094e12a430c84ab09a204fc031836307f60cfc1a1886d022e224496d83f105a6183209fc5430952134425384ab0afe04fc34c92db07ee38520a5c3c707aa10e422b8430827f385c081c3f725b5032625480c9094d03ce041916e819313440f040b796e60e72022c00f201e012405b8011008a28b4743886d1ff609340a7854316c9011680780450b8902de8078f51016e3a1c2bf85c4816f11a44638f8f010a150c25484d107960e72025c4d10e1501263b1800e808b15fc064402d8772150c08184a6801f159c007802d202221b42969000805b00b400780450092117c05b86408093012426a869b10da012c00890330d3a28b405a8077201102d621a900a8097) (ReplayFast.packedGroup 6 0xdec01582f9182a0b64439833705fa087c02c82d306f610fc01582f905ee30541a282d9055601a44fb82fd066e21cc2e785bd05ca08fc0fc826314da08dc174869b164a21e414585231fe90ba617e8b2523420a2c1058457041e435a172c2e50d36218470042e59c9e0b5e13687bd080e1f12169c02b06f6048417c82d905fa21cc60a8337043e016417b8345055601a42e782e3047e07e4536823705a30b1434d81d122050b160e890f280b3298402c87b6843f17342e781dd042a10fc162869b223a20ac29191b0842b209c877412183b60dec2e685cf0056077410f80171002425417c82f7182a083446582f300d22794286812083b708540ed81d703b60dec10a81f7059f00ac0ee87eb04da112417c827e83b708540ed83c906f617342e7802b05f20bdc10688cb05b22794155850d00d20b3c02487631d5e48d42068072859f0dec2e785cd042a076c17b88cb00560be416c82ab00d208344f2850d182a04864fb82d905560bf419b82030ec620dc91a823f03f2098c536825f164a08ec3e68791233e048406241db89660dec2e685cf05f2074485481db063614ec1ec421585a2085410f837b059e17342e781dd221a447417c801f10ca21cc41542d1842a087c1bd85cd0b9e43d487f90fb05f20b641898f81059313541b3421586f6087c10a843f0b9e173434d87e1058b00ac88482f9182a09b420383370f8a097a15cc2b9057b0fd463042b9a21209b451a42158d36087c1bd85cd0b9e00ac10a82f9182a088c0fc8a6d03a208ec879421f86f6077417c8c1510e60cdc15b869b043e42ac8d88804856f0dec60a834505f20bdc2e685cf00560bcc27d81d100d2161c859829b04760cc416881f8855b17dc8cf829c855348b48634215a1e243bc15483f504290aa6877824921e5013e027811c854b12cc1bd85cf06bd0a8e14489a8853b007c21f8c6885230474900919f097908de1bd85cf05ee08dc13e40a988d202a2140c259076a186c23c922d09f2168a02cc22907fa016213fc01f080e0002137c5db08cd0936145845f106509261fa85db01f20bf491086b909a21b04199837c81f3082407c87af09a220c41a9423b8ece0cc211cc67b24aa11fc2c98838846f0b34198423580320de2113c61b17c60da4100420b851625b2102c4d10a11073e0a982b68393247c0e0c69d13c1014e34e8052835f019471e41a1879a10720cbc22507c105de0bb81ce82f3443434c910e82ef0cdc26b82dc82bf1a6c45c414f85fa176c11483f902ee2c0202bc01300ad04e600f85b88067003c01940f3876e03ca026c3b9009904de80081358ae6002a07fc5db0545023601288ce80d709b407f40538d364482020c0411d2a014c74680171d12003c1dc808d03d63a3c743806b1cce16bc07bc55d0ff101ae02080531d1a0ee403580171d12003c04681eb1d1e002c74280771d0e0fd42ed922d034a0c6c179925505ca134409b8466811b002c0208e8500d601dc2fc8e9500a63a3400b8e89001e0ee4748922d03b6147474385d1087a215420e8e67102a0bdc3a2881705e60e8c03483370d1e0af4130406b8082161202ec01707720172029c6cd0083010407b808d203e014c0af80a72056177477883b500164004035903f2432106426585cb0f36404442c903880d7010407b820480a7010404680f7203e002c800805300d5045e00f856c80a701dc8158419011640e417b8289202210f4029903b102e0bcc034861b03661a3c19b834b05dd03de07b800b0db503de34d8475203102ce8b9921107cd0236020800b00d602cc800807701ee191404640f7801e01dc8158179083102ce00586db001603dc230869b01660c1c401849d1075040634d904681ef01ac03b8688816708b480440a98cd60334054408da02240ac0469038812727240e440898982068202ec1eb022d010600b800b00ba003c81282a7051e053c814800f002e40940058ffd00ee4074232848109321d8c40b82fb008207044c48f9080bb005c049900d001601748118ffd016601dc80e843d077248b42ed8499020204d41d180411f220cdc0d480888167005c0499029002e0dcc049c00b00d6040402e83b9245a0e8c19b85db026a024c02480770bf604e419181db0f1a1de2049c05d077248b41d183370bb604d47a78f8d0352024c2a68ffe812701748028ffb077248b421e8089912a14740ed406b8016114c191806b12a2406a035c69912a2406202ec5db002e126402e8ffd204e1a6481484e3034a13b422b8041002e0a241dc813506460f747c8405d8772166c0f586150bb6005c02e84e3034a134426e845705ca0f5433987ff0506457c08b87410fca098202ec3b903d6166c3118017022e0124805869908510126230806a807b08b40f0400b81ee02240058e8d1d0e005c744886d0eb63702005c0f7011200f40059011002e4032020cf57002e3d4a005c00b003e0c4404480f7007a010416e8337002e065a005c03d001501063df901e801703dc04486bb0082407c35d804100ba4074436801f1c12002c45790230b361e8c453403d862200f407b8089001e024c7ab8f5110da0b7402e8aa11bce0cdc7aa83f708c201243ac874504c20a0c2a982230a51024e0448093001e0b5c2e24093862203dc044809308c206bc10582dd10da0cdc00f80b28417003c1e48234835f022407b809308c2)) (q (ReplayFast.packedGroup 6 0x479434c83231d6a0c4c01b408f80b2127c10191e50e760adc3db8773011e0b7c16d82d9066e0bf4624820904c6088c0d18111054a06543548400811f1a6415282991ee901ee25d865480871d8c0214045a196470419d84ab189a47ca021c0430b9e155c16f8059093e005c02280fb011e3d246fa8edd00f63f32047c73b014a1dcc00b810903b2023c7be4109802e0ee42cd8f1c811f06540ec808f1c7d03ee7d98f6d1c4e0a6478340458086173c2ab82df00b2127c02283b90e7602941c6877307ee13242cd8e6103b203ea022c5cf00b2127c35884630b51010e00b804300b2127c02284ad03bd011624f804523ca0e3419183f71b9e1a646e64045895a0512021c04300b2127c0228109002e0294875869921d101160218059040601141008109038a0b6c16c837f03cd080602c83b90b9a155c04381c585be127c052873b0eb60b3c07d87730bfe4702022c04300b20114084c0e703e214bc22a40878c3a2fea022c49f014a16a2021c0170406011402180870b49011602c8203008a0a8410082db05be005c0e2827f0956129c28e8155002e042419d82be82ab439c72090d302aa4382100c1e706fe0e541cc820105b216f415d42a1802e011402c86a1052613741dc85cd09f2155c31082df05ea0b4c15082dc85a71734359830d0d2a0b5a150c337021107167d990952136095c8504109802e09fc25584a70a3a0afc8f981091e41011602c86a105261394268849f04060a8417485bd0402079c0e282db05ea01a424f881308ae0b9402280a510ba3e1c7b883fd1bdd011616e82fd008a02941698512808b0b7417e8045014a144a174c2a109ca13441dc82030aae0bd415d83990692071416e86b50b9218844d682e585360bb406242bb84fa2eb40fe42a18d4213441dc85cd0baa13e42ab862105ea0a841a4806905ba09043478a1e85430ee427c86210baa0c3415082dd0d720cdc15d42d78ba6103c30741e786920e7c1a482f503cd0b4e052874303c23cda167c0a50eb63782022c2db05be0b7417e80a5008a1d0c0f08e5885931a6485042bb8b9a3124409845704c619dc30181fc856f3c5434c8f12854b38cc34c8e3484ff005c0e981db0fc6389c71b8e3b003e2f42100c293072e0c3426e820084eb272c254423786862022102c389223d080636986b883d3176c186846683b73c8434c8f1e83a73dfc34c8f7c837f434c34c90d0836f007c00d8f128333007c00d8f06830300a4123850101c1058e136844308e1057600f801b1e15055e014824701c2266c1b081c1091e0cbc0ae40bf805e020405f81bf0c6904f67658eaf0b5e3b4201bc037027904869168f88821f069c05840eb8542153a028c28b00a102b6002816280a309b40bf81e900a21b0a036cdfb096e37fa02cc0ad0242005c075847d024202b41bd80eb00b2305417c82d906fe0bf419b83b9005613ec0a2819900c61d84087834902ae0d6c41b81f9044601b410487b322be098414181b681d70164056837b0b9e0be4090801701d6007c27d81df03321d8415f810921ce22bc86941098d32434412b90e481d701640568c1505f20b641bf82fd06f617342e78337024200ac0c0834906ba0d6c08481f902ae088c036883704121edc3d985f722be13ec13080eb050606640dbc0c508ae08140e940eb81d61a6400f81b6830302b417c82d900560aac02c8c1506fe0dec2e685cf066e04843b0833f00d208fc0fc826309f6097c3e685f701d61a6476787211da503ae76887211d990166056837b182a0cdc00b81dd00b203ac7138519100103ae02c8121015a0dec60a82f905b20dfc101802b0b9a0aac0f3834905fa0cdc0ee84ef0576060425484d101d61a6471a83b1217d03ae40290bd1c661ef48a38a6080b30484056837b182a0be416c837f040600ac2e682ab03ce0d2417e801701d60aec0c0820103b6016426c421f8d3239020edc1db0d324382100c4a7095612a426880ed031f007c96d83f7031e1a6472d41e787420d6c393415b8c3a057a044c15b0b6202220e0c1fd06c2123c03a415f877248a20a3c43d08ba1fcc3fa9161101e08645b3841c82570ee427c40fd8b56163441c40ad824200ac17c82d905b60bf419b81470b1e122422685bd0b7e173c27780ad0d3a1a6c0af81e71dae04ac0e0843f04da09fa056c12100560be416c82db028e0bf419b844d09120dfc2c7885702f201642708199015a07241a483a101fa12ac1d541e782421a7434d815f00a643b41648f8a83b70774487837a80cf0be41db802b00ce472c0ab810f0401019e1db8067010a079a0e8c33b0a4e21e2090c12103a2150415241d18056048417c82d90a8e0bdc4f282ab046e00ac1bd85cf0b9a048417c84fb043e074460a833703b609d434d8ec308920b5a13aceb91da2029c22482a308263b5210fc1d106f6048460a833705f20b642a382f709f617342e7802b13ca0aac10f8237833203cc4ce82ba843f076c1fa821f1d861c846b487bc843f1a6c31e8ed083b709d476041d186f604842e785cd05f20adc34d84fb03a2161c11e90c68243087c25980170242076c1bd85cf00560be417b8c15041a232c16c89e5250a0cdc155878100d212ac16782d3047e07e453682370756433c00f891485a7005c71b8e3b07762e6c8d842cf86f6048410f82f905b20bf4015805903ae0b3a10fc12103b6) (q (ReplayFast.packedGroup 6 0x3b3203ec99b048e038416f80ac80db432c789833b161e47cc19185271d6628b48554045806e00a402c8045015201b404780ef0aca068c0848279240217dc2518f250afe0fbc03e8e6a82133cdc0848f26834701640a680a51e4d05361dc814c811f02a401483b900b2010c0778565011e0626204810c811f0ee402181f71e4901b601b804501520164047806d01e23c4478482790afe0fbc900807d1cd103c600b884f014a1dcc85480e70afe061c2aa84fd01bd01b6014805900da3c4413c829108be467c2e788451e1d01b6024806d00520ee407d80a50e6e0fc4758875d00e61f0486086a1102e0c64537408f806e0114054805901e2023c054806d00b23c2458780590646046c75540f180da016402480f1023639a20b4c06902a602aa078c04900da016439b875d0f8203fc2e7811b1d5d01b61dc80591336091c070804305be098c03680f08153007c054414d8c3e13e2054c01b00b202a478481498a82187c1f782750ad21bc2054c01b005202a402c81491e2209e4148845f233e173c422876e82930164024829f023700bc086c0ff0b9e232c5e980290d42043418d84e5068201a450e8531047e053207fc3b9245902a61dc80590b9a010c00d8f1104f20a449008f090afe0fbc14f807d89a22952022c03700520164022807d015203bc34c81f71e7503be0ee874310aa213c0fb88030872112421f87730f16076407382df09a20b6c2ab83d5066e16fc3f58457100e473a054c0590b9a266c12380e105be098c34c806d077202940eb8f41010e3caa03ec037008a016403e86991e2901f601483b9161e029403e8a2d015102b6131806c81530c8c0a2407d909e1e2c030807d04a6432203ec7370eba1f0434c81bb218901b60ca884f01f61cdc3b983f10eba01f4077404580b21a643b44037806e016424f8017008a01b46fa8fcd002e016476e8fb3077212ec05480431f8e0ea433440a9802e02947e5406d808a00dc02c849f015a01b405480bd9fd60c9c2a081d7018d02a61dc80431c020fdc7fa828b007e02a4063857f1d0101b601b8045015a016424f801700da0e9407f811b017a134410c87fb23021ab477281831dc5046e02c849f006e0114056806d01fe046c77182290491046e35687f322c2160c10c40ff802e0e946e88dfb07660c9c3fa851d0a82203c4d980c680db179c2e6806d07ee02f426882190ff646041e283c3095610fc0c380c6817b12a41f7851d013a031a036c0a500d902b602c849f1be60ee403880431f720fe411483b900861a8407c82fd04dd01c60528fbc808b00dc02c849f002e01c405e80ad008a3c7c55c91e5102a1fe43db80ff002e437c14e88d321a215fc75c40ff814a005c1dc804321d103d63ae87c0815b00dc03880bd00b2127c00b80f5015a049408d80171e360c6c26e80ff05fa05b2092c01700b20ee4021811b814a3c72056c01703ba12ec052873b0b3a1dcc08d893d0756076445380ad2199046e39d87730976005c1dc85cd00860eac0ec90cf015b0b7c05640f5817a016400b8dd70976005c58783ab064638dc2bf8dc6817b016424f80170772389c7838b0f014a1edc84e804321320ea45304071806e016424f80bd00e21d4407a41119e723ca4084c541064d03ee39d885d0ee6134407340f587721d0c07a804303c2396a07ac0a51cc1038e05290c6817b00dc02c849f00e21d441dc8059017a038c6ee8043014a3782071c3270a82075c6ec40bd8e8612ec052873b071a07843b980bd127a47041d58e5705be02d42e780ac817b0ee42e6804323820eac16f8e47015b02b42ab4071806e016424f8071017a038c078c0a51e21038e02c83b90086081c78640bd806e01c402c849f0e86029439d88030ee602f407384d107a611dc07190ba81cf065425284a90956147407a8a8d23e5038e5e983b907f206ec85c848b0a3102f605283b90b9a010c05e85d514dd02f639b875d21821f0405e90a880e3016424f8dd5014a38c40388e29011f15041f7827509a205ec22540718e6e1d743f887c108ae069471740438b9a05a201bc017006e0afc01b8059093e010c00b90ed002e01640228f1f0676077439d91fd18921dcc1438289032a47cc13581250a3a147c25484a709a212ac4ed80f101ea06f40a482eb0f39011600b8e3e8087016424f8043014a005c1dc80590d32390479090eb097624f42ce90e703d64382021c017059100de02c849f006e010c02287511c01011602c849f0ea21a647014043806e3efc01b86991f8100de0218059093e00dc022807100b21d446f14071808a016424f8743014a479439b88030f9a1e2404780710ea23992038c003000a0cec038821909a212a4071851d23d9023e39b87890e661d548f287cd0e861fe440180a50772023c7c58e6522521cc41e086fd0b36449a047c005067601c410c84d1117612a2038c33b031247cc3de8e490a3a072c1a8404580b2127c02c80450ea21322022c3b90e8602941c681e107ee1a6425d8e631cba033c49e85cd03d6021c880403780b200dc7898043000a00dc0478059093e1cec3b991e50f9a077471990cb008a065419d810300e20dd44af82df024a201414182631d66069c1b681fa811f016424f80a523ca1cdc3c483231e2638cc8658f73218e3acc08d833b0312147407390aa806f016415b808f00b2127c0e6873b0ee6) (ReplayFast.packedGroup 6 0x2f40478f170976038a047c01701cd021e00b847c80c300dc0c28059002e012423e81bf00c2129c28e811901e212ec047406180b2005c024806108fa06fc01b84ab0232147403ec0a9046e1a84034823f07f616dc0148211012601f400485cd02ad01f610880170952024c28380090721018601b818500b2012400b803700fa03c4253851d08fa021c04784bb00c1021e00b80f10d3202ea03ec037030a03bc00b8049095600dc02c80f100c3018416f808680c31734054801705b6155c1a186a100c201f4034868f015a12e2078c017213e075c86840ef8956012402c801701c6005c0eb847c81cf1a640678f2081c7425478b8e371eee0ffc86640bb82aa4282043c1db03a61f8c10f407181020632024c08700e2012205ac543004218740428017005a09d40bd8485086101c601b8543030a02140548059094e16dc049818b06c60d0c25584a90a0e1344010861d0c3205c40b78017036e09d40bd843108ae02ec1ea8a010ff61ffc01491d1109a103c0388327031e00a401b81850d42016403e8609149a1acc33e82d901ce0b7c7308f3f137a3e22038c1b701c5018609580bd0c410126043806100e200dc05482370d4201a41dc8059036e01242e781530b3602ac05a90fb2206060c72440b5899e08148904049806e02d40148211009243ec87f842b1d79012602488af1da102d605a90fb08de392205ac4cf223a051c72d4061806e02a411b86a100d2021c1dc805900c2173c0a9859b0156127c071406180b2430c86581b700c209b48f28c49108e1b7c43d4087806e016404380b50042150c0b780850c321874254827506c613440bd83370862115c1ea87ff1006457c8ef86a108ce1a6417e913f01dd02d607880b50b9e021c01b80a900b21a8411b806902a602ac24f80fd0d32159487e91050306392a07ec6990b521da405240f1816a173c35840b581e2016401b81850d42287404386990ed202d401482110aca43f4880842b1d7d02d634c876908a2005c20880b52202033c79e40b58892159405a8e4b1e563e0c0a1895a81e3016401b81850d4228742288087002e03c401484110d32018415290bf218a3c547ba83f90286110c4ad40f1830a1a6403090bf1e2a3dd4024814513d208443aa87310549021e01b80a9002e0ee402c85cd00e200842a1816f010a021c30c84a9094e09d41b182af09a2141c2db817b066e0d0c0c5843108ae121405d83d5005a4a6c0ab87ff081e457c42686a100fa183433e80e70d3203be3de912481cf0a2c3304071806e01c405ec5cd0152005c35082370baa073c034802900fa1a4430580ad815a2932038c5cd006e02a400b80590d4208dc09580690c42090434780710972293401480ad8d9e103a054c2f5117d01f60f68241117e01a2038c5cd0aae0bc417a8017046e01a4120868f03fa12e4526927b0d9e123433b83af0422103a036c0fd1391011606e813103aa11ec19582e500d100f6221826d1666146439b88150eba05aa01bc0370052005c1dc8059008a00f403680c7145a01c42a08409030e09d427e817b0b6a1214021810c80e3005c15f406d802e3ecc7e680591dba12ec0cc8499087e04641e385bb0a3a15f43fa84a9094e09d48af85070aa215a40bd82bf0daa1bd429583371052209412f87bd23f6098440c887704c609ac145846d01c21c24243840d173100f6022803700520ee402c803d1f7e06dc03680bd0b9a010c7fa814d0522031a036c037008a00f402c81b7005201b40638a2d036901b601b8045007a3efc02c8417009210fc1498e8109a200bc1708ff500da1f847f5406d877217340f5876302ad00f60228037002e0ee402c806d003e00f40eb80c70afe15040c383ef064e09d427e84d102f616d422b848507aa010c401822d1cf500f601b804500da075c0638029145a007c03886991d0600f47f64071803e0ee42e680870d3202947fb406d8772016476d801b0f2e01c4021806d0312031a036c3b90f2e016476d801b00e2010c024811b1ce5011601b8029002e0164022819900da427c78f807d21da15940a490d080fb0cec08f90d1145a23ec75c406d80b2005c0228199006e01b403e80a9024a075c78b857f0a8210240c3827509fa05ec2da810d090902a602c8017033201b425d8029002e213c052893d0ee61e2c0ec82df05b6155c19b85cf239e0d9409190e280fb011402c801700fa023e34c8f2080fb00dc022806d00b2005c0cc80290976005c427893d0ee6076416f85570b9e1a64873406d80b2005c0cc83b903ba3c1c34c90a100da42542bf854107de3aa413a82890ad205ec07884bf0e8e20040f2909a80db005c02c81990d32428478381dd002e0ee40528737213a1d743e088012459011601b8059008a06dc036808f00fa02a4088814d1e5102a602c843f01521f8479c40a980520ee402c85cd00860a4479f407d80b206dc07d87430e760fd4401877300fa039c26883d508ae159405490fa811f00dc022806d00b206dc7898743109e038c401877301ce13441ea8457011e42ac054c5410e8e05ec13a408f80b206dc78987370eba01b40ee87c1100a03fa036c059036e00a4036808f1e8602a47948a2d0c2239b2054c059036e00a4036808f1e86105c21f8293125a0744268880d04c64584070837d1e71023e0148743161e07843e6856500fa448487d895f145a)))) (q (q (ReplayFast.packedGroup 6 0xa2c0408f311f0a043c0c8400d8baa1734021861b001a001c01a8be3010e2f4c1a282d500d2488435c82410d1e142c306928f0ce102ae0348029047e07e40b2823a801300dc02c8009015602fc3f7865900460346052845a817f02ac00480bf00b20434067c69b036d02fe0558009020e1f5454e8316817b01644a040ab801200dc02c80ab017702ec79140ab801200dc02c80f502ba02943a180aa816b043400f83de81571fe48889117175242ca038cf3105863c2a004c04917a606cc1a280ff05b20c140348009047e00a40fc82c104750026024800917a603fc16c82fd006e016403880ab05c601640ee8659002a44ec1148214815702ac05a869b07be05b479c40b5802a44ec34d8229223a2a7485e40ab8c921a6c72f8a9d1c6501c60248bd301fe0b6417e81b3066e00dc02c849500a2014c14080710a3243c2038c0bd212e42bc1fc822901f101460688e2a80270d140d94009802600240248035245a00dc16840138012004c0148556802701240048035245a014402c807101ee004c08c4071809200244398051006a48b408880f080a301240048035245a00dc1628009009200dc01a922d00b203d4024887300a200d491680ee80a3012401a922d0aae00dc00882d9019e0bf40284035800e155a004c009021203f4038802905e20bd40248059022a01a411f80ab04c6123c01a80bf0cb21a6c05a9102806b00d406d8634817f016405f869b1dce3cfc78f8523049902fe34d80bf21d2437c0b190e4817f1a6c00d82771fea0cd4891400980e20bc417a804900b20d1c95e80290a060c34034823f015649ec24780bf0c6a00240c88133025e0c942d585c3107103fe17880fe822b0d1418684670b862f8a07ec0fd021200dc03881150052016479180b521e5045601b805901de03d67978f2d02c63cc2077c07b006e00a40778b0f023a1cdc07a91108177006c05d40fd821201c402492bd05fa0bc417a8037098a00a402c823f0156098c93d848f017e039a03dc03700b20572038c07b00e203f408a80130212046602c810c822b00548f287b70092045436e81110d36440c44290fa822b0bc417a804901fe044434d910321f608ac8684111802a47943db873722be1a6c088826d10ca47247fa4111a23a221489140fd806e0b8c03d80fd02130bc417a804901ff06cc16a826e80e3016401b804900f601c417182f5257a0bf407f81090cb103fe1a381b280e301ec07f807100b2012495e82fd0212004c086c0a51281042600a913b014a08a413340ff80f601c407ec05901e203de6ef8ddd02c63782078c01b0af5038e02c8ee1038e3f8203dc04900f61b7401b805901c643c4791849321e5038e01b804900f61b74067805901c610fc3d18775221903be7ee8fdf02c63f82073c20b16490146071843f049e4424028910a81c742bc85881632165033e7278e431c9a058c72840bd817a435478c885921b102f605e910d2212216479640bd84520f9412491111e62216488b407b806e0bd416f804900b2125405e80cf01a2038c06390f521e201ec79140e382c2435401e8fc481a3394c7278e4310b2376a067c347092a06cc02780bb087e0ae486a80511c7102f602c8037092a02f48588e2b214600f47db40bd80e2016401b8495017642bc84b8e2b07ca42ca05dc0a521e501c6024834705ea06ca029d1e52276014c11483231d81014e1918dc8809f43cc79880cf222d012602c80710ed201240298029009e28b439991450e6e457c2c08114816b006c2314065876e19e2029c04900b201c44a2804900b2127c0388053014a02d2029c04900e200dc03285cd02b21224483805280cb019402740b58d3644a2038c69d009301c4027801f016a013c0388049003e00a401b8a2d01750126038804f006e01640248f3521b6446c72a80f70d59012601b801f03ba012404180bba3ca0c8c42b4049876e18cc27086990176444c3cf86190092034411a828b043a05e205dc26d078206e43fa86df16f102d60538037014a1802027c037009e072402c8071129e12bc1d540618baa07ca027c04f006e02d487a803700b23ccc03080af1ca6175c85a815d155215b4191803b1d8d018601b90b5087e077405d879f222602f401480372236016479983b50092108476380d500c102f688690b511f2394a05dc037221a446c1da842b04ae3b1c7f180d500521e8c72940b5806e072402c803700e2033c49540ad85e2090a049cb130d5901f658985ae80e300dc244404f806e072402c8037009e01f479a404f80b200dc30280710b9a00dc02c8093005203840438699216a436421f8061009e445c056823702a502b62e985cd0052091c1b080e12226060493d848f0d1e02fc306885707e20e12049c059006e057434c90b521b206742c840878b9a0bc412281fe80e3016401b892b00e201f685b80cf223501c601b805902ba1a6485a90d90b2a4432030c27b1fc501262cd8600806f016401b80a900920d1c665854517f20d8c2db8070809300dc02c804900c200842a18171010a186430e84a7055e02d403e84a7095612a42688017033211f400b808703b6005c05289db035d021e7bc8deb00a23dea030c04900c200dc04385cf015200a42ab82f1046e023e2e78168810f00dc0c28059010e005c0cc83b9011e434471f87a3014a437c0f590e8811f016401b8087002e) (q (ReplayFast.packedGroup 6 0x3ff204ec43d20f50246829906107ea41e2047c03d0a2d021e04380270079006e00d83f701f5022e01188ae807b00f475386991d4900f601e8087801601f61808311080a0b7410d809e80f719fc1368449003e223203bc0170a82061c1f789c900ba15544dd80de807b00f474c8017007a3a6c1dc81d71d3a061c1f784ab09a203b4750893d0c5a3a8a038c5cf06f5018e1fb886e806700cc8304047808e26ea030c01f20b9017625384a909fa011a02dc3b908d5011622f8a388077018c71240338d3641a2013c355004e00cc0028077002e1442019c027008a00cc00280410076005c42d85e1022d01160028027002e011481d828b002e00148158005002e40442888005002e10fc020803b07921064045849b00b6078c57f4045804e001400b80452055016e00290390082026c00f843f07d202745ab87f50afa457c41a851502fe09cc05c84cb207d0116002804108f20fb400b8511042e1062013c045004e01661aa8005027d009e0138675008a009c002840300ee075c80e4045804e19d402240538bee480404285430952129c26884ab029501263e687ab116d01160228027000a003c03b8511008207c421c801f16de0f8a022c0270cea011400280270092216c01380450092001400780410a22205c02982f705e6169a029c049000a08cc1d54049800a003c10181d700b901160138045000a012408090388093001442d80050a22003c21e804905ee004c002851105ee003c30d80410bb60bcc034829b066219ec34784570832488c34d83f5208501261198bd100461c8c34d8ef0808b0014013804503ae40ba022c005001e011430d8049138a0cdc00f8005020a3122024c01f115d011600281d70651009e013803d800a0d54020402786aa009c002901100671a6c0029018804f009c019803d010600bc274866e8067009c019803d000a01dc02280830c3a0c7201ec00509d500ce013800500ee00f401980458b521e1c11282a4807b001403b8417007a0394152403d800a080c02e8052804f001402c8355201a403c17d81b1007a003c30d82fb0092009c17982f7096602240224049801e3bac3c280910fe2405422b81a4807b001417d81b106aa0ee4007922d201e0014703859f009200f436c405986aa00142e24053800a167c15280530d32406c0cb90c480a7001480c90c30d2608940bb40518cfe18aa027c01b1871012611487432276200c420814e8087185c5a8403784da110c000873706ae210c8af880f0c5e06848b940078c3604aa002c005000e00340244007800a012401b86170b9e13e4003801517a6205c0e74037806e016424f80430d360434052857b00a6431a01bc043006e016424f80a5009e3cc2021c0050092173c2cd85db000e2f4c40b8015039e054c13781fd0d4605ca00ac2f105560b62006c5cf015a2f4c40b808e800b003401b8059000a005402d80430219005601b8059017a3cc2002c10700a2001400a8029001a0184516869b095a3b52030c0230fa9014602c8037063e00141db80490c3e13e4006805100b7057405240518c3e151c101910b222e42cc7f084bb00a2036c14b81c31f0a082c15387df1d890146011807d21ad0056006803700b2014405a805b001a014400a80a480b700141db80490c3e13e400680510abe1f5434d8053920e447a00ac023002a1a5a028c005076e012430f84f9006e01640288f2f1e5a01c46ed4051800a0edc024861f09f200dc02c8495014a013e8859117216623c4728400d8092003400280a70c3e08f44e28bd3102e0cdc07f82d9060a02ac027805900a213ec445405180b2127c00091fd18924604144826d027a3ada027c049001a00145e980ff0c3e271440b82d9060a02ac11e803700b2127c16c82fd00a500262e6802f02ad00160288009000a0384131804f0ae20164024800d01c2098c2e6873722be09740ab802f00c10146027804380b2033a002c049001200340278005015200140048049001a013c2e6803700b20b8c021846308b5010e00f80151e11001603d80090baa0124006804f0b9a00dc02c805b002200140018007035a2f4c18f8451033e01442568743014a20542bd80b108ae010c12a80c1089d010e4a080870a46010a043cf4d1f7a165c7e5405b80f6013c02c8009010e1754024800d0b9a2f4c2ab881700d2090416581fd04c6016c1668a4d0c161b3c24f80a50e6e31248af880f066e097416e80610162115c107840e8163190c20d8fef08923ef2054c01101a101ee0248009009e003402485030b9a01ec00880a500b201240548347000a06440d38011257a0bf42bd8119000e1a6c058812080f7012495e83050152205c03482410baa17340fe8263059a293430586cf00924af417e83250b8e2c9403080d5081d018634d82a280871a6c4d982a8801b17340218007006a0034043806101c1013e0278049001200a44cd80e10b9a02b4030803704c601ec2b880e104c6173402c8157005e082c5ee40618b9a089c1a2877b0ab204a2028c31301d2018496386eb0dde142c278857901b9013e01b805100220124004800d00b2029402790b280a30124004800d017e0124006803700b202ec024800d0b9a00dc02c805101c61254052803d2221014601b805900a102fe04385cd009200dc02c80a9257a0d1c28182fd061a01a412081fd04c612542128b2501ce) (ReplayFast.packedGroup 6 0x12e1c08039000a019c82c8017209e173c36a9055001a0e2c036804b011501b60028017209e38644dc837b0a69019e01c86170b9e057a01cc13506aa015c0138355026a005c1dc8039013d0196001869900c1012e20b80610002023c02583ee80c302942bf800080bf005c013904e80b7009c057905680af009c7fd4047802e12640238213209d015626887b080a71434246404389862da42b58370807b01b406e84c10a1a13742bb851a80771a640004031807e0002008c44920c9001e0219083000e4222000d05d014602f482e803d201601848058001011e03cc008802900561d0c71280531e090006000805f1e0900060188449211a173c00f802b00b638941fb87330e8600043aa87f9236e00ec1e28f6b095603cc04780cd00ae0154111814103fa042c13181930129016e01d80671ed500c600f805b07861e541f883f7210e389401e900b01c2091c0148263000246dc04b80cb00f200c4030cf6b007700b401d405b930e1fe201ec05b000500ee840803b0a8605bc2538065095624f4846403b9f62420400b906b022601843a187f9077207dc061908702b617548488065088a423401e83c10106389401d80088187005c83585cd099e421a060c5cd0301004e1ca8012817f0e5c0f4405f803e47943a187cd10061fe4337900b00be0fc41fb83f51c4a421c07080bf04c62d3484840bf848e17342e982650c1a1a3c0c0405f803e017c1e287a1210102f68358017017700b484040b9851e117c1eb8aff077a221a051c0a50172000a02dc01f0146423405c80a50c321a6c3a1908103c2421c2e5805a81731a6c0eb90808147112413887ad1e0a05440518e24816b0e9c1cf827d0b6502c60028355001d022609c8003002217cc1bd82ff0b7a01b41c5869920ba12cc106808901b902be13481dd02722a4a056c69920d502ae25d904e808f04dc00b8ffc807307ac2ed831b00da02c42a08047030d002e01c800a81530ed4523409b800a00b2045c45f0149021601380a480a71fe43568002807f1a6400140358442002a016c69b0007008483f80a9005a416c010907f0006423c2ed803f2012186c5e9803520d20ed436e806f140610a421e816704b614fc0d98f69011e3ebc19b81a90a46225201ac03f2012416c010907f17a6000c847861b005a176c40b80530b920dec0d680351e060bc4011806903de023c14d86730d1a1a3c3b3838e80a700b4010907f20b600fc8048003211e10a42e685cf210a22d429f8f690b163eba016d05b007e4024001908f014a029c834802d085217343259084805b00b48498003211e02941db922c805b02ac010d05b0042008c781803f201200b41bd4021805a000c8478053210a12dc84980211f5e005c834905b007e40243a186270ff2098c0708e2307ee1ac40af908b154e2552029c01720d2133c82d402d802e41a482d803f201217340fb90848043416c01f8021005a388c00c8053115e10a2029c01720d2416c010802d1c460fdc00c8003211e1d0c3fc8aa70d62422a010c003014a2554010402d807e40240148211011e005c834905b00a618e484285cd011600b2029c03f0006423c84584290d6100fe33a905a806f0ad4052400380060d54804401d803a012410980530149000e0428e23007e41a40148037014a416c516808f0006187c1db84f9210a007c3f34085807e41a40018037014a416c00c83f7010a023c041809b20fe18dc02f8f6909de3c0a04dc4470461021601f906920b60fdc00c84da807f000c01b80a50c3e0edc82d81dd0a6e023c27984f9085205d48424037a0b6021404d803f1c4600640568045015e422c3d18036815f416c01f8e23015a011405c9068815b10fc82d403fa0b610fc056906908be0214017802920b6106c40591b7057a421412380e104c6007c04b80cb00f20fc401f40ad8052021482d83b5002e41fc05c80d521163ebc21e8871015a202c13682f9080d021682d808f051e11940428e23016a41a4057908501720fac84540b984b2000a05ac0851c46023c232905b003e10fc89883930e5a4212042d05b010a092c8344085811e416c00c8003002e41fc4c18faf04b20d1c8458c15153a3c0a016c37b1e05000e054907f016a023c82d80b9014a000c0168a2d1c4500b600b906920b600641fb8017071a41a2001d093015241fc82d80b9014a021405a808f0106005c8348011000600a40158e231e060fdc05d8faf005a3da41588cc7018647f205dc10323e6331c845851d08ae04ea05cc0a920fe005c83480b90052092c71140b9815241fc00b9069016a023c84980b91e06092c71187611f5e149c2c440b9802e41a41258e2304223ebc19d811e816b0a3c84980a920fe02d4052905b0d8a021619d8faf010a150c1e540b5a0b6005c0fa90688163075c05240ad9e06416c011907f0962242a055c69d20fd02a634e9092814b024c1aa8ffe812741d434d804d20d9009602680251ffd013600b905f009a41bc0fb9050809b41d42e6801720be0dec77e90510126029425d899b20e20b7c34c865520ee013406340a5802e417c00f80a8804b005c82f9075004a0a148384025a0ea029483a802501530ee434c90770c5a02a202fc4af00bd024e049822f1c35024e83a8fff1c36006405580931df902ae70d801906f61734054c4cf20dd029634d906c813b0274836409f801e))) (q (ReplayFast.packedGroup 5 0x203c19b8081160e0d8a008c0070bb6005c17c802b05fe010c208803c801f002c1c588ae80130d0401d4007800e00dc16e82d90012176401a40098ec6013400880b1014a001c01c8045001e17341bd80e10012098c04380490172012a007c04d002202c4052800f0426012a022c04d002202c40528045009501360138049006200dc16e8337002215fc1f7808709a20e7201bc027001600fc01b84170016004400080610c3e15041f780870092134405b4037804e002c052804b0016029400880370426003a01bc00b006e001400380930b9a0dec01c8049009610fc022824701c200a41318393011e00bc00481c1025a014a025c01100960122022c049002200e421f80450036387a024c0110072422400d9058806f001c2e68005001617543a580308023002c0084035806a0bc410d40258cba2232008c0270006009c00b803920ca001c0088ffd05fe3bec055893d00bd004601c8017004e4194136805f04260044042808d0956061c05640078016009c0038039002e017c831906720ca19fc008817504da01ec31780870956211c42484a7055a1d14042806106ea150c7d14007801601240138007006e009434c80610097117c04487f08093009c0038025011e0a3c234804920aa0224937874310a5012601c9056806f009c0014025800e002c0139058803b002c00140078016009c00d800700720094841801d07ea00e400d9089003e102c064804c803b006c0138007004a007400740258072009c7d5401b800e007c224801b04da00dc34c8025078e22343fa86830d021d748af8ba7013245cc3de8b4d069a1974146833d0356196c3ee4037804e09b400d8449000e007c34c8025078e22343fa875d22be2e9c04c91730f7a0acc1a6836f067a1f6c3e88bc7052a125c5a680a12266034a012c26d0892007c35284b5097602cc1f3884710921d7c3a280990f7a0d341b792690335006e2248007003e09b449e801b01321d7c42383e70ab61f348b987bd06de0d3c035807f0e0d006e00f801b124e0f9a00dc01b0c7a094443f8bc71836112427f801f07e60fd40128c33174d00968f3826d22e60acc06b91e5169a211c353862e8037007c36f84cc800f002c003801b004e000400f893d115e12ac0c38024800f006c0138001003e00e44a884cf0092420c80285cd0baa001c3a580368037002c19d802700361ef43e2884307ce1bfc001401b8676009c00f8039099e189c292908304c6401407082ff1c3e006c78040398072009c018800b8d7601f40054039877200e432f80390c2e01c4025800500ce017428e858880bb017437840678daa02940308076809700e402583b90cbd) (q (ReplayFast.packedGroup 4 0x2a427c82e701222742007c007000a00fa003c001004e001c09b4009800201640008009026a00ca004c009000a0072004c0050d3600040059060800f04d40164001804e002c00380a5000200e4004821320ad00260058007014a000445980010016004a003c00b000e00540014001801e0104002800b0002002403380308003002c0078041000a000c34c80010022002c0078005011e1184003861b007204ac1a08055063500460078041000a002c0038003001200e400b9065209e3bec01184bb068214744844009801e010400385db000a002c001800f002e30541bd922505fe0cdc2df801b014a00240088001047211641634011800a0042004c0050016001c00180390a3a002200dc0070016005601c854d0075004600586990041003e013800b0072003c00883552009004e01c805a802300e4005800f0022016c02b4011801e002c00d804700c9003e0078029005e00e400885cd0182091c05a80d902fa1d8c31a4011800e003c0148011002a0be417a80eb002602fc0344013805200bc06c823f00e601d431a8053141e049c06240118016001c0078029000600e400b899b002200540098bd300d201cc269840c8023002c01d400f801601940058039001e075c82b400f801e002c1368e1908860e2c3b180111df2013c39b85191f42) (ReplayFast.packedGroup 3 0x1aa800b0006001c00080051059000e003800f0136000400280bb0022000c12c8071001a002477f84b100c63872001c001000a029404e8001000a41ec001801f0026460442191630d4a21ea009c001000a41ec136801f17a61f1440591730f7a106c19b8c15036612c4012907c8023000400280bb0c3e0edc0088029145a023c00f800d09f241ec83c844902ea41f4053809116bd004600080051c3a006405d861f002241ec136844902a20024053806f20fa41e41fe80508023000400280bb0a8e3e9c5e9861f076e173c0388a6f1dfe067c258831f032a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39933 : (runProg 6 (evenMask 217) (s39933,get4 s39933 0) p39933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h85 h89 h98 h104 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39933 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3649,Z7494,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z934 u81 81),Z5220,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1843,Z5883,Z1843,Z1843⟩,⟨Z2671,(R Z6790 u122 122),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z231 65),Z3878,Z7617,(R u65 Z231 65)⟩,⟨(R Z1147 u70 70),Z5380,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2026 u104 104),Z6172,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2843,(R Z7079 u122 122),Z2843,Z2843⟩⟩,⟨⟨Z501,Z4816,Z7811,Z501⟩,⟨(R u89 Z1388 89),Z5543,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2259 48),(R Z6362 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3165,Z7222,Z3165,Z3165⟩⟩,⟨⟨Z654,Z5068,Z654,Z654⟩,⟨(R u96 Z1600 96),(R Z5731 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),Z6606,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,(R Z7374 u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7533,(R u1 Z43 1)⟩,⟨(R Z988 u81 81),Z5266,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨(R Z2731 u85 85),Z6814,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z310,(R Z4512 u127 127),(R Z7740 u98 98),Z310⟩,⟨Z1194,(R Z5417 u127 127),Z1194,Z1194⟩,⟨Z2110,(R Z6224 u122 122),Z2110,Z2110⟩,⟨(R u57 Z2949 57),Z7101,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4868,(R Z7841 u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5574,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,(R Z6410 u98 98),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7264,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z719 u70 70),Z5104,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1649 96),(R Z5767 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),Z6652,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3465,(R Z7413 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7553,(R u65 Z130 65)⟩,⟨Z1028,(R Z5306 u127 127),Z1028,Z1028⟩,⟨(R u6 Z1933 6),(R Z6020 u122 122),(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨Z2774,Z6855,Z2774,Z2774⟩⟩,⟨⟨Z348,Z4751,(R Z7759 u98 98),Z348⟩,⟨(R u96 Z1229 96),(R Z5463 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2166,Z6278,Z2166,Z2166⟩,⟨Z3052,Z7152,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u89 Z1499 89),Z5621,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨Z3326,Z7289,Z3326,Z3326⟩⟩,⟨⟨Z771,Z5141,Z771,Z771⟩,⟨(R Z1734 u33 33),(R Z5801 u127 127),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2509 113),Z6734,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3514,(R Z7452 u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z7598,Z175⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z5339 u127 127),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1990,Z6136,Z1990,Z1990⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6878 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z459,Z4775,Z7786,Z459⟩,⟨Z1321,Z5503,Z1321,Z1321⟩,⟨(R u123 Z2223 123),Z6321,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3115,Z7195,Z3115,Z3115⟩⟩,⟨⟨Z616,Z5022,Z616,Z616⟩,⟨(R u96 Z1556 96),(R Z5697 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z6568 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,Z7319,Z3384,Z3384⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5168,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1801,Z5848,Z1801,Z1801⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6760,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3613,Z7470,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,(R Z7498 u122 122),(R u65 Z24 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5229,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z5930,Z1854,Z1854⟩,⟨Z2675,Z6797,Z2675,Z2675⟩⟩,⟨⟨(R u6 Z258 6),Z3883,Z7623,(R u6 Z258 6)⟩,⟨(R u21 Z1160 21),(R Z5389 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2038 48),Z6184,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2866,Z7086,Z2866,Z2866⟩⟩,⟨⟨(R Z506 u73 73),Z4821,Z7818,(R Z506 u73 73)⟩,⟨(R u89 Z1397 89),(R Z5550 u127 127),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2273 112),Z6370,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,(R Z7249 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R Z665 u73 73),(R Z5072 u127 127),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1606 96),Z5745,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6614,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,(R Z7392 u122 122),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,Z7538,(R u65 Z64 65)⟩,⟨Z999,Z5272,Z999,Z999⟩,⟨Z1906,Z5994,Z1906,Z1906⟩,⟨Z2750,(R Z6840 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z4588 u127 127),(R Z7744 u98 98),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1198 u85 85),Z5426,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6238,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u57 Z2956 57),(R Z7128 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z546,Z4876,(R Z7850 u122 122),Z546⟩,⟨(R u96 Z1445 96),Z5579,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2317,Z6418,Z2317,Z2317⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7269 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z735,Z5110,Z735,Z735⟩,⟨(R u96 Z1653 96),Z5777,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R Z6664 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3493,Z7417,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z154,Z3817,(R Z7561 u122 122),Z154⟩,⟨Z1034,Z5313,Z1034,Z1034⟩,⟨(R u6 Z1943 6),Z6104,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2780,(R Z6860 u122 122),Z2780,Z2780⟩⟩,⟨⟨Z352,Z4758,(R Z7765 u98 98),Z352⟩,⟨(R u96 Z1238 96),Z5476,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u122 122),Z6290,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3075 u59 59),Z7157,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z579,Z4942,Z579,Z579⟩,⟨(R Z1516 u85 85),Z5647,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2342,(R Z6540 u98 98),Z2342,Z2342⟩,⟨Z3333,Z7298,Z3333,Z3333⟩⟩,⟨⟨Z775,Z5146,Z775,Z775⟩,⟨Z1765,Z5811,Z1765,Z1765⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6741,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3521,Z7456,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z180,Z3860,(R Z7602 u122 122),Z180⟩,⟨(R u21 Z1102 21),Z5360,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1996,Z6144,Z1996,Z1996⟩,⟨Z2820,(R Z7043 u98 98),Z2820,Z2820⟩⟩,⟨⟨Z475,Z4784,(R Z7791 u122 122),Z475⟩,⟨Z1327,(R Z5507 u127 127),Z1327,Z1327⟩,⟨(R u123 Z2229 123),Z6326,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u57 Z3124 57),Z7202,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z622,(R Z5053 u127 127),Z622,Z622⟩,⟨(R u96 Z1560 96),(R Z5707 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),Z6576,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,(R Z7329 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z921,Z5185,Z921,Z921⟩,⟨Z1812,(R Z5859 u127 127),Z1812,Z1812⟩,⟨Z2645,(R Z6769 u98 98),Z2645,Z2645⟩,⟨Z3617,Z7475,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,(R Z7524 u98 98),Z35⟩,⟨Z970,Z5242,Z970,Z970⟩,⟨(R (R Z1867 u98 98) u104 104),Z5960,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2679,Z6801,Z2679,Z2679⟩⟩,⟨⟨(R u6 Z265 6),Z4012,Z7629,(R u6 Z265 6)⟩,⟨Z1167,Z5399,Z1167,Z1167⟩,⟨(R u48 Z2045 48),Z6200,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2879,Z7090,Z2879,Z2879⟩⟩,⟨⟨(R Z510 u73 73),Z4831,Z7823,(R Z510 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),(R Z5558 u127 127),(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u112 Z2280 112),Z6380,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3207 u122 122),(R Z7253 u98 98),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z670 u73 73),Z5089,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1636 32),(R Z5749 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6626,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,Z7402,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,Z7542,(R u65 Z116 65)⟩,⟨Z1015,Z5287,Z1015,Z1015⟩,⟨Z1919,Z6002,Z1919,Z1919⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6844 u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z333,(R Z4728 u127 127),(R Z7749 u98 98),Z333⟩,⟨(R u32 Z1206 32),Z5434,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2146,(R Z6254 u98 98),Z2146,Z2146⟩,⟨Z2965,(R Z7133 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z556,(R Z4903 u127 127),Z556,Z556⟩,⟨(R u96 Z1452 96),(R Z5583 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,Z6426,Z2327,Z2327⟩,⟨Z3318,Z7274,Z3318,Z3318⟩⟩,⟨⟨Z739,Z5120,Z739,Z739⟩,⟨(R u96 Z1657 96),(R Z5788 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),(R Z6680 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,Z7422,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z160,Z3824,(R Z7589 u98 98),Z160⟩,⟨Z1039,Z5329,Z1039,Z1039⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z6112,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨Z2784,Z6865,Z2784,Z2784⟩⟩,⟨⟨(R u6 Z357 6),Z4763,(R Z7773 u122 122),(R u6 Z357 6)⟩,⟨(R u96 Z1245 96),(R Z5480 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨(R u123 Z3087 123),(R Z7164 u122 122),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z588,Z4982,Z588,Z588⟩,⟨(R u32 Z1530 32),(R Z5652 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2348,(R Z6548 u98 98),Z2348,Z2348⟩,⟨Z3341,(R Z7310 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5150,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5815 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2574 u98 98) u122 122),Z6749,(R (R Z2574 u98 98) u122 122),(R (R Z2574 u98 98) u122 122)⟩,⟨Z3540,Z7461,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z186,Z3864,Z7607,Z186⟩,⟨(R u6 Z1114 6),Z5369,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2015,Z6152,Z2015,Z2015⟩,⟨(R Z2834 u127 127),Z7068,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z481 u9 9),Z4803,Z7798,(R Z481 u9 9)⟩,⟨(R u89 Z1335 89),(R Z5531 u127 127),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u123 Z2234 123),Z6334,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R (R Z3152 u121 121) u127 127),Z7208,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5058,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5715,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z6586,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,(R Z7358 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z925,(R Z5192 u127 127),Z925,Z925⟩,⟨Z1818,(R Z5865 u127 127),Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),Z6779,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3632,(R Z7480 u122 122),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3684,(R (R Z7528 u98 98) u122 122),(R u1 Z39 1)⟩,⟨(R Z983 u81 81),Z5259,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1873,Z5970,Z1873,Z1873⟩,⟨(R u113 Z2713 113),(R Z6808 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z4172,(R Z7735 u98 98),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1181,Z5412,Z1181,Z1181⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7097 u98 98),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z522,Z4854,Z7829,Z522⟩,⟨(R u32 Z1420 32),Z5563,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R Z6390 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3233 u59 59),Z7258,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u6 Z680 6),Z5095,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1645 96),Z5759,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),Z6636,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3458,Z7406,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7547,(R u65 Z126 65)⟩,⟨Z1022,Z5298,Z1022,Z1022⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨Z2770,Z6849,Z2770,Z2770⟩⟩,⟨⟨Z342,Z4742,(R Z7754 u98 98),Z342⟩,⟨(R u32 Z1216 32),Z5456,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2155,Z6266,Z2155,Z2155⟩,⟨(R (R u123 (R Z3047 u121 121) 123) u127 127),(R Z7142 u122 122),(R (R u123 (R Z3047 u121 121) 123) u127 127),(R (R u123 (R Z3047 u121 121) 123) u127 127)⟩⟩,⟨⟨(R Z560 u73 73),Z4912,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u21 Z1474 21),Z5604,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2332,Z6434,Z2332,Z2332⟩,⟨Z3322,(R Z7280 u122 122),Z3322,Z3322⟩⟩,⟨⟨Z745,(R Z5137 u127 127),Z745,Z745⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5794,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),Z6698,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3506,(R Z7447 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3828,(R Z7593 u98 98),(R Z165 u3 3)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5335,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1978,Z6120,Z1978,Z1978⟩,⟨Z2795,Z6870,Z2795,Z2795⟩⟩,⟨⟨Z385,Z4769,(R Z7779 u122 122),Z385⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z5487 u127 127),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2214 u59 59),Z6314,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3108,Z7188,Z3108,Z3108⟩⟩,⟨⟨Z595,Z5008,Z595,Z595⟩,⟨(R u96 Z1546 96),Z5669,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R Z6556 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5160,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z5833,Z1797,Z1797⟩,⟨(R u113 Z2605 113),Z6756,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R Z7465 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z190,Z3874,Z7612,Z190⟩,⟨(R Z1143 u85 85),Z5376,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2022,(R Z6160 u122 122),Z2022,Z2022⟩,⟨(R Z2838 u127 127),Z7075,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z497,Z4808,Z7803,Z497⟩,⟨(R u89 Z1341 89),Z5538,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2248 48),Z6346,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3156 u121 121),(R Z7217 u98 98),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z647,Z5063,Z647,Z647⟩,⟨(R u32 Z1579 32),(R Z5724 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2399,Z6598,Z2399,Z2399⟩,⟨Z3427,Z7365,Z3427,Z3427⟩⟩,⟨⟨(R Z930 u81 81),Z5208,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,(R Z5870 u127 127),Z1828,Z1828⟩,⟨Z2666,Z6786,Z2666,Z2666⟩,⟨Z3641,(R Z7487 u122 122),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7495,(R u65 Z19 65)⟩,⟨Z936,Z5225,Z936,Z936⟩,⟨Z1844,Z5895,Z1844,Z1844⟩,⟨Z2672,Z6792,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z233 65),Z3879,Z7618,(R u65 Z233 65)⟩,⟨Z1148,(R Z5381 u127 127),Z1148,Z1148⟩,⟨(R Z2027 u104 104),Z6174,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2844,Z7081,Z2844,Z2844⟩⟩,⟨⟨Z503,Z4817,(R Z7812 u122 122),Z503⟩,⟨(R u89 Z1389 89),Z5545,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2260 48),(R Z6364 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3175,(R Z7224 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z658,Z5069,Z658,Z658⟩,⟨(R u96 Z1601 96),Z5739,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z6608,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7376,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7534,(R u1 Z44 1)⟩,⟨Z989,(R Z5267 u127 127),Z989,Z989⟩,⟨Z1900,Z5980,Z1900,Z1900⟩,⟨Z2734,(R Z6815 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z320,Z4560,(R Z7741 u98 98),Z320⟩,⟨(R Z1195 u85 85),Z5420,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2130 u121 121),Z6230,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u57 Z2950 57),Z7102,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z543,Z4869,(R Z7843 u122 122),Z543⟩,⟨(R u32 Z1432 32),Z5575,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,(R Z6412 u98 98),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7265,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z721 u70 70),Z5106,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1650 96),(R Z5773 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2468 48),Z6656,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3488,Z7414,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3810,(R Z7554 u122 122),Z139⟩,⟨Z1029,(R Z5309 u127 127),Z1029,Z1029⟩,⟨(R u6 Z1934 6),Z6026,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2775,Z6856,Z2775,Z2775⟩⟩,⟨⟨Z349,Z4753,(R (R Z7760 u98 98) u122 122),Z349⟩,⟨(R u96 Z1232 96),Z5464,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2169,Z6280,Z2169,Z2169⟩,⟨Z3066,Z7153,Z3066,Z3066⟩⟩,⟨⟨Z567,Z4927,Z567,Z567⟩,⟨(R u89 Z1504 89),Z5623,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2339,(R Z6534 u98 98),Z2339,Z2339⟩,⟨Z3327,(R Z7291 u122 122),Z3327,Z3327⟩⟩,⟨⟨Z772,Z5143,Z772,Z772⟩,⟨(R (R Z1735 u33 33) u50 50),Z5807,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2511 113),Z6735,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3515,Z7453,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z176,Z3854,Z7599,Z176⟩,⟨Z1095,Z5342,Z1095,Z1095⟩,⟨Z1991,Z6138,Z1991,Z1991⟩,⟨(R (R Z2813 u51 51) u53 53),Z6880,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z470,Z4776,Z7787,Z470⟩,⟨Z1322,Z5504,Z1322,Z1322⟩,⟨Z2224,Z6322,Z2224,Z2224⟩,⟨(R u57 Z3117 57),Z7196,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z617,Z5025,Z617,Z617⟩,⟨(R u96 Z1557 96),Z5702,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z6570,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R Z7322 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5178,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1808,(R Z5849 u127 127),Z1808,Z1808⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6761 u122 122),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3614,(R Z7471 u122 122),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,Z7500,(R u65 Z27 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5230,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1864,Z5938,Z1864,Z1864⟩,⟨Z2676,Z6798,Z2676,Z2676⟩⟩,⟨⟨(R u6 Z261 6),Z3884,(R Z7624 u122 122),(R u6 Z261 6)⟩,⟨(R u21 Z1161 21),Z5393,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2039 48),(R Z6194 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2867,Z7087,Z2867,Z2867⟩⟩,⟨⟨(R Z507 u73 73),Z4822,Z7819,(R Z507 u73 73)⟩,⟨(R u89 Z1398 89),Z5553,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2274 112),Z6372,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,(R Z7250 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R Z666 u73 73),Z5077,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1628 32),(R Z5746 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z6616,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R Z7396 u122 122),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7539,(R u65 Z69 65)⟩,⟨Z1002,Z5277,Z1002,Z1002⟩,⟨Z1911,Z5996,Z1911,Z1911⟩,⟨Z2754,(R Z6841 u98 98),Z2754,Z2754⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4596,(R (R Z7745 u98 98) u122 122),(R (R Z326 u3 3) u5 5)⟩,⟨Z1199,Z5427,Z1199,Z1199⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,⟨Z2958,(R Z7129 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z547,Z4878,Z547,Z547⟩,⟨(R u96 Z1446 96),(R Z5580 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,Z6420,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7271,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z736,Z5111,Z736,Z736⟩,⟨(R u96 Z1654 96),Z5784,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),Z6670,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,Z7418,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z157,Z3820,Z7563,Z157⟩,⟨Z1036,Z5318,Z1036,Z1036⟩,⟨Z1958,Z6106,Z1958,Z1958⟩,⟨Z2781,Z6862,Z2781,Z2781⟩⟩,⟨⟨Z353,Z4760,(R (R Z7767 u98 98) u122 122),Z353⟩,⟨(R u96 Z1241 96),Z5477,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6292,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R Z3077 u59 59),Z7158,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z580,Z4957,Z580,Z580⟩,⟨(R u32 Z1521 32),Z5648,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,(R Z6542 u98 98),Z2343,Z2343⟩,⟨Z3335,Z7299,Z3335,Z3335⟩⟩,⟨⟨Z777,(R Z5147 u127 127),Z777,Z777⟩,⟨Z1770,Z5812,Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z6742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3522,Z7457,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z183,Z3861,Z7604,Z183⟩,⟨(R u21 (R u6 Z1103 6) 21),(R Z5362 u127 127),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1999,Z6146,Z1999,Z1999⟩,⟨Z2823,Z7047,Z2823,Z2823⟩⟩,⟨⟨Z477,Z4789,Z7793,Z477⟩,⟨(R Z1329 u25 25),(R Z5508 u127 127),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2230,Z6328,Z2230,Z2230⟩,⟨Z3140,(R Z7205 u98 98),Z3140,Z3140⟩⟩,⟨⟨Z628,(R Z5055 u127 127),Z628,Z628⟩,⟨(R u96 Z1561 96),Z5712,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),Z6578,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7331,Z3395,Z3395⟩⟩,⟨⟨Z922,(R Z5186 u127 127),Z922,Z922⟩,⟨Z1814,(R Z5861 u127 127),Z1814,Z1814⟩,⟨Z2646,Z6770,Z2646,Z2646⟩,⟨Z3618,(R Z7476 u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3668,(R Z7525 u98 98),(R u6 (R u1 Z36 1) 6)⟩,⟨Z971,Z5247,Z971,Z971⟩,⟨(R Z1869 u104 104),Z5962,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2680,Z6802,Z2680,Z2680⟩⟩,⟨⟨(R u6 Z267 6),Z4124,(R Z7631 u122 122),(R u6 Z267 6)⟩,⟨Z1168,Z5404,Z1168,Z1168⟩,⟨(R u48 Z2047 48),Z6202,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u104 104),Z7091,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z512,Z4839,(R Z7824 u122 122),Z512⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5560,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u112 Z2281 112),Z6382,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3208,(R (R Z7254 u98 98) u122 122),Z3208,Z3208⟩⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨(R u32 Z1642 32),(R Z5751 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z6628,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,Z7403,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R Z7543 u122 122),(R u65 Z117 65)⟩,⟨Z1018,Z5288,Z1018,Z1018⟩,⟨Z1920,Z6004,Z1920,Z1920⟩,⟨Z2764,(R (R Z6845 u98 98) u122 122),Z2764,Z2764⟩⟩,⟨⟨Z336,(R Z4732 u127 127),(R Z7750 u98 98),Z336⟩,⟨(R u32 Z1209 32),Z5439,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2150,Z6258,Z2150,Z2150⟩,⟨(R u123 Z3035 123),(R (R Z7134 u98 98) u122 122),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z557,Z4904,Z557,Z557⟩,⟨(R u96 Z1457 96),(R Z5585 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2328,Z6428,Z2328,Z2328⟩,⟨Z3319,(R Z7275 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z740,Z5127,Z740,Z740⟩,⟨(R u96 Z1658 96),Z5791,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z6686,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3501,(R Z7444 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z161,Z3825,(R Z7590 u98 98),Z161⟩,⟨Z1040,Z5330,Z1040,Z1040⟩,⟨(R (R Z1974 u70 70) u104 104),Z6114,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2785,(R Z6866 u122 122),Z2785,Z2785⟩⟩,⟨⟨(R u6 Z365 6),Z4765,Z7775,(R u6 Z365 6)⟩,⟨(R u96 Z1247 96),Z5484,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2200,Z6300,Z2200,Z2200⟩,⟨(R Z3104 u122 122),Z7166,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z590,Z4992,Z590,Z590⟩,⟨(R u32 Z1532 32),Z5658,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),(R Z6550 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3351,Z7311,Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5156 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5816 u127 127),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2602 113),Z6750,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3564,Z7462,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3866,Z7608,Z187⟩,⟨Z1134,Z5370,Z1134,Z1134⟩,⟨Z2016,Z6154,Z2016,Z2016⟩,⟨(R Z2835 u127 127),(R Z7072 u98 98),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z483 u9 9),Z4804,Z7799,(R Z483 u9 9)⟩,⟨(R u89 Z1336 89),Z5532,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u123 Z2235 123),Z6336,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R (R Z3153 u121 121) u127 127),Z7211,(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5059,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),(R Z5716 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),Z6588,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,(R (R Z7359 u98 98) u122 122),Z3417,Z3417⟩⟩,⟨⟨Z926,Z5193,Z926,Z926⟩,⟨Z1819,(R Z5867 u127 127),Z1819,Z1819⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6783 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3633,Z7482,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3701,(R Z7530 u98 98),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z984 u81 81),Z5263,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5972,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2718 113),Z6810,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z4212,(R Z7736 u98 98),Z300⟩,⟨Z1184,Z5413,Z1184,Z1184⟩,⟨(R u57 Z2089 57),Z6212,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7098,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z531,Z4859,(R Z7831 u122 122),Z531⟩,⟨(R u32 Z1424 32),Z5564,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2292,(R Z6392 u122 122),Z2292,Z2292⟩,⟨(R Z3234 u59 59),Z7259,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z694,Z5097,Z694,Z694⟩,⟨(R u96 Z1646 96),(R Z5760 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2458 48),Z6640,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,Z7407,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,Z7548,(R u65 Z127 65)⟩,⟨Z1024,Z5303,Z1024,Z1024⟩,⟨(R u6 Z1928 6),Z6014,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨Z2771,Z6851,Z2771,Z2771⟩⟩,⟨⟨Z344,Z4743,(R Z7755 u98 98),Z344⟩,⟨(R u32 Z1218 32),Z5459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2156,Z6270,Z2156,Z2156⟩,⟨(R (R u123 (R Z3048 u121 121) 123) u127 127),Z7144,(R (R u123 (R Z3048 u121 121) 123) u127 127),(R (R u123 (R Z3048 u121 121) 123) u127 127)⟩⟩,⟨⟨(R Z561 u73 73),Z4914,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u21 Z1486 21),Z5608,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2333,Z6436,Z2333,Z2333⟩,⟨Z3323,Z7282,Z3323,Z3323⟩⟩,⟨⟨Z748,Z5138,Z748,Z748⟩,⟨Z1723,(R Z5795 u127 127),Z1723,Z1723⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6700,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3509,(R Z7448 u98 98),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z172,Z3829,(R (R Z7594 u98 98) u122 122),Z172⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5336,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1980,(R Z6130 u98 98),Z1980,Z1980⟩,⟨Z2796,(R Z6871 u122 122),Z2796,Z2796⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4770,Z7781,(R (R Z403 u70 70) u104 104)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5490,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2217,Z6316,Z2217,Z2217⟩,⟨Z3109,(R Z7192 u98 98),Z3109,Z3109⟩⟩,⟨⟨Z606,Z5012,Z606,Z606⟩,⟨(R u96 Z1547 96),(R Z5671 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R (R Z6558 u98 98) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,Z7315,Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5161,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,(R Z5834 u127 127),Z1798,Z1798⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6757,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3594,Z7467,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z191,Z3875,Z7613,Z191⟩,⟨(R (R Z1144 u70 70) u85 85),Z5377,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z2023,Z6166,Z2023,Z2023⟩,⟨(R Z2839 u127 127),Z7076,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z498,Z4811,(R Z7805 u122 122),Z498⟩,⟨(R Z1359 u122 122),Z5539,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2253 48),Z6348,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3157 u121 121) u127 127),Z7218,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z648,Z5064,Z648,Z648⟩,⟨(R u32 Z1580 32),Z5727,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),Z6600,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,Z7366,Z3432,Z3432⟩⟩,⟨⟨(R Z931 u81 81),Z5211,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1832,(R Z5871 u127 127),Z1832,Z1832⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,⟨Z3642,(R Z7491 u98 98),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3654,Z7496,(R u65 Z20 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5227,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1852,(R Z5915 u98 98),Z1852,Z1852⟩,⟨Z2673,Z6793,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R Z7620 u122 122),(R u65 Z238 65)⟩,⟨Z1155,Z5386,Z1155,Z1155⟩,⟨(R Z2028 u104 104),Z6176,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2864,Z7082,Z2864,Z2864⟩⟩,⟨⟨Z504,Z4818,Z7814,Z504⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5547,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u48 Z2261 48),Z6366,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3176,Z7226,Z3176,Z3176⟩⟩,⟨⟨Z660,Z5070,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5743,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z6610,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7379,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7535,(R u1 Z45 1)⟩,⟨Z992,Z5269,Z992,Z992⟩,⟨Z1901,(R Z5990 u98 98),Z1901,Z1901⟩,⟨Z2748,Z6817,Z2748,Z2748⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4564,(R Z7742 u98 98),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1196 u85 85),Z5422,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6232,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 Z2952 57),(R Z7104 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z544,Z4874,Z7845,Z544⟩,⟨(R u96 Z1440 96),(R Z5576 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,Z6414,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7266,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z723 u70 70),Z5107,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1651 96),Z5775,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2469 48),Z6660,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3489,Z7415,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z7556,Z141⟩,⟨Z1030,(R Z5311 u127 127),Z1030,Z1030⟩,⟨(R u6 Z1937 6),Z6028,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z2776,Z6857,Z2776,Z2776⟩⟩,⟨⟨Z350,Z4754,(R Z7762 u98 98),Z350⟩,⟨(R u96 Z1235 96),Z5473,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z6282 u122 122),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3067,Z7154,Z3067,Z3067⟩⟩,⟨⟨Z568,Z4929,Z568,Z568⟩,⟨(R u89 Z1505 89),(R Z5624 u127 127),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2340,(R Z6536 u98 98),Z2340,Z2340⟩,⟨Z3328,Z7293,Z3328,Z3328⟩⟩,⟨⟨Z773,Z5144,Z773,Z773⟩,⟨(R (R Z1736 u33 33) u50 50),Z5809,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2513 113),(R Z6738 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3517,Z7454,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z177,Z3858,Z7600,Z177⟩,⟨(R u21 (R u6 Z1098 6) 21),Z5353,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1993,Z6140,Z1993,Z1993⟩,⟨Z2817,(R Z6882 u122 122),Z2817,Z2817⟩⟩,⟨⟨Z471,Z4778,(R Z7788 u122 122),Z471⟩,⟨Z1324,(R Z5505 u127 127),Z1324,Z1324⟩,⟨(R u123 Z2227 123),Z6323,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u57 Z3118 57),Z7198,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z618,Z5027,Z618,Z618⟩,⟨(R u96 Z1558 96),(R Z5704 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),Z6572,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,Z7324,Z3388,Z3388⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5183,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1809,(R Z5852 u127 127),Z1809,Z1809⟩,⟨(R u113 Z2617 113),Z6763,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,Z7473,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7522 u98 98),(R u65 Z30 65)⟩,⟨Z967,Z5231,Z967,Z967⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5942 u122 122),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2677,Z6799,Z2677,Z2677⟩⟩,⟨⟨(R u6 Z262 6),Z3885,Z7626,(R u6 Z262 6)⟩,⟨(R u21 Z1163 21),Z5394,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2041 48),(R Z6196 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2870,Z7088,Z2870,Z2870⟩⟩,⟨⟨(R Z508 u73 73),(R Z4825 u127 127),(R Z7820 u122 122),(R Z508 u73 73)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5555,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u112 Z2275 112),Z6374,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3193,(R Z7251 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R Z667 u73 73),Z5078,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1629 32),Z5747,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R Z6618 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,Z7398,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3756,Z7540,(R (R Z87 u70 70) u98 98)⟩,⟨Z1005,Z5280,Z1005,Z1005⟩,⟨Z1912,Z5998,Z1912,Z1912⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6842 u98 98),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z328,(R Z4620 u127 127),(R Z7747 u98 98),Z328⟩,⟨(R Z1200 u85 85),Z5429,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2144,Z6242,Z2144,Z2144⟩,⟨Z2959,(R Z7130 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z548,(R Z4900 u127 127),Z548,Z548⟩,⟨(R u96 Z1450 96),Z5581,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2319,Z6422,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7272,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z737,(R Z5114 u127 127),Z737,Z737⟩,⟨(R u96 Z1655 96),(R Z5785 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),Z6672,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,Z7419,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z158,Z3821,(R Z7565 u122 122),Z158⟩,⟨Z1037,Z5324,Z1037,Z1037⟩,⟨(R (R Z1971 u98 98) u104 104),Z6108,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2782,Z6863,Z2782,Z2782⟩⟩,⟨⟨(R u6 Z354 6),Z4761,Z7770,(R u6 Z354 6)⟩,⟨(R u96 Z1242 96),Z5478,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u98 98) u122 122),Z6294,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3078,(R Z7160 u122 122),Z3078,Z3078⟩⟩,⟨⟨Z581,Z4971,Z581,Z581⟩,⟨(R u32 Z1522 32),(R Z5649 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,(R Z6544 u98 98),Z2344,Z2344⟩,⟨Z3337,Z7303,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5148,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5813 u127 127),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z6745 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3524,(R Z7458 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z184,Z3862,Z7605,Z184⟩,⟨(R u21 (R u6 Z1105 6) 21),Z5363,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z2002,Z6148,Z2002,Z2002⟩,⟨Z2829,(R Z7050 u122 122),Z2829,Z2829⟩⟩,⟨⟨Z478,Z4799,(R Z7795 u122 122),Z478⟩,⟨(R Z1330 u25 25),(R Z5520 u127 127),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u123 Z2231 123),Z6330,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3141,Z7206,Z3141,Z3141⟩⟩,⟨⟨Z634,(R Z5056 u127 127),Z634,Z634⟩,⟨(R u32 Z1573 32),Z5713,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6580,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R Z7353 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z923,(R Z5189 u127 127),Z923,Z923⟩,⟨Z1815,(R Z5862 u127 127),Z1815,Z1815⟩,⟨Z2647,Z6771,Z2647,Z2647⟩,⟨Z3619,Z7478,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3670,(R Z7526 u98 98),(R u1 Z37 1)⟩,⟨Z972,Z5248,Z972,Z972⟩,⟨(R (R Z1870 u98 98) u104 104),Z5964,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),(R Z6803 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z4148,(R Z7733 u98 98),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1173,Z5405,Z1173,Z1173⟩,⟨(R u48 Z2048 48),Z6206,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2891 u104 104),(R Z7092 u122 122),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z518,(R Z4848 u127 127),Z7826,Z518⟩,⟨(R u123 Z1406 123),Z5561,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2285 112),Z6384,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3210 u122 122),(R Z7256 u98 98),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R u6 Z676 6),Z5092,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u96 Z1643 96),Z5757,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6630,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3454,Z7404,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7545,(R u65 Z118 65)⟩,⟨Z1019,(R Z5291 u127 127),Z1019,Z1019⟩,⟨Z1922,Z6006,Z1922,Z1922⟩,⟨Z2768,(R Z6847 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z340,Z4733,(R (R Z7751 u98 98) u122 122),Z340⟩,⟨(R u32 Z1210 32),(R Z5453 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2153,Z6260,Z2153,Z2153⟩,⟨(R u123 Z3045 123),(R Z7136 u98 98),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z558,Z4906,Z558,Z558⟩,⟨(R u96 Z1458 96),(R Z5586 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨Z3320,Z7277,Z3320,Z3320⟩⟩,⟨⟨Z741,Z5131,Z741,Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5792,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2480 112),Z6688,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3503,(R Z7445 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3826,(R Z7591 u98 98),(R Z163 u3 3)⟩,⟨Z1041,Z5332,Z1041,Z1041⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z6116,(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨Z2786,Z6868,Z2786,Z2786⟩⟩,⟨⟨(R u6 Z366 6),(R Z4767 u127 127),Z7777,(R u6 Z366 6)⟩,⟨(R u89 Z1281 89),Z5485,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2204,(R Z6310 u98 98),Z2204,Z2204⟩,⟨Z3105,(R Z7167 u122 122),Z3105,Z3105⟩⟩,⟨⟨Z591,(R Z5001 u127 127),Z591,Z591⟩,⟨(R u32 Z1534 32),Z5666,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R Z6552 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,Z7312,Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5157,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5819,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z6754 u98 98),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3566,Z7463,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z188,Z3868,(R Z7609 u122 122),Z188⟩,⟨Z1139,Z5373,Z1139,Z1139⟩,⟨Z2019,Z6156,Z2019,Z2019⟩,⟨Z2836,Z7073,Z2836,Z2836⟩⟩,⟨⟨(R Z484 u9 9),Z4805,(R Z7800 u122 122),(R Z484 u9 9)⟩,⟨(R u89 Z1338 89),Z5534,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2237,(R Z6338 u122 122),Z2237,Z2237⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z7212 u122 122),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5060,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5720,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R Z6590 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3420,(R Z7361 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z927,Z5198,Z927,Z927⟩,⟨Z1821,(R Z5868 u127 127),Z1821,Z1821⟩,⟨Z2661,Z6784,Z2661,Z2661⟩,⟨Z3635,(R Z7483 u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3703,Z7531,(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z985 u81 81),Z5264,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5974,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2719 113),Z6811,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z4216,(R Z7737 u98 98),Z308⟩,⟨Z1192,(R Z5414 u127 127),Z1192,Z1192⟩,⟨(R u57 Z2095 57),Z6218,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7099,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4860,(R Z7834 u122 122),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),(R Z5565 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,Z6398,Z2295,Z2295⟩,⟨Z3235,Z7261,Z3235,Z3235⟩⟩,⟨⟨Z703,Z5100,Z703,Z703⟩,⟨(R u96 Z1647 96),Z5764,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R Z6642 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3462,(R Z7408 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R Z7549 u122 122),(R u65 Z128 65)⟩,⟨Z1025,Z5304,Z1025,Z1025⟩,⟨Z1930,Z6016,Z1930,Z1930⟩,⟨Z2772,Z6852,Z2772,Z2772⟩⟩,⟨⟨Z345,Z4744,(R (R Z7756 u98 98) u122 122),Z345⟩,⟨(R u32 Z1219 32),Z5460,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z7149 u122 122),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨(R Z562 u73 73),Z4916,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R Z1489 u25 25),(R Z5616 u127 127),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2334,(R Z6440 u122 122),Z2334,Z2334⟩,⟨Z3324,Z7286,Z3324,Z3324⟩⟩,⟨⟨Z749,Z5139,Z749,Z749⟩,⟨Z1725,Z5798,Z1725,Z1725⟩,⟨(R u113 Z2506 113),(R Z6708 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,(R Z7449 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z173,Z3830,(R Z7596 u98 98),Z173⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5337,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1988,(R Z6132 u98 98),Z1988,Z1988⟩,⟨Z2797,Z6873,Z2797,Z2797⟩⟩,⟨⟨(R Z404 u104 104),Z4773,Z7782,(R Z404 u104 104)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5499,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u123 Z2218 123),Z6318,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u57 Z3111 57),Z7193,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z612,Z5015,Z612,Z612⟩,⟨(R u96 Z1548 96),(R Z5679 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R (R Z6560 u98 98) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,Z7316,Z3375,Z3375⟩⟩,⟨⟨Z883,Z5163,Z883,Z883⟩,⟨Z1799,(R Z5836 u127 127),Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3595,Z7468,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z192,Z3876,Z7614,Z192⟩,⟨(R (R Z1145 u70 70) u85 85),Z5378,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z2024 u104 104),Z6168,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2840,Z7077,Z2840,Z2840⟩⟩,⟨⟨Z499,(R Z4812 u127 127),Z7807,Z499⟩,⟨Z1360,Z5540,Z1360,Z1360⟩,⟨(R u48 Z2254 48),Z6350,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z7219,Z3158,Z3158⟩⟩,⟨⟨Z652,Z5065,Z652,Z652⟩,⟨(R u32 Z1582 32),Z5728,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),Z6602,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,(R Z7367 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R Z932 u81 81),Z5213,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1834,(R Z5872 u127 127),Z1834,Z1834⟩,⟨Z2669,Z6788,Z2669,Z2669⟩,⟨Z3644,Z7492,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z7497,(R u65 Z23 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5228,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z5923,Z1853,Z1853⟩,⟨Z2674,(R Z6796 u98 98),Z2674,Z2674⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3881,Z7622,(R (R Z244 u70 70) u85 85)⟩,⟨(R u21 Z1159 21),Z5388,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2035 48),Z6182,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2865,(R Z7085 u98 98),Z2865,Z2865⟩⟩,⟨⟨Z505,Z4820,(R Z7816 u122 122),Z505⟩,⟨(R u123 Z1396 123),Z5548,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u112 Z2269 112),Z6368,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R Z7248 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z664,Z5071,Z664,Z664⟩,⟨(R u96 Z1604 96),Z5744,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6612,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,Z7384,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7536 u122 122),(R u65 Z63 65)⟩,⟨Z993,Z5271,Z993,Z993⟩,⟨Z1905,(R Z5992 u98 98),Z1905,Z1905⟩,⟨Z2749,(R Z6839 u98 98),Z2749,Z2749⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4568,(R Z7743 u98 98),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1197 u85 85),Z5423,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6234,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u57 Z2953 57),Z7106,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z545,(R Z4875 u127 127),(R Z7847 u122 122),Z545⟩,⟨(R u96 Z1444 96),Z5577,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,Z6416,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7268,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z5108,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5776,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R Z6662 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3491,Z7416,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3816,(R Z7558 u122 122),Z152⟩,⟨Z1031,(R Z5312 u127 127),Z1031,Z1031⟩,⟨(R u6 Z1942 6),Z6102,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2779,Z6859,Z2779,Z2779⟩⟩,⟨⟨Z351,Z4757,(R (R Z7763 u98 98) u122 122),Z351⟩,⟨(R u96 Z1236 96),Z5474,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2184 u98 98),(R Z6284 u122 122),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3074 u59 59),(R Z7155 u122 122),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z569,Z4932,Z569,Z569⟩,⟨(R u89 Z1511 89),Z5628,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2341,(R Z6538 u98 98),Z2341,Z2341⟩,⟨Z3331,(R Z7297 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z774,Z5145,Z774,Z774⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5810 u127 127),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2516 113),Z6739,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3519,Z7455,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z178,Z3859,Z7601,Z178⟩,⟨(R u21 (R u6 Z1101 6) 21),Z5359,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z1994,Z6142,Z1994,Z1994⟩,⟨Z2819,Z7039,Z2819,Z2819⟩⟩,⟨⟨Z472,Z4779,Z7790,Z472⟩,⟨Z1325,Z5506,Z1325,Z1325⟩,⟨Z2228,Z6324,Z2228,Z2228⟩,⟨Z3121,(R Z7199 u122 122),Z3121,Z3121⟩⟩,⟨⟨Z621,(R Z5028 u127 127),Z621,Z621⟩,⟨(R u96 Z1559 96),(R Z5706 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z6574,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,Z7327,Z3392,Z3392⟩⟩,⟨⟨Z920,Z5184,Z920,Z920⟩,⟨Z1810,Z5857,Z1810,Z1810⟩,⟨Z2628,Z6765,Z2628,Z2628⟩,⟨Z3616,Z7474,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3665,(R Z7523 u98 98),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z968,(R Z5234 u127 127),Z968,Z968⟩,⟨(R (R Z1866 u98 98) u104 104),Z5958,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2678,Z6800,Z2678,Z2678⟩⟩,⟨⟨(R u6 Z263 6),Z3886,(R Z7627 u122 122),(R u6 Z263 6)⟩,⟨(R u21 Z1164 21),Z5395,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2044 48),Z6198,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2873,Z7089,Z2873,Z2873⟩⟩,⟨⟨(R Z509 u73 73),Z4829,Z7822,(R Z509 u73 73)⟩,⟨(R u89 Z1400 89),Z5557,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2279 112),Z6378,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3206 u122 122),(R Z7252 u98 98),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z669 u73 73),Z5083,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1633 32),Z5748,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),(R Z6620 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3449,(R Z7401 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,Z7541,(R u65 Z115 65)⟩,⟨Z1014,Z5281,Z1014,Z1014⟩,⟨Z1918,Z6000,Z1918,Z1918⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6843 u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z330,(R Z4720 u127 127),(R Z7748 u98 98),Z330⟩,⟨(R u32 Z1203 32),(R Z5430 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,⟨Z2962,(R Z7132 u98 98),Z2962,Z2962⟩⟩,⟨⟨Z555,(R Z4902 u127 127),Z555,Z555⟩,⟨(R u96 Z1451 96),Z5582,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,Z6424,Z2326,Z2326⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩,⟨⟨Z738,Z5116,Z738,Z738⟩,⟨(R u96 Z1656 96),(R Z5787 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),Z6676,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,(R Z7420 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z159,Z3823,(R Z7588 u98 98),Z159⟩,⟨Z1038,Z5325,Z1038,Z1038⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z6110,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2783,Z6864,Z2783,Z2783⟩⟩,⟨⟨(R u6 Z356 6),Z4762,Z7772,(R u6 Z356 6)⟩,⟨(R u96 Z1244 96),Z5479,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2188 u98 98) u122 122),Z6296,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u123 Z3086 123),Z7162,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z586,(R Z4978 u127 127),Z586,Z586⟩,⟨(R u32 Z1523 32),(R Z5651 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,(R Z6546 u98 98),Z2345,Z2345⟩,⟨Z3339,Z7307,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5149,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5814,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2555 113),Z6747,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3525,Z7460,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z185,Z3863,Z7606,Z185⟩,⟨(R u6 Z1107 6),Z5368,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z2014,Z6150,Z2014,Z2014⟩,⟨Z2832,Z7054,Z2832,Z2832⟩⟩,⟨⟨(R Z480 u9 9),Z4802,Z7797,(R Z480 u9 9)⟩,⟨Z1333,Z5522,Z1333,Z1333⟩,⟨(R u123 Z2232 123),Z6332,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3151,Z7207,Z3151,Z3151⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5057,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5714,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),Z6584,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R Z7356 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z924,(R Z5191 u127 127),Z924,Z924⟩,⟨Z1817,Z5864,Z1817,Z1817⟩,⟨Z2648,Z6775,Z2648,Z2648⟩,⟨Z3620,Z7479,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7527 u98 98),(R u1 Z38 1)⟩,⟨Z979,Z5253,Z979,Z979⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u113 Z2712 113),Z6805,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z4152,(R Z7734 u98 98),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1180,Z5406,Z1180,Z1180⟩,⟨(R u48 Z2050 48),Z6208,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u104 104),Z7094,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z519,Z4850,(R Z7827 u122 122),Z519⟩,⟨(R u32 Z1419 32),Z5562,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),Z6388,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3232 u59 59),Z7257,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R u6 Z679 6),Z5093,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1644 96),Z5758,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),Z6632,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,Z7405,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,Z7546,(R u65 Z125 65)⟩,⟨Z1021,Z5293,Z1021,Z1021⟩,⟨Z1923,Z6008,Z1923,Z1923⟩,⟨Z2769,Z6848,Z2769,Z2769⟩⟩,⟨⟨Z341,Z4734,(R Z7753 u98 98),Z341⟩,⟨(R u32 Z1215 32),Z5455,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2154,Z6262,Z2154,Z2154⟩,⟨(R (R u123 (R Z3046 u121 121) 123) u127 127),Z7140,(R (R u123 (R Z3046 u121 121) 123) u127 127),(R (R u123 (R Z3046 u121 121) 123) u127 127)⟩⟩,⟨⟨(R Z559 u73 73),Z4910,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1466,(R Z5597 u127 127),Z1466,Z1466⟩,⟨Z2330,Z6432,Z2330,Z2330⟩,⟨Z3321,Z7279,Z3321,Z3321⟩⟩,⟨⟨Z742,Z5133,Z742,Z742⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5793,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),(R Z6692 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3505,(R Z7446 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3827,(R Z7592 u98 98),(R Z164 u3 3)⟩,⟨(R u21 Z1044 21),Z5334,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨Z2787,Z6869,Z2787,Z2787⟩⟩,⟨⟨Z378,Z4768,Z7778,Z378⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5486,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2211,(R Z6312 u98 98),Z2211,Z2211⟩,⟨(R u57 Z3106 57),(R Z7171 u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z593,Z5007,Z593,Z593⟩,⟨(R u32 Z1535 32),Z5668,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R Z6554 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3357,Z7313,Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5158,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5832,Z1796,Z1796⟩,⟨(R u113 Z2604 113),Z6755,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3579,Z7464,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z189,Z3873,Z7611,Z189⟩,⟨(R (R Z1142 u70 70) u85 85),Z5374,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2020,(R Z6158 u122 122),Z2020,Z2020⟩,⟨(R Z2837 u127 127),Z7074,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z496,Z4806,Z7802,Z496⟩,⟨(R u89 Z1339 89),Z5537,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2243 48),(R Z6340 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u127 127),Z7214,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z646,Z5062,Z646,Z646⟩,⟨(R u32 Z1578 32),Z5721,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R Z6592 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,Z7362,Z3424,Z3424⟩⟩,⟨⟨Z929,Z5203,Z929,Z929⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,⟨Z2664,Z6785,Z2664,Z2664⟩,⟨Z3639,Z7485,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,Z7532,(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z986 u81 81),Z5265,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5976,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z6813,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z309,Z4392,(R (R Z7738 u98 98) u122 122),Z309⟩,⟨Z1193,(R Z5416 u127 127),Z1193,Z1193⟩,⟨(R (R Z2105 u9 9) u33 33),Z6220,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 Z2947 57),Z7100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4867 u127 127),(R Z7837 u122 122),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5573,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,Z6400,Z2311,Z2311⟩,⟨Z3264,(R Z7262 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z718 u70 70),(R Z5101 u127 127),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1648 96),Z5765,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),(R Z6644 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3464,Z7410,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7551,(R u65 Z129 65)⟩,⟨Z1027,Z5305,Z1027,Z1027⟩,⟨(R u6 Z1931 6),(R Z6018 u122 122),(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2773,(R Z6853 u122 122),Z2773,Z2773⟩⟩,⟨⟨Z347,Z4745,(R Z7758 u98 98),Z347⟩,⟨(R u32 Z1221 32),Z5462,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2162,Z6274,Z2162,Z2162⟩,⟨(R (R u123 (R Z3051 u121 121) 123) u127 127),Z7151,(R (R u123 (R Z3051 u121 121) 123) u127 127),(R (R u123 (R Z3051 u121 121) 123) u127 127)⟩⟩,⟨⟨(R Z564 u73 73),Z4923,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1498 89),Z5618,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2335,Z6446,Z2335,Z2335⟩,⟨Z3325,(R Z7287 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z761,Z5140,Z761,Z761⟩,⟨(R (R Z1733 u33 33) u50 50),Z5800,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6733,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3512,(R (R Z7450 u98 98) u122 122),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z174,Z3831,Z7597,Z174⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5338,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1989,Z6134,Z1989,Z1989⟩,⟨Z2807,(R Z6875 u122 122),Z2807,Z2807⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4774,(R Z7784 u122 122),(R (R Z405 u70 70) u104 104)⟩,⟨Z1307,Z5501,Z1307,Z1307⟩,⟨Z2219,Z6320,Z2219,Z2219⟩,⟨(R u57 Z3112 57),Z7194,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z614,(R Z5020 u127 127),Z614,Z614⟩,⟨(R u96 Z1549 96),(R Z5692 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R Z6566 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,(R Z7317 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z5164 u127 127),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1800,(R Z5837 u127 127),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6759,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,Z7469,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z193,Z3877,(R Z7615 u122 122),Z193⟩,⟨(R (R Z1146 u70 70) u85 85),Z5379,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z2025 u104 104),Z6170,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2841,Z7078,Z2841,Z2841⟩⟩,⟨⟨Z500,Z4815,(R Z7809 u122 122),Z500⟩,⟨(R (R Z1386 u25 25) u59 59),(R Z5541 u127 127),(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨(R u48 Z2255 48),Z6352,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,Z7220,Z3163,Z3163⟩⟩,⟨⟨Z653,Z5066,Z653,Z653⟩,⟨(R u96 Z1599 96),Z5730,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),Z6604,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,Z7369,Z3434,Z3434⟩⟩,⟨⟨(R Z933 u81 81),Z5217,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1839,Z5875,Z1839,Z1839⟩,⟨Z2670,Z6789,Z2670,Z2670⟩,⟨Z3645,Z7493,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39933 ok39933)

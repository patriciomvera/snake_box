import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s42779 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 134149814779916) (lf 90117)) (node (lf 161630893957154) (lf 981883680853491747) (lf 137453047332946) (lf 161630893957154)) (node (lf 581699) (lf 9297996769550045495326) (lf 581699) (lf 581699)) (node (lf 2105553) (lf 1157560353694859278) (lf 2105553) (lf 2105553))) (node (node (lf 24740152582149) (lf 3326259) (lf 8560181040999756775438) (lf 24740152582149)) (node (lf 1564839) (lf 8043483056850111528976) (lf 1564839) (lf 1564839)) (node (lf 12322920488879339913230) (lf 9371909852132142661672) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138553767592108) (lf 11141390374) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10537345171) (lf 3195235) (lf 6125057707475405668378) (lf 10537345171)) (node (lf 34638307680279) (lf 6863008534118911098904) (lf 34638307680279) (lf 34638307680279)) (node (lf 47834326425623) (lf 9371909862027747311674) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 1157560360539963508) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 981863889644052496) (lf 8781596025174830497828) (lf 1286173)) (node (lf 9224227824150620029082) (lf 6863008536317934354460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869909) (lf 1157502079175065608) (lf 6241869909) (lf 6241869909)) (node (lf 139105067032763) (lf 9076689871766028861448) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 11074084997) (lf 3293463) (lf 747675606019391502) (lf 11074084997)) (node (lf 57727112241161) (lf 1144016568389754938) (lf 9003056051943247773766) (lf 57727112241161)) (node (lf 127007486173319) (lf 9371927861033094037534) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577798375) (lf 141301337702422) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907479523460) (lf 3506497) (lf 1071941381091704854) (lf 774704907479523460)) (node (lf 1450157) (lf 9371846788543219826704) (lf 1450157) (lf 1450157)) (node (lf 7583965261) (lf 7896107282434980642868) (lf 7583965261) (lf 7583965261)) (node (lf 16040911055) (lf 891810593559330866) (lf 16040911055) (lf 16040911055))) (node (node (lf 810733705035399300) (lf 3408241) (lf 7305712378589747757082) (lf 810733705035399300)) (node (lf 9076653869361651925158) (lf 7896107267041817853976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621101266) (lf 9150539933640156676168) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775440055) (lf 639585915353808904) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 34636696870935) (lf 756690503801831452) (lf 127554489745446) (lf 34636696870935)) (node (lf 12685058221) (lf 8043708243428550230044) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1157559253780561928) (lf 14832803997) (lf 14832803997)) (node (lf 16980599029) (lf 6567680478356856487948) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 22541666230281) (lf 3473693) (lf 9224065669270903930894) (lf 22541666230281)) (node (lf 101716168319113) (lf 1117005965339246659) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 7600878305864728363048) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 1157522971104264218) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 13892722831) (lf 3457357) (lf 1107976775717404694) (lf 13892722831)) (node (lf 133602945179827) (lf 6862900447727854010392) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033618231379) (lf 7822320307239519846454) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 14093918290) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573015638421454856) (lf 3449251) (lf 9003056027753991962650) (lf 10330573015638421454856)) (node (lf 12416639157) (lf 9372062965723380514840) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9298122896727891165262) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393817) (lf 1125974681820774408) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270367) (lf 837756396606275614) (lf 9224471006431507546150) (lf 270367)) (node (lf 17114325179) (lf 7527028273677414498334) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 17248124940) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099197104318) (lf 6567734521552385032204) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110511187435657) (lf 3326247) (lf 9076545759876487626766) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 1080983764853276707) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1495245659191222284) (lf 7822320299542938452008) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9150666052578913616040) (lf 11007172644) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 82209907429036952849072140) (lf 3359063) (lf 1044943972181000214) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 7527028270378879615000) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230546) (lf 9298239977124063477814) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664576213) (lf 1107994370789785670) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738740763) (lf 3359103) (lf 8781451909986754379812) (lf 50031738740763)) (node (lf 67624193450011) (lf 9371657643955939688476) (lf 67624193450011) (lf 67624193450011)) (node (lf 12765570287955625000986) (lf 9372026973210245202010) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 69827377979499) (lf 8560090965708674318344) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10773132748219717271556) (lf 1144001175226966046) (lf 9076743938051301589042) (lf 10773132748219717271556)) (node (lf 1564861) (lf 6863008537417445982238) (lf 1564861) (lf 1564861)) (node (lf 1056857) (lf 738668412871671822) (lf 1056857) (lf 1056857)) (node (lf 3252619) (lf 7748380185467472363532) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 8560181039900245147660) (lf 548875)) (node (lf 11342766215) (lf 981884780365135907) (lf 137454523727976) (lf 11342766215)) (node (lf 12027664488512367419458) (lf 7896107270340352737310) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 194620672196642) (lf 90170758299670) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 42334217707533) (lf 3408183) (lf 9224317870850037137422) (lf 42334217707533)) (node (lf 1958079) (lf 7526983229984559317008) (lf 1958079) (lf 1958079)) (node (lf 14966972615) (lf 9298275998224501112872) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574799) (lf 945847192018108454) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295474323) (lf 3342691) (lf 8560027925209495666714) (lf 14295474323)) (node (lf 65425170161687) (lf 7822239225953552613400) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426780905495) (lf 9371927876426256826426) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 5239505895649074839560) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164982626875817996) (lf 1134986279256612880) (lf 9003083054849314373668) (lf 10478164982626875817996)) (node (lf 4094124061) (lf 9371765730346996776988) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 725164211529007112) (lf 6241820749) (lf 6241820749)) (node (lf 1144052860663513306) (lf 9002956938666584981512) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 1044913185855029262) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 981894675969933347) (lf 8781695129655400267858) (lf 89464347826477860678582280)) (node (lf 1035941177416278150) (lf 7379472340983537303592) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911047) (lf 141303216979990) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707908) (lf 3211591) (lf 11006148630) (lf 918828892453707908)) (node (lf 11879686313) (lf 9372080975723843518480) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9371873829932193398836) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913489) (lf 1157552659529269298) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087519223940) (lf 3506545) (lf 108861986488346) (lf 954862087519223940)) (node (lf 1107989974220161190) (lf 7600977376260437671960) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 9150548940839411433544) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 78074452492296) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 52231030431771) (lf 954848888547205148) (lf 137450094542886) (lf 52231030431771)) (node (lf 16980091053) (lf 8855419025868775440412) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 725157614727577612) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8559928838321111941132) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205152083120300036) (lf 3408159) (lf 7305649321597894688782) (lf 9740205152083120300036)) (node (lf 6789194545579406164104) (lf 1117009263874179139) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044949476249747592) (lf 8855256902879259574312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608430249) (lf 1157533966220705818) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892837519) (lf 3440975) (lf 945853783786012694) (lf 13892837519)) (node (lf 1089973376620331187) (lf 7822131139562495524888) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410953392339) (lf 9371846809433940754486) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 15973228654) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393353) (lf 3187075) (lf 9076897047244492931098) (lf 12416393353)) (node (lf 12416622761) (lf 6641539521041959993372) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 9372062995410194464846) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445145505848) (lf 7305604282303086018568) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319071) (lf 927828389891956766) (lf 127555295051826) (lf 1319071)) (node (lf 1564831) (lf 8043537107742221467678) (lf 1564831) (lf 1564831)) (node (lf 17114587351) (lf 1157552656979132428) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 9076491715581447454732) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7379382255801213173892) (lf 3506473) (lf 7748434229762512535566) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 1144034160575987747) (lf 12684992677) (lf 12684992677)) (node (lf 1810637) (lf 9150485872852442087464) (lf 1810637) (lf 1810637)) (node (lf 16175112365) (lf 1157540563961659428) (lf 16175112365) (lf 16175112365))) (node (node (lf 114908697043081) (lf 3391835) (lf 1044950569250865174) (lf 114908697043081)) (node (lf 103915996995749) (lf 8043537104443686584344) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771155) (lf 9372080996614564446262) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028021) (lf 1157555960211685458) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10404369013426501148682) (lf 684626312694005776) (lf 115459727441956) (lf 10404369013426501148682)) (node (lf 11585104751533025091610) (lf 6862945485923151052828) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439131) (lf 9372063014101892137072) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732002875) (lf 9224173752363426136072) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 95119098552453) (lf 963862685005709347) (lf 9224443991430813040690) (lf 95119098552453)) (node (lf 2105535) (lf 7896026205547059920926) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 801729253887852558) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 9224119711366920847372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 8560235083095773691916) (lf 1204359)) (node (lf 12282290311) (lf 1144014369366392867) (lf 135256305746036) (lf 12282290311)) (node (lf 118211393167559) (lf 8043699237328807100446) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242229476) (lf 141298384551958) (lf 16242229476) (lf 16242229476))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 9224416950041839468558) (lf 81000834017446539126980612)) (node (lf 1071961176731336846) (lf 7379517363785671557136) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14966972559) (lf 7896107278036934131756) (lf 14966972559) (lf 14966972559)) (node (lf 1648386740300103758) (lf 1071947981584711718) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 14295474329) (lf 3342697) (lf 6567788572444494970906) (lf 14295474329)) (node (lf 93696104730989123407757334) (lf 9297978751853001097240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 9298276008120105762874) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537855774774) (lf 76974940848136) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12684861595) (lf 900803493190197272) (lf 97867675353126) (lf 12684861595)) (node (lf 8389107765) (lf 8043618171436002656284) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 10805641224) (lf 6241755165) (lf 6241755165)) (node (lf 1144052310303523002) (lf 9003056017858387312648) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 13355835527) (lf 3195163) (lf 1125977980355657742) (lf 13355835527)) (node (lf 92919941079177) (lf 1144024264971190339) (lf 9224480037820018114642) (lf 92919941079177)) (node (lf 57729259986953) (lf 7600869298665473605672) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 137449758998550) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794827) (lf 3342663) (lf 1071946878649925654) (lf 43432789794827)) (node (lf 16174686353) (lf 6862891440528599253016) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 9372080995515052818484) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 1157560356110778418) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47832447000599) (lf 3211639) (lf 134150754304026) (lf 47832447000599)) (node (lf 3825655833) (lf 9150512885654113337368) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9372026963314640552008) (lf 5973401625) (lf 5973401625)) (node (lf 9372063017957968363734) (lf 8781289765007005958152) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86441664369572614550798350) (lf 1080949679992627228) (lf 9224263840848648126502) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 9372026939125384740892) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 725164211797442572) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634616894) (lf 693631310174011404) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110510650499207) (lf 3260709) (lf 9076536752677232869390) (lf 110510650499207)) (node (lf 8560118009301034123400) (lf 981902372551442499) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14698537165) (lf 7600896320263237877800) (lf 14698537165) (lf 14698537165)) (node (lf 136905372803241) (lf 1107974029354909722) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175854093) (lf 3227987) (lf 13288128534) (lf 26939175854093)) (node (lf 1482805) (lf 9150296712871999160344) (lf 1482805) (lf 1482805)) (node (lf 120410953375891) (lf 9371900852629469298742) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 16510099574) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 3342715) (lf 91270471270436) (lf 1269787)) (node (lf 16711622825) (lf 7526983236581629083676) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 9298140915524447191126) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456441) (lf 7748371176069194350600) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 981871586225446942) (lf 137450899849266) (lf 303139)) (node (lf 516153) (lf 6862963501421172195358) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 1157560353560641548) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 90169349013516) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7379454317793767399556) (lf 3440941) (lf 9224173755661961019406) (lf 7379454317793767399556)) (node (lf 1548461) (lf 1144046255204073539) (lf 1548461) (lf 1548461)) (node (lf 14832738445) (lf 8855364989270316662824) (lf 14832738445) (lf 14832738445)) (node (lf 16980418765) (lf 1098968479837356068) (lf 16980418765) (lf 16980418765))) (node (node (lf 7674638256168252850312) (lf 3375457) (lf 1108013059601661974) (lf 7674638256168252850312)) (node (lf 16443154611) (lf 9371702677753190219800) (lf 16443154611) (lf 16443154611)) (node (lf 16443449557) (lf 9150485882748046737466) (lf 16443449557) (lf 16443449557)) (node (lf 139104664330421) (lf 1126015366369067090) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102814874558611) (lf 756683906732064784) (lf 135250937036836) (lf 102814874558611)) (node (lf 12819325107) (lf 8043537106642709839900) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066907) (lf 10805583894) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243499579) (lf 130851011411976) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125906229502117) (lf 1116985074618228776) (lf 130855172161606) (lf 125906229502117)) (node (lf 2105533) (lf 7379535385880762466334) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 891801246435426318) (lf 1826977) (lf 1826977)) (node (lf 3449251) (lf 8560090967907697573900) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483101701) (lf 3522833) (lf 9224416948942327840780) (lf 2483101701)) (node (lf 1384489) (lf 963872580610580538) (lf 9002956972751445442630) (lf 1384489)) (node (lf 118210990497927) (lf 8043744273325080887326) (lf 118210990497927) (lf 118210990497927)) (node (lf 2007269) (lf 2105366) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 3375425) (lf 738675003700232214) (lf 95118293049477)) (node (lf 7583703085) (lf 8043618164838932889616) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 7379517383576880857140) (lf 5436465225) (lf 5436465225)) (node (lf 17114734831) (lf 1157560355305472038) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147990661) (lf 3285391) (lf 8781397861293667696666) (lf 12147990661)) (node (lf 105015642841255) (lf 7896044216647034552344) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116164807) (lf 8855365006862502707272) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672231) (lf 8781280757807751200776) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14832607389) (lf 981868287690563608) (lf 9076599816266155704358) (lf 14832607389)) (node (lf 12685107381) (lf 9371783744745506291740) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 1157540562082611208) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227619388) (lf 9076897037348888281096) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13745036271621) (lf 3326235) (lf 7748326143371455447054) (lf 13745036271621)) (node (lf 128105521160359) (lf 1135019264605519939) (lf 9224471046013926146158) (lf 128105521160359)) (node (lf 12101532535098593320968) (lf 9150395800859894513704) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129453998121) (lf 1157515274522755098) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014782356905994) (lf 3490121) (lf 11140382742) (lf 1216014782356905994)) (node (lf 1378131176279400482) (lf 6198817661073102192664) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948553) (lf 8855274924974350483510) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 13288611910) (lf 16174948529) (lf 16174948529))) (node (node (lf 1252047979033067543) (lf 3309943) (lf 8781541976481743814682) (lf 1252047979033067543)) (node (lf 8120639541) (lf 8043744270026546003992) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 9372026965513663807564) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957162926262) (lf 738665108095549448) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 999903581619609754) (lf 756691603313459230) (lf 9224317884044176670758) (lf 999903581619609754)) (node (lf 8523341855) (lf 6641584558137745408030) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 747686058225090572) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388959) (lf 1098955282677153804) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 92918464454789) (lf 3211559) (lf 7305658328797149446158) (lf 92918464454789)) (node (lf 1417261) (lf 1135024762163740707) (lf 1417261) (lf 1417261)) (node (lf 1786062) (lf 8855274917277769089064) (lf 1786062) (lf 1786062)) (node (lf 9150666052579048063144) (lf 747687708901818404) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361882121) (lf 3391829) (lf 16375513110) (lf 44531361882121)) (node (lf 11363464596172608782372) (lf 6641584554839210524696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1089990970819895442) (lf 9371909859828724056118) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528305913909) (lf 1157540566243360838) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 32437539397643) (lf 3441021) (lf 9076545771971115532324) (lf 32437539397643)) (node (lf 67624059232307) (lf 8043492070646436053020) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626206978075) (lf 9298276023513268551766) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854497302812229816) (lf 9224119709167897591816) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139809902597) (lf 1116979577059827742) (lf 9076689894855773044786) (lf 29139809902597)) (node (lf 466993) (lf 8855211861385427648542) (lf 466993) (lf 466993)) (node (lf 761945) (lf 725164211931660302) (lf 761945) (lf 761945)) (node (lf 3187075) (lf 9224110704167666089996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 3162419) (lf 130851414065166) (lf 1155085)) (node (lf 11611185293) (lf 7895891089861657165840) (lf 11611185293) (lf 11611185293)) (node (lf 61029271330831) (lf 8043744278822639026216) (lf 61029271330831) (lf 61029271330831)) (node (lf 138554573095116) (lf 1125990077601628196) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1728659) (lf 3490145) (lf 1126030756914511894) (lf 1728659)) (node (lf 16443154597) (lf 6715425574329711493144) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587207) (lf 9150512904345811009594) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618382004) (lf 1157560359734657128) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 981871590655615122) (lf 918813493921603600) (lf 8781541981979301953572) (lf 981871590655615122)) (node (lf 12550824091) (lf 8043555121041219354652) (lf 12550824091) (lf 12550824091)) (node (lf 14698569883) (lf 141303619682337) (lf 14698569883) (lf 14698569883)) (node (lf 13946306040904549089338) (lf 7748524298456525225992) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1026919682362613892) (lf 963864884029186092) (lf 127557442535506) (lf 1026919682362613892)) (node (lf 1450145) (lf 7896044219945569435678) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 1157555955648282638) (lf 1810593) (lf 1810593)) (node (lf 3383707) (lf 108861046964236) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 135249326424076) (lf 286725)) (node (lf 1324087979945549858) (lf 1144013269854871604) (lf 130857453863016) (lf 1324087979945549858)) (node (lf 680003) (lf 9371783745845017919518) (lf 680003) (lf 680003)) (node (lf 1712289) (lf 1157562552718147598) (lf 1712289) (lf 1712289))) (node (node (lf 42332338626565) (lf 3391797) (lf 9224263827654508593166) (lf 42332338626565)) (node (lf 1368207) (lf 6346391609265000529936) (lf 1368207) (lf 1368207)) (node (lf 14027448519) (lf 9150566937645734903848) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 17248337958) (lf 1957999) (lf 1957999))) (node (node (lf 12147957907) (lf 3228003) (lf 90170288537626) (lf 12147957907)) (node (lf 30239992635415) (lf 7379517368183718068248) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 8855419042361449857082) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 1157562559563251828) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025421) (lf 981863889644314640) (lf 9076743930354720194596) (lf 33537051025421)) (node (lf 1548349) (lf 7896026204447548293148) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 1157503178686709768) (lf 6241869901) (lf 6241869901)) (node (lf 140204578857179) (lf 9224263824355973709832) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 1155205) (lf 3326231) (lf 801718802353143822) (lf 1155205)) (node (lf 57727112224777) (lf 927851479636181059) (lf 9076843028238220197958) (lf 57727112224777)) (node (lf 127008023044231) (lf 9372026940224896368670) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 127554154201110) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095555379332) (lf 3522881) (lf 1125984577425457174) (lf 918820095555379332)) (node (lf 1450153) (lf 8043744265628499492880) (lf 1450153) (lf 1450153)) (node (lf 5436448785) (lf 9298059832039456702516) (lf 5436448785) (lf 5436448785)) (node (lf 17114718415) (lf 1157533967831318578) (lf 17114718415) (lf 17114718415))) (node (node (lf 954848893111255172) (lf 3441009) (lf 8781451904489196240922) (lf 954848893111255172)) (node (lf 1107989974287311026) (lf 9150485864056349065240) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1108004270019068102) (lf 9371900862525073948744) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775308983) (lf 5682236760618164142088) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915351) (lf 837755297094647836) (lf 130853024677926) (lf 52228882915351)) (node (lf 12685058205) (lf 8043735265026314502172) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1107974028146950152) (lf 16980353229) (lf 16980353229)) (node (lf 16980549821) (lf 78074720927756) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 40133852274697) (lf 3490077) (lf 6125057700878335901710) (lf 40133852274697)) (node (lf 128105521160357) (lf 1144027563506122819) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 7822239234749645635624) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361843598065704) (lf 10805788698) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10671480967) (lf 3490125) (lf 1125991174495322134) (lf 10671480967)) (node (lf 133602810945683) (lf 7379409281792660979736) (lf 133602810945683) (lf 133602810945683)) (node (lf 1522263958689046594) (lf 7896107283534492270646) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16443662515) (lf 17248698450) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028833030774806) (lf 3473785) (lf 9003083049351756234778) (lf 10330573028833030774806)) (node (lf 12416639145) (lf 9372080980121890029592) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 9371909873022863589454) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393785) (lf 6051225685288554807304) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270365) (lf 900806791725080606) (lf 9224480013630762303526) (lf 270365)) (node (lf 1564855) (lf 7600815249972386922526) (lf 1564855) (lf 1564855)) (node (lf 17114587355) (lf 891801246301208588) (lf 17114587355) (lf 17114587355)) (node (lf 9445881518900173848766) (lf 84671790792716) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261177481) (lf 3375401) (lf 9224119712466432475150) (lf 110512261177481)) (node (lf 11879686309) (lf 1117012562409111587) (lf 11879686309) (lf 11879686309)) (node (lf 1495245659191222284) (lf 7896107275837910876200) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 8255299691) (lf 17248321572) (lf 8255299691) (lf 8255299691))) (node (node (lf 82209907429036952849072136) (lf 3408215) (lf 1071965570347876374) (lf 82209907429036952849072136)) (node (lf 101716973740197) (lf 7600815246673852039192) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531274456747122770) (lf 9372026953419035902006) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 139104664576181) (lf 1157560357452955718) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10404224882845128286218) (lf 3383707) (lf 9076599815166644076580) (lf 10404224882845128286218)) (node (lf 67623924949019) (lf 6346436651858344083484) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357961242) (lf 9372063002007264231514) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827377979483) (lf 8781451894593591590920) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10773132750418740527108) (lf 900812289283219496) (lf 9224317890641246437426) (lf 10773132750418740527108)) (node (lf 1564857) (lf 7379517371482252951582) (lf 1564857) (lf 1564857)) (node (lf 1056849) (lf 1157515273717448718) (lf 1056849) (lf 1056849)) (node (lf 3260675) (lf 8781397853597086302220) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1161964990027087876) (lf 3260687) (lf 8781541968785162420236) (lf 1161964990027087876)) (node (lf 15503532199) (lf 1116992771199516707) (lf 134156391448686) (lf 15503532199)) (node (lf 1468216364308684866) (lf 8043681222930297585694) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1892581) (lf 90168610816022) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932933) (lf 3424567) (lf 8781695092272004923406) (lf 42333143932933)) (node (lf 1958031) (lf 7895918111459421437968) (lf 1958031) (lf 1958031)) (node (lf 16040714439) (lf 9372062974519473537064) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324303) (lf 1157540564095877158) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295670931) (lf 3178857) (lf 8781388854094412939290) (lf 14295670931)) (node (lf 65424633159703) (lf 7896026202248525037592) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 9150666026733141884986) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1684415537923154006) (lf 5682227753418909384712) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10478164998020239958042) (lf 1143993478645571600) (lf 9076870031144286797860) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 7379535384781250838556) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 738678858701897736) (lf 8389369941) (lf 8389369941)) (node (lf 1144052860663513274) (lf 9076743914961557405704) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 1071934784021905422) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 1080973869248479299) (lf 9003056058540317540434) (lf 89464347826477860678565896)) (node (lf 1035945575462789254) (lf 7600833269868454576168) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911015) (lf 141303619682326) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3227975) (lf 891802890870751254) (lf 1171471)) (node (lf 11879686289) (lf 5829873772398985314328) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 9150666023434607001652) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 1157555958064201778) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087519273092) (lf 3539313) (lf 115459056353306) (lf 954862087519273092)) (node (lf 1515577) (lf 7822347312344609701912) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 9298122893429356281928) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323383) (lf 7305550239107557474312) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 34636696838159) (lf 963856087936163868) (lf 7748524314949199642662) (lf 34636696838159)) (node (lf 16980091037) (lf 9150566931048665137180) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 1157503178955145228) (lf 6376087639) (lf 6376087639)) (node (lf 69827243729007) (lf 8781289767206029213708) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9740205152083657170948) (lf 3490079) (lf 7748371179367729233934) (lf 9740205152083657170948)) (node (lf 8560118009301034123428) (lf 1135023662652096579) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296258696) (lf 9150404808059149271080) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835899561) (lf 1157552657918656538) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927828394321764486) (lf 3457359) (lf 1071954575231434774) (lf 927828394321764486)) (node (lf 1089971177462849682) (lf 7895918115857467949080) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133605092925651) (lf 7896134305132256542774) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 17248927854) (lf 16846315731) (lf 16846315731))) (node (node (lf 14563877001) (lf 3219847) (lf 9224470999834437779482) (lf 14563877001)) (node (lf 12416622745) (lf 6715326497336932417564) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 9372081009808703979598) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955257345633878072) (lf 8559982879317617229832) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319069) (lf 954849988058832926) (lf 130853829984306) (lf 1319069)) (node (lf 2089151) (lf 8855193846986918133790) (lf 2089151) (lf 2089151)) (node (lf 14967038111) (lf 1098966829160628236) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 9224065668171392303116) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7379454313395251101828) (lf 3522857) (lf 8560090969007209201678) (lf 7379454313395251101828)) (node (lf 11611185293) (lf 1144034160575987779) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 9298059825442386935848) (lf 14832738445) (lf 14832738445)) (node (lf 16980517069) (lf 1044925284308811812) (lf 16980517069) (lf 16980517069))) (node (node (lf 6493974569610265067656) (lf 3490139) (lf 1126015363751493654) (lf 6493974569610265067656)) (node (lf 12685058227) (lf 8855193843688383250456) (lf 12685058227) (lf 12685058227)) (node (lf 14564368595) (lf 7896107285733515526202) (lf 14564368595) (lf 14564368595)) (node (lf 136905641205941) (lf 1157559258746617938) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 87421711769747) (lf 702640711203520528) (lf 127554355527716) (lf 87421711769747)) (node (lf 12685107379) (lf 7379454319987958022172) (lf 12685107379) (lf 12685107379)) (node (lf 16846135515) (lf 9372081028500401651824) (lf 16846135515) (lf 16846135515)) (node (lf 68727731871803) (lf 108860778528776) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125905692598437) (lf 963862685005930536) (lf 9224480020227832070194) (lf 125905692598437)) (node (lf 1548473) (lf 8043600158137004769310) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 1157522970298957838) (lf 1827033) (lf 1827033)) (node (lf 3326211) (lf 97865930522636) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 9798992004) (lf 3440913) (lf 8781596011980690964492) (lf 9798992004)) (node (lf 15503646887) (lf 1144014369366499382) (lf 137455329034356) (lf 15503646887)) (node (lf 127007486189767) (lf 7896134291938117009438) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908965) (lf 97867339808790) (lf 1908965) (lf 1908965))) (node (node (lf 95118293082253) (lf 3391803) (lf 9076897040647423164430) (lf 95118293082253)) (node (lf 1450033) (lf 7527091316375616405520) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 9150485875051465343020) (lf 16040714383) (lf 16040714383)) (node (lf 132507192058063) (lf 1157555957258895398) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147957893) (lf 3211631) (lf 91269800181786) (lf 12147957893)) (node (lf 101717107957927) (lf 9371765728147973521432) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 9372062984415078187066) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672243) (lf 7305541231908302716936) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14832345243) (lf 918817891968114712) (lf 7305712385186817523750) (lf 14832345243)) (node (lf 4094009373) (lf 8855274910680699322396) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 9127862280) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 9076842994153359736840) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3244315) (lf 6051225688587089690638) (lf 13356032135)) (node (lf 128104447402149) (lf 954875276826345539) (lf 9076870068527682142312) (lf 128104447402149)) (node (lf 12101532535098593321030) (lf 7822230227550390878248) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1908841) (lf 141304022384662) (lf 1908841) (lf 1908841))) (node (node (lf 1215988393138315274) (lf 3375433) (lf 1107975676205760534) (lf 1215988393138315274)) (node (lf 1466419) (lf 7379400274593406222360) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 7379535399074901999670) (lf 14027432137) (lf 14027432137)) (node (lf 16175194345) (lf 1157562555134066738) (lf 16175194345) (lf 16175194345))) (node (node (lf 47832447049751) (lf 3228023) (lf 135250265948186) (lf 47832447049751)) (node (lf 8120639543) (lf 9298086838244058185752) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 9372062992111659581512) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 9002650693891923230728) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86441664369572614550765582) (lf 1116978477548462108) (lf 8781596026274342125606) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 9372062967922403770396) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 1157509776025010188) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711704186097745982) (lf 738667307118805004) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92919001325703) (lf 3309861) (lf 9224110705267177717774) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 1080981565829988419) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14631420108) (lf 7822257249148155150376) (lf 14631420108) (lf 14631420108)) (node (lf 132506789159081) (lf 1157560354500165658) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854089) (lf 3277139) (lf 14093533206) (lf 26939175854089)) (node (lf 31339638579237) (lf 9297870665461944008728) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089990970954121427) (lf 8855401025763917086774) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2007157) (lf 17248993398) (lf 2007157) (lf 2007157))) (node (node (lf 17044376608779) (lf 3375485) (lf 7305658340891777351716) (lf 17044376608779)) (node (lf 16711622809) (lf 7600770212876601507868) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 9371927891819419615318) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905641107641) (lf 9076536749378697986056) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 319523) (lf 981871586225709086) (lf 7748524321546269409330) (lf 319523)) (node (lf 516145) (lf 7379472335485979164702) (lf 516145) (lf 516145)) (node (lf 778333) (lf 1157562552583929868) (lf 778333) (lf 778333)) (node (lf 2105593) (lf 7748371178268217606156) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1006739467) (lf 3457325) (lf 108861181181966) (lf 1006739467)) (node (lf 1417357) (lf 1144050653250650147) (lf 1417357) (lf 1417357)) (node (lf 1695823) (lf 9150512894450206359592) (lf 1695823) (lf 1695823)) (node (lf 16980418733) (lf 1157559255659610148) (lf 16980418733) (lf 16980418733))) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 1126027458379579414) (lf 7674638256168252833928)) (node (lf 12416622757) (lf 7379472332187444281368) (lf 12416622757) (lf 12416622757)) (node (lf 16443482325) (lf 8043699252721969889338) (lf 16443482325) (lf 16443482325)) (node (lf 134705544077493) (lf 1157562557281550418) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 120409073885339) (lf 819734301515366416) (lf 137449960325156) (lf 120409073885339)) (node (lf 138001528610995) (lf 9150341751067296202780) (lf 138001528610995) (lf 138001528610995)) (node (lf 16846151899) (lf 2105377) (lf 16846151899) (lf 16846151899)) (node (lf 67627146502203) (lf 134149546344456) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 810742502202318980) (lf 1144006672785104936) (lf 134153707094086) (lf 810742502202318980)) (node (lf 1515697) (lf 7527109338470707314718) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 1157533965415399438) (lf 1810649) (lf 1810649)) (node (lf 3482023) (lf 8781451896792614846476) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 2483134469) (lf 3211543) (lf 9076870017950147264524) (lf 2483134469)) (node (lf 26940786663461) (lf 981886979388424227) (lf 9076743949046417866822) (lf 26940786663461)) (node (lf 127007083520135) (lf 8855419026968287068190) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876133) (lf 108862456250390) (lf 1876133) (lf 1876133))) (node (node (lf 112710479093893) (lf 3408193) (lf 747682203089190934) (lf 112710479093893)) (node (lf 3288670225) (lf 7896107262643771342864) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 9371765743541136310324) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 1157562554328760358) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474309) (lf 3309935) (lf 9076545766473557393434) (lf 14295474309)) (node (lf 135801968418983) (lf 8043618169236979400728) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 9150512912042392404040) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 9002641686692668473352) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615939724) (lf 1116976278525206552) (lf 9224173768856100552742) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 7896107269240841109532) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1157552656710696968) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 639588114377064460) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 22541129293829) (lf 3375389) (lf 8559982882616152113166) (lf 22541129293829)) (node (lf 128104447402121) (lf 1144026463994478659) (lf 9224480053213180903534) (lf 128104447402121)) (node (lf 128107132035271) (lf 9297969753449839362088) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 747686059164614682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956871) (lf 3539273) (lf 891803990382395414) (lf 9731956871)) (node (lf 1378133375302656034) (lf 6346391613663047041048) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027399313) (lf 9150422830154240180278) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 17248600134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1252047979033116695) (lf 3342711) (lf 9076689881661633511450) (lf 1252047979033116695)) (node (lf 3825541145) (lf 9150548914451132366872) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 9372062994310682837068) (lf 5973286937) (lf 5973286937)) (node (lf 9372058511608756486326) (lf 801715503818260488) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8191210140627843104910) (lf 810734798842003486) (lf 9003083055948826001446) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 6715371534432717832222) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 801729253753634828) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099734106334) (lf 1107962482066112524) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110510650499205) (lf 3227943) (lf 7748380186566983991310) (lf 110510650499205)) (node (lf 11068316686594672459788) (lf 1135024762163740739) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679437) (lf 9150422822457658785832) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 747687706754334756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44533509398537) (lf 3424597) (lf 16509747222) (lf 44533509398537)) (node (lf 93091568025198314593337380) (lf 6715371531134182948888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089990970954113170) (lf 9298140897932261146678) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727329169461) (lf 1157552660871446598) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 3473789) (lf 9224119724561060380708) (lf 50031738724379)) (node (lf 67624059232283) (lf 8855148809891132719132) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626341195803) (lf 9372062999808240975958) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854497302006923448) (lf 97865662087176) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29140078338053) (lf 1116979577060089886) (lf 9224263847445717893170) (lf 29140078338053)) (node (lf 1056825) (lf 6862999530218191224862) (lf 1056825) (lf 1056825)) (node (lf 761937) (lf 1157509776159227918) (lf 761937) (lf 761937)) (node (lf 3195139) (lf 6567788564747913576460) (lf 3195139) (lf 3195139)))) (node (node (node (lf 15944059559947) (lf 3195187) (lf 134149948997646) (lf 15944059559947)) (node (lf 1450151) (lf 5829873768000938803216) (lf 1450151) (lf 1450151)) (node (lf 12322920488879407095878) (lf 8855401018067335692328) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 138554573095084) (lf 1157562554194542628) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 12013756563) (lf 3514795) (lf 1108019656671526934) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 7379508360984463310872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 8043735281518988918842) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150688575524852891828) (lf 1157562558757945448) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 981886983952629915) (lf 927820693310562320) (lf 9076689887159191650340) (lf 981886983952629915)) (node (lf 16845856947) (lf 9297933718055750565916) (lf 16845856947) (lf 16845856947)) (node (lf 138003407855771) (lf 134151224172660) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204713140467) (lf 8560181037701221892104) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1026919682631049348) (lf 981879282806915107) (lf 130855977467986) (lf 1026919682631049348)) (node (lf 2105521) (lf 8043618172535514284062) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 1098966829294845966) (lf 1777873) (lf 1777873)) (node (lf 3178761) (lf 115458116829196) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 137448349712396) (lf 548869)) (node (lf 161631833481250) (lf 954863182198366262) (lf 134155988795496) (lf 161631833481250)) (node (lf 1630279) (lf 7527172388865490616350) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 88521021014038) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 24740957921293) (lf 3424565) (lf 8560235084195285319694) (lf 24740957921293)) (node (lf 1958055) (lf 6715326490739862650896) (lf 1958055) (lf 1958055)) (node (lf 16040730831) (lf 9298239969427482083368) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 891803996489564198) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295441555) (lf 3260771) (lf 7305649328194964455450) (lf 14295441555)) (node (lf 65424633258023) (lf 7527091320773662916632) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 9150566947541339553850) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827109511223) (lf 1126035157578367094) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237069837) (lf 1080943082922860560) (lf 9224317882944665042980) (lf 51129237069837)) (node (lf 4094124085) (lf 8043600157037493141532) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 88519813021704) (lf 8389369947) (lf 8389369947)) (node (lf 140204578857147) (lf 8560235080896750436360) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 9529638926) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 954873077803057219) (lf 9076870049835984470086) (lf 89462576903014139050622984)) (node (lf 1035945575865450695) (lf 9372062969021915398174) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257831) (lf 141302814277654) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401540) (lf 3547567) (lf 747687700647411734) (lf 918828891648401540)) (node (lf 1450129) (lf 9372026932528314974224) (lf 1450129) (lf 1450129)) (node (lf 7583965257) (lf 9371846808334429126708) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788341966) (lf 1157540564901183538) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 954862087519273106) (lf 3457393) (lf 9076599809669085937690) (lf 954862087519273106)) (node (lf 1107986675685277862) (lf 9298059816646293913624) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568621101254) (lf 8043744296414825070664) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204310421719) (lf 6051171642093026263048) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 34636696870927) (lf 900805692213452828) (lf 134151559610406) (lf 34636696870927)) (node (lf 16980091061) (lf 8043744272225569259548) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1157560353292206088) (lf 14832738461) (lf 14832738461)) (node (lf 16980353213) (lf 7305550241306580729868) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 40134926016521) (lf 3522845) (lf 6567779558648170446862) (lf 40134926016521)) (node (lf 128104447385737) (lf 963886874261880899) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766045382) (lf 7896026211044618059816) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803303) (lf 17248239642) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124955783) (lf 3359055) (lf 11945787414) (lf 113810124955783)) (node (lf 133603213631667) (lf 7526983234382605828120) (lf 133603213631667) (lf 133603213631667)) (node (lf 1522266157712302146) (lf 8855337975369133785142) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16846348531) (lf 15570575464) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107210760) (lf 3506553) (lf 9076870025646728658970) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 6198817663272125448220) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 9150666037728258162766) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950943320) (lf 6567734519353361776648) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270361) (lf 918821190502998046) (lf 108863597101106) (lf 270361)) (node (lf 12819292319) (lf 7822176178857304195102) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 1157533965281181708) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 7305604284502109274124) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 97866064740366) (lf 110512261243017)) (node (lf 11879686285) (lf 1117012562409111619) (lf 11879686285) (lf 11879686285)) (node (lf 1712333) (lf 8043681228427855724584) (lf 1712333) (lf 1712333)) (node (lf 16980517093) (lf 891802896977936420) (lf 16980517093) (lf 16980517093))) (node (node (lf 82209907429036952849055752) (lf 3424599) (lf 1107994367903711254) (lf 82209907429036952849055752)) (node (lf 12416622771) (lf 7822176175558769311768) (lf 12416622771) (lf 12416622771)) (node (lf 12544308438262711230546) (lf 9298276005921082507318) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 134706483601589) (lf 1157562556476244038) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10404368998033204142090) (lf 3506559) (lf 9224173767756588924964) (lf 10404368998033204142090)) (node (lf 11584834534455804051482) (lf 6641584557038233780252) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765696389844770185242) (lf 9372081016405773746266) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827377979451) (lf 9002812823478508863496) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10773132750418941878276) (lf 927833887450095656) (lf 8781695112063214223410) (lf 10773132750418941878276)) (node (lf 1564849) (lf 7527091324072197799966) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 747686058359308302) (lf 663585) (lf 663585)) (node (lf 3285391) (lf 9002758782482003574796) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 9076689873965052117004) (lf 1106053)) (node (lf 127005875314855) (lf 1116992771199623222) (lf 135255903092846) (lf 127005875314855)) (node (lf 1468220762355195970) (lf 9150485867354883948574) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1990885) (lf 141298250317846) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3473719) (lf 9003056021156922195982) (lf 42334217805837)) (node (lf 16040386703) (lf 8043492064049366286352) (lf 16040386703) (lf 16040386703)) (node (lf 13893165199) (lf 9372080988917983051816) (lf 13893165199) (lf 13893165199)) (node (lf 13503584177088541573198) (lf 1044926383820439590) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10537345157) (lf 3211625) (lf 9076536759274302636058) (lf 10537345157)) (node (lf 93694038668630720082395158) (lf 8043600154838469885976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 9298239979323086733370) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1684415537923153974) (lf 6051162634893771505672) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10478164998020239958028) (lf 756688304778575896) (lf 9224443983734231646244) (lf 10478164998020239958028)) (node (lf 4094074925) (lf 7527109337371195686940) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 747686057956655112) (lf 6241820701) (lf 6241820701)) (node (lf 1144052860663316666) (lf 9224317867551502254088) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 1098956382188781582) (lf 13355786375)) (node (lf 97318121824421) (lf 1117002666804314179) (lf 9076843034835289964626) (lf 97318121824421)) (node (lf 1035945575865442438) (lf 6715425583125804515368) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781959) (lf 135250735710230) (lf 16577781959) (lf 16577781959))) (node (node (lf 43431850270731) (lf 3260743) (lf 945846087204503574) (lf 43431850270731)) (node (lf 16174686381) (lf 6198808653873847435288) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 9372026952319524274228) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 1157559256599134258) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 30238650343447) (lf 3178869) (lf 127553684439066) (lf 30238650343447)) (node (lf 3825655861) (lf 7896134288639582126104) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 9371909869724328706120) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 7748272096877392019464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882882575) (lf 981870486713819164) (lf 8781541983078813581350) (lf 52228882882575)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 88520081457164) (lf 6376087631) (lf 6376087631)) (node (lf 69827243663455) (lf 9002650696090946486284) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 84122371432583) (lf 3178789) (lf 8560027918612425900046) (lf 84122371432583)) (node (lf 8560081976655523119240) (lf 1144030862041055299) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769480) (lf 9371765736944066543656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 1157555956453589018) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1187857) (lf 3539279) (lf 1107983372787269654) (lf 1187857)) (node (lf 1089973376486105234) (lf 8043492068447412797464) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 133605361361107) (lf 9150512902146787754038) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 16375881844) (lf 16846315699) (lf 16846315699))) (node (node (lf 119309428007049) (lf 3244411) (lf 9224480007033692536858) (lf 119309428007049)) (node (lf 16711622837) (lf 6862900449926877265948) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 9372026969911710318676) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554793) (lf 6567779555349635563528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319065) (lf 963857187447529502) (lf 134152364916786) (lf 1319065)) (node (lf 17114325151) (lf 9150341752166807830558) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 1157559254048997388) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 6125057699778824273932) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7379454317793297612932) (lf 3375405) (lf 8781451897892126474254) (lf 7379454317793297612932)) (node (lf 1417381) (lf 1117024657037197379) (lf 1417381) (lf 1417381)) (node (lf 1679501) (lf 9371846801737359360040) (lf 1679501) (lf 1679501)) (node (lf 16980517037) (lf 1157552658589745188) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674566190327676371080) (lf 3539291) (lf 1071984262045827094) (lf 7674566190327676371080)) (node (lf 12148170917) (lf 9150341748868272947224) (lf 12148170917) (lf 12148170917)) (node (lf 14832804051) (lf 8043681238323460374586) (lf 14832804051) (lf 14832804051)) (node (lf 136905641074869) (lf 1108000967859552338) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102815008792731) (lf 711647908310794256) (lf 130852890460196) (lf 102815008792731)) (node (lf 12685107355) (lf 7600815248872875294748) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 9372081032898448162936) (lf 14832853147) (lf 14832853147)) (node (lf 69827243630683) (lf 115457848393736) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 99517145063557) (lf 981877083783626787) (lf 115462009143366) (lf 99517145063557)) (node (lf 1548465) (lf 8855256897381701435422) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 10805690382) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 7305712370893166362636) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1089541) (lf 3457297) (lf 9224317869750525509644) (lf 1089541)) (node (lf 15503515783) (lf 900822184887869498) (lf 137455463252086) (lf 15503515783)) (node (lf 113812943986823) (lf 8043708244528061857822) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443580645) (lf 141299189956630) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479126669) (lf 3506491) (lf 9224470993237368012814) (lf 112710479126669)) (node (lf 3288703017) (lf 7896026197850478526480) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 9372026947921477763116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1157559255793827878) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295441541) (lf 3244399) (lf 7305658335394219212826) (lf 14295441541)) (node (lf 135802102669491) (lf 7379535382582227583000) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976631495) (lf 9372080998813587701818) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775538391) (lf 7748263089678137262088) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12684861581) (lf 954846689523949592) (lf 7748434242956652068902) (lf 12684861581)) (node (lf 8389107757) (lf 9150422815860589019164) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 17248092168) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084829) (lf 9224416946743304585224) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 891803995215036551) (lf 3277083) (lf 6125012664882062114830) (lf 891803995215036551)) (node (lf 97318121824393) (lf 963882476215304259) (lf 9224480049914646020200) (lf 97318121824393)) (node (lf 12101460473106039095304) (lf 7896017203845363302440) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528037642313) (lf 738678859909857306) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593097067841052682) (lf 3424585) (lf 1125990074983677974) (lf 9961593097067841052682)) (node (lf 32439284441139) (lf 7895909108658213191704) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 7896044233139708969014) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 13288128545) (lf 16175145169) (lf 16175145169))) (node (node (lf 1252030385236410391) (lf 3252619) (lf 137449289236506) (lf 1252030385236410391)) (node (lf 3825639465) (lf 9371873814539030609944) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 9372081006510169096264) (lf 8120901717) (lf 8120901717)) (node (lf 9372063017957968232630) (lf 9076437670186895654920) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 855771900802187406) (lf 1134992876326379548) (lf 9002956955159259398182) (lf 855771900802187406)) (node (lf 4228309023) (lf 9372080982320913285148) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 738678858970333196) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711701987074490430) (lf 9395421196) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187370119) (lf 3326245) (lf 6567788565847425204238) (lf 110511187370119)) (node (lf 1532077) (lf 1117010363385823267) (lf 1532077) (lf 1532077)) (node (lf 1687756) (lf 7896044225443127574568) (lf 1687756) (lf 1687756)) (node (lf 136904835670185) (lf 1157562553523453978) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898505) (lf 3293523) (lf 15570108438) (lf 44531361898505)) (node (lf 33538661834789) (lf 9371657641756916432920) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380739747986) (lf 9150548930943806783542) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727597867093) (lf 16778535034) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 3391869) (lf 7748380198661611896868) (lf 32437673631771)) (node (lf 1531963) (lf 7822131141761518780444) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 9224110701968642834440) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417827) (lf 1080950779503992862) (lf 8560181060790966075442) (lf 417827)) (node (lf 499769) (lf 7527046288075924013086) (lf 499769) (lf 499769)) (node (lf 778329) (lf 88520215674894) (lf 778329) (lf 778329)) (node (lf 2105585) (lf 8781388846397831544844) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1812045835) (lf 3506477) (lf 115458251046926) (lf 1812045835)) (node (lf 97318390243469) (lf 1144050653250650179) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806735) (lf 9298086847040151207976) (lf 61028331806735) (lf 61028331806735)) (node (lf 15369609389) (lf 1107975679092113444) (lf 15369609389) (lf 15369609389))) (node (node (lf 1269907) (lf 3440993) (lf 1099009158747635734) (lf 1269907)) (node (lf 134702591025317) (lf 7600833261072361553944) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 7896134307331279798330) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618513108) (lf 1157555961688080488) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120409073901723) (lf 837748700024881168) (lf 7748524313849688014884) (lf 120409073901723)) (node (lf 12819325083) (lf 9297915703657241051164) (lf 12819325083) (lf 12819325083)) (node (lf 14967070875) (lf 141300532297761) (lf 14967070875) (lf 14967070875)) (node (lf 13946306041455445885018) (lf 135249057988616) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1026919682631073957) (lf 900814488306475052) (lf 135253218738246) (lf 1026919682631073957)) (node (lf 1515681) (lf 7600896314765679738910) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 1157540562485264398) (lf 1810641) (lf 1810641)) (node (lf 3514795) (lf 9002812825677532119052) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9463472261) (lf 3227927) (lf 9224479999337111142412) (lf 9463472261)) (node (lf 22542605918217) (lf 981886979388497978) (lf 9224317901636362715206) (lf 22542605918217)) (node (lf 127008023109831) (lf 9150566932148176764958) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 141300532297750) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3440961) (lf 10334978070) (lf 112711552835717)) (node (lf 7583703081) (lf 8043681215233716191248) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 8043618184630142189620) (lf 5436465169) (lf 5436465169)) (node (lf 140203773452495) (lf 11946696754) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295670941) (lf 3342703) (lf 9224119719063502241818) (lf 14295670941)) (node (lf 135802505322663) (lf 7600959361861928157208) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 9298086864632337252424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 9076428662987640897544) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 1143997876692082712) (lf 108862791794726) (lf 1302559)) (node (lf 12685107357) (lf 8043681221830785957916) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 1071945231127920648) (lf 14832804045) (lf 14832804045)) (node (lf 14020102025499227422780) (lf 6051171644292049518604) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40133315338245) (lf 3391773) (lf 8781343811501069385742) (lf 40133315338245)) (node (lf 97318121808009) (lf 963883575726948419) (lf 9224480056511715786868) (lf 97318121808009)) (node (lf 128107668906183) (lf 9371756729744811786280) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 1157516374034399258) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113809185431687) (lf 3391821) (lf 945847186716147734) (lf 113809185431687)) (node (lf 1378133375436873762) (lf 6641539518842936737816) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948497) (lf 9297996782744185028662) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 14093533217) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 3408249) (lf 9224263834251578359834) (lf 1253401)) (node (lf 8120639529) (lf 9371909843336049639448) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 9372081008709192351820) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 9126985736) (lf 2039929) (lf 2039929))) (node (node (lf 999903581619609742) (lf 819741997224189982) (lf 9076870032243798425638) (lf 999903581619609742)) (node (lf 1564859) (lf 6862945487022662680606) (lf 1564859) (lf 1564859)) (node (lf 8523603999) (lf 1157522970164740108) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106302) (lf 6051225687487578062860) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261111941) (lf 3260711) (lf 8781397854696597929998) (lf 110512261111941)) (node (lf 1351112876781576204) (lf 1144031961552699427) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 182525104881741) (lf 7527172394363048755240) (lf 182525104881741) (lf 182525104881741)) (node (lf 9150634525732254580904) (lf 801730904430362660) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 82208726765350394861289480) (lf 3490133) (lf 16778215446) (lf 82208726765350394861289480)) (node (lf 11363716799950966136882) (lf 6862945483724127797272) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 9371927874227233570870) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768852) (lf 1157555959406379078) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 32437673615371) (lf 3506557) (lf 97867541135396) (lf 32437673615371)) (node (lf 34638576115739) (lf 9150296715071022415900) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626072694811) (lf 9372081014206750490710) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854496202495295672) (lf 7305712368694143107080) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10773132750418941878306) (lf 1134993975838007326) (lf 8560235103986494619698) (lf 10773132750418941878306)) (node (lf 1056817) (lf 7379508364282998194206) (lf 1056817) (lf 1056817)) (node (lf 1056861) (lf 738668406630522894) (lf 1056861) (lf 1056861)) (node (lf 3219847) (lf 91268860657676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42333143932939) (lf 3277107) (lf 135249460641806) (lf 42333143932939)) (node (lf 1450127) (lf 6715317483540607893520) (lf 1450127) (lf 1450127)) (node (lf 12322848423588720590862) (lf 9150548923247225389096) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131956697825452) (lf 801732003941990438) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14161240211) (lf 3539297) (lf 1126034055449444374) (lf 14161240211)) (node (lf 1499191) (lf 7600869289869380583448) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 8043744288718243676218) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298262528114529304756) (lf 1157560360137310318) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 981886983818403986) (lf 954842291477438480) (lf 9224263839749136498724) (lf 981886983818403986)) (node (lf 138001260109979) (lf 6862999529118679597084) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846119067) (lf 137449759055994) (lf 16846119067) (lf 16846119067)) (node (lf 139105067229403) (lf 8781541966586139164680) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1368103) (lf 900818886352986164) (lf 134154512400466) (lf 1368103)) (node (lf 2105505) (lf 8855274911780210950174) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 1157559254183215118) (lf 2105561) (lf 2105561)) (node (lf 3211529) (lf 127552744914956) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286731) (lf 3211535) (lf 7748524300655548481548) (lf 286731)) (node (lf 12282306727) (lf 963870381587218467) (lf 135255500439656) (lf 12282306727)) (node (lf 47834058006599) (lf 7822320294045380313118) (lf 47834058006599) (lf 47834058006599)) (node (lf 876611) (lf 141297579147286) (lf 876611) (lf 876611))) (node (node (lf 42333143965709) (lf 3359031) (lf 9002956941965119864846) (lf 42333143965709)) (node (lf 1564815) (lf 6862900443329807499280) (lf 1564815) (lf 1564815)) (node (lf 14027448463) (lf 9372026945722454507560) (lf 14027448463) (lf 14027448463)) (node (lf 62129856929871) (lf 1157533967026012198) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12147990675) (lf 3309923) (lf 7748371185964799000602) (lf 12147990675)) (node (lf 65424633258007) (lf 7600878297068635340824) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907479) (lf 9298140900131284402234) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440148023) (lf 1157562559697469558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478020867438799962124) (lf 1116971880478695440) (lf 9224416962136467374116) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 8855256896282189807644) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 141296371154952) (lf 6241869853) (lf 6241869853)) (node (lf 140204578660539) (lf 8781596009781667708936) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1351813) (lf 3408153) (lf 945833992576483342) (lf 1351813)) (node (lf 89464347826477860678582308) (lf 963880277192015939) (lf 9224480031222948347974) (lf 89464347826477860678582308)) (node (lf 963883583378350214) (lf 9372080983420424912926) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16577847527) (lf 130852689133590) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453732493) (lf 3162439) (lf 801730896981164054) (lf 918828892453732493)) (node (lf 1974449) (lf 9372062961325334003728) (lf 1974449) (lf 1974449)) (node (lf 5436416017) (lf 8855364995867386429492) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 1044932980890206258) (lf 1974385) (lf 1974385))) (node (node (lf 954862087250788484) (lf 3482023) (lf 9224173762259030786074) (lf 954862087250788484)) (node (lf 1107989974287311014) (lf 9371846792941266337816) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568553951430) (lf 8855401035659521736776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 6567680476157833232392) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882915343) (lf 918820090991370268) (lf 135251071254566) (lf 52228882915343)) (node (lf 12684992669) (lf 9298122869240100470812) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1125988426656464904) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 7748272099076415275020) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134926082057) (lf 3359007) (lf 90169483231246) (lf 40134926082057)) (node (lf 128105521160329) (lf 1080980466318344259) (lf 128105521160329) (lf 128105521160329)) (node (lf 972891882211819656) (lf 8043600163634562908200) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132506789404841) (lf 891801247240732698) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892706439) (lf 3408207) (lf 891810587452260374) (lf 13892706439)) (node (lf 837769598330101906) (lf 7600770210677578252312) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1522266157846519874) (lf 9150485880549023481910) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16577880275) (lf 17248878696) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028833030774792) (lf 3539321) (lf 9224443978236673507354) (lf 10330573028833030774792)) (node (lf 16711622839) (lf 6346391615862070296604) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 9372026966613175435342) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950812216) (lf 84671522357256) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270353) (lf 927828389891694622) (lf 115460666966066) (lf 270353)) (node (lf 17114325175) (lf 7895963155152276619294) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 1044923633632083980) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 8781343810401557757964) (lf 1056895) (lf 1056895)))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 7305712371992677990414) (lf 6198790635083801870468)) (node (lf 1450157) (lf 1135026961187029027) (lf 1450157) (lf 1450157)) (node (lf 14027432077) (lf 8855337967672552390696) (lf 14027432077) (lf 14027432077)) (node (lf 16175112397) (lf 1157533966891794468) (lf 16175112397) (lf 16175112397))) (node (node (lf 79724190736521) (lf 3359067) (lf 1126008766681628694) (lf 79724190736521)) (node (lf 134702591025331) (lf 7895963151853741735960) (lf 134702591025331) (lf 134702591025331)) (node (lf 1531287651155116117) (lf 9372062982216054931510) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 139104933028053) (lf 1157552661676752978) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404369013426366930954) (lf 3539327) (lf 108862657576996) (lf 10404369013426366930954)) (node (lf 11585104751533025091634) (lf 6715371533333206204444) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853203) (lf 9298276037806919712880) (lf 14832853203) (lf 14832853203)) (node (lf 68727732002907) (lf 9076599799773481287688) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 99517413531813) (lf 954855485616971816) (lf 9076870038840868192306) (lf 99517413531813)) (node (lf 1564833) (lf 7600878300367170224158) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 1157516373229092878) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293443) (lf 9076545758776975998988) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 9224263826554996965388) (lf 1204357)) (node (lf 127004935774343) (lf 1135007169977540662) (lf 137454926381166) (lf 127004935774343)) (node (lf 1468220762757849154) (lf 9298059819944828796958) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990887) (lf 91270269943830) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 3506487) (lf 9076842997451894620174) (lf 81000833945388945089052676)) (node (lf 16040583311) (lf 7379454313390888255504) (lf 16040583311) (lf 16040583311)) (node (lf 16040845519) (lf 8043618180232095678508) (lf 16040845519) (lf 16040845519)) (node (lf 1648379043718709326) (lf 1157552658723962918) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 12147990681) (lf 3309929) (lf 9224110711864247484442) (lf 12147990681)) (node (lf 93696104730989123407855654) (lf 9150404799263056248856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 9372026955618059157562) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 6567671468958578475016) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10537361549) (lf 837753098071392280) (lf 9224480012531250675748) (lf 10537361549)) (node (lf 4094074909) (lf 7600896313666168111132) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 801729253485199368) (lf 8389369933) (lf 8389369933)) (node (lf 1135045111048782010) (lf 8781695088973470040072) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 1107963581577740302) (lf 11208351879)) (node (lf 101716168335525) (lf 1135017065582231619) (lf 9224444009022999085138) (lf 101716168335525)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 141303753916438) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3293511) (lf 1044925280483049494) (lf 43432789811215)) (node (lf 11879653521) (lf 6715317487938654404632) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 9372062981116543303732) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 1107983375673507890) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47830836387863) (lf 3162487) (lf 130852219371546) (lf 47830836387863)) (node (lf 3825655849) (lf 8043708241229526974488) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 9298239987019668127816) (lf 8120901719) (lf 8120901719)) (node (lf 135805189939383) (lf 8559928836122088685576) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550798358) (lf 981870486714081308) (lf 9076689888258703278118) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 9371927859933582409756) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 141296639590412) (lf 8523604059) (lf 8523604059)) (node (lf 69826975227999) (lf 9076437672385918910476) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 92918464454791) (lf 3195173) (lf 8781388847497343172622) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 981902372551442467) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874766045320) (lf 7379535391378320605224) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905372803273) (lf 1157559254988521498) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 3195219) (lf 1125997771565187094) (lf 9346855575561)) (node (lf 1089973376620322962) (lf 8855148807692109463576) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 133605361377491) (lf 9298086854736732602422) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 17248977012) (lf 16309182643) (lf 16309182643))) (node (node (lf 972878685320454280) (lf 3277179) (lf 6567788577942053109796) (lf 972878685320454280)) (node (lf 12416524441) (lf 7379409283991684235292) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 9372081013107238862932) (lf 14564270233) (lf 14564270233)) (node (lf 136905775456473) (lf 90169080578056) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319057) (lf 963857187447791646) (lf 135251876560946) (lf 1319057)) (node (lf 516157) (lf 9371702681051725103134) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 1107974028415385612) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 6567779557548658819084) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7379454317793767399558) (lf 3391789) (lf 9076599803072016171022) (lf 7379454317793767399558)) (node (lf 12684992653) (lf 1144046255204073507) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 7822347321140702724136) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 1071946882073083940) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252850316) (lf 3318163) (lf 1099005860212703254) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 9297915701458217795608) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416787) (lf 8855337977568157040698) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 1157560358258262098) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407194837147) (lf 711647910458277904) (lf 134151425392676) (lf 120407194837147)) (node (lf 16845873339) (lf 7895963154052764991516) (lf 16845873339) (lf 16845873339)) (node (lf 14967070931) (lf 88520082333708) (lf 14967070931) (lf 14967070931)) (node (lf 69827243630651) (lf 127552476479496) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 125906229469349) (lf 1080956277062393896) (lf 127556637229126) (lf 125906229469349)) (node (lf 1548449) (lf 9371765731446508404766) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 17248141326) (lf 2105567) (lf 2105567)) (node (lf 3416479) (lf 7748434228663000907788) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 872488965) (lf 3490065) (lf 9076842996352382992396) (lf 872488965)) (node (lf 1035927981128999046) (lf 918836583665786938) (lf 8560235114981610897478) (lf 1035927981128999046)) (node (lf 127008023060679) (lf 8043735266125826129950) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1318934) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3350935) (lf 9224480000436622770190) (lf 112711552868493)) (node (lf 3288702993) (lf 9371765723749927010320) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 9372080991117006307372) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1107976778603741222) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295670937) (lf 3260783) (lf 7748380193164053757978) (lf 14295670937)) (node (lf 135802102669479) (lf 7600896311467144855576) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068499) (lf 9371864833728054919240) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775538359) (lf 8559919828922833928200) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14832345229) (lf 963853888912646168) (lf 8781451911086266007590) (lf 14832345229)) (node (lf 8389107741) (lf 9297996768450533867548) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 1157533965012746248) (lf 14832853197) (lf 14832853197)) (node (lf 14020102025499227619420) (lf 9003083039456151584776) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1122313) (lf 3293467) (lf 84671925010446) (lf 1122313)) (node (lf 101716168335497) (lf 1117004865827602499) (lf 9076897093423981297774) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 8043591156435308150824) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 738675009941438490) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1216014781417381898) (lf 3457353) (lf 801731996492808214) (lf 1216014781417381898)) (node (lf 11289668611578937106466) (lf 8043483061248158040088) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027432081) (lf 8043618185729653817398) (lf 14027432081) (lf 14027432081)) (node (lf 16175145137) (lf 13288874054) (lf 16175145137) (lf 16175145137))) (node (node (lf 1252047977422454807) (lf 3277175) (lf 8560181047596826542106) (lf 1252047977422454807)) (node (lf 3825639449) (lf 7896161310237346398232) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9371900864724097204300) (lf 5973385241) (lf 5973385241)) (node (lf 9150697582724241866934) (lf 9224011622776840503304) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 999887088878043278) (lf 1144000075715338268) (lf 9076743931454231822374) (lf 999887088878043278)) (node (lf 8523341879) (lf 6346436652957855711262) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1157515273583230988) (lf 6376054815) (lf 6376054815)) (node (lf 140204578889967) (lf 1044912086343401484) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 110512261111943) (lf 3162407) (lf 91268994875406) (lf 110512261111943)) (node (lf 1523884) (lf 1117010363385823299) (lf 1523884) (lf 1523884)) (node (lf 1786060) (lf 8043618178033072422952) (lf 1786060) (lf 1786060)) (node (lf 9150666052579048063176) (lf 747687700647411745) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175837705) (lf 3342675) (lf 15972810774) (lf 26939175837705)) (node (lf 64324987412517) (lf 6346436649659320827928) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771796639890) (lf 9298122883533751631926) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727597867061) (lf 17249026170) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 3416479) (lf 8781397866791225835556) (lf 50029859676187)) (node (lf 33539064487963) (lf 7895918118056491204636) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398278171) (lf 9372026971011221946454) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 91268592222216) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1351717) (lf 1080950779504255006) (lf 8781541989675883348018) (lf 1351717)) (node (lf 499761) (lf 8043555122140730982430) (lf 499761) (lf 499761)) (node (lf 778321) (lf 141296773808142) (lf 778321) (lf 778321)) (node (lf 3162371) (lf 9076536751577721241612) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812062219) (lf 3522861) (lf 127552879132686) (lf 1812062219)) (node (lf 103915460010125) (lf 6715299469142098378768) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 7896161319033439420456) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980222125) (lf 1157560355171254308) (lf 16980222125) (lf 16980222125))) (node (node (lf 1466515) (lf 3473761) (lf 1108016358136594454) (lf 1466515)) (node (lf 12685058213) (lf 7895981166252251250712) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 8043708259921224646714) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 1157559260223012968) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 837756402579759250) (lf 900799095143686160) (lf 8560181053094384680996) (lf 837756402579759250)) (node (lf 16845889723) (lf 6862963500321660567580) (lf 16845889723) (lf 16845889723)) (node (lf 16846119123) (lf 141302814277665) (lf 16846119123) (lf 16846119123)) (node (lf 13946297033705294348346) (lf 137448081276936) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1026915284316102788) (lf 963864884028997667) (lf 137452242026566) (lf 1026915284316102788)) (node (lf 2105529) (lf 7822257243650597011486) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 1157552657113350158) (lf 2105565) (lf 2105565)) (node (lf 3547567) (lf 9076599801972504543244) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1122437) (lf 3277079) (lf 738668406630432782) (lf 1122437)) (node (lf 57727112241189) (lf 1116994970222878778) (lf 8781695123058330501190) (lf 57727112241189)) (node (lf 118211393151111) (lf 9298140884738121613342) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 115459526115350) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 3473729) (lf 1044919782924828694) (lf 112711552966797)) (node (lf 7583703057) (lf 9150485859658302554128) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 7822320306140008218676) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 17248436274) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295670917) (lf 3375473) (lf 97866870046746) (lf 14295670917)) (node (lf 855785096552530086) (lf 7822320290746845429784) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999917878962176198) (lf 9371873840927309676616) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775440087) (lf 9224002615577585745928) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 17044242358287) (lf 711654507528044572) (lf 115459861659686) (lf 17044242358287)) (node (lf 16980091067) (lf 8043699236229295472668) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 1098966828892192776) (lf 16980353237) (lf 16980353237)) (node (lf 14020102025498824769596) (lf 6124958620587021942796) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 40133852209157) (lf 3440925) (lf 9002704740385986658318) (lf 40133852209157)) (node (lf 128104984289445) (lf 1080977167783411779) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502125705) (lf 7379517376979811090472) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 801729254693158938) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 10671497359) (lf 3440973) (lf 1071947978161569814) (lf 10671497359)) (node (lf 102816619602099) (lf 6715326495137909162008) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 9371783759039157452854) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 14094180434) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428900450345598984) (lf 3424633) (lf 9224317877447106904090) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 9372026936926361485336) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9150548944137946316878) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393833) (lf 1107960283042856968) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1318945) (lf 819741998096760862) (lf 9224443984833743274022) (lf 1318945)) (node (lf 12819325087) (lf 7379454321087469649950) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 10805673996) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 6125012663782550487052) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92919001391241) (lf 3309863) (lf 9002758783581515202574) (lf 92919001391241)) (node (lf 1351112876580175884) (lf 1144031961552699459) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1495245659191222284) (lf 7600959370658021179432) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9150666052579047833768) (lf 1157522971775352868) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82209907356971112272592904) (lf 3539285) (lf 945864778902454294) (lf 82209907356971112272592904)) (node (lf 11363716797751741530148) (lf 7379454317788934766616) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 64327672045651) (lf 9150666024534118629430) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320629) (lf 1157559257941311558) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 50029859659787) (lf 3539325) (lf 7305712384087305895972) (lf 50029859659787)) (node (lf 67624193450035) (lf 9297870667660967264284) (lf 67624193450035) (lf 67624193450035)) (node (lf 12765696389844770185298) (lf 9298239996915272777818) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2056315) (lf 7748434226463977652232) (lf 2056315) (lf 2056315))) (node (node (lf 10773096719422698307588) (lf 1144001175226703902) (lf 8781596032871411892274) (lf 10773096719422698307588)) (node (lf 96718788214909369626001440) (lf 8043591150937750011934) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 738678859104550926) (lf 729169) (lf 729169)) (node (lf 3227907) (lf 7305658327697637818380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 15944059559941) (lf 3309875) (lf 137448483930126) (lf 15944059559941)) (node (lf 1958065) (lf 6862891436130552741904) (lf 1958065) (lf 1958065)) (node (lf 12322920481182758518798) (lf 9298122875837170237480) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 138554572898476) (lf 1157522971909570598) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14161436819) (lf 3162467) (lf 1126035154961088534) (lf 14161436819)) (node (lf 31339772796951) (lf 7896017195049270280216) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003847) (lf 9298122885732774887482) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040562678857908) (lf 1157562559160598638) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952621714) (lf 963849490866397200) (lf 8560235096289913225252) (lf 981886983952621714)) (node (lf 16845856923) (lf 8043591149838238384156) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675162) (lf 725156514947497992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067229371) (lf 9002902895471056437256) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1324087979945549858) (lf 963869282075574307) (lf 135254024044626) (lf 1324087979945549858)) (node (lf 9445588753034933305504) (lf 9150422816960100646942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 1107974028549603342) (lf 1777825) (lf 1777825)) (node (lf 3293449) (lf 130851279847436) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p42779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c9bf8bd307264dda9bfc1e71fa14dee0c0819f26f639ec55c8ac326fe2aec1c9934527060e945698593270b063442087f310e6096a9c1cfd1270307ec30b861d01f204ac2a3844f0bea13d29a2c39304b621cc3f98841031a164c56987d11fa236fc9a28fdca6ff39ec5619379157a0e3c6e08db507522b4c3e48593031a210c3fa895d0f361b4c36d86d715922b442a3937d8caa1d726dacdc105520ffc1368db4a6f706049ad8ab926f62aec1c98ac30302048c2a3825b10e61fcc420818d0b222b142598fd1089e08cc7ee537b82424de615483a103ce36de6db8db507fd4d6e0c0934126b614a42a5854f0aa215145e98c09180e30341c9858d0f964dde0c6883d107e1fbc3f888f311b64ccc27145dd871e17729bac4b30256151c223844f0c464dc632686109cf74d049b881030a9e0e3c5ee4e799cf239ec1ff5373839a4d042fe83fea6e34d0408181050a9e15445ee8c07181a0ce42c686d9031a0b8441f936f928222129b6c6c50c214dae35f8610a6d3054405581b583920f240da536783ce0e8417d536595724d8e1a48120a6c30e24195834b069e0d145dc8bbb0bbb0ad41d785dd05b14d7e3128610a6bb184c308535b839a4d042fe854b0a9e04a45df935987420aa41ff5357839206d29aac5470966113a9a9cbbd069e2b029a8c84307be1fd4450534f95de4d0c635534d8066004a9a5c54b26814d261768120a68f1b343085345845a0ffa9a1c1cd0a9e053a9a0c1cd029d4ca60e483bf03694c7e317862d006a004a946c26d04ad07fe0ff9319007600e40cf928d002e3faa983c0b911574cdc455528d80064c7a0ffc0f7007600e40cf9319265207fa92fc6290c2107fe00a80370032005c0c081ff24be18343648dcf1fae0bb4946812103f2152c1a7814ea4bf000c000930705fa0b3c1aa925ea67f0e5c992533d8c4e184299dc0b92673216c99bc93510114ca62aa819f266a00ec001800126514cd62398458a66713f427d85e6a6630bb4165532f8a32136a996c0f9002522464b1889083ff000c18581fea65718b42165329817220243f0885b04011ed63e385b90f69497e92f8168a64f1f1c3da53258f92164c1ef818d11364c8e4ab883ca6430f7c4928927113d4c7e18181fea63b234498dc93512994c660c080cd002a4c5e13980a0a4bf497c418531584d60282989c6c90c214c464b188e0a61f1b2439b530d92c62312985d2a304014c2648086088bbb220c44287ef0fe2226c41f83df0bba0632983c00303ff07fc09a930590ba207e48c881ea60717dc2f780ff01f615fa980c55d25994bfe30083fd07f6025c07752fb8fa21f3c97d87690ede1dcc6b24c598faa1f4c62d8c4f0c6a3162948c6c725214bee3e887cf25f6342497ec7671a294bee3b687611a0d4be696e840aa5ef23bc45747df8fbe002a3f6c861098e1fb446b52f58052032a979d27710ad4b4e3ea87d325a54bc607b8012a5df002c976c7e90fcd4bae3f68860a5d3218420792e78fda22c2972c7dd080222a420752e388064b2a970c19f02d202e441888079296201a94dc1d325354a760e9929ca5bf10040e987d50fa6195c32c842f0432102c10092dd915e23bc42f52db8c3e195a96cc4ff1d854b5e2818e1ca5ab1f543e986390c76337a966c40325994b4e31c863b1aa94b4636592cf8aee1e22966c4ff2597103c26388a91296233a947c7d10f9e4a3c3c687890c1a4aba3ebc7d700154b2613581faa583006c0f1527d83a649f2947c7d10f9e4a3c960860d0f160dec74f48558fda2152960d2c1251e18443668e9ea58f1b34962c37b0f154b063e887cf0c1e1e2c1bd92c0a587100c26252c1a51e3a7a954c7d50fa24aa292ac00b24aa078a947c7d10f9e4a3c30792bfa56e1e2a95ec6351de94aee20186d70daa0aec94f84c4a57323bc46a52b78c164aba959d2b30c114ad630484c525672414958c91911a54abe3ea87d1255b095433d52ab804e07ea954c26d0cf54a76182929aa51f15dc94e86bf0d8a4a3c76152a78faa1f442288678a54b1f543e987cf19ce337c3448ccca51f4a3c76752978d12332a947d29703fa0acc1f483f70642074c2aa928f0fca2174102528f88061f4c3e8887d11a60ae494784c4a547182442c894b12014a763e887cf0f160d5494e52a18806131c15e929f91aa23bc43f529d856607f40e987d30f9e0fdc1f4831f0e664a5c94dc2bd10f61f7494cc85924894a5e182927ea52b252c43d5293843e080a936c60924da0af2948c7d30f9e0fdc1f4831f0e654a3e36c86db19c94a360138128a503074c1819280a517182c3ea87d30c0217f431184470cc14a260138012a50f074c15b8205250b491c43d5281a5020ada941c2b9250321ec3ee8859040549fe1818e2ea4fb0c1415e527b920a182293cc87924ef25244265275a4e649b4304527385ae0aea938c7d50fa219e2937c7d30fa213bc37a526d920a49ae48c887ca4d324d43ef526780a203c2932c70924c71c1c6a452619cc6087c763525f8fba2164100525d8062004a92dc7d30f9e1464398525981fe0b3a92bc2f10ded495642689490fad494e0148012a4a318242078901249f252c454524d8fc2240e4818608a497147c3985249926a240a923c94b10b132ae3ea87d30c7618e4655524583a60812921c62f0e6549060ea82b8a47f0fec1fb82070495) (q (ReplayFast.packedGroup 6 0x1f764ab886e8a57324464987cb266509862d5852a83ff071c06a80d3007600e401e819f03fe0984055815107c64d5c5db8ab906a22b44000801906922af41a18abf0f964da40b188310fba206c09b852f09ee4d4c5618aab07ee0fac1958bc106121b4c36c86d715922b4c2d0854702121e9c3bf878109b613d29b4c3af26312f060e380d501a600ec01c819f03fe0984055815107c64d5c5db8ab906922af41c68385157609549a94bb787d60cac0a8801900020d2c1a7834506a62d145dd8bb9179a04445e286d90a6a0c241c68385176e058c9c5883117821f742c4881b0a0e04da184c7cb05c2220c3f7889b127a0f7c184874684c34e2413083e507c2067c01c80370032005c0e380d501a600ec01e815103fe2f4c9b48aab03962ae400a811d15924e3455d938f158a4dfc1ca939115a6169c0cd5391819a4e3c00a80370032005c01c803d038e0354069803b02a2067c0ff8bd326d22aac55c826107ca4e249c680a4a71f00dc00c8017038e0354069803b007200f40a8819f03fe2f4c9b48aab04c20f840e585a508da066a9c6c10703ce09241048012a717072c2d2809f03354e2601b8019002e071c06a80d3007600e401e8151033e07fc5e9936904c222f455e452b8a5613049c2c5e709c64e06479937592ae236247cc7f511f2179a45ec3bd26ea2b0222fc5e711e61fbc45e845ea6eb0eb41e183cb157e2b54438c7c7263109860cf8039006e006400b81c701aa034c01d803d02a207fc5e9936915564dd455c811d15924e0455d826110e14dfe2c4937ea707105401a4871807200ec55c8aab0746072c9bd42618fa21f4c5698ad10b160e5436a853509ce098446d894110e14e061d182a903ce4d929bac19f007200dc00c8017038e0354069803b007a05440ff8bd326d22af45618ab9155600549ba8383074e0eac0ca8abb15a64e0456284b327063f44227864d03f54e0e29485410a9a151c5658ad115920ce436c858b0a0d4e062c7937f84c2118c43a88c391f6230a9bac1c701a600e40cf81ff006e006400b80d5007600f40a88bd326d22af49ba8aab03962ae49bdc2a307fd4de644c937792c625829bac01900021f143e787d10fa62b545698ad107221b5c19c82e111061fbc44d83df07660edc0b1813510624d864a5881aa6b70e4419c93458dae3f3a992c7050e122cea98cc385065a0ad43a2c3df0e8a0b62607c95711053016128803308992f4e05581cd268214a42f585f30bfa152c2a785510a8a06dc5df8c09180e30345a787cb021e2f7436c83390bba141c2c4858b180a303c1d583ff03360eb404f8bd3071a3f3e1708e7b87be1d1644189571135141e3e584e711b21fbc479893d0bce141c3a345dd85522f4c1c682e1110a1fc4438825a83ff067c0a880390076034c0e380ab002e006498c875f03fe0cac1f183eb26ae1d1455c834906862af455f838f0bba4d4c1c082b305b222143f8887104b636d612a8aba8e8b0fac1f1832b06960d3c9b08bbd17720e041c782b305b222143f8887104b6131612a8bb683ff4c640ff819f007a00e401d80d301aa071c0668017003200dc00a93690e8a2ae473d8ac3002e006401b8015098a3f446da82ed1fd60d8c1de8ac09b6b1d7c0c08151024204ac7ee80f90a8e3f447fd82330aba113c56685ed0bea15fa262c017003213146da82eb07320bdc56083631f9d36d69bc9324898b2b0c0c08017003200dc00a80050002048409580f701f213746da93451f9e3f4c1b1855d098a23460b488d1106724d4419534584d24e026dacdb5264b4d1455d4e7b806e00e49b4819f007a005400c8017019a071c06a803b26321d145618ab901a639ec1f283ad03024c949ad824904a618cc3298655159e2b443e6937501ee042c564937701421b4c9b353778a6a163427388d911b61fbc3f8893d107e1d2c1ea818ca6eb060409185470146004c2598033088d4c960c08abd024204ac1c780f90a8e028c9ba84b30b3a113c27a86550dc22b445698339264939ee01c936900762ae40c080cd0032005473d935b03024ddc1d080a0a6ef06049b282a901414d967318e6107fd4d6e0c093149cf700e401d8ab9019a006400a9315024203dc05082a91cc639848ae83ff06c60e6c56047458ebe06049a08e7b0a5217cc2fe854b0a9e15442a2935b02522efc6048c07181a0f841f293770b1a1f2c9b282530c664dec36984e711b21fbc479893d0bce141c3a2537b8f4e45bc36a8c0ea6cb079c050531983fe067c0a880390076034c0e380ab002e006400a931926f60f8c9ab936526fe2ae47ee822f1fa14dfe008834b069e0d149b08bbd177609540f980f71f9a3f3c9bf8216a6cb06049b2834b069e4d845de825503e63f429bfc3070c5e3f5a9bdd31903fe06040cf803d007200ec06980d5038e005c00c8037002a4da49bd937f1cf62ae4561938915764e0c1c9810b159216349c25389a712079c1408fcca713067c73d8ac3030203e40958547200a3f747e8823303d6112c22786310bea184435f84f4a70f1fcc4608462a6ff005401b8019002e071c06a80d3007600e401e81ff26324da49bd83e9033e4ddc55c8ac3030204840918fd10a8e0be47ee82330eba2b44800844b089e3ff401986310bea12b439f84f5085a1464801537783024d04294854b0a9e15442a28129177e30246038c0d0b1a) (ReplayFast.packedGroup 6 0x4d123f0c3390f962b5a0b6c4ad02d91ed600a80370032005c06a80d3007600e401e8003014605ac0e380ab157a0a8c45e8b65157e1ed4568854d17811ed605181cb000600e406981c7003200043e5833926d21ed456080b9073a20241ff87e10fa22074569813707221b5c297830896cb0a8c1038b1505220944193861f0c9a4c4a3dac3390f96072c9b48ac1073a0ffc3e787d10faa2b545698acf076e1c141c8868916ca1ed25e0c1cb0fa619549be83ff04a618741d381fa976f1ec43cd8add92c2258c4a94ad7870a1dc494a4ab3895a30f2556c7350bbb3154899416d8caa113a0b5c1c726824d0c0878111020215442a2816b03560a8c556888502da17741968339198d22161e1820718722c522eec16d0bba22143e58d290266331a556c39d077a4dca442d31917820e1466386d91f9d1776659813319d505b664c8133194105ae9a085450aa204440879343030230246038bd317ba303436c819106721f2c2ee826126e6302c1d6817317e20e147e740a3800607fc01e80390076034c0e3801702da0cac051888515be2efc5b5834b06a606ac617816b18d122161958349069e0d4457d8ac31566327c59140a382da0cac00181ff007200ec06981c7002e006401b80150146221455c8aad035602bc571931f176e0e241c98add04aa2b5a98fc4ad07ee0fcc3e387cb0f9a2bc45768aeb0d462db632786ba910b0cac0e3854f06960d141a98885035602bc5b684ad26a203d498f5351895a440c227861703f12db66188c7302d62db2442cb4517722f345dd838f0f96061c41e883f0fde1fc444d888507be0c0416c4c9f835605ae1c787cb176d028e0b6834f069207fc0668017003200dc00a8c33025605ac11680a304da3ef2116c5470966440c121844e82db000c0ff803d007200ec06a81c7002e00dc0b6822d15be2efc5b59341035a14a42a5855118c231a42c687cb193d08b60b6800303fe00e401d80cd002e006401b801526862ae4057822d15c54cce1de83fe845b4d0c55c822d26663f0a116d34326a24ccc1165351895a0f0c56d813315ce150461ec411088d08b605082a104592d9e12a80a088371704302416d96ce000c20d816d16ce000c0668019002a03d461e935102ed4d962df8604a6a30a8c00b839926a14d8e1048248a66703d49998122a6a336fc6e083fea66703d42568547263f314c2234c3d81420aa40f383a126c905b65b3816d18792d8e1e583bd07862d8a940c89b07bd2d9e0ff80171f86005400c80cd03fe2d9a116ce4522063f0c721822c96cf4c54881456382662c1a116c27707fd05b600181ff002e006400a816d045a106e07a83bd02ed08b688180cd0ac505b601b93410a9617f40e6800303fe00ec0668017003200540b680f502524d64050841b02ee0d5400b80191fa20b4400b822d05da3fac9408fdc88374d042a580f50252106c9b9416d819a05b2577c0f502ed158e0b582791f85106e1cc817682db05ac1549373220609dc7e1416b81423f0a001c1ff007a00e401d80d301aa071c0558017003200dc00a81c900062d9c19583e326ae06f42d485c50b96173c2e8856302da05ac20d8af115d22b9c56e87c707661dc4577834706822bb456c8703070a4a563d88b65a6f20f7a577caf10f8e2b9c1308ae515b64da408e8ad888370fcc1f181c701560d241a18b630026082401a82910836095c352865304da09322b1c0ab03920f8c0de85d10b9617142f485a907ee0fac0e39295155a2bc45748ae70f8e161c130818915ca20ec41e87f90fde239c47985e7266614bc2b18aed0ebe1d8c5b28aeea52b02ac1f1935701ea4d8a5b3c3c916cd34860f3825299231cd498f87330d8e004c20c851e98ab063c8014b6396c62c9a629c415002530f600a8c3381ea04825b3c003039200e401d80d301aa071c0558019002a4d5c0de85ef0b8a172c2e88b6702d605b46198c3d15e22ba457387c704c204745724c3d87464dea39ac7350c1e1ce2619c1c718662b645788add00261f1c9b48adb04220c7c61cc3270d920b32619c2a303220ffa5b3c0ab039206f42e885cb0b8a17bc2f485a9000607fc01c803b01aa071c00b8b6718662ab45788ae915ce1f1c2c3826103122b9441d883d0ff21fbc47388f30bce4ccc297856315da1d7c3b887630dda2b7457783990f4d30ce5b38c3301564d5c0e481bd0b8a03d40be4c378c5a1cea619c0ab039206f42f7839926f52dd6362873096cf02ac9ab80f516cd2dce3e387cb16812dbe3fb88fc96cf0054001812096cb1b9c3d34b638f8e206a58ac207063d206e5818afb26d22c52001c1c9033a00ec06980d5038e02ac00c803719220cac1f183eb07ee0d2c1a7834506a64d5c0de85a90bd217142e585d101ea206c001816d02222d8c5b29369188e31141308c4296cb315462b826118a52d8e61b8c3304c230d2001c03b1036000c0be481b8f8e1f2c645400386aa07fc01c803b01a603540e3801700322d8c001818716de2d945b38b730a5e0c2436b86d316ea0dfc3d340038032000c41e883f0fde1fc444d888507be30e416c8301026a0af494a881a987330f41db8c2c96c730e45b2838d04aa2d8a660c7f1127d30e61c78c37187230d42c3852f193f0624649c5e7107a255c4794c9183924d042f583c903792f066908c9f19821f2c98c42618b0209825dbd351030d))) (q (ReplayFast.packedGroup 6 0x2c949c585a709891b7e2e383f70396168429f84c509561812283c171002513161f581cb098a066a116c35106860d24195822d0a0e1ed43f086df16162bfc59d85350db20c241c68af7070a095458c47e18a822f4a3dac35106860d241958afd160e2cc459587cb0a6a1b649b48309162e0e3412a8af48a0f13dc09986df160e2be458785350db2141c3e5858910e222f2116c35106860d241fb81cb0b42151c3f087b5095a2f4c3028b0b15fe2cec2e687cb0e6a2cf49b48705045a2c623dacb2d02121ed400947e18a8e16841a8834306920fdc0e584f702662c1c57c8b0f095a106c3028b0d0b9a1cd458987030fc22c04116c109045a063c7eb8c53002608bc01a45dd86a20d0c1a4832b038e2b0c55e8abf15a21f2c9b493530bba2b2429a86d906120e346da45dd86a22b4405581090bba14bc0098acb0f6b106455645dd8b420d445688343157e0d2455e83f707d60cac0e380cd045a095455d838d06fe0c2436986d70f4e2b4a116c5a107d6072c0cd822d098b0954052416d8656071c1a5834f068a0d4c0b681ad015e13146178c3f18d21f2c9b48c4f0222318429a86d906120e3412a8c28898b0d4c1a2834f06960fdc195854f02221314256841b0bba2acc61a8c7d18ee31e43e585350db216042dc45dd8266311c6168c431896160429a86d90a0d13161958c731862310463787cb0a6a1b649b4830918a20e3412a8c2a82db0d4c1a2834f06960cac5dc8bbb179a1f2c9b4811126a62f1429a86d906120e34262416b8146000c0ff803d007200ec06980d5038e02ac00b8019006e00540b5816d15722b7c0d581ad015e2b8c2ee89610f8a1f443e9934f15da04743da8ae492c3258408e8ac70a822b9c0998adb020e004c56ac2112705177656c85dd0f8a1f443e9934f26b62bb22eecad915be25842ee8ae5158e14a42a0854d15ce2bb413083390db22ba4567c5070b1211445704ac795ca12b420d8ab315d2098457345dd95be151c2ee49618f962bb425687c70f9a2bc457586a3054e2db22eecadf095a072c2d086050b8e2b9c0998adb078617741ff82a103e6440c0c78fd08bbb0e9c0f98191220505b60e393412686043c08885290aa215145df8c2f18c231a463180af0db21f2c19c826118be141c632858908a231720b5c0a30396000c01e80390076034c06a81c70156005c00c8037002a05ac0b68ac3035606b40578b1d054617741d1896107fe0f0c58181331642041c0098ac5883e2ab6104803492c31f143e887d3164a2c8c08e87b5163d177615181cb15f62d8c2b183ff0f8a1f443e98b2526b62c8a2b1c39d05c30e9c12b416d806e006400b80d501a600ec01c803d0006028c0b581cb03fe0b841d1816d0ac617f42a0854d05460ffc1e583c30e6a25845858b3d264a17724b0c3cb07861cd40998b13161e1c0c2ee4563815e06b40d581c70156158c3e287d10fa604744b08bd316622ccc59587b58a6a1ed24b0cb650fa61f3c39a896116162cf49928b1092c31f4c3e7813316262f0458746df961204cc59b456385460e8c0e583ff07960ef41e186df16e6158c5e98b35162e2c1c5988705023a2cac29a8c07165e166c2df860509662ca42c4845e8ac70e8c0e582a307fe0f2c1de83c30dbe2dcc2b184ad0836047445e8b0b16762cf458c8b37167214d49928c06917b04cc584826116191b7e32a937d0dda1b7c3ad86d30dd22f4c3808b33166a2c5c59587c9176d1ed636a858b0b73179c9c084e682db0e8c0e581c701560a8c5b28abf02da17f42a0854d07fe2b2c56883cb0e0e2ab20b6cb65157e16e45638bd3159605b45688707117a1ed456545b996ca2afc1518ac50f8a1f3c3e887d30faa2b545698ad1159e16e41db83330e0a1a2499389610ff2226448f83df0d5e0e543198d2115752b165b28abf05460e8c0e583ff075a0f2c1de8ad5158216e45828bdd15a21c1408e8ac90a6a2b146038acd0b364d92603c7c70b021dc456bc5e715ae1ec25eec7c70caa4df4376875b0da61ba4564870115a62ede1c587650b162eda582c3a303960a8c1ff83cb15aa1f1c1d68b65157e2b2c38486df15a21cd4297811d15920984566859b158a18142ba9132958b16e43e384b309722b1456785890d12179c9938ad7a6ee23c236fc2a30caa4df436f875b04a2082c39d48bd8f9e1cd458847b595a21f2c256841b159a098408e8ac88837072c20d42e1802a00dc00c801701aa034c01d8039007a000c051816b03fe071c05587b5035606b405782e10a5217f42a0854d0a8e2f742b18b650546072c45e8b0b16762cdc19687cb0db24da41848b1907064cca45ec133161e2c243e583390db209842838b0d0b1221c62288b048ac72cb45b2856285c30a8c6038871095a2b5c5e98b6503960b845858b3b0f964da458c839d077a0ffc3e78735167a1c1458842e182662c3c17088bd0f9e2c4c39a8bc18e062c46729818f1ba122f60e583ff07960ef45898b010e061f84586841b8b36106a170c3390f960e0c1d583df1622226c36b87ef11060b82438c2a303962d94583832d10e22f0459887cb26d22c5c1ce83ff0fa222f4599487187960ef459a8871162d301e57e8bd317bb2bfc0998af916cb0f0c5b24bd3895a171c208851f0a4a1134363862126e12b5e25682a30fa619549be8bc115661d6c22686bd07960f0c61b48bd8722) (q (ReplayFast.packedGroup 6 0x2c5e29e8146962718042fe83fb07ee015c6024b118c3a0be49554b0f860a4a3c7834b0d8c2e1f543e9862504661962584c30509952c1e47f8608960b2bfc3e887d50f9e1f4c69d8d3d1a7218042fe85f71d9e1b5469b92710c16183430984f51d8e1cfc31a8d17088a496c7694b0181ea004a57fc7d50fa2186433c4afd907a255c4134afb8fe6249257cc7d50fa6196403286568cc31984305865e95ef1f543e8867a95eb249c45b46ff8dfe183437c4af387f60fdc12582510042494a576c7d50fa607c40f3866095d3040c0094ac98faa1f4c3e886150dea183c32b4abd820a004a54bc0e50a0b204c3f88829028d132e3e787d319ce1f4467486010bfa2b2426586130c323bdc36a86d719a2326c085811f152e366c2828cc9088a1d0601680128a0b1f443e78ce9099617f430c85f70fa6339c3098ac91dee1b5466886d7193604745c48593072e1f14306860b0e663be43a087431aee045c5898a97028e209c3f789550f3a20f40c5882b0fe622dc41487f111ea13d43ea8ce3094a10dc2f385050ab633642648cdc952f1f3c3e88ce90fa6339c26586131592186477b86d519a21b5c64d85fd022e2c4c30d860107f60fdc01b8abc89971f3c3e98ce70fa217f42fb85ef09962a5c29785350a7a33646688b1309ea045c37b86bd0a412a5e26587d10f9e1f4c6738ce90bfa17dc54b86d30daa13d46684a9795921f3c3e98ce70faa338c3e88ce90f8a18041fe83fb15d22e240e18593072e2b643cf83d9067a0cfc4aa895d189a2c4c3f787f51242210c358818d094a12a403c8cc9152e01940794ae98faa1f4433c867b15921f3c3e98ce719c61f14574874b127a24fc4a287ef0fe21fd44aa8923105a2bb458981c5028e00dc5728a9715e30a7c25486b095db1f443e78ce90f8a04440878cd11936162c575c3910f3d2ba619f83391626043c64d4ad9872e164c3a5879f0fb324f42f2c95712a9132e3e787d319ce2b64626833d097e1f543e886790cf62b2467487c515c633443ec8ae909961d2c36b8c9b0bca2bac5728a970082045c5894ae58c020ff41fd8ae495d71f543e98d9b251619622f2c7cf0faa338c14e87d319ce0cf456487c5006e08ac43288670fe21fcc491882b0d62179425284a9028e332454b80611625132e3e287d10f9e33a43e98ce7159212fc56c8c4d067a2b8c3ec8cd10faa338c14e86010bfa177c29785390d623364664892309961fc43088865082e08ac01b844695d31f3c3ea8ce3053a1f4c673833d0fa219e433d8ac90f8a18041fe83fb127e250c3f887f31246219c358822b095200dc54b8ae5812e03ca571c6d50a6a162c3a58a1189ca4dd449e47d995b21f543e886790cf609645648ec70f9e1f4c6738c4d067a1f4467487d50bfa196431286210c3e188c330860f02d600dc3ec82d10dae1bdc76747d98f9e334450887d319ce1f446748a1319363a0c7658ed31ae649bc08b811d251e3b3c5898b891dae1d040a38593072e198c41386090fde23fc41e87d9031a21349604ad995b22b86360926e95b31f3c3ea87d10cf60fdc56c8c9b26ce1b3c07f92af059d2b663e787d319ce1f4467486d71d9d2b46954825295932b243e787d519c61f4c6738635199218dc62686330c0217f4227805700ba4cb2564cac90f9e1f5467187d319ce18d46648637189a18cc30085fd089e015c02e92f095932b243e787d519c61f4c6738635199218dc62686330fa233a43e286010bfa17dc1fb83f115a2186c27a844f05f6334401b806519361b5429a858b16260e4419c8d790f3e257c0a3882f8fee20ba568cac90f9e1f5467187d319ce18dc62687d107ee19ec33c936715a12b564ac8ad38fe2236c2734ad18f9e1f4c67387d519c618d46648637189a18cc30085fd0bee13d4227805d00ca04ac093809f15652b263e787d519c61f4c6738635199218dc62686330fa218042fe86190cf6111456487d30fa20fec1fb86110dee18c4567c1e704952b263e787d319ce1f546718635199218dc62686010c6617f42278065162614f419f8063152e12a414f81c7006e1b4c3e88ce90f8a17dc1fe83f115921b9464d8391028e209c41487ef0fe2220c4aa8813113a0b743cf879901ca0f7c2c9858500f20d7c5c48cdd197e05cc0cd4ac98f9e1f4c673853d067e071c36987d119d233442c58147104e1fbc46c84e6958f01740094ac585f21bda55ec44f04a633240238c4c9577252447f4ab38bee0ff41f880f503352ab60c5896190861fd44ae879e917b0fc41f4928f07010df6366837d01f60b3a438c21f190d206e263800b11a624643f147fb8c5210b23f0c04910ae1ed64a487fa8dbf4a8c10245dd823605e2283c861098b4b9c206430986064a6a130c6510eb908b615481e7049107fe0ff838b070e2dea0ffcb77072a2e5a0b6c7cb0a5e16ac2f3416b8966111a06acc930319028e1f485ef0375000e01e80390076034c06a81c70156005c00c8037002a07fc00180a302d60cac1fb816d045a2ae456f80af15c64c7c1848ae5158e14a42a0854d15ce2bb4099826115b62ba41a08ad90db22b3a184c4ad07ee072c2d085470c0a171c573813315b62b540848012845b05b41f5832b038e0334055834906860d442ee81ab035a02bc1168b03163a2bec59181330f962c8440d8ac50a0e1b7c58f85350db20c241c6839115e6) (ReplayFast.packedGroup 6 0x9e45508ca50dae37340678b351bf92be630d87d30f9e34cc57687d50fa22be46d04b378c722eda57cc6d715f2329259ac02f00252c7e1cb818c95d703e426b4ae98dae2baa0a0c7d30f9e18042fe8447158a2b440a08d3295a3365475d84311d8d0506562861907f60fdc56885fd0c02111c5628ae882271f4c3e886010bfa137408986d50282111c76786ff158a2a9c46c8ae995da3b1a199c613165505060a081130a6a1b5462a84dd0c0217f4199844515d23b3a57cc1e70cf520667568e9507ee0fa440c8e2a95d3007c3e987d107f60fdc37f82f9154e2be41258ae900d20a0c97f4ae9803e2ba257cc01f15d201b2199c0370fa61f443e787c50bfa17bc1fb83e90c66184c5928ecf16461bd430786bd0d822be4190851d09960ccc598874b0e0e251459e8ac98fea071441681468283044c36a84dd0faa1f4c0a0802b163e184c5648b370c422cd432b4b379d2a38ac1fb83e9064e3c0418584ca95931f543e987d10dea2b243078b3580ae196258fc02b0c0217f41fb83e9088a2c7c5768ef71c4a3a3c30c8b2310323aa258fc02b002200341fd83f707d2014c125812705f20bb47158e951d5a206618f88188283044c36a81411d9e2a9e3ea87d10c3219ea0a0c60107f60ff40a080f10bfa044c62a84dd07ee19d49a08aa695db1f543e78aed0c6a2f4a576c7d50f9e2f046984aa78bfa18042238011001a1f543e98127154e19845768b2a954f17f430084470f9e2c9c46c8b33166e2a844088c6c91b30fec1fb8d20902318dc58f41418022003408986d518aa13743ea87d30f9e18042fe83fd07f60fdc1f883e9015600a4017844726e6048c093814101e620441168b330cc22cdc5508c6d0c6e366c0208b26902317f430084470faa1f443e783fb07ee14ac33d82510c32186c5998da11d2a39cc59b821d18d905061fd83e907e20fdc9b985fd0c02111c3e78079013e02542958b2704a22ccc59b8aa109520502295c7d50fa232820a0c1c70a6a1b543ea87cf067e050406f80e100860a7c6984141838e162c3e987c50bfa17bc4088813102a1fbc3f887f311b2255441488f709ca1e7c0a38143097e0e54021851f0a55044e62a858b09ba1f4c3e78c6902262d0429b8141001a0044091812708da2ecc3e987cf0f8a18042fb83fd07f60fc40cd8151166a32bc07784591a922a9c0b78173184a344c2dd80af0762179c0d88cb398c223c2657c7cf0fa61f546b487c50c0217bc1fe83e908a2358c05e8aa7053e125434186ad124a1fcc47b85e70b6206f46124b3580221f543e883f7005200bc59a8af3045a3286309867a817b18041fe83fb01792ece3e787d30faa35a430083fd07f6126c2548d49154e11b405ec0bd01dd05066348c550b162ecc01b801f0f9e1f4c5a085370faa35a42f783fd07d2004c07a80f918ba05040dc8d5b093630940978d491c4211442608d6282831f4c3e787c50bde0ff41f480f518ba06e46ad8c25025e16dc0a08c998bce31de414894111e92ece3e787d3168218042fe83fd07f6111c6998bb301e62a9c637c0431b292ece2368c5482271f4c3e78c5518de31dc36d8caf0206044c5d9801299271fcc40a4bb387f60fdc1f883e926e61f3c3e98c9f184a2ecc6498d4908a205e464c4c9f8bfa17bc1fe83f707d24d0464dc029037932663e987cf18f2309464c8d4908a2358c0ab8e4499330fec1fb83f107d24dcc649c7cf0fa61f546b4804d005201540298aa71a66322c33080af0c7237da63cc5ef07fa0fa40dc4c778fa61f3c6378bb3072e31a42c584dd0fa21f142fb85ef07e20fa43cf895d0fea210c0c581511d9e186459186f50d7e1b041c0857f1a26056c6b14c6f8fa61f3c5dc810f195e1b6c7674c698fa61f3c0e181c517662d045dc810f1af21b6c6574c6580aa004a630c963108d31762fe85ef01f2147a62acc5d0fa21f5433f8aff24e2186c3098c550c0217f422287d30f9e0fec1fb8d331d763b3c76386390db610c46458caf1b2a092c9b3801f00564bc262ecaff0faa1f4c3e78d6918ab1b547674c4f828e2bf40c64c4d8e22311e43d8c43929624c2620c36324d930f63f1800a98730c1c2654c378fa61f3c3168732986b007c0094c3187ee0fa418f4c2f83a64a0a562c5fd0c02111c3ea87d30fa2185433086571656183c5624c2d8dee1bd4615c11f16392c8e3e987d11645301e00980f50afd30160798aa497bb044c0094bd38c76321a5e2d28904a52f0631b8c6c97731f4c3e88111021e1bfa593c6010bfa113c3ea87d30f9e2cfc5a08b37164d2ede0228d9a97131f443e787d31ada1f546b586010bfa113c69a86350086366a5bdc7d10f9e1f4c6b687d51ad618042fe844716322cdc69a4b738e0e355a5b6c7d30fa21f3c6b687071ab92d963e987d10dee047437a4b638022003417c861d0242014c0fc4b3b864e0b2a59cc3fb07ee0fc41f4802b26e52cde31a8ec6966b1f4c2fe8601088e1f3c6998b411916011c6ca4b338faa1f4c33087cf1ad22cfc6438d310c76011c6cd4b319d6249fc74c4b2f8fa61f4408481070dfd2c6630a87d50fa61f445648657023a2c62595c7d50fa618042fe83fb07ee092422386250cad2ca636b839105ba1d2c441895712792c963ea87d30c4a08ec32c4b238d86495a40cc30309951fde3fb8818963f01046cd4b1d8216004a58cc60f0ded)))) (q (q (ReplayFast.packedGroup 6 0x18545b28bb10b260e5c5db4b738f9e1f4c3ea8d690bfa17bc717852116e5334610380dc99930f7c0a2889d197f250441448718c2a1962437c02316011fd65088023002603d463c47e98046004a295cbb10b262c7c57e8142872b22741ef425f8702343a06ec02314221f3c3ea8101167e037400987d50f9e17bc1fe83f707d203d407b81b9063e308c083c12d0995037e1fb83f101ee0bea06ec7cf0faa040459f87d31ad2037465f825f10de255c3fa40dd87d2037450887d50f9e375c2f783fd037a308c3e98d6902022cfc19f853d038a1f1401b801d028a004c41388290fde1fc4437889d04be0e5408383df04e6037a083c7d10f9e1f546b5839707222ec40838cac872b0fdc1f481a5076a381c26580fb063d037e3e787d5192a0fec1fb8295190e14ac12540dd9422037c3e787d30faa35a40808b3f067e14f40e2807907f60fdc0558395006e00740738145154a019c034882908821fc4125881304d6037414b8c94872b32fc3f483948feb0cfc29e81c5104e050a1cacd871c221f543e783fb07ee38941288221190d037e50887cf0fa61f546b48101167e0cfc29e81c50fa235ac3e280df006e00740a28013105a1fd44a283950c661d2c36a86d71a9a042c65643958f9e1f4c3ea8d6902022cfc19f853d038a037c01b8145104e1fbc4378e1107f60fdc712825f049621c4706425f8f9e1f5403c87d11ad6075c1358c95072a097a06fc7cf0faa17bc1f483fd01be06f46118dd71c3a3844080860107f603c46348cbf154a185c14880af0c3e4b7a06fce111c3a040406f8c69197e1fa630b92a881bf02ac50887cf0fa61f546b48101167e0cfc29e81c500f229c45378037003a039c0a28aa500ce01a44148219085e1fc4100881310be037c3f4849d115e102a65fcd871c221f543e783fb07ee0924706821d190d32be3ea87d307f60fdc30f86570c2e4d8a652c7d50f9e0fec1f482090d4a0a4220cc011001a1f543e787d30bde0ff41fd83f707d200c401981bd04a2092461186230c2e106432b8d5718a604bc6a380af1bad328614d80410f9e1f4c3ea8d69067e14f40e287c50c0217f44148865127e0514595844d0c6608a43a481fd0e023092595c011001a1f543e785ef07fa0fa462980311a8e360c0de80af184528463e787d30faa35a40808b3f067e14f403c87d11ad60fdc1f88a1107ae0e5c1c88395176232b464a818f2716024c5828aa509462a5c01b8043008234c46438b13045a079c3268033165528463e787d30faa35a40808b3f067e14f403c87d11ad61f141fe8a110bb6164c2c5858f17623534582818f023a027c04a8cad192a2a9436b829715c6028c6118b190e9618cc54b8043008234c45898c86952f071454b4b29905225044094b19838a24fc4a287f10fea204c44e882d01c20f7c0d5814295c71f443e787d51ad61f4c6b4811d195a1b5c59f85fd006200a4017816b18d234c458c80431b4128463e787d30faa35a40808b3f067e14f43e28a11006200a40178c690c662b8c3a4874b0e021b4c6128c5495c71f3c3e987d51ad2040459f833f0a7a071403c87d11ad61f142fe85ef07fa0fdc1f4893d128a1fbc3fa883d105a2c7c0a18bb1031e06e4611812f025a355c265851f063e12fc1598ae3165231b66a6811d195931a630085fd07f60fdc128844d166530963ea87cf0bfa17bc1fb83e90a4a0c9c5e9cd570262132a508c7cf0faa17bc1f483fd037a308c3e98d6902022cfc19f853d038a1f446b58a111aae04bc0a18c55104e1b4c3f78bb694231f3c3ea85ef07d20ff40de8c230fa635a40808b3f067e14f43e285fd0832147c29284bf0e022f4c36984ef0e8e28446a648dd8fea23725e9c5ef0bfa1f3c3ea8101167e0fa41fe81bd1846106429287010a3e1b1c00887d31ad20cfc29e81c500f21f446b587c518aa04b42658bd309b2084401a8037028e2c9c41386d7184910663ea87cf0c020ff41fd841f005a10646a380f11a622a9402180af1b0531563e787d30faa35a40808b3f067e14f40e280790fa235ac71581430daa1b5c4138d4d184b32b43f7811d107a2c7c5d84bd38f9e1f542f783e907fa06f461187d11ad61f4c6b485fd0a3e13242bc8d4d0daa393c6fe819f1c552f063e887cf0faa35ac3e98d690daa1b5c6a681171959221e4b1888682030fec1fb83f107d24dcc00e80790faa1f3c3e88d6b0fa635a4080801300a6015464f804d0052321c3308aed18462a9419e8d771c4a37dc14d81ab033e4cfc725818f176104061fe87d10f9e1f546b587d31ad21f142fb85ef07d203d407c8105020604040dc8d4d195a1bfc5d88c230b161b541c88d79163e393c42181570fea35844ae857f0ebe1e6a5dbc7c512aa1e7a5d9cedf1c561f543e785fd0bde3bac28f8b418a02355a593c33f0e8e2be60a38aa1928a236647d882c82834b6476941138faa1f4c30085fd088e044c30986610a5609b459541138bfa1804223814102261f543e987cf0bee0ff41fd8ad11a6234cc69184f501f22be477b86d7194a045c08f8b2711b231b44088aa101e202ec00948d995a217f430084470f9e1f4c699814115f23bdc36b8ca50faa1f441fd83f704a6236459ec61b0cf52be62fb81410bfa1f3c0898601088e2b4469184f501f21f4c69987d50fa20fec1fb8aed04a60944013861b15f219e433d8ae511b2) (q (ReplayFast.packedGroup 6 0x164c0e187c5017a097c59f82b797822ab212fc0bd0f9e1f541f485ef02020ff40dc8c230fa235ac3e98d690bfa17dc097812d1aae132c12f82b71a9a13242bf85210e4e1e2a15bc33f0a7a0e5c2c981c30fa61f443e283f707d2137436a8e4f03161bfc178883d098a0c8a12fc1010f9e1f541f485ef07fa06e4611812d025e1f4c6b4853d017a15543e88d6b072e164c0e18a6f06aa14ac6a686d51c9e062c37f82f1107e39043f892a111b6139205ec2b704be02f4009452b8f9e1f541f485ef02020ff40dc8c230fa235ac3e98d690f8a17f42fb853d067e04bc6ab84c90a4215fc380875f0a561b4c27a452b872e164c3cd87d90e8d0ade3e787d507d217bc08083fd0372308c0aa8d0f0fa235ac1cb85930fa635a43e285fd07e203dc1c0875f0aee0adc6a6810b020a32b459f86d7067214f4097879b1aae255429084c58fde1c0449e8746856f1f443e787d51ad60e5c2c987d31ad21f1436a853515aa1e6a12fc7cf0faa0fa42f7810107fa06e461181a303420adc6a687cf0fa61f546b485350fa235ac1cb8593038603743e2860107fa0fec1fb83f107d2007c079937304be2a9459f87ef067e209c44d88f3028e0f7c06d85e6856f1f3c3ea83e90bde0ff40dc8c230fa61f442fe85f7022a047c59f812f1aae13242bf852109ea1b1430c86f6817b1f3c3ea83e90bde04041fe81b91846067c06e83fb07ee0fc415b84c5160a115405e8aa5010e36ac014802f26e63604124852b167d13163ea87cf08a213146a342b78202067c0c085fd07ee1fe415b934117822d8c6fe42b78faa1f3c5388a6f0202054c30083fb07fa03740778aa5033e36ac03f800b0fc61f9443e8011001a05540c08b3f024204b416882ed056e37aa3fcc7d50f9e0fec1fb83f107d200a4018802f26e62cfc634812f025a309430b8d57099618843938610898b1f3c3ea83e90bde04041fe81b91846055468781530346067c06e860107f60fdc1f8887112a625544ac87f90fde1fc446288f3098a00a401780f326e609245528b3f190e328459944c58fa21f3c3ea8d6b0b26070c06e8a7114de1f4c6b487c50c020ff41fd80ef1b56378c552801b093a002c2f3847d0fd614bc29c84c490e31f3c3ea83e90bde0ff40dc8c2302021f443e787d51ad60e5c2c987d31ad21f141fb83f115d21e7c65686d305f60afc5e084cb025a2cfa080c7d10f9e1f546b583970b26070c3e98d690f8a17f42fb81010fde25543fa887115d21e7c65686d30daa037c6a68bc1023e2cfc29e833f0286209441487f90fe2238447a801309ea12fc44184510992351c6ab85b30bce143424e8499080a2a9469880510225220e3e887cf0faa35ac1cb81010fde25542c987c50fea1f4c6b48ae9195a1e7c36986d51a9a070c41e818b023e037c0a8801307fa358422c8157184603140514871960a1fd408087ef12aa20f43e887cf0faa35ac1cb8593038603743e98d690f8a18041fe83fb15fe2ba43cf8cad0daa037c6a6811f163e021c55280ef24a603ca3fac61b255114ae0208c8684bf1f3c3ea89550fa235ac1cb85930fa635a43e286d50f3d041e0e1818c82031f3c3ea81c30fa635a44138101167e14f419f814282031f3c3ea8101195a24f43e98d6907f60fdc1f883e926e6040c5e0801f022e38ac6a682f10a6a041c19e8c8700a6004a083c3f7178238ac57f80dd1b5e0fec1f483f126e61f3c3e987d51ad21f143a5874704be1c045528323010a132c64a8b730d8219d49374101904e1f3c3ea87d31ad2040459f81070a6a14e46a68d31020a0fec1fb83f107d24dcc08a8c6484bf017c0308aec820f1f3c3e987d51ad20ce43e88d6b0dae1f1449e87470e02209c0808107167d04266ab87070995041e3e887cf0faa35ac3e98d690dae0b441fd83f707e20fa49b98e2b003e1bfc277810516e6186400984cb16462ce418f41018672070c29e814281bb1f443e787d51ad61f4c6b4807902022cfc0e2853d067e037429580dd0fa21f3c3ea8d6b0fa635a40838cad0dae008c5088013165e38aa06ec7d10f9e1f546b587d31ad2041c65686d70fea308c0808b3f067e14f403c87c507ee0fa409684cb01ba0c8c3808747127a1fbc41e825f1762063c084425f838a164c58f41098f9e1f4c3ea8d6902022cfc19f853d0f8a1f446b58107195a1b5c3fa8c23025a132c1fb83e901ba0c8c3808747127a1fbc4aa88830722008c50883f105ba004c59781091c9e35342c5879b0ebe0d8c12f40dd8faa1f3c0808b3f0fea308c0978d570046037450885fd0bde0be429080ff00250be63e987cf0c5e0c6c3648732820f041c0118a1125e1041e06e87d50fa60fdc1f8810705f22c34312887105f5219e49388668fe7008c13581f685f3041c17c80dd142218042fe844f088a00dc31882170fe61b4c58e4b65838a313a58ec7cf0fa61f546b48101167e14f40e287c507ee0fa4593870106451fce3e787d5020e321c06e81fd0fa635a40808b3f067e14f40e283f707e20bec0eb8147105609ac3f98c9510ce0a5411242f980462844080806d1665041e3e787d505f21fd46118101167e1f446b58b1d1a9a162c62a8cd1020d2c760118a1116390be63e787d50fea308c3e98d6902022cfc19f853d038a1f446b587c507f60fdc1f486d305f2386409684cb06461c0435e8747164e24f401b87ef04a6) (ReplayFast.packedGroup 6 0x6e2085c01f158a2e2204fcaff0da61f443e787d31ada02f41fe85ef07d201e40118097013e2aa45da829f0952220c0b6801301f203dc0dc8c2710e21af40c4810b1a9e1be429a810316860cfc5c48037152d042e07b80f910e21c0405e84a9053e1f443e787d31ada1f14085810519622d0c19c838f0a7a2c643a341898d7a18540c3c6210c2105b657f80bd0f9e1f4404b8aa909520a7c04f8bb5004601e43e98d6d002205b45a181230de604820b6c0bd0952071c3e887cf0fa635b42fe85ef193e309c0c38d4b08a235942c385b102ae062441d884512c6229447388fd0ac205b425f8d5d083e147a0c3c0bd09520a7c3e887cf030e055412a8d14910702f43e787d115fe025c55484a9053e027c5da807902a221bc07a8883193e309c0bc818708a2352a441c0f515fe02f43e787d1012e2aa4254829f013e008c03c87d31ada2d0c61981230de70cfc29e86f30dca2a5c01b804100862e246468d35108f19243084815837a309a0c3c1c7015e16ec070880f102a258c4938847108206c41e7818690fb02f43e887cf0c0217f41fd83f704a611346468b371a6921c63e887cf0fa635b42fe85ef07ee0fa429083231aba132c38381331c5d14ae2c98961163d13163e887cf16da14ac6ae425f81ea4a22080c61904be2bfc07a80130202007c2624843838a0cfc29e814315421d2a41ec8fb10851f9675892a11ddd13162fe85ef0fca11642bc87f1098a148420b87f98d7a18423f8c6010bfa1fbe21684270c46113a3f2c5ef07fa0fa42468451037a05e23f1c7d50fa6188c32c47d996da35745a1852b826238ba12fc3f107d2097c29583810d8610643058b228e4f1f543e8860b0cf514ae35f87d30fa2186461644198c32184212fc5f707e20ff40cd87cf0832097c63c8e45021304245d78b9902c22d82084c1091806055c68444e5823e0a4220cc7d10f9e1afc3c5425f8c3217dc2f78ae10afd047e246845882271f443e7878c821b4c84358410982b6055461040dd8c521a92062ce8f1df20c1475440bd8faa1f3c06e80bd17622acc062801f0e8203743e787d5017a2ec4062801f1566004c3e787d30faa35a405e8bb1021a044c5dc8b3f038a031401b87c50a7a2c9c38085fd0bde0fdc1f4802b064e14940844113818a04342fb80dd07e20ff43e787d5017a2ec40cd8ab30bde0fa40898029005600b440c8bb3037a0de42bc817e822703743e787d5017a2ec4062801f1566004a062c10d01ba044c0628dcc82271f3c3ea80bd176203740808bb91566044c00987cf0faa2cfc30083fb07fa03740798aa50832321c59980411655044e3ea87cf0fa2044c6b541018fa61f4408c811b0dfd03163e787d50c020fec1fe80dd01e62a9408685f707e202f45d8819b0bfa36840678dfd02022cfc0218d31018a0034223848d08b205bc06540c58f9e1f5430083fb07fa03740798aa5021a368405e8bb102022cfc0208c87018a2acc1fb8013005e2b8c40c824905da049a080c5fd07ee4d02062c7cf0faa18041fd83fd01ba03cc552810d0bfa0fdc57f8da1018a321c0209341167d031606e87cf0faa2bfc0868dcd0fa235ac0628d310202044a086c7cf0faa02f45d887d11ad61f4c6b486d50dae31b2080c7cf0faa18041fd83fd01ba03cc55280bd17622acc6d08043019e2cfc6fe810d24b9031630085fd089e193493840bd817a03d43e787d30faa35a40628d4d0a6a1f446b586d5020202f40a883970b26070c0c087c5003e062c0098123107a014c02a87ef190e2bb449e833d0e95031605e87d50f9e03146b0857902a21f446b583970b26070c3e285fd0bee13d43698aac820302f407a87d50f9e02f40a8825f1a9a0fec1f483f107ee04049b980c51ac215e43e9811f0c1a183c2958b3309ca195c5e2452b8faa1f3c05e815104be353408f87d31ad20fec1f483f107ee04049b98b3f067e14f40628d610af215f43e88d6b072e164c0e187c50bfa17bc0c5883d0fde24f429586330e961d2436986d70e0232b4368852105822f4a295c6010bfa113a12fc7cf0fa61f546b483fb07d20fc41fb9373167e14f43e88d6b072e164c0e186d503162b4c41f411f8f9e1f541fd83e907e20fdc0809373167e18041fe80dd01e62a9405e80c51ac215e42fe85ef023e004c272852b0082321c58984190c92147c12f8d57025e308a295c7cf0faa18041fd83fd01ba03cc55285fd1b022cac043816b160913963e787d507f60fa41f883f726e62cfc30083fd01ba03cc55285fd0bde34c459980430832366428f8b411b2d047e3e787d507f60fa41f883f726e62cfc30083fd01ba03cc55280bd018a35842bc811f18de34c2262c5fd0bde148428f862d0851047e3e987d10c0217f42fb844f09ea047c30a86f6818b1554062425f8bde0fa41fe81bd0faa1f4c3e785fd193e00c40178b3f0a3e1cc461240c5817a06043ea87cf0fa235ac2f783fd07d2116407a8179037a03142468013003e044a06cc3f707d20c7c3178322817b03743ea87cf0bde0ff41f481b9184602f46b081570b6236cc12f80d9167d0ade15f838081b31f3c3e987d51ad20cfc29e87d11ad60e5c2c981c301ba1f1430083fd07f6062c41e87ef104e23cc0a385e7006e0364602425f8f9e1f541f485ef07fa06e461181570fa235ac1cb859303861f1415b40bd8fa21f3c3ea8d6b072e))) (q (ReplayFast.packedGroup 6 0x1443e887cf07fa17bc1f4801f00c22aa40de8e25184e067c0578e4b1a9603d46294115822e00dc2ef8114822f1fd43e887cf0fa635b405e83fd0c020fec1fb80f104a605b208ac7d10f9e1f4c6b6833f1aee02f43e28d9b028e015c41688fb12521ac2026c051080a1f443e787d31ada02f469a84a50c6a14e408a8437116e249c415822b1aee01345a1833f028d01363e787d1009a32c405e87d31ada34d431a8115045635dc252853900a2101421b88b5128223d43e283fd0bde0fa408b810f037a38946a78bb5184e06b42c685e6809b045405e87d10f9e1f4c6b68d350c6a08ac6cd801f1aee027c77b84a50a7201442028437116e249c415804d06721b640a38d4f157a2d0a115c7d30faa014431186570c1a01343e887cf0856198405e8d35094a35b429c84050c6a10dc45b89271056027c1fe85fd0bde0fdc1f481bd184e070411580f90a320ccc6d0814f1b4a2d0c3a181468667013461a422b80a201342fe85ef07ee0fa42908d95186e007c11d92f1063d04563e887cf1a6a0ff430085fd07f60fdc01b80f11552010c0a78b4281bf37f46fb873f1c010256367861081271b1c379405b8d8e496a028c7cf0fa218041fd83fd00a203c455487d50fa617f4223805b1a6a2b44586861725b6015202dc5fd0c02111c3ea87d310fa0ccc3304051817a1f3c3e887d31ada014431a8d350c0217f4319844480a31f443e787d31ada014408a805100ae126c2ef87cf0fa2016c55481c7006e024c47d80df12562294435882d0fa635b404a8c8d00ca2c5c5a140df817a1f14358409584321f543e9822903fa015430f86130cb1024e3e787d100a2126c2ef8057006e1f4c6b680bd0f8a21a449486af0d0601540fe823b191a0cf4114405b80a2015c01b804d013e1f443e787d31ada0ff430083fb00b603bc031806100f232345a1833d038a14f404a86e51a9e1be464b8093176a004c3248147071e20b465888fb01be21a40eb822a8df31f443ea82590cfd1b9604f85fd0bee4cb427a40958fa21f3c3e98d6d0a7a01e404f85fd0bee025c04a8013192e2ed41c986491a9e03e427a46498b1a2d922efc0370fa21f3c3e98d6d017a0ff430083fb0bbe176c25484a1155234f4077806300c2025c04a8079191a2d0c64b8bb5067a0e4c5b2449b8c0217f4222805080af02f43e887cf053a0a7c6468063155101561fd83e9052101463e887cf0bde0fa41fe81bd184e01343ea87d3003e0144330823b00261f4c3e783f707d203e407b8c5d063e1cd443840518fa21f3c2f783e907fa06f4613804d1bee38940cf8b011c9501363e887cf0fa635b405e87c507fa18042fe85ef07d2015469a84a50c6a14e402b8037005a06f461380511bee3b6c7128649168601340298aa9191a0a7c057833d1a96125434186af124a249c4a1849b0e9119260e087d10f9e1f4c6b68539017a18d43e285fd0bde0cfc0978d5d0a4a1c0457c874880a31f443e785ef07d20ff402b81bd184e0704015802d006e02f43e98d6d00aa34d431a84a50faa1f141fd80510cc22aa4029829f168619243578683052119263e887cf0fa635b419f8539017a18d425287c50bfa17bc4928929124e23ec4a1882b11721d240a2843709371c0428486f880af02f43e887cf0fa635b402a8d350c6a0ff430085fd07f60fdc1f480f11552126c019814f1686010c6cd80570521126e24d83fb00aa1f543e983e90cc2015c104829089371f3c3e8805515a234d202bc7d50fa632bc330405589361054324849b102a1a0c20a80bd0f9e1f4441d8aa909520a7c0e387d31ada1f141fe85fd0bde0fa401b805700aa06f46468b43184e18dc19e853d0d5e2494493894310561d240a287010fb1192630085fd088d126e3e887cf1a96126c41d8aa907fa17f42f783f707d2053c0de8b43184e02bc6c18041191a2c4c3248ca489371b9405e849b0f9e1f4441d8aa9053e071c3e98d6d0f8a0ff42f783e9006e015c0de8c8d184e18dc05786af01c6220e494881791f6205a41dc3fd0c020fec93346e5802200343e887cf0fa617f42f783fb07d21a0c1488b39042200ac0198b4319d2324437248158c0217bc20a849480a31f543e983fd0c020fec0788051009e1982408c29f095203823ecc12f0df314946ae46f38fa61f3c310873082171f443e783f707d2042a372c525098914d671285011dcd05b655488111919045619e833f191a01945a1410b8646045205fc0fb0025027e55387d30fa21f3c1fe85ef07d21864591809f017e1bd436086bd02161f443e785fd0bde0fdc1f4851d10e20c8c6138ce9193e1f6205fc09f0c322c8c3e887cf0fa613bc05f86f70c22045c5a1816d0fa61f443e785fd0bde147c06c842399d21cd4262416d8fa21f3c019862d1862108c08ac4c519d102fe277809f0c322c8c3e887cf07fa17bc1f486bd017e042e0188871102902fe37286bd09de027c30c8b230fa21f3c05f8871184d02fe008800d07fa17bc1f48c9f0242326c5bd409f8c322c8c3e887cf0fa60ff42f783e9017e13bc61686bd10e2309c0b687d10fa61f3c04f861915fe2c8c05f8c2d0202045400f8b4315ca042c55440bf813e04043e986190fa21bd436086bd0dfe2c8c57f87cf02062d0c438810b184e2aa405f92fe8207040c5ee410b8bde1b0435e87d10f9e0ff41f48871184e042c0b6c01301ea) (q (ReplayFast.packedGroup 6 0x335c3b2876325410ae62fe85ef160a0ae2537c76525350ae61f483f706422c3453788b70c1e182c3e987d107f60fdc1f883e909961eac74d8eb303a6081442c894b10f60ae416886f71e060b5c3fa8e7894df22dc58447e787d20fdc1908edd1dca3b8c7438a6f1d450566304800b25da241a04cc401002a0fa41fb83210faa132c58487ab1d3639540e982051136217c47788af0fce103c005868900ea05646e98099170d2c267838e991d622c247294b0d9dfe3a4c77e8eab1c9a0c14584c36325352c1607e8525154d2c0677e85091c512bfe1458ae4958b05045628ee295cb0fec1f48ae515f3189c1484aed8aaa1162572ce031bce0fdc1f483211542187c0e9886f1bed2b8e06c851f0e692b563e987cf017a356c31a8d2c95a7332c3828d3e95a31f543e98d550e0a334a562d2d71db12af63ea8ac4916f22dc7088b31060e39fa3f1c82d0fc5284641687d50fa61b943b28c591a1618ec67746e58faa1f4c3e886e49033284441687630f562af440c4ac598f64b4c6934a11942220b43d58abd9dde38bc2808ee2905b1f4c3e780bd15da20b431c8d3294231f5450887ab1dc63bbc20084c7119e252c454840f081a1a249698c7a95671de498e84c6955b38442808e8a954f183c552c57909b52a861f483f7064237e46f38e011bd629be3d58b08902b205477c4a118fa61f3c05e8d5b0c6e32024b0cf071dca1f542fe85ef0a4a38cc284830719a5255606c8734928718b430787d30f9e17f42f78735059e03fc28f493f8802103c49ec00b1152252c3ed49138ed21dbc02648e1a566131a438c7d50fa621c496a8cc50c6e331a46ac8d5098d23162008f071d663bcc18284ff0fda081245bcb31060a0c2c70a489b9e0e4a74759487d9d1e031494d8ea890e31f543e98c49189618d461f486f9be6100470087d50fa617f42f78dd70a4a0c2c2848cd519a618dc31a806090d74a8c101484399a6311431b8cd4907731c4639863518bd20b63e987cf15da322a414c7ab0d2120663e88c7f25a634aa40acef51c4a3aa43d58c389013252c48947e387ee0fa419080c509951f6697482048f8b18d463e4743860a3a9237ccd510eca354a379c60f07ee0fa432446f192121822377c02100251b966b38c850c7634ba370c6010bfa111236cc7d1099632dc3b18cbc8d5f1dc43b5804c8cc303ec324c327059d177e0e9930a80e3067c05c800b24d22022037c071001a01ba29cc1c30676051a283c043052e021454b45058dc21bbc30842ab855603ba225c5c30f85053e0bf84db0b9606f2029c053029d0ac625e82b101e1112622485fb0895131625985970c09126e3e686ae884712ec077433d8de2167c3d343398fa20d34374875886671b24115c0ff09b504ae1cb879c824b04ac0078124831b15042e384ad0c0905b61f983e30c62045e3148290822b179c65981b2821714cc21a41058a6204bc0a14103838e021c2c8818c813f070c1c980850319019636080f900c713bc26c4057867e14f42f38c77028501363e787d100ae2d0c02680650052027c3e98d6d003e040c0098cb1020a03dc6a786d90506206202bc04d00ca00a401b80ab0fa21f3c3e98d6d017a1f141fe85ef07d2071419f853d028e20b441488fb12822514409801f002603e407b80f50372309c43887010e9218d431b8d35191a015c0318aa90952038a032c7cf0fa218041fd83fd00ca03cc55481c70fa635b42fe83f7029e2d0c19f853d0216250441481151a6a010c0a341158f9e1f441fe83f70bfa053c5a1810b128220a430083fb00ca03cc55487d31ada14f419f81c7022a32340208146822b1f3c3e8860107f60ff403280f315520fdc2fe814f16862e24223804d00621f4c6b687c50a7a0cfc319810b128224fc3a487010bde0fa408a8b0d004e0c9c0098ce9098a03e4290411587f60fdc141824882171f3c3e8860107f60ff403280f315522e2431980bd0f8a248c5784065809a1f443e787d31ada1f141fe86010bfa17bc1fb83e900460194437801301ee03e40a781b91b2a2d0c61381c5067e14f44388701021634d422786330e92251447d882d028604b46748283063d042e3e887cf0fa635b429e833f038a02f43e283f707d218d40238749191a251447d882d028604b458a8ce880cb008c02687d10f9e1f543e983fd0c0217f42f783fb07ee00c40178447029e34d45a18ad10cc2092430b826b0cae07ec31082ed0a4a042a030c5070405016e0e3833f0a7a141407140518c5a016a026cdef00a20ff42fe83f7009a0184220814f00c9024e30987e280cb1f3c3e8860107f60ff4028804d00c211040788aa90fea027c2fe85f70bde0fdc1f88b430126365427a804100ca323417d824905f21484262820719d1024e3e887cf16861f3c3e8860107f60ff4028804d00c211040788aa90bde0fdc1f481bd184e02bc6a584111aba024c09784c51b0e33a40208327040e3232032c7cf0fa232c45a18051009a0184220860107f60ff40788aa90c66027c3e98d6d0f8a17bc1f48d4f0db2368442180cf1b9a06f40118c27024e067c07a8e4e80c301343fa80510fa21f3c3e98d6d017a0ff42f783fb07ee0fa40308637191a094c031806515522d0c0de8c27015e352c91f84110845018602687d10f9e0ff42fe83f7022a2d0c030814e822b1f443e787d31ada14f408a4061809a) (ReplayFast.packedGroup 6 0x3222498c4ff1de51f16167930308b11bde74d830b1c651bce3e98abd25a61f12205cedb1df6392c9808ee6857b075415e41e58802102a06fc7cf0c1e1f4495f81e50506037a20bc01f04a5037e06f81e50c6218ac307860b0faa1f4c3e88e031be637ac6fc86630802075433d87f504e609646f18dab0036213416882d70dee37f206fc1e50c5e18c431586250c1e182c3ea87d30fa21bcc07f84171c0637cc6fc8e010cc610043d5867b0fea09cc12c8de31b56074400d884d0c120b4448086f70596252c06f82fd12621c32550cabd1a5218dc63149558a4a136a4a1c4011d7521360f1860915762132379c1e50c1e17dc2f786f3260615fc1bc8213059d1bce0f2862f0c6217f42f7851d0c561f3c30084171c0637cc6fc84951c0237d457687ab09fe354a20bc28303cb07949478e8283cb0794316862915421bcc20b89428fe30fa41fb8321116e25544388814882f00c4009862315e618b41f483f7064218a43ea87d1091a2cbc20b8f071dfa3a6475888b725361d946708689199d105e31683e907ee0c8431187d50fe21eac74d8efb1d660c1443892a5082e1c0c94b8cd28fe318b41f483f70642188c3148e931d563bd41828871082e1fc2597c62d07d20fdc19088b709951bce0f28aa10c5a1bca3f8c01f0fe12c763d584cb105a3a3c1858e2495430794316862901ee250c08f80f90022003c2fb85ef180d250e5508e028db31b6435787d109961b643b28cda90df17bc2fe85210f9e3a6c71e8e931d32384459b8e8a86671f543e880bd1abe1d9468141e58c1e1f443e781e50f161e241bd83330aee1b92199c7cf0c1e1f443c5837b251e39fc74c81d51d0e1e242aa83550aee3a2c27f88b7254107963e881e510de2ccc313862106660de407d8af30dc2250c76e8ee51db620b458e8a110eca1a2447f80c9170e05fa4a1c1e510de2ccc199837912861cbc31080fb0dc22bcc3138b2f1d363bec77f8e33168214045538ef2965f0794599833306f2250c39780fb16e60de44a1872f16f523fe63a86391a390cce0f2886f1666188431388ff01fe2cbc76e8ee506664adc5c3c6e115e63b6c4168e870c161f543e88b1d14221d9434486790fea1144733821f18e90cce07f860f0666136422c872f0596031c6154b2f9dae07945998b2f16f61cbc95b894296f73a0c3e787d30e6a0bf43318b2a965f07944378b3311fe03fc30587d50fa22cbc5b9c86f03ca2ccc31086271dea3a4c0e984010c161f543e987d10f9e1cd417e820510c2225c48492ad163a2db64898608965f1cbc9568942955b074c92848ff96661884313860b0faa1f445568edd1dca3a1c76d8ed90cc6074c20186090cf61fd413988ff04b2399c6e28949165d2ab62f785f70afe2ccc31080f715e62ab474d8ef316da14047194b6d8c4e3bfc3108efb0dc217f42f7851f168320b43e987cf0e6a2af417e8af98d122d82556c5fd0bde147c31086e115e61f4c3e7873505fa116423992b70df22ab429a8b41163a2844357863515f12d8e0e986df8cc61b7a5b0c40125d249125a1c7d10f9e34b469287631a552d0620092f924891be63e887cf0df21abc680876319fd2cfe77485011c512ce649a8914966f1eac2ae85031aa52cce07b86f38c161f543e892ad0de52cc677493011c992be631c8c8295cb3a2c9808e3c929b1eac3bc486f87f60fa457c886e8df31f443e786f919f921be1fd83e90522379c1fb83e90c3e37dc19381d310dd0ae63bc924d1299079657282b903ca1b9257fcea31db2100c7728c411c912b8e76c84031dca39242ae88e095c3075493648a78fea092a372c7d30f9e17f42f78ae283cb18840f28e871db63a8c37280fd01b22bcc370887106063872372cee51d463a1c7248363061238720f2c6210c4e182c3ea87d30fa21f3c37280fd15e61b8406c873512aa2bfc0f292ad15e61b84747882d1cfe182c3e883f707e22c7415a87650fea2b8417d8ca3195630ea0f2cb3309ee03f43708af30c161f543e881e51d524ab44168257166228420f2cb3301fa182c3ea87d1255a2bcc37083031c4a20b42008257163a284412c82b50d12103c45387f504e625247068daf109a087c00d81e496673a4c75583031c512bfe4388e8f1dea3aa457f8b1786aa4a6a4aace9b1df62c5c43846e58fa61f3c372895496571004591c1d30dbd2c7e1b18e4a96270814537c00b25da217a372c3f107d20e0431086270e5e29bc58986e51d363a3c73f8b1f1c791b961f484f707e20e0412b87d50fa22c5c5918ea916562cc43728d0d163a1d8c2688d028dcb1f543e886af0eca357c2688af30dc21b92598c1d304b21004344840f114e1fd413989491cbe36f4597c84d043e006c0ef4b2b9d520fec1fb87f504961b844164b23860638947038b1f86c603e458ec7d315e61b8462c8a110c722c6631b8cf0962f3acc1818e3296270fc41f4838108022bfc74d8e7f1c7a198c0ea8c4095ff132c27b84010faa1f440e9820510be23bc457840f081a11cc344842f197233843b28efb10e211642688af294df3bfc7498eab1c9a38a43ecc36306110ae63ea87d10bfa17bc1fb83e906422bfc3f384010572147458288b70282132c66b8cd314de281c3d586890fb23a6a537c3e907ee0c842658f071d3229bc7584b0587d20fdc19087d11dfe3a4c77e8eab1dd2074c18284ff0996))))) (q (q (q (ReplayFast.packedGroup 6 0x103c45488af129623bc467885f040228447738efb022e392a508d28f07f60fdc1f883e9043e1fd473c8e69022e38e24aac0530fa61f3c399873105fa13dc5b040df850a3a0c02982850f9e1f5435284730516028c06f48ff83a622bc477885f0402087c5d7487d9df621f4754480d8802074c02987cf0faa1a94239828516c2103c18280c5115e23bc42f8201043e1fd472f40df917a4a3c45b880d0f8a3b8c7728ea31c920d8c06f47c587d20fdc19088b7099622f494787d30fa22c2406f87030a1233943b28e3281471f3c02987d50d4a0a2c23982850fa6028c36787c50e661cc417e84f7101b20346f38e871c2238f4200840f10e301dc0cf9306901b074c5b08df31c92387403b819f267608123f1c8ef1019197e02987d50fa618042fe83fb07ee0924223865e8f8b014c3e787d50d4a17bc05186cf01fe0a143e885fd07ee0fa4292832709b60b3c22886f784aa19fa350c509081d07be1fd83f703de092a051c0530fa61f3c2fe85ef0146083e364924a81471f3c02987d50d4a0a2c20b83fd014611cc142820f0d411b965a0882c841f17f42f7851d0bee15fc562820f1dde3c1c7178e53033e23fa350cdf31bb637d470193011c01105e3e887cf258d083e56283f707d20c9c2fe85ef0a3e083c1068ae51d35083e7248e1d157a067c5f4420d96c22cbc37b420b8802100c76c41178aba131a06ccf071df61bdc421405380a60fdc31880d907f6188c453405380a6082c06c40df87d20fdc19087d30bfa17bc45b8525099632d43818cba80a70fa406f80ab07f60a4408b86a11732014a0f6cbe9015e2a52029c61f0c4e1a841fd80d907ee092c128802103da0ff42fe85ef07e22f4c009852500a61154553825703ce4e2c09041ed81b2045c30783fb07ee03fc3728625041e083400982cb03da105a377c02d0ddd1b963728b7b01bd1c9e2fe85ef12a91b9608b80ff01b2183c1fd83f707d2187c315862704960c9c99842158fa61f3c10a92630995085638187091999036608b80df015618042f787270c4a18ac318862f092a28443f18edb1df21f1475480d9042a2e64009801503aa037c2008e4b00ee01c471240d99d52045c06f80ab0dca03f406c8e251c960c1c0cf8be68fc71c9c31885ef0c02037c055862b092a18bc4388ee31dfa11dc3f1883a953f11dc7654a118e4e18c42f7860101be02ac31584950c5e18943f18a111df23b8c77e84771075284659987270c6217bc30080df015618ac24a862510e23b6c77a87c51df6198c3d582130d22132c48d92f7178921c639387e30c6217bc31785fd105a084c43887090a4a1bca3f1c6310c4a1b82393c11701be02ac1fd83f107d20a44350861f0e4e3a3c3f18e7f17ba2e245cc8e9b070238f4508836318b218e458c47e381be02ac1f483fb0522187c3938e8f0d42045c3e987d107fa2ccc5da8e9b105a20ec22a8b9901464adc12b8a1125fe1f8c31c863515751f8e508882d0fa61f4454f472781be02ac1f483fb0522189c35087e30e4e045c94788b717322c22393c117251e037c05583e907f60a4431387e31e0e187c77c81d30d42183c3e987d107fa03fc5da882d107611545cc80a30e4e096412a92ff059e0b3450882fd05a2081442c894b109e2c7c54fca9f163218dc3b28c6a963f18e45d847e3822e4a3c06f80ab07d20fec14886270c3e1a845e087e31df63aa45cc887d963e21f23f1c0df01560fa41fd82910c4e0fdc5e08321022e4a3c30f86a10fa61f441fe83f117ba1f8c41d88710e0a0c14759845517320e04051825714224bfc54f863915772aec62d4bdd81be02ac1f483fb176a0a425e9c0f9022d2f0608b80df03a602ac1f483fb0522187c30780ff17824adc12b82cf059a096417e82d1040a21644a5884f0fea09cc73692c11b912f1620087d30f9e49942074bc181be02ac1f483fb052218a43138bb5176d2ee639f870e953f30340578a9e90771f5441d8bb90c7618dc68c4bb98faa1f4c6a286391a352ede41685fd0bde0fdc1f48525064e2d065a086f2976b18a430f86e0976713dc17e8734976307745d7c7f51ced2e662bc84589713045c3078b738fa21f3c9674aa7822e183c1f883e909b62a9c2bb8380926f246449b494f9232253a5a0c70910e11b961fe85ef07d206f208bc0df01561b9431883e907f6045a47fc55d18311b9630787d10f9e4afc37247c59db611dc77a46e58dca18bc56287c4902b2844416868911fd1f16372820b04261f142fe85ef0c5e147431586250dc22052569cad31a85205676b86f310291f162f786e50c02037c055862b092a183c5998b4104261f125a0cb330bde1b9430080df015618ac24a85f716e51b965c48b410dc920ee3ea87d310752e2606f80ab07d20fec5c4829090871f543e9884296331f4c58c8c5891ff28443e987d111fe1d94628863719f124c677289311e0d2a865508e98961f2c3c7594b8996820fa41fb83210bfa17bc28e80df01560ff445b81bd158a037c05583fd0c020fec5f486a1199602bc54a80ef256e2e1e13982569683037c5a0862716f702ac02a4b4181be02ac1fd83e916820a425b9c3790afe11625a0cb330c1e17dc2f783f707d20c9c3508459260615fc59bc379059d2a8674384ff1d151bce3e986f315412cce30787d10f9e4b12597c30b1c424c047034abd9d0e0c2c70e4abb8eca) (q (ReplayFast.packedGroup 6 0x4a3c7724095818a02540f7928f0c1a1f4c3e7805303a6100439982fd01463bfc94c894b12020ff40fe929101fe3bec4aa84771c061b84579882d0d1618221fec60d0fa61f3c02987310bfa17bc28f41ef818a07f405183f707d207bc190928f1dfe3acc587820589963c1c71989610a122be20f7c1fd012a081407f80c5082e3c1c0f78efb0dc22eda0f7c60d07ee0fa40f78b3a840b031420b85fd0bde147449880c5082e3bec0fe83fb07ee1b8445386f281b31824483926d11de1abc46a40c58fa6025430680530f9e03141fe873305fa028c9228861112e242476e866303a6250c30440c5812a183402987d30f9e198406c81fd0146102c06282050ebe198c97d85791619102e06c88bd018a03f42bc840a81b31f4c04a860d00a61f3c06c86618e660bf420081d30dbe19260518eca8573198c3d582b881b3036407f80950c1a07f405183f707d20c9c16586e103de192477a8b1d1df119265db8ed288170254306872681b3025430681fd07ee0fa406c85fd0bde14743af85f70afe116423986e108162b14200840f168622c497586488817102c77c464983a64b4c10043fd9db6028c76e81fd0c0217f41fd83f71dc6053e3d587f50496111441640c58146053a04ac1fd00a6025406292910281031604a805326250256062809501fa07f405180530c0217bc94786110d9e2e6424a8af30dc21fc204ac09503fa028c94787e707d20fdc19080c500a61f543e986110d8221f458682050cc63acc7838f03060a1cfc265868519bd081620081fd03a61824480894b10b222dc92241f19d560c1477e4095818a014c04a40d986f21982062c5fd0bde147405181fd03a61f441fd83f707d24abc062832101b2054414880ab116e2b142658205196a335c42f83b30eca0e2c47783691042224c4ab8849029e3b747718d751c3a1ebc0d8813a829f074c0fe88b7040a217c47788af07d20fdc19085fd0bde14743e98ac519aa1f5466984cb041607c42068689257903660fe83e907ee0c842fe85ef0a3a082c05181d30bee0fc4947857f0fce21f412b80d91d663954783889b1262231422b830502b64e2c5c140d98bde17dc947857f03fa0fa41fb83210faa1f4c97d86f90db219247298eef1d620d8c2ae8d051a0618dc2ef40c580a6184405187d30f9e17dc2f784170d8603642bf814f0189036620b85fd0bde14740fe80a307f60fdc1f480fb05222bcc1938ac501b217bc0fe80a307d20fec14880fb15e617f428e8ac507fa1b8458e88191df10ff677a8efd1c520c2c421411981f60fdc1f4817f02fa030c009832702320b1a0a7c1fd082e17bc2fb857f08b211cc0a78f07126208320a7d2af082e17bc2fb857f0bfa147456286f8818b3b747718edb1dca392476c8edf0f561cfc2ae8d6281470a1414580a3018a1b9402983fd07d24a4436380fd0af20de40a746e5850a03140a080c5041f014c3e987cf0bfa17bc107414180a61f4c3e785fd0bde0fdc1f4831f0a3e1ce2062c285018a3a0a06fce9903aa3a1c20087d10f9e17f42f7851d1d162a8420788a9129621ec46784c70986155406f82bb06aa1abc3c68e9a81bf13743e987d105a21bfc74a873f0db63562062c0a30f9e014c3ea86a508e60a141fb83e903a6037c190928f018a0504029861325bd0316051928f050a0fa41fb80df0642074c06281419dc63b947518305040a218442c88971296242443d81410af22c5c36c414183a6082c5b6927c818b028c06f81410c1a031427b86e501fa2a92372c7cf00a61f5435280df08e60a140f84333a67649120a0caf70bde0a2c05181410af203f412a83fd07d206f40bf414182820cca324c4ff0e850cce06f80c58802014c3e787d50d4a11cc1428b61081e031440688fe83e322dc5628b6081bf014c3e787d501461a94239828506f203ec06f811725be3aea08bc3f707d2183432440df8f9e014c3ea86a501460de412b80fb082e074c23982850fa61f4406f86c30d9e082c08b8ee31db63b9476f873f03e20bf41028861112e242449d86090e1a244c3b08d1083e33b6c77185fd0bde14741fd83f7058e1b8456786e4822f105c76b87cf00a61f5435280a306f2095c23980df0d9e05042fe85ef00a61f3c3ea86a508e6028c1bc825701be1b3c28e860d0f9e014c3ea86a501460de495386f881bf096407d81d300a6184416782cd05fa0b440f880df1db6399c10f820525e6077206fc0fb059e0bf45b084f7154a0502051c7cf00a61f5435285ef08e60a143e987d10bee0fc41f480a3022e037c9488189066639fc71e8e8b1d2a075455386c507023a6c2bf8a10954f014c9ae43338fa61f442fb85ef03a64a3c45e857f06663b947518e491dbe3b64508c3630aba341495d8d068667014c96f860d12a9045e05187cf00a60a143e987d101be4a4408b8e7f1d16075419986c50e661cc43c4878b05fa13dc2aa835525410cce02992911cfe3a2c71e8e8f0fa618042fe85f70bde0fc41f483811d3615fc1b1855d0666341431a844519d9045e0518053050a037c94887d30f9e17dc2f781d3251e22f42bf81171dca4bec5718bb315fd045e02987cf0faa074c05180df0d4a11cc3e989550d7a045c27b873505fa081442c894b109e22f412b825903a61fd47318e9f1d9e498416b81dc822f1f3c02987d50d4a11cc06f80a3050a4a4494781d30416) (ReplayFast.packedGroup 6 0x23923f5c94111b51f9e4a088b48fcb250444547db92ae23a23e2c95711251f0e4b188e68f83246441a47bf926a20023dec94b12191eee4a587fc8f4f252449647679292242a304c9070c11179e47e85e68ec323dc2f3475d91ea179a3adc8f30bcd1d6647885e687bf22841ef4757913e0f7a005c7eb00151d0e3ed800a8e731f5402987cf0d49130e20184c2898f100c26341af838206ba0d8c1c10361038e0e380e28e4f075493942bb83aa0aea101c1d3040508060e98200881f100420741b3838206ca225c7cf08950cf63e8833c8557073c1554423839e108a37fc1c710211be63e68af082d7151c0b5422d869208b2379c02526291b861a4936681e7073c07940ed839e03b2075c1cf01d503c60e780f081df073c077419b8396066a0dec1c9037906e60e481b88d771f5435d46df8fa61d7236cc7cf0f851abe3e9875a8cc31f4c3ac465f8fa61d5a0dbc1c9036d06ee0e481ba8c931f3c3e046018f9e1efa2fbc7cf0f7914d63e787ba89971f443d342b1839e0ac2205c3a727150ff61ef889d12822192190c3df0bce2dbc4514215831e05f2107c89907bd08161ef88a5114507c6018842c822f03d40bf409983a64a4a038c6092492245202ac07700e1013602a809900a61b1c9ae804c8133015402680530132031e365935c8133013408b80988147198c414409980aa0134051805301321f9c367935c8133028c1fd83e9052201540268053013211641fe8055041e07c404c8b99116e0fa41fb832109964a945848703042a1a24568409983e20fa4107805507e208142bc838104ae031c07c809900250ff6267935c813322dc04c8b090a121f14708420580aa115c107804d00a61f543e985fd07e20fa4102838101fa184c32b865902d600a4563420583e2083c1f483f7064222dc36c8eb3040a3a6a0f8c0a31d26074c10781f10802013402987d50fa6184c32b8659085e08645808060841f015402680a300a60fec1f480ff0d9e184430b865f003e004c0148290841b100410741f183e23a4a0a0c02918690156026805502821b145534141841a0502105d24f109d050602a8141251e3a1a0a0c055082e0fa41fb83210bfa17bc28e820b01461f5456288b70996281c66981410aaa4a3c7498e991d161a249664141882e1f443e7878d06aa4a3c7498e7f0d0a49b202ac04d022e05040268117014601547728edd1dc61eac77183f707d20c9c55e84ca841f074c030405580aa083608b804c80ab050402a41198952179c47b8927124a2bc202ac04d00aa045e02987d50fa618042fe86130cae2c942234055822e028c02a4117850617f42f7851d01461f541fb83e9022e2c1419081191d363acc7838931060a132c57c8cd28233045c05185fd0bde147458283e907ee0c842fe85ef0a3a1f4445b8ac50996281c66b87ab0eca1d8c3f241178bde013402987d50fa617dc1fb83e9023211642bf930306f2095c08b83270cae1964163822d00520174603411988e6046410789311d360834783411986f203ec08b92a70231083e10785ef0bee15fc331820b01462b14556886e841f013405180531d263bfc77e8b3106f203ec08b92de81bf0d5405ec25904ad025634586870179013675d804d01be1f3c36387d1259e014c06f804d0d8e1f4c3e7873109ee100404a92910c920a0c1078efb1d5237dc33181d508ee4942107c5ef0c02028c02680df0d8e025402992910506125432487d30f9e1ccc1f883e917320e043708207102a1bfc41d409581be0be404a8e82809b037c02987d30f9e17f42f7804d0d8a492a0a7c1d5254101362fe85ef0a3e01342f7860101461b7c24a80df00a61f4c3e787310c1a053c77d85351bee11dc9578660829f053c02685ef0c02028c36f8495080211642aa820f1de638cc701850107f9083e06f87d30f9e17bc30080a3092a1cd417e820f080217f4331840b03aa49b41aa8207088a2052205c663081611dc6f5404d8bde028c06f820f0bfa147c7558ee903aa3bfc20087d30f9e1cd417e804d167e1abc48988e08dbf0a0c0a7440b88021f443e78ea51c2a1404965840f1152252c480860914b21d8c52e404d88023bfc7558ee9167e0754950926d0eda1d9c02640d983aa014c3e987cf0e660bf406c414f81be0506107814081bf1f443e780df25a2053c76b40df81461bcc22c855501be1c9c2058ef91dce37dc23b92cc8817028c36f86f308b2155406f87270bfa17bc28e8401081611dc6f58df51c02075427f86f888171b7c37984590aaa17bc2fe851d0802102c7778ac525951c9e77e8ee91bf22a7c96646ff88ee380a06fc2830de611642aa85fd0bde147436f8401012a028c7498e8f1cfe2a8474580df03aa1be626388d31232241437086090d162b52379c5ef0c02028c24a84730506037e36f80951d1e037c73f46df829e025405186010bfa17bc20b8f071dfe3bec74d8283092a380c23b86e10a4a0854103883a88170fdc1f48323042b08543e987cf15a5053e324814f014618042fe85ef0506125429286e108161b7c23b8dee88173be471287ab0a12102a36fc6df0dcb1eac76946df8fa61f3c05e8d490c6a347a0a7c0950c0217f41fd83f71d1e053c74c46618fa21f3c6a08cf50eca350a205c7cf0c0217f46a184771bee111456a43fd88ee4b2a04ec09d002507be30c80c580a6184204ac0c5012a))) (q (ReplayFast.packedGroup 6 0x88432181ef04051936326884695fb2bf40a14b6f8c2e07d25b6c57708ad2d0e1de825696831acc30f83cb0d492cfe2cb859d09b12cee359867c9133201c9b080b9113204ea48cc239062e085a026c04d1231131602684c4831b01340c6441b809a106a422c04d10891816026860487ff01341ff4b33854e1aea598d26b0e4d2cbe2aa933496032c0460f4b2782ae2e5a592c07325dd2b5e2de83b915ad2ad65ab812d15692c7e5a5812f155d2c765cf8c1102aa33ca2bdc0fd0af605e258ccb4717ae056c5e84b1586fe095a587c2190c8521ae0e9886a961b08841004b09804e07e2030c1d30a120c2c0304b0586064902580cd0702aa2eb257fc6c30c2117f603b85fc95b3008c0524ad1900e02da038c071014523860198216918b49ec460d26b2481224e01192f090df008c0c780f50251213607d837902fd1fd63d5886e8fab140c47047d38056004a3e8c07725c11f3e2bc84568e732fe45f0813115811c2e3b18c028dcb13bc26b44e5806610aa20bc6cb0c210fc601083f087f703e49a643f7843e08021f8c23103ed0fa656882ba85f34bcc10041efa5d62442080c5031771036612a878a812b0bf416882ca812700ac61a4053805a23f2028c25903bd013602687f500a23b0c20181ef1d96025476b86630202398c0e886e50faa1f44378885500a6183433c867b08da09646e08893003608640f1809305ae3b1c74f889d01ee30d46ca405383de3b2c04a8ed70cc6398c0e880511d86100c30492b90dca014c3e987cf07f60fa41f887ab1da61cc427b80d91d3e131c17c855509c90fc60e884032612202430492b903de3b2c029869108e610b427b811391821162062c73f0e1501460f78ecb012a3b5c33181011cc6074437280530fa61f3c0288ed30f56044c06286131d8e1cfc53a93091012310c05188990e15044e0808e6303a21b4c3ea87d10f9e0fdc1f8860d0d9e19e433d82fb1d3e11b412c82d71b82280c00d884c812b02540898ec30d962dca089c1011cc607443e887cf080649ec583926b24ee044c306878b06aa1c9c20b8e9e8227040473187d50fa219e433d846d04b2370420b801b118a3a7a04ac1011cc607440f78ecb0dca1b4c02987d50f9e0fdc1f88607012a2bfc08984170aaa11442bb82fb1d3e10b476182d709ee131c6538ad9195117f60cf80b88bdf123455d41ef80a61f543e7848b0d490406767804d02021ce40f786bd0d82014c2fe85ef0dca148421646e587f60fa40188033052104063e887d50c3219e423681ef07f60fa4026848b091a0a4401981010dca3b2a57fc7d50fa21f3c33f867904aa18343c541138faa1f443e78789022618349564af9929e1de257bc07725dd2bce0168c3495e303d40a04ae98c361842572c5e50eb52b8e07b82cc8dcb1afc35e86e51dad2b6695c8ad295ab0c0c570409180e60242569c6850c112b4694f92c2959f213c9238202959329bc1014ac790262b1665f8146957b2b241ef4abb88da1152559c6a30db12ab61a386ae954f066c1d18126954b1684550c39d03352a7e22a80c9036d29662a3853f084928466f68def0c09258e365857b01fa13624b0c93d03c918fe39f863e92af10bc32d4955804e07da4a5c0cb01e70a940794949a572131a4a1c4ff081d25067128e2307fd24d617e821692630c2c101492d8c3e1842493c57b01fa23a2492c30705792426284890892330e8415083fe922b18a4214491384320802486c93710b9242e07b90c892130c2c388490789fe1032482c4af0851240625b82aa91ff188c21448fd803a004a47dd26b187923de1a38660865303fc166432586520f8c19248f5861642c2479c221040513b607c84ed09b123c657a876091df49dc44d48eb81f2136a474c6cb09b5239e35f86150c21239618388b691b7137496148d5867e0c8244dc21d1135234e00c92ee91970c2c922482990520f7a44ac8291129231616b81e29183155426348bd803e01b245cc0191ead22de16b9240916b08742ef48af8e1e18ec10148a988621032440c8810c11229e977887f2481229625b80f09147154409342f785ee07ea450c77b0c21227e27f850321552276111889b8032077a44cc4f70f7f11cc2164091819e005c3ef87bf0121225e16b924124f2078a449c01b03bd222e0c780a8910b03ec1664881a572130a10ac0f5042921f63d4870a90ef1ab457d87608fdb100c3f6487383a22132437c403156503560e180d48a0f129c2834057838a015a295c1c30a5521963e48ad890c31f2c593485986862212425c1c3267d14e629b85388217127c0854105838a0412095c7c9025521263e58ae884c31f4c130484586924d62421c343162920ee3e9937c8e971f2c3a547498f961d220c5c1c303151ec63e387b08f671f1c3d947478f961d1a3ccc7c90f31077e0e881de88131004204440d880210320f1c1d103c507860e881e083bb07440ee40e5838e0392070c1c701c11ac63e686b0828f07140a34143838a050a09fc1c5027d05160e281448f371f243cd479f8f921e7a3cbc7c90f2d1e763e4879c8d5b1f343564839914a21da41bc8a5108920d647d88ea905b23ec45c482991f6212a005c8970015208e44b88809043225c41c4819912e208a40ac8ef106d20464778820900723bc40147ff91de1ffa406c9271195200649388c08ffb249c43947f19282) (q (ReplayFast.packedGroup 6 0x72c0e68d22965b34946d48dad097e17fc2f881cf03920734280851f098e2cb446b88231a522a2c09680ad182534a60e481cb15df2bbc15e4d259b8601cc6f84cf18d92073c0e481cb19e2370c7428ea100e637c4065801102ee386c1aa830899e31b2425f85ff0be2073c0e481cb039a33c46dc8e7d00e63794065801102ee147c70783550a02348c0a74cf18d8a1b2430681c9039633c46928aef86aa2bba693c5010606053a692c6c91a424a6c1818dad00e63752690cdbb00e637a2678c4bf0bfe17c41fa81cf0392072c1f381cd051634740658649001a00440bb851f063e095467887351a42140426388cf248e4914691cab500f62a2a690c3ef0bf2132c0048e311c4e198c33d865103ee33f42ef4d1f99d636fc75f80750af2390a68ec1cf03924bd268dc6c726b93446688824b0042345e22280689a2b2b7c0978bbe9a274b740f24d118bfe073c30181cd088a01ba687c0751b72370c6e385ff07ea07240e5860307f235fc128844d044210c45b58153177d34360e781c91871332e54a807b170507b60f68cca98a303ec6284d0b9b2239844778e809a134bcc0ef4d01839e07240e580a1014e003422880ca99ff073c56c4cfd9b0a08747044cf186aa073c0e58255014233c267cc6270d8e184267ac6c70e7533c66d68db9061236ea677c143197e0e5257ec3cf07a22bf40834ceb839e33a62368ad899cf17fc2f8862f0c621492672c6c3059523ee47d82bc99c7073c0e68219008201bc6bf4ce188e6032a61fc1c9039a2efc0968ade9523073c0e68c3f160601045484cdf88da19fc3c0845699bb00ac11b806f19b70d1410b4c73896231ca66bc237029a01ba66ac3490682085a669c02525910bde13482f699a315742634b29888200b42144a8b951604b453c492d8c2624b224dc29f0952126a293c33f0a7a051459480e28a47149c2f58522999f128c2c4875c999b0d0c151820704a1331e2e881bc998b03fc3678cc526520b3a662c6cf01fe0f1462581bb0b8a136a65ec55d258532ee2a3853f085509de30682c303f509d613a827707fd0b7e73d82de9973123422a44b98972241435d4cb5854e303425c8c04996718bc9b64cb18f6a0122261c501098532be25d80f0995b170424a4cab831e05da654c21707860d040264ca784d6095a652c44f0855328e1e685d1037532861e386489923066c0924c7984f60954119861704ae31e45b78281068232423f9c26b0fe5327e136861b0cf9326e2cc8678990b18849b647f384ae2d0c3f94c73854a03040774c538eca1dc4533495598a609b46398c5312da186c6428c8b12a9325e1e58a54992b115422c8429085a317e2df8c5e990f0d0c0fa4c8184da186c34047f3804a09ac3f98c81190e07ea648c39907fd3226006825703ee07ec64183991911321e1cc8c86991b0dfc0be4c8b84ae32261de8c8785460ffa642cc53004e320e0fd834903ed320613580250fe60d240fd4c7d802223a426c853f0a4931ce629826918fa31cc17b4c058066301225cc4b90d7531ee010823118f531fe01381f298fb186c6294c7b83ee0e840fc4c79846618940fb800d042d31de019842c98eb09a412b4c73804e314a559c7330e76150c36f4a738b9a1922325c3510c96094a52ac5cd1565282e5058a550e1229ca632c5452681316e0198631085a316c6324c718e7e301c3214c6f8c4a239a636c57711d131ae138825683230db40c8817698d307440e9804106760ff61fe822498cb11640198455180a317e2a084c498bb1b0420c4c5b8b7e171c22c4aad868e2ab436f87170831045e1bf811698b309c462ac36f04ad2b661398ad898a707540e8915c98970f142e581bc9893173c0de4c4184e20ffa1cdc3bf03790aa6154839b07fd30de1a183fe986708cc312865c938f073c0e6802b0042314a4b6c3f5039e07241f783f907ce07440e989c7189630dc72c80f71866003401182831b6e377c624896d18a2310471a4c518392072c1bc81769897271c0e781cb039a07540e98027189e312c0918e7d002203d47098e3f050637a46288d8f18a708c40334c51839e07240cf80cf12d9271e1fa81cf03960fbc1fc83e703a2271c6258db700464c5a625c1cf0396075462786f31b75271e4e3826d1895313e01381cb039a03dc9a44c4b83a23982624cc3701ee07440e98e590026007c6c580cf18570a0c6ef49c7839e07240e881d3185630dc72c80f704ae0de414282831c6a377c4e38013003e362c067896d1883067c70449c783a2377c73781d31cb217c40e48603006638247328495033e11dc4e34c2b83aa074c013861b03f60bb473e80270c3630ac10481f69877140497148ef843a08044778856987300c424680ca986f07540e88e5c9867072c0e680f702452cb60e781c9039a2cb453c80af159530c60e781cd0056007c0334c2d8d9e135a030c40100c1309e33d867d074a30962d184ca981b12bc34d8b32980f4bdc4874c058c6210a2601c60b0d022f7633d8bd7896a1aea5e9c5cb036d2f4609d840f103222c25e2c53f1783171c3024bb78d9a0b320bac3bf0b8a05d40dc4bb5a48e493c206870704052b260e9830315912ece1a388f70dbe1c5c390935c97631c8c47b4baf8a7e13242904b978c3e239a41dc35110752e261d7832d25012dee3ee825c96e70a6435648478b920f1c396860083df) (ReplayFast.packedGroup 6 0xecc3d84c1da50a080a5f0c1c9039630725c0cd870392072c65b8be102ae2e02450c6711141362631786109abb1e3c3c686c514a91dce3518d5c8edb1dcc3b692fc9b0f07240e5817b1c85360e3138d209b031b1c9974d7f81ee0b3a6bcc29f0d5921de14f84a910ed235629e88d499cf03fc3088ce709b535de3d587109aeb11b422b4ae38d860bc4571433d81fe0ca419e84d8984309140fb476b8022048a385c70b0ed61d94610470b8e162fea562cac50eb935b60e581c9039a2aac298853d16ae1c6c5ae46ff905e051a0d4c1a909520a7c19083df030a205c46c86ff033e050a0d4c29f035133be14f853d067e0e5c6b681a98352068c6774d7391b2050a6b6c3970b2612a414f853d067e0c840d080569ad307245fd81cb07720ed40848d5f196d355e46c853b1aad35662ff81c906760cdc5e48bdf0dda20ea5cbc5ff07ea07244b3895f0f621c0433086d30dce356238dc5ff0be20fd41f3871b0d5e2e5c3304d658392072c1d783b317d6358e6af8108957b0cec55e4d618392072c0aa8d5f0212073c54684a9071217fc1fa81bf06721abc47b8d45183e1e3431986d31e0a1e6c4ad895d15f623e43d7849a9abf17fc2f883f507ce1c743578b9711ed35762f883e71ab71b646a886489ab31e6c60f4d578086051a6aac6e90dce049255ec04105362af26a9c03708993546362878e9a9f122c22c4d4d8dda2e8a6a5c1c9039605840ad876b16bd35260e781c9150e0a7c5fe4d478392072c5ff815717292c9e0e481cb164d2eb60e781c9150e12a424e8bfd0d2e2fd2558c1c903960734558815715812eae0e781bf039607345c88bad17562a0455b8ba906b60d843e4833f053e12a4102892b0d5930765d58155183935160aa8593183d2b360e481cb039a2b340aa8ab69a87324c3ab4829825a0cc441481b29a8307240e587710eca2c02600c1c903961d8c593cb27180134fe07b82ca9a7b00442bb8b6d09a6167469dccbb0c0934e61e5869f052218bc36c4d3788063db269ac36b04ad34ce20191f8994b348c6524d3190660592697c59b03352e5e3008b970db134b62e581b89a570d3437686de9a5301dc0054d278ff6317c48a4d2583a6002a691c42b095a10b2690c6bd0831347e362879091a333442ae88d09a3b115c25584589a1f11943e74d0b8d7e1e843c74d018d2612bc35d4c3786f2009c17682c7059a183412b81f905420f0c1348c3699fb0de412b4ce38ba218025e2c28704fa0ffa5cdc0fb059a0d041674171801e05c405447ef8bd617b43f74b1f83c62a4e06f82ba94230d5412b48958c3632223f6c4ab0d962cfc36588e9178a13620a4c14900cd112e35f87a10c321e3c3c5861107961a7c225451d88064ad20d8c3b106d222540d841eda5ca233a003c1ed000e11cc68f85551876385a003c00714220a0c692851d0066097c68f800714220a0c28e8c511a4234943188033097e17fc1fa81c9039617e41fc81cd0aaa03d40bb801306aa007c549812509ba13d496188d710460af417e821704a606243f68dcf124a36b2549c51d039607240bb835518a234842ff83f507de180c16882fb057621fc95c84c709ee10ac22781890fda373c2818dac942307b42288cfe8feb140c3fa4007800e07b42288cb907f20f9c03ec48b0521001e0f6845119fe3a140f684511a3e0fd40e781c903960f9c0e680070aaa370c03a8e4718a23a84508817706aa0c7c03e8e1a9423370c03a80f51c8d01f618192a1163e01f403d8a928a3b147403980771b6114766d480751bb107b650881cf0392032c0178d1d039607b43798d0104b2342a0f6cce31a4617fc68f84bf142234342f881cf0392032c28f83f91a3a07b41fa802f04a2180c2268d0f19fa14746c68b9b1c1d33f66c48e05173710c42808b9a8a3b284468e81ed039e0724065802f1a1a338c691828b0bfe347c25f85f10a3e0fe41fa825100220034301844d03960f9c00485550afa31440bb8649063e0d5412a851d0e6a1b7c35e873b0c1607dc6938e311c4e33f433185de9a4f14046938b9b0862363a671ca111a1a3ada5cdc1cf0396073454d8b211736318c03d8ce29a4707b47624a1195762842665c01f00d12bbe1688a7986aa0aea3f6c07314f107b65778abb03d9053e281814e83db347c2aa87ed1a3e12fc2ff85f107ea073c0e483e7199601cc03b8dcf1b6231446dd8521064636b4281830703d91fd633187f49997347c6d48a7980ea37646288de91bfe12fc2ff85f107ea073c0e583e70a4237541918503060e332a3f6c2831a1a347428ecd2319e20f9c1fa8327097e17fc2f8851d0fda131c467924f248e29e474b8dcf1c5a304c9224a79839e07342068d291b0a01140238a789a53073c4658db91b1a304c0228a949a470f9c1fa8327097e17fc2f8851d039e072c6e18ee11c363a14281830b19951fb625f85ff0be214746918ee11c363a1428187ed0401348e1f383f5064e073c67884c7119e493c9b09247040236e47078d8d1826103454a8043027133c627f85011c592bbe0c4862126ba155468f86c90bf217c425f86c50afe2bbc25f85ff0bf2073c0e584f507de0fd40e686f3165b0bec0924aef95de3434508cdbf00e617fc2f886030bf22842577c6c9097e17fc2f881c9039633c41418d211a4a147c59680731baa140426388d710462bbc609c1cf0392)))) (q (q (ReplayFast.packedGroup 6 0x180c3ab820525020f7c4008afb12be4c8c46c8d57181606a455e80e1013e0c846a28591163a051c33580371752113c319810c813f361c0c1815503922f2460583890c060fe42e9838f0d5a2ea432986bb013e2c043ce86990e15027e0e781c91b0e060c0aa8a8d039619b404f8b18871f174c05581c91b0e060c0aa81cf151a17c40e5860307ce1a0c23c8c15092a10442098c190b6a042432486d90d8a1e3c4508c11010e1182070c1bf03060e2494081a9040a257c3ab8afb1926073c0e48d8702aa2a342f881cb07ce212c07085d3010a021c58c8b1d0cee19bc5808ba90f3a35e43af870b0d0619220d4c1cf0392361c0c18155151a0e240e584a309522c745d4866f163202145bd41839b0e073c0e481bf039607345fd8b1b1532060c28383db0a562f843e5853d071e18646858d9b02120ee40d48d030bc218cc2c98c0d19ed164e0df8d8703922fec0e78a99039a2c6c2958be10f9614f41ed818303960e3c30c8d0b1b3604241dc81a91a0616f4283849d015e212c14b8c8f0cda2c042c988f912ba1e7a425c7570642324c0c280e0871f073458d852b17c214f43e583db0306073c54c81c917f6361c0df81cb07de17e41c78d0319de0a7c25481a91a0e0ee40d281a1076a132c084852717021dec01b80410086315c676864d19990e3e0e48bfb1b0e17c40e5860307f20f9c1c783b902121a6435d86490db22106310883f8d8a4d721c7c1cd163614ac5f0853d0f960f6c2838183039e2a640df81cb0c060fe42f086330d760e3c102884112be323c0428dcb014e19ac58086e38b261e7a1c7c1cd163614ac5f0853d0f96141c0c181cf153207245fd8d87037e072c14b8c8f071e19bc34c8b0119e604242c9879f094616f457245e18f9621943a58d07128e19b41028297191d14ae1ed85070306073c54c81cd1636361c2ff83f5037e35a42958d7b0dbe18cc0868d0304c2193c62b806f0082367a295cd871ad20f6c2838183039e2a640e68b1b03922fec0df81cb0c32342c6cd81090f8e14ac681829f035208142ec853712be33ec3cf86e71a0d14ae0e481cb1b0e18646858d9b1b2a04221edc5070306073c54c81cd163607245fd8d87037e072c1ed8331067e0cdc5c08be1193a357c08485bd0bc21ba43768b0119f6164c29b879f0a562574042808711f2323c58e84a90cde340a2f0c1cd16360cfc5f08331170217fc5d94507839a2c6c2ff86d30a0e0cc419f8b8117662f82283c1cf1532287464782970306073458d8d87037e141c2f085d90a7a027c5f0883d1ad20f7a283c3ef0bf21b4c3718d070996073c54c8a1d191e021414b81cd163617fc301850719da20fc2ed858d152e33ec01b804118ae113c27a86cb0c9920fe0e78a99039a2c6c50e8c8f0a0e33b404282970da6060c0e48bfb1b0e17fc0df809f16ca20fc41e8041197e315c0a1883b03422f843e583de8dc7073c54c8a1d191e021414b81cd163607245fd8d870b261b8c5f0853d067e212c0d08afc8dc71b4c0e78a99143a323c14b86e31a061f240c181cd1636361c2ff83f5037e1b7c6b482610c9e315c676833b1aae0f7a50ec6d30306073c54c81cd163607245fd8d870bfe0fd41c78b010f92164c42083d905360a7c62b8d0304c219bc5f08cf30a7a128c043810701aa20fc0d18cbf028521061c78b010b26073c54c86e31a0619bc67984a3010e4e1c0e78a99071e2c043718d030cde33cc0c1884102051b8e2c987c90306073c54c81cd163607245fd8d870bfe0fd40df81cb19de12a45f086df1ad218cc37c892912562bec40b82051b2e0cc462b8b811076357c67681090a7616f43b0438f8306073c54c866d0cee340c67980870b220e3c4208106871f073c54c84a9270d060e6c381c917f6054c0e78a99039a2c6c1fa83ef0bf20fe41ea83d70726060c1c78397191e3274683866d1a06287401b804100861b8c62b8ced0da6079c37084cb04a61b343264a1d839e2a6425481cd163617fc0728a97102e14dc29e892919f62f8435886331a551b8e6478c9d039e2a640e68b1b143a25b41fa83f9006e0104021803918ae33b497781e710a6094c0ee864d0dc639c26d1c79f09462b92086c29f095204326d0c1cb039e2a045c88d87052e0a7c5bc866d1751366e2f883e70c9218046c7c6bd267934163358c0088bf128c043845e8f2f361c3cc8d0b0da607240e581cd1a0a04246aa81c903962d341dc85b1039e29fc55885ff07ea07345938c010b0a1e5c4a9895b26ee2bec3d887b30e021a0c35786330df22e4c328864f1b1e2da23cccd0b0da6361c2ff83f5039e07240e581cd02b6058453d8aab1a0a04243b885af076636345af838b0f32254c4ad937715f61ec43d987010d061abc31986f916b619443278d8f168936360e681cb1aa9306e0e481cb1b0e342c682810916b20ec456686d3037e0d6c6a083630dd22dfc19b9281181e0b725d4c1c903962ea40aa8c1a953b07240e58d870be20f9c30081090bfe0fd43578acd039e073435986510c9e01bc6cc8d8d0082011c54e4d998392072c5b88155179136566c58d949b2f010419d80e5030608126cac5ff07ea1abc0e78a99039a2c6c35986510c9e315c6c7c06f008236366d38da30f5636726c5c60307f21af43a6933d0d7534162f883e70c021c646904be19b0e2f846824b019b0e07240e58b00996f) (q (ReplayFast.packedGroup 6 0xa346d440e18392072c04f8b59039a2adc0e78a811722361c0d483390156067c0578ba108c205741ea838516fe03845f0853d0286072c04f81a9067202ac0e48b59039e2a040578ba108c22e440ae838516fe03845f08d87070e2de43368ba90212141c0d3818307622094415937715f6149c35886371b3105760e481cb1b0e027c0d4833901562d640e78a81015e2e8423081090f8e141c0d3819f17220ec40e68ab70bfe0fd40df815d0a562f841b0820f072a4ddc65f87b1028a1c0429b86610dce2e8a295c53d067e3322230c5f107f20f9c3518d390c920e3e450845682bb141c0e5809f03922d640e78a810672361c0d380ab03522e440ae83b1039a2adc4d7896d0be20fd40df83f9006e0104021803916e22e74977838f17c21f2c19f820f072a4ddc66084610a4e04243bd8d390c9a2ba4129452783960fe41f387b10f661c143418b85040e0a42283c1cb039e027c54081c916b20ce46c3819f03522e440ae83b1039a2adc4d7896d037e0fbc2fc875f06b6132c30c8d9b02121f1c3b78c1b17c214f419f8395197e11e40a243398352060c0e5809f1722361c0e48b5902ba0ec40e68ab7039e2a044d7896d037e0fbc2fc83390ebe0d6c26586191b3604243e3876f18362f8419f87571926038c23cc03902b10ce60e5809f1722361c0e48b5902ba073455b81cf150226bc4b68339006e010401c8b7125de214c23c8387070a2de40ef8b7f045a079c6154479839a072c04f8ab70352073c540833900822dc40218b9d071e2f8419f87cb1722361c0e48b5912da05744d7803925de00dc1d885ff07ea06fc30183f9041e0e549bb8cc108c211e43bd864d089a0944129863115d111e60e5809f172207245ac83b1039a2adc6c383f5037e0f9c0848d1f0f2216f4366882906462e12230c1cd0396027c55b8b71173a0e3c5f0833f0a7a243c5c881c916b20ec44d78d8712da0fbc2fc84cb0da618646cd874b021216f43d98ad30c810e3e0e681cb0bfe355441d43398352060c0e5809f172207245ac83b1039e2a042ff83f5037e038c40b838f08c22f8433083610672342c5bf8d7d070a0f7a230c1cb039e027c540818301c6205c0d48b9103922d641d881cd156e17fc2f883f5037e0f9c3e5833f0a4e0f7c096812f070e0e145c28ba516f22dfc19183270a4219cc1608ce6871f072c0e7809f1502060c071880f26ee205c5c881c916b20ec40e68ab71b0e1c041c78be10a4e04b409781a3170a2e943d8872d02110e3e0d481cb013e2e440e48b59076206fc1b0846107be0e1c1c28b7916fe19cc0708713071d11860e5809f1722361c0e487cd0f8e35f45d481090ef619941c7c7190c210d860e681cb013e2adc1988337170a2dfc6af80e0835306a41b0838f0f1a3b521c7c1cb013e0e3c3b98ba0871f072c04f8b010352162c5d181c91b0e163c58e85d317220e2c3e4818316b20ec40e68ab7039e2a040df80af10522e146af8be1067e1d5c649880d01c600dc0218b9d02d6101423e4361960207240e5809f16b2073c5408b911b0e17c41f3875f0eca1e5408181091742192430080af0c4e34841458dfa8353072c04f8b9116020e2c3e4818303922d641d881cd156e073c5408d87037e06a43b2810902062e8405785bb105223545c28d5f17c1040e3af85f107ce07240e58d871602027c5c887650212180432486270d0617fc1fa81031a422eac36f8713125906a60e5809f17220e2c3e4818303922d641d881cd156e361c2ff83f5037e1e744a9895d12be4ddc1028331067e0cdc5c28be116fe357c08485bd0f6223e438085371a9a19820c1c1cb013e2e440e48b590762073455b81cf1502361c2ff81bf07f2178c2ed84a30952127458e8ba9174219bc3358b0103fe040c3ce895f040a0cec198833f16e22e145f086511a022ab2081cd870be207240e583e70ebe1d94053c1090d2e192204fcd870392060c56681550206029c04f83d106c235945f0853d03522c046a2812b12b232fc0a38d87030605540e481cf151a2b3408180a7013e0f441b081a91a8a2c04095895d1aae302c4ad8afb075e2fac01b80411792333431986530df22ea20d4cd8703062b340aa8103014e027c0e481cb076604241d78beb039e2a341c481a9175212a41c78b190cee19cc60880870b2211e449488c308c111e60e781c9151a12a42f883e71af20f6e34186490db21cac9b6438f8952021412e88750fba205c49080e50d6200dc0208633199a2f220d4c5f10c060fe41f386650d321aec3248c850db1029e0e781c91b0e060c0aa8a8d03961f343e48ba9183e19ac3368c11014e021c6b74103839e07246c3818302aa2a342f881cb07ce0a5c14f8b19175219b408186991ab5040e0e781c91b0e060c0aa8a8d053e2ea40e58297163219bc608866d1a8a2c041c4870b0256257441e8102813f07246c3818302aa0e2456681bf03960fbc2fc809f0baa176429885370a7a14ec60c8c1717c2302c38d8d59021208145cb875f1a821b9c265409f8392361c0c18155159a072c04f8331067e0cdc5f58be117be357c08480e1160235143c68d41025625744a99377035216d460c8723153a35845d441a9839e07246c3818302aa2a340df88f909521ec45d48701153903862ff83ef0bf20ce43748d1f0995027e0e781c91b0e060c0aa8a8d07122b342ff81bf0396) (ReplayFast.packedGroup 6 0x29a13cc1570396073c53f81bf156216c4130822909462e343358b270cde07fc020829b01c21e740d08959197e0512130c1cb0b0a160c593866b171908a6020829b0257035c2f387f701c503860e781cb14fe06fc2ed84a3171a19bc33581ff164e08144af879c80af034c6c3809f15620cfc29e81cf0392072c5438b4d0b0e03845de80410256015c25184a917e62ff40aec66f16320e4c0428b64825707240708bbd039e2a1c069809f1b0e17c41f3812b094612a45d68bf317fa1b64324866b1aa104ae55881c9039e2a1c02081cb169a161c19f853d0f9617c40df83ef0bf20f9c37f895f1256179c2ad85ad02562fd459384cb0ef6050c5fe81030d2e4d7431086d8828718dc37c40e18392073c5438d870396180c1fc80e11a920a5c58c866f17e6128c02b815d0285038604f81c903962d342c381cf150e034c6c38ab1067e14f43e581bf01c204242d7813f17e2060c02b84a9093a2ff46068bf480af361c04f81c9039604240d485af169a161c0698ab10a7a1f2c2ff85f107ea06fc1f785f907ce073447c895d02562c9c2658d1f0f221b3436580570646148439c41a987de17e43af84cb1801060e0e481cf150e06fc3198653030504fe02184a71589038604f81c903962d342c381cf150e034c6c38ab1067e14f43e581bf01c204fc319815d030704645fe415d8be20f9c35986470db220fc324413f8392073c543860307f204fc5fe81438d321aea09fc5f107ea06fc1fc83e7095221dc2f386830dfe1b6432480370d8a0944129862f15d103860e48d87013e2ac406985f107ce175c2d685ab17ea2fe4070810317fa04fc36c86490e4a1ca41c7878e827f07240e78a87067e14f42ff86030d06122c6bc89291256355c37f8d5317e1040e30183f90d2e1aea070c1c90b562fe42eb85f107ce18cc07086b117fa1acc32386d90e4a4d72070c633039216b45fa8ab1067e14f41f3892319821d243808a5481a7027c6c385ff07ea073c0e481bf0396073406981570b0e056c5438ac117fe040c09f883b0dbe09845f8863301c22ff429d87cd0df224a46ab88f9066216bc6b18b80827f040c04f8d8701a6055c0e4815b17fe161c0e5860307f21b4c30c8d0b1b3636340848b270b5e30041cb879f12a64ddc09f83d31a921ecc32886830d7504fe36980d31b0e027c0ad815703922ffc6c68b27072e161c3cf895b15f6254c9bb81cb0c32342c6cd8109180216bc08181cf150e17fc1fa813f07a21ec438086af0c66194407086b117f904fe36980d31b0e027c0ad815703922ffc6c68b27072e161c3cf895f12ba072c30c8d0b1b3604243e38103037e081409f83b7170104fe0e481cd1582073c54385ff07ea355c5f886550d5e1c845564103813e361c06981570392056c5ff81cd1582073c543858707ea06fc0e583e7177a0cec14d804102061b4c30c8d0b1b3636340848b270f8e30041cb879f1b4e25644af8cbf26de081429c83b717ee2e043768bdb05ba0acc618831e8207361c04f80d302b607340e481571582073c543804105362ffc2ff83f50396198436f862101c2040c0728085010e2c645f9867726ba2c9c38987170e2a1b1438587391c61040e0e481cf150e0fd42ff86df01c218cc0e68ac100820a6c19d8813102e32fc49486b117fa193c0a18bf081c312a42538bfd0c9e2fc2069c09f1b0e17fc1fa81cf0396040c3cb86df01a603845588a7f027e057425484a71726193c5c5415d839e072c53f8b6900820a6c0ae80e2827f073c0e58a7f16d2010419d81c9169a0fd42ff86df0c66067c0c18b930df224a446c813e8307073c0e6864f00de36120aec1cf039629fc5b4804105360cec1fa85ff0dbe18cc4098817197e24a43588b930c9e2e2c0a1c53b028d03861fa85ff013e1e5c36f863301c21c046c381cf0392072c0e6816114f62aac0a18b4506760a6c020815d16b6193c359806f169e367429d84a7030621a411481a9158e038a0d4c1fd07f20f9c05582908307072c0e781c914f6129c0e68aab0a7617c43018817105a038c21b80ab080a11dc24a8b5282bb07240e681cb1b0e027c0b08aab039e29ec02086f9123e24a49bb815d1ada04243b88cb682bb236419d814681a7361c04f810307ea17fc3cb86df0c66034c41d8183039e072c5588a7f172605745c5418387ea17fc04f87970dbe18cc6c381cf0392072c0e6816114f62aac5ad8b4f02bb12a437c853b008624a441684388287027c6c381c9039616bc2d581090e362d5a081c1c90396351c0b08b5c81c3027c2ff83f50f2e1982069c09f0bfe0fd40e580d3172a1e5c13040d3813e361c2ff83f50392072c0b08b5d0f32098204fcd870bfe0fd40e781cb013e2e4454080e1052e0a6c14f8b7916e22ea433480d317c209843288d8b0d5d034e04f80e11b0e072c5c881cf15020a7c5d480d31b422c0414b8b790cde2e7c2c784a30cd20a6c5b883d907ba07245ac81cd156e0fd40df83e70a7a040c0a2812d025e068c5c28ba511f2081c421895d064e21245bf82c10e5e1842081c09f01c2368458081cb039e2a0414b8b791b0e2e4414f8ba90cde2e7c2c784a307ae0f740e48b59037e209c65f85e50eba1e742dd81031741035e0cf81a719320512069c1cb039e2a0414d8b71052e2de40e68ab707ea180c1fc80370086035c0698b9d0ca6094c12886bb04f2))) (q (ReplayFast.packedGroup 6 0x361c04f805702b605840e481cd03962aac29e80a7079e016c08483af1696035c040883907a6073c53d85f1037e0f9c06d8b5101c22c64336867316b60f6c43b40e18112097206dc67704ad035e0e481cb07de17e42c285830b022d7c5a88b5501ae1a7c45085050995035e2f883e70c921b6439588a0814f07240e58d8700b60424069809f00ae056c0e6816115560cfc29e81cf14f61f2c2ff85f1037e180c1f380a71256035c58c8387052e02042ed85850b062d7c5a8866b16b6043435686330c6a1a0c5a786490db2228431684448103257c0e481bf0396179c3ce808116bd035e0e581cf039229ec0df80d70bce128c2548b510cde2d6a06bc1c90396036a053c0d31b0e027c02b815b039207340e5816115560cfc0e78a7b0f9606fc06b8b19014e036e2c2858316be19dc5a840a79b0e072c0e4809f00ae05840df80d30f96056c0e78a7b039a2aac19f80d71632016c084853d0be20fd41fc83e7014e2d7c040876115f619b43398b5b053e21dc08c814306421a0c3198b45070a192436c8b490ef6079c308862f0495035e1c382970409029e0698d87013e015c0ad81c9039a072c0b08aab067e14f40e78a7b0f9606fc1c5879d040a257414f829711f22d6c58c84a30cde2d4202dc0d31b0e027c02b815b039207340e5816115560cfc29e81cf14f61f2c0df87710b5e0ecc02d8b5f0b0a0e2c3ce895d12be23e410284a309520a5c5a88b5b0cde2c6202dc0570766027c2d7877101a6361c0ad81c9039a072c0b08aab067e073c53d87cb0bfe06fc301805b0b062d44335867716b62c6414f8387021a0814319863512ce2d3c3d987b10d121c0c2228b5308222d5a02dcd87013e015c0ad816101020ecc2d787710f52034c0e481cd03962aac29e87cb07ea06fc1f783e70eb24ddc3d887010e0a1c0c5a58b5700b617fc2f885208103072c0e781c914f6128c2548b510cd62d6a02dc3230d9e1e4419e405781a61f2c04f8d87039e07240df81cb156214f419f80570c32342c02d81570b0e2a1c6cd81090b5e04fc04f81c90396361c02b86191a16016c0ab8d9b021216bc0e78a870b0e034c558853d0f9606fc22f809f1b0e016c0ab81c90396015c30c8d0b1b3604242d781cf150e161c0698ab1067e14f43e58bf3010205740e481cf150e06fc5fe84a9158902060e48bf1039e2a1c29e87cb0bfe180c01b8041177a060c227405b80ae342c6c3809f00b6156476a405b813e361c0e481cb169a25b40e78a7f1562016c01c815f13464bbc021804100ae18646858d9b02120ee42d886d301a60cfc29e87cb037e02040538945128e23e410284a309522e345c9866f0cd607fa053c90f067e14f43e5896d037e1d2c3208ad310ed02060e581cf14fe361c04f8ab100b6010c5c5804116d207245a680570c32342c6cd8109077216c4069853d0f9606fc14f829701b62e4c5bb875911f2194c336888712ba2c9c424814680b707240e58d8700ae18646858d9b0212027c5a685b1039e29fc36980d315620cfc29e87cb037e016c0408b93014e0f5c14b8b770cde19b45c68da3164d029e0e581bf1562073c53f81c9169a16c40408b93077204ac25180e11a0a2e32040c29f095204aa02dcd8700ae342c04f85590aae0194778405781a6361c04f8ab1067e14f43e581cf037e072c02b85b102ae29fc0538b93053e12a402d8b77010204ac2c28583164e19dc5c640818396027c6c3805702ae016c5bb81cf14fe029c5c984a90b62034c558853d0f9606fc0408b270cee2e342c1876110021172040c09f1b0e015c0ab81cb1562073c53f804116d200dc02d8b77014e2e4c254829f0b62034c19f853d0f960fd40df83f90b0a04642f381030c660814129839103ce2df202dc1cf0396027c6c3805702ae29fc55883ef0bf2035c2c28557164e132c02d804103522da202dcd87013e035c2c28b2700ae055c0e581cf14fe029c5c984a9053e268c0af80d315620cfc29e896d0392016c055819f015e05145c7882b08c2324c57d810901ca1ab4342808102b106a60e581cf14fe010c0d48b8b0c9a1b2c75f405b839e072c53f84a9053e016a0d4c1cf039629fc2ff8603006e010c2278b8a81af073c0e5809f1b0e015c0ab8a7f014e2e4c254829f0b62034c558833f0a7a1f2c0df822902321d642f388f916d218cc44387f702060f7c1c6814701ae038a0a3c1cb013e361c0ab89a3039e29fc0af80d315620cfc4b683f507f200dc01c8251199a4bbc0fe8b8110fe04b415d830c8207034c6c3809f156214f40e781cb00ae055c53f80a7172612a43e585b1037e179c3fb81190c660cfc1148b69053e06941da80e3170200dc66640a78396027c6c3805702ae16c40698ab10a7a1f2c2f881c9037e0f9c13080a716d2040c2f3876111f220bc400895d028e2ddc13c8b8d0cd606a4593875f0ec6042434c8648828f09840e781cb14fe2ac419f853d07ea0fe43368b2710922df40f38147006e010c1298653171509e60e781cb14fe022423141a984c2072c337866b03fe1e745934103813e361c02b81570396029c5b481cf14fe034c558833f0f960724251849d094e2e345c78b8b0cde194c5bb8103052e04241dc81a901c1029e6c3809f02ae09840e781cb14fe16c40698ab1067e14f43e585f1039206fc1f38229094612745c68b8f0cd62c9c13c875f0ec6) (q (ReplayFast.packedGroup 6 0x256e05a861323f1256605a88778c3247f2204c0f901ea40e41419116816b03dc20480b52189219607b915c881303dc204484b80e640ca204c0b50812212630d915c881302d44aa88490036102407a911e881314042008408909302d40b88fea881301d442443d5843e34241fb42af833e04ea05ac61b01690426034806d055e042205ac3d510ca212c469801701ea0004432860b0022003c7308f4f220642a48a889590a02067c43b917318b20a148b684771876102405a8555085e033422b806b19ba19d4645442380ce108c036484b90ca05c47e843d58c36219407a884b07aa234e4af90a887ab234c1ea90a891a701d4039895a909705c47de8fb30a02257c42588d292bf21e44aec303032d256e8808283206525668a88283208d234e7ce82831f9920e630d883890cb184c432801b003205c430c88d310f23ed2469c1710c16004442f887f1b7e3c447da8ffd2002218416b87271fba49041aa82fd04ae085c140827b04e208dc1ff486592b207540b8840110ca21e497780751f69219642f88d312b6221430c9245060621924adc61912b601d41ea90d892b705c44ad8fb90a02212a1eac1d50a020f524adcfe505063eb24acc0f50c32427443c88d32261254e29c928510c1254607c894781ee471a49ad19f12570c0c869492982d2205443f49218aee116248cc509060e2f420b8c0f902e123e6181928691b3100423b805491ab142409d419790be49120b8c61308da2aec6ba8273170e05c42e08c0d032e337c2bf48d385ae2292462c57d08b1230e10e88c1959e0782455c07702b12296429887f163d228627484d2816b01dc261819f0169065e0078196912b100457b488b8c32184c902488590be0fda440c5d310bd218610f886090f3140497b92b90226130a43ac30310e921de1b188d090eb04ec40f9361115a233c2d84869880234a205ac8ab0169219630990ee90c30c0c10143d5880224fc59783d4909710041c788429093002c421c8b111ae16c2204d307081120ee42a8823163d20b6331882c9073184c8b5482f860e3132416c36307a520ae411895090530dec12b44c38a02103a0f6c50103da130a413c3c90371206e280840c902f09bc69a481384ca095a407c4f703cd1dee30584710ef520362308605090611523f6c48b08a91ee6306837107860b3a3d9c36b0742095a3cfc45908aa16fc2cb857e8153122423040a181422294054479d85f60e8c0914799869a1b7a3cbc34b18c91e5624a84548f0f072c0e780a08eff06040b3477b802203dc66a82fa88e30e841cc825688df0f0c02640e988de03a4052419788e2065c054465188da2aec3288d748ee722c4206474b8046065413780a088c3119c23047498c1a182c3a447398f021ce23a4c50f1976135a39cc39f09951ca622c8d1d17811c6e1ff83170e351c9601582168e4300ac38dc237042d1c662e281b68e2f184c306860b0bd61ee439d8aad0e611c561e481bc8e1707340e581208dff0a9407846f9895610a2376c50f087a0572374c1e111822142373c3cb0c9119462e082850ca11a5e07f86968d630d545c346ad90a621fc350c1e1043224d4920469d81ee1a5e18d82ca8cd3122c22c8d2708a9199607f82ca8bc300442f0465399421cda328c49509622b62327c2a10521191e2ca859d08ad179e10f85e38616080c4868bb88bc313ac26b45d98aaa115a2ebc023024d1756242846708a9174e97b92b90b63103c089c473022516b61bd813e8b57087410045938b7e14922c2c57716da1fb422c45838b2a18122add27710f21c9a2acc02d088210aa29dd361027114e616b8b048a6f0de4442452b86fe1e42293c30324890ca619486f08a0f4bac922450596860e02272c5551ae9118e1378c5488c311ac302445f8aee35d221cd341268610de2a28424882304849a5812887bb071441443db83aa23121ecc40311010f5e0e3887687ab075440d43d383a249d21e8c03118f90f3e0e38c6887670f0c0de43af83822b5a08cc61b02310e3e0ea8d2886c3071c667433d870a2e2219cc1d111a50cc60e2886081c3187c07043298802349216ec0fb186d0b0620086a0849f12a46bc422b8d9e08aa126c24f07e6093213bc00f04ed0a36136889484f3008c44542618b7e2eba12ec6211231094e30b8c3280b70f0402d4229878a34b20ffc5491a55079e3188c76837f188c59441a9879a338a0c1c3cd198d057631884e482b7153441d41478a862ec20a2c0ff1859050e3679258827f1b3c194412b976a190a08cc26d03ea07ec0078021199a0b2a086c36b05d20b22084c4b101dd040e318861081c31acc32c40db88ee2d8206bc36b1789034e284840c814f1664265409f873e1dfc2654081838a0cdc940405b8f0e170c32440578be207240e583e71b0e027c02b815b02c2016c08480d30102174c2eb85ad16a6029c5af838b0f3a256c57d8d5b0396073c0e48a7b0d061a5c6bc8b5a814f07240e58d8700b6042404f805702c2056c06980810b5a2d4c2d58b5701ae029c3bd86110ce6095a06bc5f107ce1a7439486d8814f0fbc2fc80a681a70fbc2fc875f1a96029e26586191b3502060e481cb1b0e016c08480d3013e015c0ad81cd02c22aac29e81cf14f61f2c2f881bf07ce029c1e783af1696035c0408b5f0f3a257447c84a9093a2d6c5a986991aba1922040c0d30f96) (ReplayFast.packedGroup 6 0xa4c0e881d5066a1d12087c5bd077226040e389fb052607440e9833b1332218c0878a01066a083c3ab8c6110ce1ff40d98225019e096a087c9fb052626041dc833b1332218c08785bd0772071c4aa81d1010a096c43687dd18c24a040d7832f02aa2824443c2bf1435218e1c683931402043e08789ac867725540e881d503a6010419d83cf044a0e341c388631402286c44382bf061a2822685ccfd12a934264aa8d0b1a122132685c2a513020a8c150827b12aa347c68589d1004634ac17681f29a5707440e98d2797e2410c692c19f2149347e2f489fb07da25540e881d3033626b40428fcd05da31fa685c3e526ad34262e784589a0f1b2499e4d0586e20dec3004d038d821362069d24110f6493c0694cfb869a1aba615c613185533de30986b30cfa19e41d4859f099533ce3078cef88ae136426d859d19db14fc394496188622582673c5950a7e16fc30248a391461bea482c43b120a195a671c55d15c92c4e0e9807316252bfe30a8afe8a5714ac4624ccf831e028238dc62f0e350f761da83dc96bf12b45af4b1b963631b246cc1d311b1332620092ee87af1f341eb43d18d960f421e7c29b079d0ebe3e383ae976b18345da43f180560fc217bc02705ed2e4630d8b9095a718b45694abd8c462af234bc6c70d2d038630980e08ab3188c2ac4cc7831e296421b8122901b0d540bf40a9901a15d405444378a9e10da65fc43d098932de3168d2099530d54650c19d02fd31362aa817e901b02a42b6880c827304e46269240993b00ac3f44bb183f62ec40fb4c99891e1162649c27f07fd323e1818b1699071afc30c810298fb19dc22b4c7b8c324daa63bc48b122931a610f8ace8ff7122c3fd4787804a1e1a62bc4410cb931562aa8164989b0b4409e81268467185c1194c478c2618940df8559088208ec2e3865d0a8614825bec1d516f930de312823b0e4930ce368861098634d042f9819a914f07544534c2f833e0c0c49441f1891a07c2566c03115992eae5d58956985b1e843404c2b8d66195a4abd24f248e07944ab82008f0711643c186a4983f13fc182850710851e163c286109837311c3874c1984f60ffa593c1d3164d305e29f8736982b07040e281349823062487e4bb5976a2e1c6ba8599013d2ed61398bb4846718941194b49a4d6253c15d8b490eed302e35e8d88980718bc690414f860e053a0c3c6c9030d300697583f697ff46b433191b097f7466c331919697f3491c1fb4bf58a06178a5f9c7ab0ee92fc60e981d122012fae138836d04ad2f860cf88d097bf24346bb4bdb8b9214d225dc4bb089d2f2613e8c029783096458bcb1704ad2ef6359865a905720ac3bc49578432255a5dac46d0d012ece1398b871aea11b43c0868097630b4410c8c2e80a321540288256879b0f3436c4baf84e611b433e494d8cc625325d6ccb50cf52d963318b6497571a9c3474b4f8f422d3c6854ba9887e109a5d1c7a10df92e860398ac8973f0c149224899833e2262588c26d16212a4e16b8a92973b067c0b44a9383aa0ce492a887f15250cc629e833091f7075447d4b97a082198c81e4b9580e63f1a5c9c48309122e3c3024b91801e0bdc13681f71906322a5c7c4690ada115a567cacf03bd2e3636c8788971720a45c4c25907a92e162e48648968b03e45a24b8180ee067c5bb8c3c96ff11cc0514b7d8aba0d8c572c077033e2b9461e4b7b9046215400886a0958f2b1c3984b7981ee453a5bbc81f02752dc62ae8b6986c61f425b2d27b126e35da0ccc4710332191c0924b5f8bea17b4259857f08a50fc64e383f08e9b1af43a64b5d80ea01dc7d5474d8e9a1bea5adc26b16212d6699b80b696af067c3d589de87e331ec11883f1042e07e415083c316ab33541ff4233846607e465481f696a733540264b4f8f121fce1e086d88f0f1fcc13587869157074c4554b4d8c8e134a5a4c79305a21bf25a2c0f5227d29be0e8821f14dd2cbe1e586a314e52cb612c8896965307342fc83ef03960fd42ff84f516592c9e977895c914f0c0c4534b1f962e2e1a58ec7990e6d23ee18188fa91bf02140594837906e237a537ca6f04012c6e008860b085a348c30684891a792c662e580ca925324a415e4b058afa115a38dc27b0e352c0616b883a82930044007823702912bf60e683ef03960fd4596452b992e15f429540718cc601c257dc6b10e4d1c6e140871a8f7f13dc3df80b895ef182c0088acc95d302a42b9856b101905ee0c1817a95cb1f040b44ad788e602e2054c4590152115a569c513087e10aa566c48d1a1a325255bc60b00222ada563c737078e29ca562c451180a317c0f34ac1860e35da55ec43d0a2610aa55bc6471a752ac607b90c4955b0d1c36f490b81f2242a555c19f208d20064008760953b186486c4a9981f2434a546c0f521392a1e30c91a4950318648984a7f92a603e48cf487781f221da52ac0f923f1287607a912c935f4a1415e496781f203d488b495b81ea03e4895493d898e058609d81610579206e200893d1035256628081d508020c0c283819711ae204497784c702be04ea4a3c61b1fa1235630d9102816b03e405a48a58c3245ba204c0f712a902d630d80b482e3067c46a40b5816a45a407c8171016a434a0b8c0f9016a251c07c895912b6254c0b8801b05ae074405a8401114a4bbc03a8073081105c605a81711ff5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd441a989ff13d2265c1c6829504b604b4023840d215507a64aa810d06f6013c1aa896d03a2074c8ad915503d2455c11380d7048208b48ac42418b7e170c4aa86c9062a1cd41a68d3e845b07440e987f52149089e4aa810d06f22fc402785c50b860dc41aa81d103a6410c8ab8291054e42940cf87d113be1a244ea41e983a607444aa810d06f60de45f8804f0b7e1714852828b2086067c0f487171a0d07a60e981d122aa42944b691590a062734291879f083e19a2086c1e903a2074c0869150844b11dc61d410d92aa0a0413d896d18d60ffc18984090219083e88687ab221507a6204895503d20b1c166860d10b22c220f4c2ed12a907562bf859708a9043617282c680b30f14167404f821a4a3402c804f12aa25b41b58371041e075460c81e8841f25541b5896d062a2f120f4c05912aa0dc419381d580b20d0c4aa82bf021a06d612a8c7e835f0e140d741a98d9e1992087c1d103a6454202cc059021b013c0e881d301030a0c8a8405992aa0bb4027895512da0434075805913322f1412a834f00bd01664aa810d009e25b45e28a0901d60204500832d03a2075402c8889181e09540da89fa810325541bd8371009e0edc1da8a6913a20a2c2e8864880b325541b8837903aa074c1e7830d13a204c40dc85cb149d013e4aa8059009e0204174810c810301644aa82ed009e0204075c0bf12a90206087896d12aa0dc41ff805904aa0b8c30d92aa80bf07d40f9860d001e0b2a027c059021e25544b683c303660ffc1718343009e06a450d404f821e0f0c4b6895500b206cc1ff834714c61f2c02f89d105c60d144cc8a01009e07541c283b1010203ac3e2836483670dac63a41a181ee4a22086c36b04d2043413b82c681d727440e083c300b2013c087895512da0ffc19582e3068e0d0c5008a6301d6299c0d081a984aa0b145b78118834327444aa884d1436329c0aa89ad01a3169c0cd405f878625544b682dd26ad01664aa81d103a60164821805f0352312c18d822b149e407c82885032095017e0e88059203e01640e88955109a40cc4e88de103a6410c6ee80d1009e043c4b681a100be0ffc1958313141204b44cc835306960d3c5318a0113da06cc1c2838d143609544fd41b383a207540e9875725020e544338c0f0fca089c16d873f061d03ae0e881d507221b5c16f405f80b207444aa884d206627441b58a1b02aa26b41d38d3512a90166068810f12aa25b402c805f06260ffc2388955021e03444b6805900be0c4c1ff836b040e27b418d8285009e280419a80eb03d24d5c170817c81d725541b58a1b070607440ea884d13a207041d880eb25021f140d98367135a1d7c1d585f718a629a2075ce37033e382a02fc0d1009e043c4aa896d03a2075450481a913a20ed402f836b04aa0ffc4fd832b079e22344448867181e03ac50081b5871a0b62075c32b076a07440e9834b069a0d244cc8a6313da04b43e58225044e0cec01b863713020ac4530405f80b206a44e88955109a282414280d1009e043c4b681d1028603ac00881b507fe017c10b860f0c6218bc1648523069a293c53181330e0e42ca0dac955141206d4534820f0f660b22107c6c90d9a17da0dac383143627441da81c103aa074c3e381b514020cb419e83950f8a1f941b2819f061906d650d89d112aa21340e882c307460e943c781b481d7286c4aa896d03a20b3c16386c90d9a17dc53480eb07fe0e8c1d281b5935a314c0aa910e83530344087895512da07a414982c701d60bac1ff40eb85ca255202cc0d1021e25544b6805913a203ac0da83ff03d206a41bc8386835328244aa81d103a60b3c16386c90d9a0d348ac81a914c61c1453441e981f64d5a0dac95506d603ac12b895506d6286c1f58a0903a2074c72d8e5701a2013c4b6804d26d22802075c0d1021e25544b681d103a6312c1158a4f22aa06d41ff836b05c203aa0dac95503a2074c18a90a50a064562075c955041e4d5a02cc95503a2074c0ce884d00b103464aa81d103a60f24140884d1a4e274202ccd2517e1013e0e881d3009e260414b89fb00b203ac140904301a209cc7e640eb809e260414d89ed052e27ec12a805900be286c087895512da07440e9884507fe0e9c13789ad01d60b1c103904301a23f32075c95503a203ec9ab89d102aa40cc0688fbc80bf25541a48343017d01660278981052e09b44fd404f821e255402f8a6105320a744fd89ed00b207a413580eb009e4bc202cc25512aa25b402c82070502211405fc0f7058d016612a810f12aa07440ea81d300b20924116834316f20b1a02cc1d103a6410c4aa804f00b202fc8528bf1033e06d44e8405f821e12f40778b8705622554087896d03a2074c1bc836b06e2095499483ff13f6274414a89ed00be0d0c11b82411332282409690a4879f0cac4aa81d503a60c341878133025a1c04527899906a6298c3828a690b9234121c3c3e326ad0a4e4aa83792651083e07d817c836705541c48364835f0cd4107410f87ca255413f82a11a12043c53488290c91043e1f28d0905420a944c082a313da0a9c53087cd1a1606ec4e883b913f6255408781af133204b41e78a09071a0e1c4438a00835f255415082a513020a8c4f682a714c21f340e389fb07e60a4c43181af140206cc12d832f14120afc12b425b83a2074c1fe41b3806e01149a18a28835f) (q (ReplayFast.packedGroup 6 0x84a332c04f12c118760278b648653013c1944609809e1f522f4c04f1701169e0278d288b3f013c92a4565809e225228ec04f10d112f6027881a88f3013c664446f809e11e20acc04f02b11026027851c87b3013c1ec4071809e01c215cc04f05710ff6027874287cb013c3eb43cf809e1f7a1e2c04f18790ee602786f0876b013c93d43b1809e2c1a1d2c04f12050e8e0278608872b013c9844391809e4bba005c04f001501560278054870f013c49f4367850617c43018611020618ac24a433b8be20f9c1bd93470d9a1e2c167869f06750d960278ae486a7088c1108e588123013c048433d809e338a19dc72b0db10cb636085ff0be21bd426b871f0a490cae0198c76861f15541aa8056861b1b241654299845e0b8c14c81f90c16183410b801105950be62188643180e103202cc6cf01fe0efc02c42ef8a921982175c2ed03510b8611581a10a7e171c29242df88ee1a4216dc7eb09c50b661518216858b4c6c499422586260892161c5450a96135a15fc6c92486089c158c5430f310a66006800f042e183c16542978d921a7214ac61718410a4e29f859f0c0909de1d284ca84d316d43b287b115ba1e6a131c75b0fb615920fbc61b03ed096e305867881df0a940774243868a3192120c055033e26e2109c40325dd083e1a0846f105107a66219247249e13fc18288af120d074e05187ab03d1074618a82e5059506f630a84ef1a061b0426b874d0b7e228c29241218242049c2d0819a836b1b0c16641b38c46184208cc019043a043e17c81e081d701dc5ce405f8512324a027c05f12aa20a4366804f0aaa0dec63e878e80bf043c141804f0aaa11644aa810f050206d43158a730c6218bc312860f02323474075805f092a17ac2e781bd01ee06ca0dec10f042606d20d9c955059633ec0d941b5821e0a0c087828512aa043c140896d009e155422c8d1d036a09ec0de83ff062604642048495006605740098cd5042e017416382cb0472329412a860d0d862ccc2f984cb0cf506f64aa836b18d506d6204804f0aaa255408c810f05021164075805f12da17a42f585cf0b9a1244247848904820dac60c8955044e1554115831303660d341a982cb0d8606d400684f5024d06ce2aa8955045607440e981bd0366441c84c820f0a0229720d9c1d1036509064aa810f08120a044b682570482084416382e50099090612b810f04f62554204828112da2d4c1638313188108fe69d8494837b44142ae9174836b0d4410b411992aa03dc027855508b2171c4aa810f050206d430781bd058a0a0c1b586c90d8618344b684570232347413d828504aa0ffc24a80330a42085c2f982390996303433d41b38aba42b48c181b32095074e0e8918f221e42d482981b3833e06ca0dec955021e0a04027855508b2171c0da86c90c1e25b422b8119021a3474075825705060a1420584950a4200cc2a28b53024906d64b68955009e155422b811908b2171c087823f03a60d341a081bd036a490c29041d3821e25540e9896d183108fe4aa81d312da0b2c1898c1883a70dac23882cc837b150c4b68955009e155422b811908b2043c16582cf0f660dc40da92430a4618c4019827b16a906d61428a72836726f44ec870513bd04663678118821f03ac02f804f0aaa25544b681d103a62fc48ad855d021e455208cc1a1167e33b2075c04f0aaa25544b6884d01d604640d983c5009a33f208cc95505ca03ae4aa80fb06f2013c2aa884d058e0f1422c85cf019206f202fc0eb12aa0b8c136805f068631fa02fc26d01d604644aa82e3009e155402f824308b2303459e411981d60fac08c81b5099504664aa80eb0d860b8c1368119048608b2075c95512da03ac946836b06e20ffc13181b509961b0c177822d047e04620dac04f0aaa168c22b41b392aa03ec0278555109a0de44b682c704ae0f2402640eb92aa25b40d9826304d20ffc1b883c305da03aa0d9c955036625544b68b3d054e0ffc1b8825683431b3c07f84d8821f1b3c07f8cee821b191c676404f809e043c0da84511902043c4aa810d06e20dac4b681a107fe098c1bd804f014e322c11641a1821e06844aa810d06f60dac1bc804f05c609042cc80a70afe18741368c8703510906087804f036a114464041b5821e06844aa810d06f60dc41b58379009e25b40ea824107fe0b8c0d48343036909064aa810d021e098c027837b06d60a8c153822d014e2cf2116c2ef0c3a07d20f4c779129e245a087c10f050606844aa810d06f60dc41b58379009e25b412a827b050a0ffc18981e902da00cc10b8cd5047206a425c857f158a166433f41e992aa04341b8836b12da09ec1ff8313050a06841bd8379009e07a42bf822585ca06a20f4c5f50b2e1e520d0c04f0ade07a413681e9045a255408682e3044a34fc0f4896d12aa183464481a0845b04344aa81e9044a0dc41b5896d07fe098c64582ed00bd08964aa837106d625b415f822506860aa464542258c362c220f4c04f0b7e170c4aa81e9044a089e364831b0c5e1cea112c955009e17140f485c10b860a144b6810d06f60de462d828303a208948259107230646148c08b5721590896142828303a2089c828918b216608948bd4227809e16fc2e285c312aa04341b8836b12da074412a827b07fe0cac189889f098e273452e89f7140e233c0e087c707721c149278a0b069a) (ReplayFast.packedGroup 6 0xfd40e483e7010a3a74292801b002e39846c889c71d020c7c181808317c914961878ded00fa2c147218e1708aa11cc02a4085861e37b403e8b051c8601dc0428259042204641aa80f7189e2edc2928e60861f01f470b8d0d08aa115c5b68eb708e6155461d8ebe8113385c1e287c10111021667f8dbf010a01f470b8039162a37b40cf8e42848301d43b9408d8a020e1a042c085048102260cf8163061e0c8a042c1cf0392072c0448b51010a2a22044c1cf0392072c046808914f515ee30c8c2c8a4b0b442cf444d8a021dca12fc613030d01f603e825f1c2e073c0e481cb1daa31447218cff1b7e115c2aa8441011634346f68447833e27144cf808712dd11066288e4300ea084408c828b0d3a3b221b3c5030ee509060e781c903962f545a380871505084600d8c4f1cc101f61aa807c8117100475b407d84be313c02b808b19fe04fc168800708aa095c12c821100fa36fc7308eb708020922108c1c90396022c07f817708e6313c0a186cf0506024c108820706ce004c30980151c2e07247218e611bda3644762822304810fe60cf83dd8f56278203ec3f907ce343403e438d88e60d4e28483868647067c69883ce861311cc1c3408b80ae17c40e481cb0bf215fc07d81768107073c0e5808b010629f212fc4570aaa115423983090af23afc1c683f907ce0d4c245829108aa0c2470b8ed508ae15e42aa8ebf06a6122c76483e70be219242ff83f50c6200cc1ee825f1652348419185211da2140c3d58cd887bb11541848e171d3a115c2bc855506a618c41f785f9060e3b4469084cb19022ca21a9ce171d7e11cc1a9438d9c2e34341a943099c2e0fbc1f3838100ae155422a84731d3a390c76a83630fa237b414183091d010e1600a932c86a730ec75b42498036167a122c473173107de07e85790f6506c6362873682ab00e41fc83e70f161edc14841199c8637b41b28e16808309b40fb40399a1a073c01c80290c060fe402082830bfe0fd40e68d108083010408c8039005206c43668e9c808300e401480410bfe17c436580c702aa1884007852518d9046601c80290232183c0d8c01f02ab073c0e680690c9a019a08cc8e7056600e401485ff039e17e40e684f5003e2bf412280668083073c01c8029039a1104665403f85ae1ba201ccd0d007100f6923839480771b349ae40399b22073c14183f503960fbc1fc83e71d6e00f401d8e0f007e09444a0843104422a3c5b580391c121bcc1368dad010a30a201ccd911d6e0fe41f383f507de00ec01f89410862073c01e81c9050609447078221151e180c14586bb18ce0a7c0e68adf00722efc6b880ab110a2e2c97b831f081a11342db83dd02320e341ea403b807e1cac01d803d1d6e364414183f507f20f9c01f825102aa1d5c18f8829008206c41368352836307240e68d148083073c0e68a9b1642010463141558d8a00f42ff85f107ea07240e583e709ee147c2bd8155063e1cbc396837b10524d1c339878a82ab0fd41fc8251039e072c22683d1187e0d4c37981550606088475341559c7636e400b80750eb500fe420803a807b17fc30184468077364475b81cf03920a0c2ff85f1039a149401e885f10fe24e401f81550e0a2a2c01d87431cfa0c1c74b403b839e072414183f507ce0c9c366837b07a2015c1678555000e004406584730fae0e1c01d820082ab00fc14183f507ce0c9c3af81550d9a0dec6bf415583920a0c1fa83e7064e02ac0e582490516491473e8e971d221424388924117d22e0c3d7838502aa06c2124c3f507ce0c9c12482bd1d5d09260e781cd0a12249454a8b0b1cfa0104101403f8506383c92281cf03920a0c1fa83e7064e1c143ee86cd06f60f4402b82cf1c3e15540088ce125c500f60e781c905060fd41f383271b224bdc01f8705081e103423980cb002200f43ee81538d9a0dec167403d88020fd40e781c903960fe40e68a8b156a00f4021804515962b9c12483910de6001c03d81530f6636c2382c3f507ce0c9c3a283d10fba14243828e968fbb38b470783051c250f461bd8142807f4bdc14183f507ce0c9c01f81cf039a2a545858043081900fe97b81cf03920a0c1fa83e7064e10042f881cb0e8a15ec431803f03ca11cc06583d1000e0e443ee85091c2d1d1667887451c3d218e70285091ca100fe20081cf0392072c0e6803f14ee2abc55f803d02a60e4201fc401039e07240e5803f00860e4453e8153150921661c88196908b1404421481b843e07723fec7b507c91fd63f082028fcb01dc10947df80ee15743b947dd839e072c00b80191b9e1bcc73a47db8802080492383fc86a71f6c1a98e8c8fb708741108e6a8ee7100c3b947d79d124b8c74247d5a49e0e523b9c773098d11362ff83f50c060fe4226825115211f167408ec511e636423adc4010eb511162ff81cf0c06073422284468f6707240e581788f3702dc99c82008d3f006410e869f03c11e6629e833f0e8e35cc4a243af8e060eba3cac07504251dce00588d68eb7002c3b94757839207343a68b03158604cc590474d8e9a330c0978be28e9b04c40968c088e8b14042848eec8e571cac75b474386060c2c75741ef8e7e07ba395cec50862364238bcbb9126e0ed2382c3031d5d1bc60e481cb0daf03d40bc444580ce08ec222469f8722214a34ec66302b1013e0278b248483013c1204213809e))) (q (ReplayFast.packedGroup 6 0x1f5e13d8118818b031426d4123954e048a3cbc79702451f163068579021a13623dbc54502451ece2eb8c908f6315dc26c46e58d821b920d0c22b021a06823d7c2c10a1222b449b8ac08a6f03ec1668b9b00990df6366837d041e14da395c2a5195d0eee2da872a856f0e641dd82b688c7192436c8291078f118c19dc02b06750dce1b98791078e0b3a3adc5fb0a86057424a45f78d061eac50983cb0bed1d5e1e586008e8b0e7c08c449b8936220c07147438d8213bc57546e3872e1b8a397c5330b71042e1b087e702151cb62ce84b302a91cae38487b08e531ca43958ae702662b6a395c12d025e3112394cbc7157204c45dd40e38952038a38dd26b2562253c15d92c30db61dda352c6b30d491c2e462857d06fe3572382c07510951bce41789248de32be41da46d78c3e184c5de469d8a9a12b40aa4669a19a42cc16b90fa8cab472421891c48c9b42ec86084ff21790a7e2a6842a81c70a7c071463d966e14dc1bc82e50c0b095c1e1804c8c0717043f745ff8c62079c69185c102a917e6465819f267517c60268cfc8bb302d43084585860606c692293050275017631681e702ba00cc470801300ba1614652865503622cbc39a45858bd615340d887350d461b9a2c1c3ef002514961829286846b08d411b81188a3f0fac1a48120898b0804230d2dd081d113616782cb08970ef41cc8118800f001c5a9405f800e017a149c00705250436003810c888b001c3944441800e33ca107c007041d08fe003823e87ff001c65f40a9800e02a2119c00704650fd60038b9287df001c5c843e9800e2b121f3c00718b50cee003871a865b001c55b431f800e2ba2187c00716350c26003858485bb001c23042a9800e19a206bc00701ad0a5600382dc84eb001c13a428d800e0a32108c007178907ee0038c5e83ef001c63c41cf800e322a0e6c0070551072e0038c94809b001c02641c9800e13120c6c0070319055600386048233001c1ff40c5800e182c21685c11a46135c3a48582811318c449c890f0e7e0224342863f0c7a086421788e102ba022e17e84f71771022639f80330c6224e448780c50e1a13dc17e842b11c210bc5874085800e00c42138ce708b101fe200807e810718bc989407f8016210a03ec6cb09a501ee3ea84c280cf188468d4057813e19ea003c07d08da001a01cc0f515e5001e01c8067002a001c2aa805706aa385c6df801b0422005c7308e9d1b22186c13681fb138e0b4447c8e80807301ec01c8e4280f701f403a846d1b7d019e033847315da001a033cceb1b7e01ec201808b00ce3afa03dc0070aaa07240e5800b116201ec75f86d71c2e01fc6f68d0d09863ada03fce4300aa385a03dce1703ee390c03d80551bd901ee00588b1000e155470b8d0d1d6e0b0476886c7070e13dc4754039800e155437840078106001c75f8e1707ea073c0e481cb07ce07dc7218039002a006c10880171cc23a746c880f924a6271c6f68e81063e067c1818b4b00fe2a1201cc0071d7e00e475b80679c2e07dc7218d0d1bda067c0e781c900f625bc067806680f701f470b81f71c8634346f6819f00ea116c1fe8089100e237c048806781f22bcc6c84039800e3afc2008067007201ec76a825706aa110203dc0071d7e10040fb8e4300ea019c01c80ff0aee31b427b830908b100e60038ebf03ee0fbc1f3825706aa0e0401c811880cf01f40fb8e4300ea100420282590cee19d407c80671d3a09b4730807b1d9a13bc360832d0c2101ee16b824880cf01f40fb8e4300ea100412c80f90cea19dc1fe92470722313c3678e610c220cec76a824907460b4433181a90e163b2417e801f0c56187c3e240458d9e13bc17886fc800f385c04180671a1a3adc28080071c8601d43b98083039a0112003c007002a0212003ce1700fa020c0338d0d1d6e14042f884bf0bfe147c03d8459000e1dca042c1c9039603d429240678392072c0aa829502ee0d5403380150109019e0aa807d00ce11446f685d9001a113214ac0f502ab01f42fc8067008a19d433b84bf0be215fc14a835504da055459480f70675055622586bd1966055214ace171bda390c0cf807d08b6011412c8083080602446c880730232006c1088e611d3a271c49483031d01019e022808300ce073600d826d1cc1019e02b835508061bc408c4045861e01f40418e17097e100c2ff85f1039e07240e683e91a1a3adc28f8501052a019c6c8807b08b2032c003802f00160ff474088b1248e1f6c2069245008a2a2a03dce170a02073c0e584510ee62e9403d8aa280cf385c0418d0d1d6e14042f884bf0bfe147c0e781cd005201a4033842f088a08643b98e811826083214ac6031a1a17fc0e781cd0036005c7308d9100520a5468b43e9861e020c70b83e90036084400b8e611d3a36444e3861b1d020c0c5d843e99bda0c3c20183e90bb301f40e481cb0de2114422680110a4b05dc1aa8084889b020c039844d1c2d0c3e03e8e170392072c00a800d001e0c3c0bc800708a211363b984f70a061404768932b1d6d0c3e00a80830806390c03a830f07d3284408c430f802a385c686844d1d6d021625f85ff039617e40e6870b02460b4426e84f507d20bc474e408399d636fa03ec07d19fe36fa03ec5d91c2e01f45828e43061e37b40cf81c90106100c4e985771d7d020e70b807d160a390c1878ded033e) (q (ReplayFast.packedGroup 6 0x4f405980031ed52abe43f88b7153504f610382fd04f6004400787e310221d2c09a813d08451d2e13d8281016603343a5814902312a9e30d916c914b186c4524aa38c3645a2550d24711192a2e57b80b515162a6e30d9166952b03e48f64a8b8d6202d48688a63016a0a0c8ce8a8992a618648f9484980323cf239bc6192415192e00d8fa2820302d483981010c36411a080caf7020203e483a410183ae03dc53184e515ee03d481b861920f60b5c080882310760aec00d8355170e3e8a080caf70806004415490790c3241ec16b902512760ee4331907f18b2192c83e83070201192e424827b08062bdc306860b00220c7419d82171e52192c548873700ea144c18f8fa290932bdc82b80f70c2607ac57b861920f613944a990248d6303dc272c951156203d488f8849151241940cf8077151611cc20180550172006c4058feb0f82139435880ea9527006c02a4a9187160ce44294a8b816a07ec8e24a89816a2bdc8e245f98bf2473a541cc1d116d28061818a0094fb01cc1244a7780322a4a531c61303d52956141919c943b004403b889907f907ae50e90d514ee41dc03b80110c1602d48f78a7d01ee472452a835504ae003c0cf80b9100a202c99b9277103e1f0442d852723420a040fd84830912001c19681eb026a04f40928a630302315422b41eb84b20bf415a884b043207ac0ee916a94fb11cc0e54a77816a2bdc8f74a5594aa435405a91ef15ee41dc07a912d080629da53dc011055129de05a91ef107207ec23980550fa2006c2aa8d751ff90dbe432800115ee07ec239904706de03d4881819f057602e4534c7e310fd0dbe000801115ee07ec239904709061224196860b05a203d407c9103036e45a43e8819f0aba02e48b9880b266e207c3e0926b10b6058c15e852703020bf48a8812510960b6409e834f050204dc08c84c106de2fda0fdc60b002210a43058011085a11640fd845494cf00442168b190195298e093812501ea102a2cdc59b02510e6e07c80c50a2a182c0e5839b090629862b3815494bb0b5c1c54a4f8c5231ea514c62d00660a5e14b831b12832504167412b886208843de812a918700644614407880e14b421a46eb838616343ac45ff8b2a32ec2ff438b844600640f042b18dd60ac2191c077064509a61c58268837b03e40de4665880219923cbc4010f2d17e603b85f88eb715343ad4085891a021215fc31b057d0cf6201833c8f07183c3c14a1b88062df24fdc48b13f527462d989d09423198c5f945ff806617fa31ec0f50c79266630f8998836b03e40da42c781f60b1a231c5cd08c51ec636587b087770edc1dd41d181ee0742457c61f18550fc601083f08f8b1b1c457473981fa1f12396c5470e5917462cc8738879b17441e64a0b805a2b4a194c4010651282635f8b4e86e71b341b98b8c940f2aec7f54a01860e469a478c2a516860a42219c58911e210ca3dbc53f0f6d042e299810a932f144c0aa498189e20dda17dc2fb08211fce3f8850c8c9b19343f991af0a0246da3f9c5030a1246aa322c3cb077a1e2a253c4a70952127468c45c98b921fca1d0c78f0b861e2a0e2c57308b104560e285b3025e04521bbc9970c8a1afc30c87a10dea0d341bb42ad855a1aea1bbc3a104ce04641bb878b079601324aac5970b7e0552322c6190f4219ec35f86f512aa19149ae4609880618224aacc7b0af618643d0867b096a1a54599493f8b1a162c5d347d5938e3dbc10f8f568b8317042b5848302a91e5e23b86630faa103a372c62d0a3210922ebc697063618bc4aa41ff83521b3c115814513021cec31081fe8b5b0f4410785ac8a6f0de429b8256863b0c7418b81188b371e5c26b41b585e206d437284ef00ca04942eb893f0b362a82415c82b124927fe2bb845283a7198c0e9489980ee22624fdc62d0d8e1464308830f158e27dc2b38b4c93ef146424484830c5a055434e85490856004443449ed80620aa213ac6c709b508f608c8275047a07ca4f4c61b0f0d277e07d86c90c790b1e1bc82c693b30fac137837481b7142418580da93ab10040ac40cb904e032a22ec58908b92096988882493a3101c24c847a939b0574192445d893e11724e3cf4f22d608848a849bd893e162439749ad8b1220024ccc5410a8630aa4cbc6bf0c322e8a4c0c1430e6e1cd4313805a92db100c1d841ed88ee07b203dc40300f525860d489559282050a4a2c40107451a9630f86a4818b183406247338e6e1ccc1e08b8492830b6466a844a927f13240b981249253182c30786fa9207121c22a40c98b9e032438a48f98d8e2baa475c57909a9238605a80128c0b12c430248df85e23392468c2f1052d034e18380d28b070a342c1429986260a62441c6cd110517c617285f0915f003c006862d0a32228e26d84d7085a348c2e085951976055244fc663074503461ce817301a1118e2588c730c0a0a9435183cb08c522562a68660911b100c1fe4139903e49ac09c48898c2e4d7a443c549182d220e1bd8341859a0d04167486d975e303455d48698d8e136426b85670a220552433c077033e140446848638b9e2e62302c0c10dfd0d061a08604909718c4470479d8f3a049a1cdc60d09da11120bec179073605f23ebc75701b907be18281ee86eb095c1ba836d0fad0bee1f683f305f520be2be8c8c8fbb45d416b92188f8b18342bc87c509b5) (ReplayFast.packedGroup 6 0x230c218801900960b4409782cd02ea2efa05ec01f09ee18347da800309b6004c0148fa30e9604fc16880bd10351d2e2aa835501d611361b78fc2855f22a47888fb5089a3e8c39c82af1f851d1e39287451ff6026442f92b925ee16c47fd85011f691c9639287458c263ff2392cfdd05fa043c001860d1fd63fe4165840105ca0e66001860d05960b3c1cc87250e6f0dec802866300be3ffa392c21f0bbd043e3098ffd021e251c29e8fdd12a63ed2087c10f002a000c4a380190fa63c4238ec6631ffd043e3098ffd0a7a251c16b810f0dd2087c7ee88b7104621fc44b825904463c4438e86ab1ff11c7620083b905060a147d18fff0aca198c7e18b152009043e4a3853d05ae184c7fe871d1fba087c087471d85fa14f44a386131ffa1c747fc87250e6e0a0c7d1472585ae182c52e81e11e22086439247378802214c42892770aca49ac1d88fc30e4e0d5414282571ffe19cc14087448e3b0bf44a3853d05ae00cc425871d04320784428927724d61c9c1aa87371f461d1c2018ffb0922400c1838fb48e8f00cc1c8807705523f0c7ff828104ae19cc1d887458e16198c80247378c162b32390cbc118d11c7630586ac8923000c24846b1842e0a0411a46ab80062bca342ccc10e8d155e10f830b118114f630c90008a6f251495c8cd08a0f03f418444e589fe210a24ec527267217f2248c519018911be1aa834088c7217c2d5444d80060502214c0030125108e236827887bf008c667436f800618343dc853686bb000c306860b04a32504165408b8006182c01981eb01160312104c209084a00c4311802d02da09421abc3bd0e89025e04b890086770d149a0433186860d240d4432d8156054403b80b3266e0f3c0db896e860312dc07642ff80ee0ce216cc613167508de1b881d1023106c60d884010a0e22c420780b110b107ee305831b03d700cc16c80030c1a113466a82ca83bb0c4c08c41db9a3a115c234815483870c140cb40c189220552052c0c10149058e40892b9104624f209bc48f02a9041e3fe804a816b0d3c66d406d8e7e140c1838c1b11c9000e07c8a630d62041c03680b5233a004400182a92345041e30d80b5020e459c54490d0820f186c0018a7b22da000c86b89530e6d04061828a8280db1ac41428a8b020204dc036800323f6100c39b8aa705ae03d409e8077033e2a4c05c81071ffd05262818307027504f6142912e80db11cc0fd806c826f000c09ac28521ad01b600180b5050a47c2001c06d000621da036c0f900d9041e4058b8724d629e2036c06d00062a8a036c0f514c6000c4a8810700da000c53f41078da62a2c080806d0006254407c895b05ae01dc0cf81070032006c7b68ffb170e1d2c1aa8b311015041e5458101033e000c05a91ed03ae07ec2448473036e01543bd89ba80db2a64001c0f709ca03d40368a8100da04f453184031516040400188d50c661a0c16b8cb5020e198c89a813506aa095466f87271f8649ac039801b078904d6545810104ae2e1c12c8a7d1f85041e16b860b07720f4c5bd835500362e1c7e1406d94c601b430d90a9027a000c30d806d114a07ec2398a8b020201dc201819f00aa02e41b793370fc60d541d2808904ae2e1c8b88271128e0cec072c0171e9d01b6545810100ee04f4001840303ae03940838a9d0da60b5c13d82810ef601b408c8c59105a4372036c1fb08e609ec54581010c1601b40ee8807026a006405b8f3d019a052209ac1e10dd2214c17e83390e423cf2036c1fb090612241968a8b0c16004400782190446085c79e834500da0494211843f083635d2083cab101cb1ac45458101027a000c201860b0022039410c821705fa287444c81d910f64902072c151027a100c5458101033e18cc03b80030d06041c43d839507fa039400c82fd040e22dc65a83c326ae2f2c3438685178602e45e7880b192e207c380871d026a0cc45e64107833e01dc3058011100e4d843de8899016602e417f849d08e610a4216842f09ee190432181370d561a1c29e815908de006c54b40e58d0618cc09e8003196a100c5458101033e01dc43d839507fa006400d80e505fe0c045458101080601dc1fe801b10621a0c319813d000632d40a8819f05024d5c0ee82d503b60ad407581630aae070c083883d03d62f6412a8bfc83d71f3435583de83bb21ec42782bb01be0772072c151057a49041ab835d05a60a049ab8bed0f9a1aac35486850d0e2fbc5f38463150a071c6a180e4827b1ac400184031516040407a813d03d642e48898077033e07ec239861b22a2015405c801b10163f749358afa83d7100c11b85df07724bac29386130c3607ac10f90a8846f000c2018683151604043318237213a4374309861b00ee07ec24181eb215229bc599801b1f6a2e1c1398cde846f2a2c0808a630a4e254c42f88d50fc607ec118c077033e2b5a09ec0f500062a2c080860b00222a1c54e8a810606257403b819f03621f8c3df4003816a18648f980f709ca43445318003233a254c54d4003816a2a2c08080f709ca434407a91290022182c20180770c3247cc0018217027a08bc11b916714ee3daa09ec28104f62a2c08080b523e6046409e823122ce194462c8ff923ee006c50d413d9516040403b8403016a3dac53b8a9a800702d407b84e521a203d48948a8b020201dc0cf861923e60bf455787e30426)))) (q (q (ReplayFast.packedGroup 6 0x19ac22a42b78802094c894840323da14448fa90d10a7e150c2a085290bd60adc17082db1332124c8f7871920e6067c4e589c513b6270c2c4845d0e7e22fc3f584e085b7100420191ed0a7e2db48fb851123ea150429491f117b61eac51d8a4d146211742c482db117d0b862f58253056e115a129c401080647b428891f521a214fc2a1854109ee258c39c87cf01fa15e48fb81a11a0611048e291f3060e0b84192884704a647bc39f8bb914ea299449d877110462492129c401000a19741298219007e459a170c401141a281439f86d523de283c3358656856f100420191ed21a214448fa845105c24714183853f0a860cac24982b723e60a0c8ce8325141a281436a8b170cee283a15bc40123e244a420191ed21a214448fa83070a7e150c30c8a090d8247dc5ed86fb06c61eac50982b714410cae2009129080647b4868851123ea471418385430bf641cc24a81b7033e26644ed89bf23de0c9439f862b18ba47ca18fccb90b2e047a087c63109ae043c26d42a98c46348c214842a851b18bc6c08519021e135a130c5790881024604881ef097e0c7c245879f065506560ca850481bb01cc3b940918916115422c85750a7a14a420681ef087210dc1548555005a0f9c25f840313da0a3407280dd0122415c13091a11fba3d5c8a89191234e01cc6c18a91049f0b5c8d2409189160f9c154802d073203940f7840313da02447e8904717424572048c1ef0916115422d84590aaa0aa401684030c5227b4341844d049e41dc7fe91c9012201cc06f88fa849f300444288d712221ffc26392c309ee140c27e8425085e0124321834b00960cfc1eb824f09be1a14491444d9e523c447b7804f11090e661cc87d481bb122c22a89df19fa19bc06e4439886e122c154802d07ce07bc20189ed1f6a409479e90b900e6005c206828d21aa29bc8544437889a29ec314848b198e02a21ccc9c70872088c8d0432b83de12fc18f848b0c521fec212802d16be116422a85970afe10342f585bf089e109206ec31f091603741cc875683df0cac21b856303dd13d62ca845883df0c7c24581ef0bda15ac37284f508a915ae24584b308a907be2b58d4f03de165421e90d48b2b15bc530456b891618a4212850f08b2255422a41ef885e122c53d856f0ace21a40aa90db0a1e10fc0f3814509ae3cf485c90c50d8207bc86c4437a1a60cae245862913da2aec20684370fda119483a8ffb23f20cac0f387fb084a467c016842f1eda113c00b80cf044215343fa82fd06160c0c8ff930f238d0cae3f6848b08ca0cac4aa8458865727b421b87ed20ea122c55d8ffb00e610348fc845b14f611342a08513065624548ff919f005a0c2c7b688f3002e033c42f8803011e06043db453d88d214f221bc56309162e6455d8a7b089a18a422c84550ade159c2328155086e048a2b1c48b0c52296422c84550c8e15bc29ec46502a913d625a87d6863f29ec18f44918616124446544ed861624c4248c90d0e210396248801b01c912467e880191e210c7e2458abb063d10e610e89c686970884320431f8c52122c18f84ed06962314226849108b215ac091434b869610e2276c02d05510c7e226831f0922158c09444918c52122c248431f889a122c314831f092329641848647149e13d2226c00d05510c7e24588c5024e04a421b831f033634bc2d28452881b122c30986a50d660e6420687570f06497a214c43d02a9103624586a50732184c22c845524be0ffc38988ae8733122c2e1845887171d4412380e085f316ec23d42bf8f9a1f243e58d66824b0d241a78124850f14744214261a0ae3f7485c919f00e60d9a0f5c19b075609c433f41738c8e151c0aa404d84fa0a1c026844b04ad057e03b8f9e827709ec1b58118821f00cc2ff40bd928e022e0458745005e043c7f581fb02763fec05e84031fba087c001860d003207440af82fd11e6230c567924705a209641ca82cd1a6a1cda0afc3991fb904ee01787450c661864045810f1fd607ec7ee80030c1a182c6c084910f8a146401681451e22057c09d88c282bf000c30682d103520b3418a841102e62a9209dc2fd0596221c58e408b821e022c7f540bd8d563c42045c02f0d5614f404584030e8a00bc30590031e223ed428185e71fba07ac17e8bb91272204495c83390276131c0af844c81173fec01780bd0116000c30684d90a2a143c2b382be811700bc35580bd09ee022c801853d0e8a179c7da408ba00602f4017826109ba1454287853d0e8a00bc306860b0e7e3f74019808b125e49dc3b387a70dba1e4c7888223113a13b431f864304b20554353842f0df219fa05ec02f0006183426d81450b2a15bc05e82bf82aa0abe24182ae817b13ac0a2402f8e8a00bc05e82bf1ff23fec3928fb50a020be418d900285f31c94001860d06ba0b2c01582d11e22082e1c5820b11510afe7fc802f017a14f47fd873f09fe0afa017c02f017a14f47da90031ff2184c7fe85090e7e0afe0c184291e21060e11182f8805f3fe405e87250bae00bc01586970a7a1b4c7da82d10636184c22482bf1ffa3c440c18223071610c400c884f249e1eec206804b09ee1d32392c10f1fd502f605e8fdc855f119422a40bd9ff21d1c3a287250132217c40892f7021e3fac157821f0132215c93b84f70006183426d885f102a1ffc31981d71f6a02f4788824d0892) (q (ReplayFast.packedGroup 6 0xdfc3c68677162908162018033126905ee22881bb0f1a0eac0bd41bb873a05ee6ba819a822f0b840bd81170a92098a0bdc04308a206ec2019201091a081441780030f0a05ea102c403091a41d48958ca3040a067c869420588a208144e942638086114417081bb022e15342a8842b001a1daa08bc29d008611440dd840324022dd413191ff040a045c1804205840a267a14ec04308a20b842f981bb080648042468489033a0a7434e8b7504c647fc1028301935626dc38189b2853b10ac008817d036d098e5358a51080629945ba870323fd0816246840320ea3b0475e81ef23f60b842948489095611cc0218009000a181c2c38205233e057421e843f017234cc69b87e312361a44347846d0b5e1aa47fd80ed04c6033c19642058b0e100c7608ebd0012181c19980b9266e1f8c42d891b04021a44347832f0b5e0edc14e855f11da20d4102896507260e5c1dd89f90cee296a0ddc48d080641d4900848908e6183c318862d233e47fc64b8791077a0cc419583010a5606ea180c009060227844e7870906650cae1aa8403233e26ac19589b686630d54201919f14a229ac195c70925360dec8e343018806480408bc157022e44aa170c4890a790b6e0018610856f03e426a41cf850a467204bc7ab0806467c10c90750402216c151829116720f841f183c90146073c4f08473015e115404b898a8557288450982b51405073636781cc84c303f413041cd86820cc41b58371039a073a114c22913950a961528a6d145a18e44f842a5854a278c31a89ee854b18ec31b8a2a851f1e3c2e487888453276c36a89dc819b146c4cb40cb8efe04a2045c0f30195010e021828f0116010c06681a388aa170422b408b80860334114808a8217485490990dd20fe1cfc0cf89da8117068c31980cd0122010c201828f0216115422b83f50906106c2bf8cb922562ccc2cc9075193e19e433f916904e60aac8698bd3088e022a147c46908ca255422242298a2a07ae29e81b988aa115c2418594834706e40668043080607ac29e8cb9034618b428c920123f2434c83a86132626471c0ed855508aa11cc1fa8b692255068e066804303d614f420191ff240e068c09641eb819a100c28d851523fd06e611481eb019a43540dc812c84a747443d591ca83d707ac114c0cd01221c045ed8043080647ec90091f90a421eac31184890b96042c4f08acd157606fc521830120ea02bc4c541eb819a02443808bdb0086145429e8cb90f9e2f4c0dc812d2406482483b83f9225906e602180cd0a2a14f40d1c4cf08ad04b6311935c818f188c063410b8b7e171c22940cd8802100c8f684011d6a3ae406685f5092e343c2329129120641cc22a845716da12b425784b1099e134426491f715b23fe40f5812d02de4ca4085897912de25f44bb896b0b22069c299880108b9042e2008eb9019e068c4d389a9133e26940d3810a8347100404389c50317067c868416f942e25d404389a2825b10041aa836306824712066c0430b2a03342348444819b010c2ca845680b319e43498610808714fc29484030086143c28991ff012247ec02c80cd025a05442be920117b61eac52689e102ea05bc51089b7071216342718837031504b606680590806010c287851323fe14fc2a185eb0be615fc413840306ee47f44e589db0e7e1b548fc89dd0c261df40d940cd80b2010c28785450a8217ac2fd8d7508b2047c20f8715080641d406680ef12dd016620180430a1e15142a085fb00b235d422c811f083e41d4066812d01de25da096c0430a1e100c048805921a6047c83a819f2256067422c81ad08e6144c08b812c830b047c0778982819b100c7fd80cd019e332c69b412d880647ec75e8ec123fe151429f85290c0e13dc9008bdb0f562934535899d0b0204b42b08d770f8624cc3ac8b39094a1a3202cc4030086143c04891fb21a63af4760851323fe14fc2a0852900b212342289075033e06b4895857d24022f6c3d58a3b149a28c424f89ad08b9016620180430a1e02448fd90d30a2647fc29f85430a8217ac2f984f7180a467c02c88c52402023e3d5849080b3100c602919f033a44ac2bf819f06ee41d48fe8031187232e447f82a523f22f5c39f85e314da18e451640438a8a14fc2a185410a5217ac201840109ee47b428890d123ea094c89482b708b21554267857705b602ac22a80590d0626648f781b90452068c0218a2d144a288c39f848123e6231c98686190dea4dd448f866b0cee138451589f50bb62dca021c4012252068c22d8abb1ff23ae40048005030a1cfc4cd8a49148204b424084990e1e232498689390fce1bac40184350086023a0c2c40115763fe48948eb91d6a47cc30c86f50cd61e8c69781850c6a12945248a41136611fc98686ea830b26c451f8a47030a12642dc42298802276c4e1873f0c6a47cc4eb86190cd61bd20dcc28f0371016620091f7080647b428891f521a23ae475a85450a7e150429485eb09ee47c45ed87ab14862934518899d09320b844f082290372284c02c830723890b8620085bb025a11f46bb930d12661d6498d858b14210b6e200840323da0adc22c857723ee094c894851123ea434438c9073033e0b6c8f88bdb07b90b6e15b845904a6100420191ed0e3244a48689073033e15044e1854313b6133c28891f50a7e26648f7873f0c6a47cc4eb86190dea) (ReplayFast.packedGroup 6 0x4242fd84b3096a12dc2338425084e1b94311803102f605b435782a524063dbc83b8ffd019e0412084c005008211642b780e317320424018808b00822aea084c0050086010422c859502121094213860f0bc10426020804303ce100c0f7800508b215bc5cc81b70b2a14a449086e701c61cb41ff854d0a9e1cac0a28b33022e04241aa825704da0a8433b840b0732093414882bf12e227bc4d089e713d627944dc898d075a12a42c680af0229045e8e590651eb604140678a06821303b408281092536415c7ab80cf15763f72084c2fd0e6a280486d810b21b903b68d1929b0606435a071c0ed022e00dc0218041000a2e642008465021213d429480e3147a289c24c843511664c3423f82f9015606dc4e740e380860104002846502ae045c20091f109ea24848fb8b992252038c34c869509d605148e28363023a0bf4868830719ea47d208ec4012536073a071c0430082055c08b84650212047407141098bd6042208ec401051647c2071c043008200145cc8037022e10040ab912901c6119455d80ee81c710040d984a7034e16cc23d88c9119a1f9c3fb811d1456038c05581b7037506ce4bb897b093206cc4e841bb8802129c0d385b3015e11ec4e181b391921f9c20341a78806100451e8a23147e25ec2968435116622ec98887f701c602ac0db89c9034e067c2864117806e010402180ed02ae119408b4157805a109a08ec499080d045e0208043000a248420091f7173244a475c8eb50d0604242f585290dce13ac0a28459238a15541b1811703a623e48fa4117823a28545128a27077a0e0408b839d08e20e7c47189a513fa28bc2f286db0dc504762008499086a22cc57a9311022e297c5228a190f5a0ef41c08761073a0e7c49f41178806100430385b30a1a142c3d5882a8213010427a800481db0104236846908b201040028b99096615bc2ca872d0a9e03e400f8122800b010455d815709660424201840123da010402181e7233e001483a81f1023e182c307862d0c46165c8ff8d3301da03cc201840123da055c0029075023e10fc08b853c81db1554200840323da10bc0f791fb0c0e30e42e28155087e153469b8221161a215c42d87672636190c39f91fd06ee1bd4900879317e500162018041080247b40ab80051eda10fc08e853c800b100c0208043080247b40f3919f01563fec0ab84b3085e00dc06780ed08b200148fc83ff0b8a15d4869896f033e44aa002c005161a08843f04157880610048f680410086079c8cf8425084e188c01680311a6634dc83a822108ca11b47fd80ed019e05ec4b8410982ae119408441578802100c8f68041008600c40f8842702ae188c9aa410980822aec084417b854608220abc401080647b4020804302ad0426201840123da0104021810902af00b4213872d023b116408bc403080247b40218041005a10b431691ff03de47ec30385550ae615d457992012256434c4a887ab06c620aa084c4031ff6010402190751a6e03b4067897f08b2100c869810912de04462e28714821304bc099896912e6152c19d410592f62614344898a812f1fc4285407d81ee220a020c07d0b9e173424785a900821144021840123e2100420191ed01f209d48fa809718da1eac8fb40978802100c8f680f909aa29ac52f89e1012e26dc0bc81572251025e2018401023a0444501899d066e04bc2988105104a143203ec04108a2010c201840123da14f40bd840108062a52020c4510082010c115807d0ebe1234244840303de12ac04b81090be6061429a811721ae435486290db087a1bb43d589cd21720c1450941858c5a1b1c4fb8ac6822f17cc08b82a9002205ee27584d4822f1d7c29a822b0be6480c8e492070f560c1c5098117064904262288041091212ac0218108812f010424484510956010c319809702f60554227859d09aa134c008860f085505ee2288041008613ac15b410b8f56042c52f87071425045e3188033047e0ada04bc0410086025a084c1550b3a0ada04bc02d091a1224228846d0a7a10fc215860f0882134c007854b0211010624480430082057404b843f0a79025e24480430082057404b8d33080607bc2469075085e00cc31884ab08e600240028ca51a6e1d6c2368ffb01da033c05b8987181a20144c287b50c6e012204bc40303de12240218041091a41d4019807d0ebe11442558559055234dc23585a3012e3fea020c489008214f204bc0ed019e06144c486e70ec6262a020c07d091a122420181ef08e6010c2f99075233e11b47fd80411a66045c7b6843f141647fc20191fb0f5634cc3af86e7181a025c51889f30c7229c208bc009019e08843cd404188063fec83a919f001215641548d37001a033c3cd8219043a01048b4410b94ea295c3848a0c80fb1234244840303de1144255847300860b8408b822b00fa41fc8e890dd02f646a431880330dda1d6c65d920909aa134c07e86c70d8244d40db810a82f7002424e8303226a0ccc94d80fd195101f603e85470a92152c115830f082e18b43658103064a06cc244848d124e06dc4748011001e100c0f78b33192e05b43c4879108be0d5c07783ef054601a41cc82a50e52435208bc2e10806480408b85f308a205ec20581bb04ad05ee2398009091a100c83a860703de47ec0bd87a90d22246c3f180b9033a11440a8837f12b605fa0bdc45102f6))) (q (ReplayFast.packedGroup 6 0x1152002c0051972041420181ef012e00148fd8ebd1d8241d4900845508ae11cc24184890aaa1b9c066919f04f6010c17e820701da471c05c91ff063a0c5c1d990d3070611c400480b706aa1d9412b83a9074e09bc51c89b501de3fec0438988816f100c83a80050fa244ac1ba836d13b20e9c077816f1ff500262aa8403012e3b0475e80050012181c51d869113e62784501891b122e067c0d581ad066a1f8c4a7912b016e1dd42b6829b0946163c0aa8529064102e600280090f56028c0e98a3b13e6246c48e891706be0d643f18823126e253c05b80b924821c443868a110536128c19a85b70a5e163c19040ed84f60a04189813b18d60462021c097080603348cf863120ea041490081ef000a115424486e7023a47ec10b8043085603b48e3835d044e040c8ff86c302b6042a076c097080603348cf863120ea041490081ef000a115424486e7023a010c21584570aaa11cc8fd90d301da074c3e891ff22561cd42b6869c81db010c140800508ae115404b840306aa0d8c12b912b000e15b4155869d0f561cd48ff40cd812e100c09791c7019a0d54071c92b2535033604b8403025e471c0fe81ef020a47ec12b82a105220f0c06684032402038c8ff40cd880607bc0fe825705420a441e1812f012e41d40829201000a115424486e7023a120c23984570c5a03b42b68155019a0a7c39a412f812e100c83a81052402434c00284570aaa1154239840303de025c8fd812f061647fc316931313be1b24001912b06820d543e8411d800a115420181ef012e47ec019841f0842434c8cf811d238e04bc17e830b23fe1b2439d412f800a115423980970012100c922833310b6067c59c912b0146277c8ff411d812e100c019919f005a34dc869800508aa11cc00482050a4e065c58b88570fc6096493b80b71136033c8b4826b1ff504160028455012e100c0028b05225641d4244848308e6002422b8555036e434c3e8819f0bfa0d544e2880b170e03bc3e08ffb12de021c0b240ed880641d48cf912b21a612748e340c58d02073c33f4097800a047465c8b6d000a115c0768097023a00142b784550372031427485d104ad03b60028455023a122404b800508ae0314266867f025a3032062c005023a1f3c0db840303de1b9c150848308e6025c0dc81a713f609540b985490a9604540ae8291078603b406289c103e207fa076d1a920fe474489a849d21b903160629133021644ba062c363232241942fc90c4812f001422a8005020a159c08e87cf0ade32e45b6840303de100424185950a52143c0c28535018a2a7c076843f087a1a742a7872b166604bc4e289e1139e272c4ed896f0f8e16d404b412f800a070409987c70b7a071c0978a35148a294c250829c825f16f43e38005080610040978993132a266c4b480978e06025c1b041c7a1ae43743d590da82670014201840114be293451d8a75133a262c2db87cb025e1fcc1b040ed800a2db408e87cf020a120c2ca850f028a0d5412b82a10ade2a7c20181ef0ace061429a8cb902ba0a441d683e107c60f0c0768a5f13c2284c09990d721ba431486d80e3217103b62878aeb0f8e143c29480050c1e1b0421584cb005a18140768209138a273c4b789c3139608a42da81c7137908263e38005038216f41048263147228cc51b86d50b161c0c13442638b7a07043e38263053a292c524858f0eca0eba14ec4030b124e12104c005146a289c5228a5b14ae098c2c486d50e5d03b63e38529000a10042a8865f0c6603b40e085bd041228d45138a4504c610ca104c5bd0f8e0014152820914720a744c9420984c60822152ca4b132a0a763b2812f21b9098e24f84a312ed08262c481c1080610043ae84330fe22644097850c81db1f1c0028401138a273c4b789c3139616d40e384a3086503160028b6d020a15bc201811d03de159c24185950a1e061429a81450f9e32e42aa80c502ba03b40ffca21077a0e040b6c3ed052103b6287815d028a07fc12980ed0f5646a483f913502da43720ffd1cf20fa44cc86d816d234d031629a850f0826105421e869d0a9e031459986110d8206dc0ff89e1139e27044ed809f0e0608a490841ff800a08240ff8a20841300140f881ff813e19e20f8ca19143e263c381812f21b506ee36388690ade13620d9c3c10c9104de2428136823b06ec0028457023a174437b800508ae06ec08e85d108aa06cc34081cf8c2630320d9c255023b00143e78401225204748fb84570ace115412b8b87022a31cc1388ff9033606ca0ddc0430e8506ce0b78363238906a61b182ba8183121c06040a78cfa19e41d480a6834f143c0dc40c5800603120c5c6cf01fe043a0bdc5470a8205120b6c009185d04760028b6c822f115422b84850b290416002845681c70c142fb40418062109a002c0e3080204140208043000a24848fb8b99022e1b3c07f822b0aaa15bc08e834106aa0bf4200860705160a0c06b91f1233a0c5492291f510b61eac98d8778823b10048fb814303520a2c06b91f10dce0d340ff810b23e9045e20091f7225247141b1811d0506045c8ce411d88024a6c52a41178606434208ac6cf01fe0d02071c041000a10040828b992252038c839810908b21c6408a818b12dd045602080e3020a10048398f6b019e2aec7fc4109896e1bfa082c0e30082010c0028921080607bc22c856f0dce) (q (ReplayFast.packedGroup 6 0x1b341bd882904b209a442f824881b300bc03a801b0426217c19582c901b208448e440d980ea006c109885f0016139416480d912b2184c64290da85931b341bd882904b2092692282fd05920b4412442a381ee0502125c5011102218206fc26910fe0b5c06f87268423256486a41ff8a02067c43a419b9082082c8ff40f38416471a06cc8430a024312042c30b02e100be1f6802e80a72b34311862d0c1e047c65c809101e630e41e681a301b22f22017c02f010a32e4246805307a605440cd853c834719dc3c08256833700c42fd808a829b0f4c034408580fa014c07280851f464194812812580ea0ce2042c07707723cf419c8f5a80a700bc1e9815100a632e429e806b863e123401685fb087e02142138c590a8a066c10881251179014e01783d300a601a629e81a280a700bc0fe807d005a17ec21f80ef00a601a400a81ff1f460db483b406980d201ac0a682a3049507fe03b820d23920ce486a4053887e00b42ac8545199500ee00d8ffc805f00bc00d83ed1ff100be01d83ed00a600bc03a83da80a70fb41ee805305f207fc9b683ba87db35d42368abb170e09cc3c080c487cb156c0f1403b85f200ec4738bb526b900ee17c883f00750f5e001888280770be4029803b1ff201d41ddc21307750be61eb82f907c7006c7fc43e186060cd217cc3d705f20f7603a8ff885f30f6c17c861f23e10be61eb8ff900ea0f6c31086830c1e014c17c91c50672434217cd1f505f2115c868855506cd0f6e19591ee877747140e191f4866f01dc1dc42ad80ee0f3a029c05304160ab403e86230c5a0f5c1e2833719720f6c1ee83ba87b747741069068866f0cdc0a883bb07b60f74246803107a6119404543dd841a0db47d343db9ff601d419c8a9915e50f4e24481c48777404491683af80ea0f3a19bd1dd07763fba17cc37b105219dc1d742ad84160ab403e91d282b701dc0ad42ad8416014c15687dd07ae401c00d8075066e437a156c20b00a60f6c80382f907a6183c30584550f4215ec12d8059055a1ae468043db80a60f5e3058bb285f311b4803801b00ea0f4c90b821f05f2437a1e9c0750036188490d83cf84d2070a1e0cc6d0a2a143c29e420f8a1e2282105c0f90611014e02988e704160f043089347041e474c5da9007003601d419c90de841f4d1c9b68acd041e2ecc1e790751ff647fc00d830506610f3e8348fef23c2006c198830b1215083e566934726da239c5d983d3079e421c7d382d700ea083c5798f2c879f01dc1dc83cf10be2e7c5798f8a87a741a403b8af307723d7a1e0c61300a7082c8f68acd00a618449a386bf07824214834908712a6409a1e0d36d268e184435f83c107ee217c5da8077079f09a41e2c01b1ff50f0691691dd24560c145cf9285116d014e566805320e90eee00d836d80ea0caa029c07706da014c1dd83f710be0b847b643bb80ee3e141dcc01906bb08741ae820086db01dc00183b907ee217c1b682e115e63c521dcc0772022006c44191dd067243a21b9c417000631b428a85771b021ec41b982930ce2120c4ff43b786160c82106c0770655082e20b80030611025610f84310416025410643b5a25218a489743b18762446431891388767444c3179132876318ac3149114861f035c026813e81bf037c18743af8c8a1e2c1d086d880a7000c02943ab860e08a21d4c4ff0ee50e9e1ca84c6874b25244a243a386ae0e7e359867a873b00540ac4397803605621cad2b105390e4e16b801905c21ab21c8c2d707050e2607f8388871f09a443f438986360a140a1836506e21d4409d4383853a0a7c93588550d4104be239842f025d0b0697b82c0847708ec62b438180323d1a1bac0231f8d0db600d804e86cb1b2439982ce86c34ac446d8b4886bf09fc40b87b902310d76134885e820f2fe413740d38606034a002c005020d0bfe00282fe807b001401e4359800a227a1a5c0050de10cfe0028b62864700141914249800a0922027c005009d0cee0028364867300145934337800a229a19ac00516450cce0028ad486630014589432f800a1872196c00511f50cae0028a6e864300142f44317800a22aa18ac0050b4d0c3e002859e860300141c742f9800a2b22038c00500e10ae600282b885c3001419c42bf800a0ff2155c00507c90aa600283ce854b00141e2429f800a0ee214ec00507690a6e00283b0852f00141d2428d800a0e8a137c005072909a60028390801700140054055800a0152131c00510e508a60028ae082b300140ac421790122eaa0ffc6cd0c2207fc0a9420f800a1a7a104c0050772215410e801903f602540f04207800a22d2102c6c30831080e00283d283ff000c1bd820f059900fe182803e82a7054c001934683f708740de41f183f6020a0f7c6c9052d074e002884b05fa01c430e8473101d073e27f843118e222a20e3c937025d07060138582837b001443540d397822b3a023c01905ae0c1c28488e501a61ba443d80470a7506de367892c835b00141ed41ab81f2024a0b7c6150d8218420aec2f1003e06f20adc00510b104ce363828c825f22bc352873d10f9047600284ff0e2d043627481ba82171d3c2218656820b26bc10140ed843a3cfa066c0050bbd02e62308202816f1b1c26c810d04e9025e2188d131619021e002871b0769010e3988aad0e75001604b80050802100c8f64009895e) (ReplayFast.packedGroup 6 0x540dc81cb08e6120c2448055021e453436085790f9e48f40be80df013601cc80e420f841e02a20dcc631001e003416d81cb04f603242418489021e183436081b9026615e43e7819109720ba60bf8c25255906e600a914b01be01cc5da8fca821f043c28781b9167e055216dc3070c62003400a807711320afa028c663002a0eac0e9829f06aa0864028428f801e0c22122c245051e472a04cc07704d2217c18583b71262026427b821d23ca15647b1428f848a0fec147833720e2411482a9023007b00f4837862d0d8e0b6c0e4403d8cc600f41744337848a0fec147833722ca453c85380f90392127c8b14337848a0fec14791d12322431424f8336883f10ec2ca4337897e473c4a883371b0215e488f433780ee0ee43a08f5a85270a4c888424587f60a3c19b916d048a45ca200c07706c6114a122d15101f242a4293830310b64a6c59c81c906c645c4881824501450cde1fd828f066e03e483c8401241d0cb603b8363065910068d18401225e15e4130873900263604016920d1ee2087408086110d82482a200d0d7080a100400c8216866f03e419b438190760a7a19bc3fb051e0cdc83f8663002600b41c0826f053e491c0e485ab08063cd21c0c663204207248308307075606b41b182d7206a12a482f40ed8cc60cfc066830501d9072631685190d8e36044fd84d70ade11542128a5903910cde20f843507f60e04009802d094e42e484e83371e79129e33184012226081c7a3440180ee0d8c1968453067610048d343818702004c01684968703004c016847b0fb20e0221ac3fb051e129a20fc5790026116468e841f091213542758434894f46a486e852710ba49ac29c9213094e44d4254c57900c9129e181815b0e82124a252c8950cb1128e1b1833b124a15540329236894311cc02a449f86160cfa24ec303067d114e1c789248527198c18a829e851f03e436585770f6231b46c08515051e0a4c1e0848308a512668a8801b1fb9125e42490a8892745cc00c8f7689233d5c00b8fdc8917457400c8f5a890f22e48a844818c96411a23fcf290032411a0d1c305034511f6019915088f700cc01688b888e3006c80140218042160a174c30b065e07ec04c84f71e4e1564835413f84f60464174836b027d010e0a286cf03a21d0c27586df0ca6010a235c3070641113e019818b12c213dc17e8320830b02440c241df80e6077a1c4c625071108de1b582368737113c1cd434f869e147a1afc00306bd0dce0488372821718840854461850204ea22fc0f7145111762f5875a88b716fc301420f8d82083a0f7c62f03dd073607f81cc88a303d465540458c320112227c0030e91113607b88de83a31b240e8444783ae00ba222c0f90b35110e16b86ac8883037c8d2443d86b2472a11dd02f057240aa11cc26906b1064e311823a826703f409986ed0066188c30686c10472241411d80fd0026064c28a85710fde173c2ee84d48873414c19090b4832703f40aa8569032508e633088f70472212a21bcf41072643f20c9c19302f910d60aa80fd0ad213542d0817c87ff067c1ff443381f20502214c0f7239d0e9627f83a4884f03dc8e2442188e6255a20dc0df1ee5106600d8fb487cb0b5c1f2441789fe140486d419d833a3132209c30308250e8655088ca86ff1e8435f837f07421e2c36c86bf0f42191220ac30b082714040d8440d843204020c1c73f0305102e28485e6880f24b47984403a5d62e7a200c5551b010ffe284830b17a10ff61aa83dd8aaa0cea164c19f12310aae2fe90d284972bcc7ad42179ee22bcc8f841ff88ee085a017c20b005d077e00b80cf08620884020ccb1055500be017804122d100be1e6820b005e44ac020c3ed008107668948091225d014e8908091224501061e6804100a6440a0d1c1ad03b206f2029c3cd00823f0c029804100fa068c88f912d049642720d1d11f183e0f72029c04103fe0b2489481ff023e15cc2aa8cb90062123400d81a307fa087c0ef88532572131c27b842709660db402943fd808244b20d1c1ff04b2047c65c8acd13da068c5e443f9860a1c82164c19b225107fe1e680411f860f340ff82c90082006c1fc8073206d0fe660f832b0672427c1eec841226507fe0ff83cd8afa2c141bf8b150cee1c2c1e5878c85930f341fc88c50afa0b247fc907307ba43421fcc3cd008240dc7e1909d07bb006c1edc30306610f360ff857d118a0f34164c48901ea0b221e6c37d23890b261bf871502fd07fe020807d223d058e039800a80830fb4020406b860a0cd2020c041059200bc0b190a8808300bc25f81ff00d605448b3804101c901ae0ff82c9005e459c1dd83cc8083047c2b983bb091a32e41b6804100d614821e6c02f22e200bc1d78fd0877718b4566436d887e07220ffc36d059200bc85481ff208d055e27b815686f71b1431682da86db0fb4164802f05f2411c8b3836d01ca00b4854819f093a16142398503039618b48b8436d805e0ce4854431fa092024482742f980ea01dc7ce42c9805e01f48ae4249928a084695c92f709fe16c20cdc623159902e61858509017103ce7c481891f15036635a8494805f0fb401740cb89ba1304065402f81b200bc1058ffa805f00bc06c80f31f6a058e181850112ba058c42140f380fa3faa06cc0d9041601d400d832b23f201d400d821101e60f3c0cd42118036))))) (q (q (q (ReplayFast.packedGroup 6 0x27c1aa855505724172063c09f20c5010e579847e805b04cc017802d007a024407f814522e218b428c8d81018e010a0a2c133005a42a401791730122127c8b64133805a454401e802d0b5a04cc04880ff0d9e18c4019818b04a20b6c27b82fd028a056c19786310066175c859844f2219056e318910b089e42c20a2c439221d04ce07f801508fa004a016c03d0d9e04b401640c7818e188c07f85191b0205142b381850dca296420f410f890610ec60240ed85a20b2c19383f3052102a62bc81a0805b026401e80ff015200b40e490db01fe1b3c08a863d039206841aa83dd226500b604880ff002a0064009802d1eea18b428c8d81008715bc02140a981520264048803d022a06841aa855521ae0ae486e40b186aa155415c40a98132024401e80ff0d9e02a408a863d03420d542aa833b226a0ae489740a98122101400a80190152004c10b849f08f502a65798492813f00cc367863101fe094418984610229026601e80ff18da0dcc20e83c113fd00f6048803c80a30e3c93e403d848a003400787c500a20264822902320da0c24838906f007a0c9482a409981320144862409d8cc6033204cc051048a1f1400a8405013a45848f3809f0132014c13087cf0af2003c00680a90395027e007800d080a465c04f809b00a50276122800f00a21f1404e80b1093e473a058c30923a10276007800d013a464404fc26101d9027600783090f8a005404e82930c620034190809b224902768cd9127013718c400680150942072a028c05120f2014412287c5001e003400a809b231642c4184918d080202c4885409b80a2091400a809b013a027c311826121da0834850409f801e1f14006801521ee0ab40e590a10906122419b409d80a2026c04e8631217d0276122805101360034007809d217e027c076c5790f9e0f9c054cd1d09120a3a04fc015214201dc1b182a524d61c9c04f90f4813b003c18490f881370144122809b001e0054181800d013a0cb405480b18af21f3c5cc8d1d091205f42d281550a1e1354130823e815300540cb804f06e90276184920e81370144122809d001e0c243e2800d002a48ec8de8631015245142bc87cf05b61b041f392370912110c0be8269013601cc80d40a980ee0d8c152926b0e4e128a04ec24500a20054202809d080202a413083b08153003c0068015015244642bc87cf0e72072c30884890d8205f48dd809b01be01cc7f140a9801e003400a83e70906122419b83e70912120c08786c122862ed45ca80de813b0914007830900a2003400a91bf0c620c241f384730906122402a8337228d01461228051013a407c007830920a6127482186310f8a4144007830920a6198c00683ab06aa0d8c81981cb0af203240bf409d80a2091404e80b10f8a40bc18280a90cc607ec00f8f20816302c43e2902e816302a48108663053649dc00680150c62074c10c81e105ae40b4360839b0c2102a60078309206102760288245001e0c2404e8303066a198c0078015162e09645798acf043a3cda04ec051048a1f140078309013a418484b86630c621f1400680150722424c04fc0650e860fa40d3409d860e0274331832f035a08a427b82d706c6027c31882612069027e007800d085610b44518d2309121b040b988eb207d02760078309001a005483186310396120c244810f0c1a1b0484a889704b207ac12b85f30dda027c5d64051848a014404e80a90f8a42cc0078309060a0cfc85a40a981521f1485940a98152198c1378809214a00343188b7f039502a600783092169027600780150612027418183310606127458f8fd8813b003c3e2800d002a0c24076809d22b218c40e580c908e6120c2448055021e02c4886409d8cc60c1c200832f0756056427b835500e602a48808fcd04ae02743e740a98152079a076c30922b618c40e580c908e6120c2448055021e443c058c60d0d8204cc2bc87cf032232d41744051848a014401780b10f8a056c19f83050cc60a34007800d002a03b447e804f1f75056e3e290ff001e003400a82ad214615e41308b9903720fd2058c051048a00bc293885d24d614e4181885f1022305449b80150662056c3e2849d0162453480e923d0af2083a058c1fd253a490458b82d504b22b3c150821b05220eb41b48891035e1f1c3e5870c80a3091402880b10f8a43041c1807108e62e6422c909b0aaa0d8c15c4383801e0c2486140b1848a003c02887c5001a18c40588663064a072c2418489021e1b043348631001a00541c143258c620c8605481ca81630914318800f0612014400681cb0192120c244810f0c1a1b041db800f0612003431881cb0906122408786c1214601dc00f8436815311cc0384051848a1f14007800d00a20c9418480b12386198c1ce807300ee3f9c88d80a90af209840dcc50f19761352058c015060e06e43d58663045205641aa8257054201c414880b107920f2c5f741b9860e003c18480150372098488e80770642037c27b8743238106e60078309001a072c2398483091206e488e83378af21f3c147c17d0b4a08fc0aa850f09a906e600a805480a30914007800d0c620a3c0dc866300a2072c06484830912043c30686c1066e0ede2bc87cf032204cc0bf8c2516664ab219bc00f001a18c40e584830912043c360801508e601543e2839122910b6e39c8102837318c43e2800f001a) (q (ReplayFast.packedGroup 6 0x204033811d010202bc0d085790aaa04541aa82450106093411f4245848a443a08ec405015e0acc04180290102019c04080af022a0d540d085550af2020c128823f00ea09847eb811d0261098608a83550342155415c9172823b06842b78567037204741874251810202bc8b881a10aaa04541aa82b9216a456c15f9247119508fe84c910d2202443c284830b129a0b146bb40838506020405780ff034204542bc855506aa016c11f862f07120c6c34b822701060ac41b2423f847e0914126c2b920a20cec8594245a0a60cec85a423fa21a0ae4887423b8582070a114c555016d02be057916c841b101432841eb8a122b02058c467120502be040820d0162020407c915d22e6198c114904703d608d405b91030aaa0d8c05741eb88ee07aa114c01524a62cd485483e1090d02c604080b1041b457428391030aee0c240178459000642a48a88473041a45c414182c9208d02c604080b1046a08ec8b990472206198c114423b810202c411a828322ba45cc8a891030cc60d8c19990a8846b03f42bc80b6816302048ae917322e207ac854847301622e641b19102845315944a242218a3a13920e4c0150fa6122a0e2c2f90e0a3ef20b9c27308da23c456c4081a2da07140e4916922ba42a407d91030102411c23b8871098502060b99173005e02020b9c28302e507260e2915d22d2220c8b990a90a0205cc1418797208d05ce280866322ba45440e4917113be05cc88141c98616084449c81c884370de410a408f8a12023a10bc76306c1083e1838170838b0714854820f22d2411c23b8501081e22c4975852722a218bc456926b103e4b8c2aa840508b2347424a85c70b9a1e5c8b986c5079a1cec88182fd02c1083e85491690a02210c14192eb0a4e454200bc073002d071685481c5005e0f341078501108620648b89151220605241418aaa841f460c8aa91070506412c23b82c8838b42a48b481c522e245cc5608211127108360178cb322a102c628480b083f70d8c07541eba15245748b987af22e1078623c887f124a0c1c28483551942031a0e9c477070d07168b484ff22e1005e00b80cf15a20afa060c0c10389073e23b80730119072627f8d76805300a48b3411d8d9e04720dec221039d00a60149150823b186427482e70ea61bea014c029023a4572098c113170d0476098811d035e06f48b4861910da360c361863d03a6157407b844d05e22b8c1b5805f068a048400a81c883a71b0c31e9102821b01d408641c99fa245c403a83a8837b04740d781c90c1a000c1a0836b00be45ac0e881bc8393341c8b581bda2d245bc0ddd17109fe084449c8bb9061642a20d7c0a9022a0dac0d085670ade068c02f81a78d9e03fc16184eb05ca1eca0d1c53d022d047608e914f22ae198c8ad8b7911050476017916d0097198c8b94029a2ce00a4025807b2151044e55d846d1aea09cc062c5d1018904362ae83a880f70a3495c8501022601ea025c04b22b904262ea80b7021a1652025c04b22fe0424145904c821302a4884828d102a04540d083550aaa03ac857404b8096454204ec595012f13ac0dd404b8096025c8b4809d220606842aa811506aa02be146881501d642a204ec2a3208d025e025824d22d2025c1459046812f02ac66284491e9e10c41108bbf012e088421880ab08e602bc22a8109151d012e05489df23060a7c97588cb215900a60149151023a012c8bb802f230e442404e90ae8097457408e91510052012c8bc802f231a442c858809d8a0214da025d16722a20474014804b054604c488190470aba11dc04e4131805e45ca025c28d25ee04c42398abb22063d3c0258fd0826307942188f4e823b4544014915d22d604c48bc89df231618f4361918911ea0472098c131053e4bac4ef917b119642aa098c13113be0a8c7a781a722e104c667e82a105220f244268555013a11dc823409d987642a2014c02922d202a48ae4029a2ce00a48b4404b80ea005c0984029a2a24574014804b22da02740d79108813b027407f8c34813b00bc04e905303463d5204ec09d037a407c0d18f38813b3d0c110809c837b03fc009801511b23c94098889305f1012e025916a8373030429e845480970a8c01480ff002600547a7804b026100a601481b8835f413423b81af215d06e68b691032152411c23b81af822a06841aa85550fa1069e095826e834711dc04b4029a2d600a47a78221019904c611087da80970884218800104de06f492787bb1152012c09890a8832f182c37e419381be46d20c2c50309d9056e0c2815a83170e4483d41858ab230dc39180b482db00b40b6915482ff087c04e4173872a33420b6c2852301056e0168c46828b068c028413f863a08d442540c796ee0a9201ec299007900b60168031091a2e640634133a352198c8d140ed8eae1a92063c455023e2aec232856f0b2a022c2878ba8816b184c0c940b18f561bca04fc257077a05b42824099816a4d02028c36300a1010e0398158805b0704016403d863204fa016c043007a03fc01681c920f9010e01e802d080a010c18f809f005e414c08a80b10341010e380803d01fe00b402180910d9e027c04c811503420d541b8855504760ae4063812d2115026601680990122027c01e86cf01fe010c08a83712062031c0969090818f07f438080ed0aad027e01e802d0132031c04881150342) (ReplayFast.packedGroup 6 0x1c40e940a18cca3db2038c20b00e218cc637888b26da105c8fe407198f648143328f7280d300ac07a8c3480bb01a48b3806922ba01a402e8071016245ca038c05d014201a403880af016300cc318802d15e6072c07a84732152411c8818b7122d102be034805d22e501c6142818b00d201740ca80330c62072c140827b14e6031c038831f17d60fd422e80b1049901c63188033039611cc13d80af1faa2fac1fa845d016201c47eb40c784f618c401981cb01ca03d40168f511e4a3c340398beb07ea066422e835501623ce47a98307018d066613d86310066072c5f583f508ba02c479c84531ea506560c58069006618c40e58473032a411c3188033039611cc01680af1fa63ef42ae83630fa23eca0cac02d1ea23c947a1855d06c61f4479c418b80d201748298fd9015e3d5204cc57900c501a6034809920e505f636084ef08890286011827b04e62e1c1ef81950141018e360806282b70c1c147413f82f2218c0be410f87e60bea04cc0690ca20262059c35923e10266034805d23ee0a141f18ff900e608e48f84069813201a48324099821e02640ad80330c62072c3028ce8813302cc087815b00d202440198631039611cc09f8099002e3fca04cc13f0c6200cc0e584730642026400b8ff6827f024401986311ec60c8404c8f66821f02cc03480b5012232d40198631021e472c0e58321050209ec2418489239e282c09f815504e214f43d2867e821f024401986311fd63d6c8e580730396033c331847316b20a5a059c05d23a201a602e80b3012241e40348019021e41fa0a4c63100660c82087c6310066198c1c8907b0642348483e406980d2056c7944069a0fe198c01986311e520c8483e81491a42006c034404184460102059c0b302b602cc02e810f012200cc3188f7103961814239801719d23ffa087c18b039218c401981cb08e61814038809919d2400a04cc6310066072c244827b0502043c55e825d013205540cc8118839318c401981cb0c0a33a4802418b8c6200cc0e58473003601cc00b8f7706423dd40c4841a808301cc02040b3812200b402e80b3039247ec3188033039611cc01692010316198c03c828d047e1f8c155912a8393024402e81d9039205261188663016a052411f820306c63f0a118c0b52009076602e8079003608c4048920f047e076450d90d68463006c03c86310066072c239823f0462198c0398396846344d402a90dc831702d47fd40af8c6200cc05740b38c6200cc0e58473012202cc00b818b039302d47ff418b8c6200cc0e584730166005c00c80b5006618c480281490cc60e420a4c0330c6202f4802900118160c8480140b38122062c0598073029202d478c4149829218c401983210cc60e4405a8f1b1a423c720c5c0b501c902ce04880b31ee1052678f80b590da186409840b382b2198c7bb40af815e072a04dc62f18f50106067804081133dc41c9920a80d300cc318818a80bb02cc8e2805d01664194318800326d600440e5847309060b147ad801707da3faa02ec0b3238a02cc832803300260f3402e80b50c6200cc0e5847300d23d1400b83ed1f8101a604d90c480bb017457982db1e99017664181c9079a0174579808880bb09ec1e98c5900ba01a2044d1c9223e18c401981cb08e602441f6807702923d6c00b82e102b23fcc0448ff682933fd400b8f64816702cc154916700060044016863122d2411c659917101ea42a4881819f029220740e5933704610aa6059820b05aa41cc174801b05510ba60018cb305aa0f348fa91ed22520ba486842f980323daa174c50308d50b5631880110396120c001936b05aa0b1609880ef05890b56001863126d60b5423f907b02623e8c1e6903705cf01d406f42d58c6200440e58473000632cc9b580f505aa005c17383ed1f850b9e00c807700aa037c86c42d59eea3dcc79e8f470bfa29a447240b38166459c82382d505b700cc00980230c62072c23983cd002e3ef404d8fb285ab00cc0098af3079a3d0c04d8f38858b09ec14083d30c62316408c8cdd087e01a2160c62502dd02ce05982a900661fa47d18fb5079a004c04d8fc2855319447fc40b3803602cc0198af305520f3400982c1206e01d406f8c8320f50b063188033039611cc04d80171e8d0aa681286310066072c23980171e7902ce00d90d120e601cc1e682a9012644a499b8f6b033e033c05942b180364012156c01b1fd50a6e3158c7a8533006c00c8f12837300647b640c186ee13c427980c103710a4e00584e484a7094c8e7428f8a060cba130c01b1ffd0946252865a833b2f7c92241038d9a0f5c08140c78a06031c0ce8366849b18c4190905083bb026c00941918c1e18f20a3c37901f60d043078acc800f00cc31880fb050233f40e5827b000e0324163819103b902d605a855918de051c61b405d8a260dec18e805c848b00c4246811f08b6075211fcbeb07ce09ec1408c7307ea046421f8cd681630c742898734815f11cc00b4083a2da020405780ff110602c40418081015e0acc202823f005202c404080af0d9e068408a863d0aaa0d541228067010202bc08a83550342155415c9170848b414c85a910f08ee1f4211fc01501fe1f4c08ec65101c902c60418081015e03fc00a92530d9e068408a85670c7a0dac07280b10b2a069c06b4083810202bc07f8883080a02bc15980830052))) (q (ReplayFast.packedGroup 6 0x1c6978805c8087010c0389072815b0c6c317815280e30a140198043015a01c483c907f029241f2021c285008502b602e80f703dd010e02180ad00d2017405786c913be061c894800323ee47b4868846f067902be05691ed00ba01a405691f723e247d48688663053e18240ac83150aaa01cc894821b1ff1010e056806900ba47bc8f691f723e2198c4b69277053e02cc0578f6b0086327407d83152251010e0218ff8815f227412c8cfd0fca44a2056c069015e02b2051c88d00aa20248979135014644ca056c05d006618c400381cb08e602c402a80ac816300cc318912f226a0c8489940af83e20172056d0db006618c486e832121ad01c6081805c80d301f402ec05d000a011e1428082800b00140389064800b01c4023800500ba120464e8069000603e481b902520ea1404056907f0aba0d8c668814f11ae41f4411862f0e4e184435e907a815b120464e80f920ea40942808069206e0f1c83e818b04220c1c40c8823127223940b0871120f630ec14d83a50d1641e2038c05d008e01c410682ac813714046684071808e0014038802b070901c60388047000a0174106801b05620f140348fc306c6219c20c4071800a00ac023801500ba23846598285079a1014328801b1ffe400c7e1847705921062023c04700ba01c404d80690009026e09a903680e3011c142800500d201c402e8005223e026c62c8077239608e48e8409b84f60474317831d00561ac2038c285000a06ac02e84050ca20014015801f00d2024c4708071011b01dc0398fc280e3002c06f8071015e300c9054071857e4d8400581d302b2198c0638cb3082e44ac0388a98808f06ac002400d80ee04f2002c00508fe00142458005002a003402380fd01ca063c0be810f04e60f7a023c28500ba001400c800d037203947b8849708ee07b461d84c309ba1554456886f042a49ac5774005800a4194142800d008e001402e91cb0a0e08d48e891cf0f2e14248624047850a011a03fc50100fd011e002800d008e01748e3807b2189011e8e58663079a4742002c047011a026c00281808137026c0238c03000a017405681a920e902b600281668137011c006809b0d060dfa002c047000a0236254800c800b0664002408989fe250c0978906800b011c02e8005050a056404480ad011a06248ff920104de310c8fd81eb21a5023614692f70ffe02348fc40ad815a0624146807b0422436a056c28d00f64bdc3ff808d21a902267b6807b1e79001602e8047000a01cc1428405011219447ff4089880a198c32890048083010433186511e3101063288f1e800b0a1400281890082480433191fa8083002c27288430a0243dc3319214800b0a140058405000a194430c8c0b011211dc914901300823e1a002c00b0da6139405680051116302c91a8663246502b60568f950cc63e3a056cf7108ee198c058408d844610c402480ad03c9001615f924f08f2243c0024047801a01740ca808d20f63ca411a907d008e4092046c1a50a0e1014328808c834b15e407e8405046a1944908900100e6078486c4195801a06940ca41a9849241f20cac3cd20f62c04142907f032a41e20d2c199034a04c4046c08d16020a1406f8073032a3ffa046c08d2009069602e813123fa400486c81cf050a482a0ccc3cd00190656331829e811b01cc06f400d801a122c046409d813a02da06cc6130cfa0b6406c413d80e63f02046c00d223e02340069064823b473c11091c6811b0234006805d0aca082c8e882850879023602e800d238e10143288feb011a0a148e5408d839e4312020c431008100162188223120e0012038c20f23fd00162188643000a12f43cc400d801a047402e400d801a40dc09e800d00e201740468181850a41e2046c011061202340ac81678cc641fa09ec05d001a04d683a90250a02210c005808d80ea059a006c00d011a04f2006c08d00e201740ca80770022003406f819900ca05f42aa8181064604d20ccc077054a1f0440f8285061243d491c820f03f608a491b419580ba0234180828521ae21148fd40a185ae06a2046c07100220174050808d0612023400881950e8613dc3cb9134832b07f489882d70d063d1c84e9135008e198c3cb9133076606b427b86c704ea0bf42b786e70e75023623b81992256023484e40a1802201dc0e984f701be02843a183090472484a050c07708ee037c0ca807702b2198c30c830100ee302c0638c6f014106568fe808d21b101c602e8071023b101408e407180ba01c40ca9037033301cc20286511f8506561428199032a2e5c0ac4199850a44bc0cc8f4708ee037c3329135225a31bc898407180ba01c403a807702cf10143288fa280e301c402e828502ce08e483c4167850a147406f88b102ce06647b8920b0e860b0427b88a92405059e23c887f03520b4c06f828503fa06648fd836308f221fc15e82a50f82147446b8cbd0aba286c66884e509f2059c0b4858d034a0c4444788dd09cd066623c835880e30174038907f032b082c00580df20f6026c0c5d07509ca41f2038c05d00e20a1490780df0a3a074c27b818b0e86484a0c5c47701be02c444580c7a426480460584e5242902c63328f7680e3082c14280710c5e1894050851d015f47ec272920c8143147423b80898112481c27291f88113199405084e51ee901c6142807118f60222038c0df08ee) (q (ReplayFast.packedGroup 6 0xa0c002409fa322022e045809f0c5a02945668cb703ae12640ad8440813f467404f820b014a075c1e68499233e3f74889807501cf01fc85c409fa33a04cc04f919f00f642e204fc1d7014a126404f824f0701027e0458d2103ae029424c838105a21d0c277871f1251022e0eb80812322075c040808b013e00b48cf409f83ae02048d1808b03ae020404f91a703ae02048cf919d041646a414e893703d642e2060c0f9003e1d0c03280990066164a045c1d70102029404f80e7079a03040a689810116075c24c80930881022e2fd83d3079a00c4246828d257204f404540c1814a0f3409680c103ae12640c3412d825a46b412491bc825b075c24c84bf0c9a05cc09685d3051905ce8ce81d320ad056e7ee807320ad04b67ef807320b1039e0eb80812352468c8d3815b2171027e0eb8081025a027c8c9919917f60fb47ed83cd0036444403a80e7232a15dc85b838d08b1039e1f68fdb079a444403a801b00fe42da04fc1d70102027c052c46d15762b640b980e70c09027e0eb8081025a027c0eb84990266082c1e691ab23663f8488b80750c9a074c82d80df018246d204fc1d7010205f401183ed04e611b455d8279014a027a0bec12d03ae02040eb849902660f340be80c1030f3f7488982e7234905f68ce9113234e088482b412d83ae02048c8802d03ae020409691b30cc646e401683ed1fc20f3488b8075003605344c08192825b075c040812d02bf17bc0b9412d82be061c096814d03ae02048d091a7130205f48d2418783ae0204099415f83ae02040af813283034474331911882bf075c04083cd2226075c040860f159a057c306936b03ae1264220417d80da42e20b6c15f206a01cc7df415f80ea057a09fc093065504a60e0917281a3063c2bc813e808b113402281b50e86007c121404595c60bc407b804509de0194068812882cf3c5c4968f1882c3222c67c8f96817307048ae40618a1224c403080b910ba10bc23981c682bb09fc1d141579ff6307c801415596ba3f1a0a9c56f1931053e30d82e3184e0a9c22541499ffe24b47fe413d891a047c65c85550ae60db40ab84c6826b11642ba80ec8067052c07c85f3006504862ea809d81f20272013c02705da050c14a813d0c1a0b34165836b02420d1409a413d804e0bb40a1829505ee04f409a4105860604120a1ccd304d6205c306861703e62d0c1658343047a333209ac135024104f601382f3069e07e209dcc270d762f5c2fa8277190104d66188410812702340498fa2825f307c86d4123882e131a08ec7ab1211043e00d80750651042e027888482070de412b825911dd02ce03b80b281c300b412240c987d6069a028c07700a1031e01690d0816f00ec8b540b1856245ca057c02d02b902b636482368147020c8bc400583ae0012040c283000d012e08581548057411c0159169000e4544025808122cd012e017804b0122028c8b69173015a32dc02540ada2ba42a48b883030a060672051c44d05fa45cc19f916c809700bc02540418082341a025c131014602048b380ad009602448b640ad9fa20a3402780e510ca2bca051d1730102459c048916d0cc60cd418190a880d301c40344081800e4544017802b22d2001c8a888d30101022623c885f011211cc352871312260382044c2bf0d66189c4ab408181021014003802904be4572040c007080a00a40418007005601a42398071043202048ac9183098a14048594081810600ac003916901124bac100915080e3123c359861301c21b5c2a6869d0a7a326c0ed406988b203b42e186a4805700b40159166808307441af402b810600ac31386c7000e4cf46c185d922a220e411a8131016e3f442b7856703be068c7a782c3003e00ce2758122805700ac019915d008245c2023c3050a1206c2020c04122062e64239823b215101060e18811010a42a2019c2b3000e00b401481b7010500ae8a880078082011c019802b03fa01a48ba80070d0605b202ec1a107fa045202dd0ad005a42aa023c04100ba0c6c364862f006600ac14280470286016c28b81d111a20f441c481b31565011e364845f22e900ce015805d00661b2425f82850102117c8b34033897e00cc020c02b008d00ce01580070122459a003c0070056413c8288083209200ac02e81030292414a003c007003e01c2003c02b0106459c02e8007005645b4019802b00ba03dc3f481c501ca03dc08180ad0082028c88340ada166052485a40a38c6200cc0e584730145016e18d81430456016c113402b805601a602e811505020dac13d82250231010e42680c908b1010601981dc8057010c02e802b20ea0a1415980ad008201a2056c951037232741e24069a3fe01a405691ff24021e5c28490d280d301a4056c28523f501a61be912b00ee0acc23b888306a6242a015c04300560a14034409380ea40da034c05d00fa41fc83c866300f64092015c28500ba00ac0218041815a0c6c364862f050217641b2830d059e0d3409d402b850a017415980af00360064015804300d20102015cf75005602c2020c05d01ee006400d84050126010412440af850a010c02e807d00ba0a0420b8287018e17c40578cfc818f44d43cb912e815f0b1c150831317d60462038c02b00e10226458893b0111010e02e8043015e0f8c17c82b3084e3272059c50317c102c621487e9200502be0218033002a) (ReplayFast.packedGroup 6 0x70401c8091125a1acc3098baf1ed603947ad8f11183e01cc0448f748137070406b8f2880bb11b40788ad880ab04c478e40418382035c01c8091025641fc86e805500ba01cc04d90050082480202ac1c101ae04ac83f8039016235d455d847300a9026e07c807300ee4014068913480bb04ac8fb90dd00fe0ce490091d100ba02a489a4041825602448fb895f108a474497580411196485202ac09123ee155461d9201024215e490a83ff226900e606b802b010201540a68055013647ec06b803901b6015483c812521ae0cb402e91ca8137015406b907900aa035c0158081013605360528260813700e403b80db024a015406b802b06563dc403b855d0ee613dc15292b1013605342ac9202829b01dc109885f21c6487c19688cb23ae097c912409b8136435a092c0550256483a02ac663025643740928663029a00e406b812b20fe0544095819f00aa11cc345868708aa11642aa871903aa0cec2e18355184619bc12b41258cc6035c095907f005a036c331814d007204ac03b812511b20ce402e91da824b198c09590dc81b7020409581250cc646a201cc0d70056020401c82b3011600e406d866301ae00ac0b1826121ae0ce47ff807320f100e606d86631ee2060406d866301ae00ac040818320da448c0528ff3055a01cc01c90cb23ae01fc8ef82351732479c239830b0a122d820c1c08101b6198c06b802b225e02944ef8cfd04b2099c14883c3058e0b440c381832419061e13081e28307213c92388cb21ad060606d8663024b02048d140db81ae020409580db0302418c7ac80a5024a3fa4039818317f602a44ef80392372470c1498bfe8307020406b802b02fb0acc04540db8256035c06d817d00e641fa0bec12b200a058e04080a481b7053409580db228e43e419c91e90152277c91783a12475036e0a680d70256058c0be80db172e02a483883392061036e06b814d02c605f40958b450056036c01690a3015208d45cc80990af2343c86790ff21fa125416b8863101a149206dc12b067244d401680a9046a476c06d91ea82fb04ac844913f1f1a00e490e90eb0672036c8f189df2461058e04080d7029a029409581631eee44d4802803921ba073c09e416382562e5c79b8039210601fc818414d810204ac092c0a50161035e145817d02c6053406b808115e204940029156824b0204052916d1ffe44bc86b801b024905f60b180d72395058e0a68af10cc6035c040812b02c600148ad41638cc6035c09591d101020294095814d0cc604a40b180b10cc604ac0be81870336060c18287212411061e807913d075e489a0bec663025605f42198183183e0f3c03a90148307198c095921482fb04ac8a68c1f086644fa0b1c12b01620eec0b98163226905ce041917c82c704ac0b180752009058e0958339065643cc06f812b182105360a6866302563dda06bc0d7054605361458f70828f051c07040d78cc604ac1518f76809b035c02682cc825704ac0a4c1c1010104ae095812f838200ba095c1c100fa082c1f68499079a04ac015816d000a01b463d8441232104ae145800522a102de1cf8c2505b102565c48cfc810b123c2ba845880db021403680b7038245a414590750c3e02d47fd83c5021502160428627012a44cc03681c122e202dc30f828b20fa01dc195801b016a400a04ac62700da021431491f50c1e18f48e7895f025d021603686290c1e04ac09e80850c7a02542238c1f23a104f60e09167088e47da042c09509fe04ac0368447226a0a2c421907f1032021486e412b827a13fc09582b3016e01b404a821f1086174c9758463126205ca09ec6830c5201b405b813d012a187c1da828b20e601dc19580b507c504ae314806d016e04f404a861f029204ac8e241498516307c832911f044202d4156413d8c3e02d4307863d0c5201b405b81c1051600ac09590651fd60ab4085412b860a307c3908b1704e60f8a05bc06d038218a4313861f0c1e47e490391ef22d6111c90480b7225a18f460f91c8816f47e427f80b5051602dc3ef90768203211487840b386d6017a04ac1c1051600aa036c06d0c5218ac8ce406d812a01b4313861f0c56469c145905709ca02d45888fdd0932058a04ac62b233d01b63158095233e0254080862b234a02cc036808d83824542036c62b1fba189c8d3861f2342183c00d90b900da211414591910016415c31e808c8167189c31591a709fe187c8d0860f0c161e1c8a881831eae42e4036919100fa03dc31e82a32352444c82b846f0165040631580950c52467204ac6290c4e187c0e0814d012a459c8f791f523e6087c5fa90d0812b189c30f8629029a07043078095242245bc27f8447242604044678cd1226218f460f91cc820302540e0916f088e484c30f9205043e189c9088629029a491c0f4812b126205f204ac6270c3e18a40a681c10c1e1a0c04a920722d613fc2239209183e02d48e480b7029218f409e912c812b187c3138629029a07040dd86270c3e18a40a681010c4e111c90a860f21b6105c4a98429239e025431e8f752266050483e846f10cd040610f84470c3e189c314814d081606f408090dd02fb189c30f8629029a05ce55884ff0c1e3cf486281410c7a409484e93010fbe11cc55d8418829b07048f6916923f247fc8fe840b21a504f62ae8240825b0244002409f88ae32b422a4005813e)))) (q (q (ReplayFast.packedGroup 6 0xbc02c80910112198c0944089838245b202cc1c1005e00ac145805880df40940398fb48097012c099806f226a198c897406f80b201a402580a500de01d48078663201501be02580a5010601a403a871d200901b6477800a80d30d740054047a33a011c8cf4061809e3fe202ec53d00c101660b986630145015e836866320e1011e14991a68073040c00540218166095c138805e801704ac025800b13d2029406b805480170524023800b233e05240058f57004200e404881490016126406b919d20ae3f7403980e68097020413d828504da186c12b81f700960d5c11781f505ea04ea025c61b04da2f74640404780960a140058f570042035c010804b02a6068c2fd85f3008e00b4077801f01f2025c0a584eb006603040938b990af21e741a484d5031a01ba025c00b0382036a023c00b025604540e681af01b609b430d81f5045a053a01fc1a101de02fc2ca400d8ace0322005c03f038200e406b802b0256012c00680510016011c8e4810b20c9011e02a8091038200ac0238057012a04fa02bd1ef23f241dc039807f21a9011e02a804182a6068c2fd80ef017d002e0e080d70056002c0258885043e0034069804f2049002e09581c1007200fc028800d0096024406b8041001601a439c857901fa018c023400b80ae016403981c30016488c080922c80b342048478c1f2109015e0279081211e0844842404780820acc0e080390256011c0368c32808f070406b803900aa054c0d185fb01de016402082b3025600fc028800d0096024402b83af008e2fac2bc87cf01fa309433d801f029613ac09384d50dc21504037405980820acc09581c1007200fc028800d0096024406b805d0cde19b422a80590da21f3c034c057075e011e81d9137008e427a02ec041056604ac0e08039007e0144006804b01ae00ac12b8695181a0d5430884590da215e402b83af0a4a0b5c8a04057a11e0f6c87840418256070401c803f00a20034025809101ae00ac6c18041181a1154337866704ae33e41aa805d0e4e01a443f4041838200e46c1812b007e0144006804b01ae0154020805708aa115c3518c73014e022405ac0c504ad02260e080d70056222c16b80390d06096433983e503c61da43b788531ad62aa4027849a80af360c04881c10056015c12b82590cea33e402e82d703c6214c034c04f20ed0176910922b211a104c877405788d20704015835504aa015c02e8c8f10fe013c81440579b06015c99e405d8e4e222a028c05d0716014202ec051048e01a2028c61300be09c40ae8256801b012c0e080d70072015401f8041012204ac02e808902a6068c2fd80ef017e03440068fa5201a3fb48048051016a3f12006c1c101ae00e4048803f00aa012c02e808902a6068c06885fb01de02fc05e812b01b23e847f8861f0d6602d4076800d016d03660e080d70072024401f80550096010402e808902a6068c068812b01b2405c7d780b51f920cb47dd40d98382035c01c8091007e0154025805d0112054c0d180d102560364023823b1f5211cc07640d98382035c01c8091007e0154025804100ba02240a981a301a204ac7cd8fb700a202d47d840d18bf603bc05f80d11f46400c7f580471f6903462fd80ef017e0704015900d07f23fb205fc6cf039a03fc0bd82c300dd02d65f5813500be091c03840898382035c01c805500960174048802b02563fe47d18ffb2006055c1108feb1f8633f412c83d501363ff202ec055017a02446838cf900ba3ed2030c13708a901767fc8fa31fd6104c7fd404b8382035c01c8055007e0244015812b00360f8c05e8fb500963ff40308d0719f20172030c21f00363ed41f19003081624c4800885f018208441e2404b80363ed4359806108aa11643528b4108ca11a42e1804b0c01018604883e300361214038821900c2400c04e8d0700bb0f144af82ac80ab024405a8abb08da09cc24780d8807f070401c80d7007e0174072403f8382035c015803f110a18cc05a80d0807f02240e080d700720244015812b00aa3de47bd815300ce24b47c080ed0d9e1b040388f5d1efe086401f4055838200e406b805500bb175413f805c80ab02240e0803900aa02fc0d78f84817f02247b681c1036e00e202ac0550112070406b803902563d7c7938f611e1e054c03386130c3e1acc03980ed016f108415f40558112070406b8039005604ac02a8f2d1e5e184c0a98cf90c3e03b479a816f00e210347994055817e02240e080390d06035c015812b00ee01cc78a8f171e1602f40b38cf917d61b0402a80b71e360c1459640bf8112070406b80390d0600ac06f83cf111602fc30f80f302de05847cc40bf9f0a33e47c940898382035c01c80910056022405f80b501ca03747bd8f2f1ec23c5c60f80731f26037c6c18f9081bb070406b802b011202d4072888501a309a479480731e2102fe04481c1007212fc03680d701220104015812b016a081407280bf010a2fac5c78cfd06f2277c3ab84cb04b21db41ea8f931ef63cbc78b84ff01b902fe0e080d7011202d4072802b017e3cbc7848f230f2a221205fc1c101ae022405a802b017e3c2c0858f4a817f02240e080d7005601dc1958f6e8113070401c84bf00da0244020812b01122bfc7b581310382039412f8f111eea026c0868f468137097c1448beb06f204d42f8805f017e0d0c03840898136) (q (ReplayFast.packedGroup 6 0xfc02c92470b563cac1808f48801f054c0d1828b00aa003a043c02d0062419a004c08708ca0022043c00503fa027c599866f0d6e095c1b882908103400c7ff82b9200900867fd80211f6901fe17e804680eb00dc002407185a2096403f404b85a2012a036c0d1056d01061458040800f082c40982650a0a001c2ca81a0809b054c16e81168007000c026406380060422027c0030495012e00180ca8087000c0a04033800602da017c0030271005e0018340800b001400b8149233d005e00181490066005c04c8619005e010c0229110808705240e08033002e1864017849900863f6c03a802d0026464a021c0170292186401780448067000c016803302920c248d480170d82018c04c86190aaa15bc889817d06c6068c27480a6806707040a4802b0516012a012c0030612054c03880ec803b115c05a8454802f05248d281c122a204c424c801700be464200bc149038204c47ee8017093202a48898075002500160a48005233a008485c4017800a4672008c00315e5003e00f8032801b17cc0644007803a03a2002c003005a467c04880070aaa116408f847320ae003400291510dde3d5c00b815f1fb900360018555110646a42ae80432225001e0018091005a467c0038af3001a46a40079151090e00f4002814720ae1f94069400f96b6329c01291a506aa021c8c8400d8006220c00289e922a1001e0018007159a00343778010801b001c566815b09320032003c0030122183c31691a7000e4544002888301b246a2003c0031fba001c8898075005a467c31691a70dde12441b390b8800f02440c891910116454494680910c5a183c29591a901ae469a001c00f0006013c003806d0b064542027c0070006025c8ce401182b6030a001c04f0022149c001404fa48e00fa008c0f7038245740089191007a025c8e28081006e3d6c0df8091091a057c8328feb055a013a04bc03d000621e404b4081815603dc8e44011815603dc008800f010208cc8e440ab815603dc0039190815707040058864812f03e44a88097004e000a04bc007233d01b607b812c805f2ebc55d869b0149001e1f7808080072a34003806d01ee431485c90d1038200bc86e836300060eec94e90da800703dc86280072172070401790dd06c642a403690d1012e4364001902500ee02fc86d862d0ff1001e06280ab000d0316036815100060044007902521a2123431881e7180a020453383f10a8208cc25d406d953203dc00190c5029242e40e0802f21ba021401e80890aba0d8c98d92b9010e048c036807b21b21af406240d98682024406bc3550572468a05ec5010aba02f2069c0232225034667b816b115e1b5c1a882ee819f084c01e40c389220032046c5010119029e0538088817701cc0094023831e03d401180bb042a05e422c83bf189102ee01185750e2a114412a8422804703d43f4818f0046030c22880bb16cd002e005810680d7002c03540cd80160b7a062c00b042d030600581fe817f002c0a240bd80160e9a043c00b010d02de00582088167002c1a540af80160cd2053c00b1691026e0058316812f002c101409580161022046c00b07b10226005829c810b002c14b407f8016098a03dc00b0eed01b60058778804b009407b82ed028501a6005824880bf0b5c02ec00b07010166005829e80af01cc006404b8106454a024c00b0199011e0058b2a800f0704003403f801609ba01ec00b051900de0058206806b002c08740318062019c07f8037006a1b3c0898340806b00c401b80350073184c367861101fe0d040d0803f0ba21ad4232825a806f00d40578030806b00dc01a9056806f00c43678889000d00d600581c100561b3c07f82091e6a082c79b80310d9e03fc1a081a106aa155415c8406806300c482b800705d600c482b803d000d00c600590770382041c015402780160f82010c00b00f5004e00589d4801b0564005c03900fa009c040800b006204ca005c027010200e4018800b006e0244145805501ca003400180fb01fe341c01a400d8072008400981a10152054c00681a2802702440058037004e0204145805501ca00c401c802103a2004c01ac16d0062011a009c09100720084013800b006e020414580350026074429182e5171e026c1bc8043058e021402e844902220d141a38553023605da013c03901ee002c01b8026807300e40a48031011900e601881d7010242e401c8031000a075c040828b00aa056a01cc00b03ae020400c80310072001415f80df01220a2c9b080490c32363c500919d20ae469c0b8807f2226259c04c919e809300c48d2403983ae02048c880318016016422380190062437433190d7051601540378068806300e40058059043a01b41aa810508c61ffc01884470032474433191cb051601548328feb05fe033c88f8049171e2fac042842f0caa017c02e8755115d00e600580590062111c00c81c1007201a4025828b00aa024a018c0310122002c02c821d088e07f40af846300da0d54044809520560b840828b5d00ae00e45cb4095811201b41aa8059001607f4048815f0062087400c8095020a01a402c807302aa00e47f940958112024486b408983fa02440af80310cc6022402c800b08c6111c17080732009022602c844720fd01b60368058806301640058037006217bc246811f055e252c0ba806d84ae096403640598382) (ReplayFast.packedGroup 5 0x1b240014045800a07f416383c30c9e33f2017c005005e0222020c011002d00760e0801c807301d4041402f8a02023418184dd005d00ce35e81970e75005e00391ed000a04f40e09167010a00f441992b900ea3dac021907321a2009c8e28033004644a42ae84c701d6140c1aa91f50d92005a019c1c122ce0f8c030402d805a00cc03480431ed500ce00380431ed900c60218f5a805b010c7ba402580ea3d6a007d02f00863cfa003c1c1000e003c00ec02b0516020a007c01d000a003c033802504320122007c00f005a001402c8c01239100b60d7801d805a045400281fd014a01140188033013a02b42328267003900c6002812f005a07f4052807500b2300401c8f77000a04bc0e080b1000e0a8c05d803080730114002812f203200e478f4033800a001c097802d0d9e18f40d08555022a0d540fe80a5008a01d402c8081180200cc15c8f75240e00e61518038806700d4897402d800a003c0978007005a00cc00280751ece3d8c79d808f1ed100ce016800f000a04bc0038043007e00cc621907120da408c08e906e8067003c8e5803f101200b4002800f025e001c12980cc805b0014007812f23a2472c033817f2391003e019874309ee003c002812f000e0164013802d0806437481290db0f2e018c86b4033805200b60078005000e00f4013806f083211e2014c005025e0164013882321ba436401180a12139003e03a8043000a009c79e400d80160012003c029001e1b3c31e802d000e0a2c018805900ea003402083e30065003608a837106d61b3c31e827f009a003408c4033862a3d22003c005022a0dac1aa81a10aaa1b3c31e812f006600c402980ad013a17ec003800b00a9001e01682f9000e0f8a02ac031022a0d540d085550d9e18f401680550676019c89b4055805a019c8704053800a00b401f8059248e208402a8053227603ac8724055805a44e407590e280a70ae446590e6806704541aa81a10aaa001409786cf005a010c02980331efa3e0c15c8f8080a7045413e80ac8053003c08a835503421554002812f056607040fe802d005600a48be828b01460ae4033917a801f00140fe802d001e029402983e300aa475c7f6805b00ea3d7202dc005005a04bc8ed8043010e431c039849f23b2019c19591d480ab001401380c680a70704016915f000a070425f802700b5003e00782350af200140e0828b005600b4032803f248e16ac0a9812f0346014c01383f700aa01444cc806c80ab00b48704053800a0704145802b025e00b47ae805107ee4752007c00503820a2c0158683005a0154007808700a63fb400d809a801f0a2c02a8005038200ac016800f0532))) (q (ReplayFast.packedGroup 4 0x257c002400d80120624010801700460074005801f005e003486a4023803a01d400e800d1edd008665b80088017001400e800b0006472430980090c42000c002801d088e00fc03a8f5b006200440289065002e03048e5401d80120704015801d00270eec00b4009838200248b88007000600140e0915d22d200ac0fe812f183e0a2c0219173002e45b40cd87ab073206148544009800e000c00280090026471c88f8023055a006c8328021002e1054862402180060044012401b800601d40184013800a01ac004d133004611c4801800900ae41f2004c04300ea3dd2001c0030122001c0018009000a07048b4803700223db2004c00300fa07040088147005600240e0800300fa00440a3802b002601e4011803d00ea1f8c40a92b91e523dc46c98f3d1e8e33440cf85fd00ee157465e84fd09f605a40b2847506b6163406a40138006004403e8147005a004c04980ce8027000c008802d038201f40a3802b19fa01c4022400980ea3dda001c003000a113417e8047002d000e0988017000600240498013000e0704001802b002e006c0104009802e01649758855000a0704015836f0322277c67e803904b2002402283f700920b44172821903c6094401d4039800a0a242f8807f058d000e001801703820a2c01c402d83820392001c02d03a2) (q (ReplayFast.packedGroup 3 0x3a005d003200206247fe4001802a00040028447000e000c00481c1001a002c249400d808200142238003000e00344af90dc801b0054000800700060024005c55d06c6016401e80951042208c95c82bb0096131a001c0070012000c002800b001a111c00c91d1009e005c05e90c4801b000c05c400b800607048ae80050006002400d809b20c9001e0038005038245a400191c70012111c900836301c500260038005000600248e3802721a50026002801d0016003400f801700120044014802d00be3dcc83d900100e60ee2004c0090026007e00e800b00420b5c00f800d00ba00a420c4021803e003486c401f8016) (ReplayFast.packedGroup 2 0x503820004015800902a204bc021828b01c2020c00b40018006005c00280090002026c2238151002201d40708f288007001c0018005010a4c6c01e92b900b20024000809b088e256401a805f00d202bc2e9807500ba300400582fd09ee437416882b50052157465e80b300f613743d487930066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42779 : (runProg 6 (evenMask 217) (s42779,get4 s42779 0) p42779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h34 h37 h50 h51 h57 h69 h74 h75 h85 h87 h98 h101 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u23 := (R u87 Z1148 87)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s42779 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R Z6998 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R (R (R Z959 u3 3) u23 23) u51 51),Z4449,(R (R Z7753 u34 34) u98 98),(R (R (R Z959 u3 3) u23 23) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5266,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2484 112),Z6164,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z259,Z3561,Z7139,Z259⟩,⟨(R u87 (R u85 Z1185 85) 87),Z4763,(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨(R Z2003 u37 37),Z5407,(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6410 u34 34) u98 98),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 Z486 74),Z3767,Z7398,(R u74 Z486 74)⟩,⟨Z1372,Z4991,Z1372,Z1372⟩,⟨Z2204,Z5742,Z2204,Z2204⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨Z671,Z4029,Z7548,Z671⟩,⟨Z1515,Z5127,Z1515,Z1515⟩,⟨(R u48 Z2349 48),Z5956,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3141,Z6854,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3428,(R Z7055 u75 75),(R u65 Z64 65)⟩,⟨Z999,Z4551,Z7784,Z999⟩,⟨Z1810,Z5306,Z1810,Z1810⟩,⟨(R u113 Z2603 113),(R Z6268 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3618,(R Z7303 u75 75),(R Z294 u69 69)⟩,⟨(R u96 (R u87 Z1229 87) 96),Z4867,(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,⟨(R u48 Z2044 48),Z5611,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u87 Z2832 87),Z6498,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u74 Z506 74),Z3827,Z7435,(R u74 Z506 74)⟩,⟨Z1408,Z5015,Z1408,Z1408⟩,⟨(R Z2238 u75 75),Z5771,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3034,(R Z6732 u75 75),Z3034,Z3034⟩⟩,⟨⟨Z736,Z4127,(R (R Z7591 u34 34) u98 98),Z736⟩,⟨(R u96 Z1556 96),Z5167,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),Z6020,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u118 Z3189 118),Z6890,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z158,Z3455,Z7081,Z158⟩,⟨Z1029,Z4639,Z1029,Z1029⟩,⟨Z1854,Z5355,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),Z6308,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u87 Z336 87),Z3675,(R Z7330 u75 75),(R u87 Z336 87)⟩,⟨Z1284,Z4926,Z1284,Z1284⟩,⟨Z2084,Z5665,Z2084,Z2084⟩,⟨(R u113 Z2927 113),(R (R Z6543 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z587 u10 10),Z3861,Z7476,(R Z587 u10 10)⟩,⟨(R u96 Z1440 96),Z5055,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z5826,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3055,(R Z6778 u75 75),Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4211,Z7631,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),Z5199,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),(R (R Z6064 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3261,Z6935,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z185,Z3506,Z7105,Z185⟩,⟨(R Z1121 u54 54),Z4693,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5375,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2680,(R (R Z6362 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z377,Z3716,(R Z7364 u75 75),Z377⟩,⟨(R Z1333 u10 10),Z4943,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2157 u34 34),Z5703,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2978,Z6594,Z2978,Z2978⟩⟩,⟨⟨Z634,Z3880,Z7518,Z634⟩,⟨Z1482,Z5072,Z1482,Z1482⟩,⟨(R Z2317 u37 37),Z5865,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3107,Z6833,Z3107,Z3107⟩⟩,⟨⟨(R Z907 u50 50),Z4251,Z7716,(R Z907 u50 50)⟩,⟨(R u96 Z1643 96),Z5247,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2466 48),Z6115,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3322,Z6964,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,Z7003,(R u1 Z14 1)⟩,⟨(R u87 Z968 87),Z4493,(R (R Z7758 u34 34) u98 98),(R u87 Z968 87)⟩,⟨(R Z1787 u3 3),Z5271,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6238 u75 75),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z263,Z3574,Z7157,Z263⟩,⟨(R u87 (R u85 Z1189 85) 87),Z4775,(R u87 (R u85 Z1189 85) 87),(R u87 (R u85 Z1189 85) 87)⟩,⟨(R u101 Z2014 101),Z5415,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2795,Z6422,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z492 74),Z3774,Z7405,(R u74 Z492 74)⟩,⟨Z1379,Z4995,Z1379,Z1379⟩,⟨Z2209,Z5746,Z2209,Z2209⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R Z693 u10 10),Z4043,Z7561,(R Z693 u10 10)⟩,⟨(R u32 Z1522 32),Z5137,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),Z5970,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3152 u117 117),Z6866,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R Z7062 u75 75),(R u65 Z115 65)⟩,⟨Z1014,Z4569,Z7819,Z1014⟩,⟨(R Z1814 u97 97),Z5317,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2613 113),(R Z6280 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3644,(R (R (R Z7310 u34 34) u75 75) u98 98),(R Z298 u69 69)⟩,⟨(R u96 Z1238 96),Z4903,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5631,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2846,Z6512,Z2846,Z2846⟩⟩,⟨⟨(R u74 Z510 74),Z3831,(R (R Z7444 u34 34) u98 98),(R u74 Z510 74)⟩,⟨(R Z1412 u75 75),Z5021,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2242,Z5776,Z2242,Z2242⟩,⟨Z3042,(R (R Z6738 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨Z740,Z4163,(R (R Z7596 u34 34) u98 98),Z740⟩,⟨(R u96 Z1560 96),Z5183,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨Z3211,Z6895,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3462,Z7086,(R Z164 u3 3)⟩,⟨Z1036,Z4663,Z1036,Z1036⟩,⟨(R Z1867 u98 98),Z5359,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2664,Z6316,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z346 87),Z3683,(R Z7346 u75 75),(R u87 Z346 87)⟩,⟨(R Z1302 u81 81),Z4930,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2110,Z5671,Z2110,Z2110⟩,⟨(R u113 Z2934 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z605 74),Z3866,Z7486,(R u74 Z605 74)⟩,⟨(R u96 Z1450 96),Z5060,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z5836,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3077,Z6784,Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4223,(R (R Z7691 u34 34) u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 (R u87 Z1606 87) 96),Z5203,(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u112 Z2433 112),Z6080,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6944,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z189,Z3514,Z7121,Z189⟩,⟨(R u85 Z1126 85),Z4705,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5379,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u118 Z2773 118),Z6376,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z392,Z3735,(R Z7377 u75 75),Z392⟩,⟨Z1338,Z4947,Z1338,Z1338⟩,⟨Z2165,Z5707,Z2165,Z2165⟩,⟨Z2985,Z6640,Z2985,Z2985⟩⟩,⟨⟨(R Z644 u9 9),Z3975,(R (R Z7524 u34 34) u98 98),(R Z644 u9 9)⟩,⟨(R Z1490 u21 21),Z5077,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2328,Z5870,Z2328,Z2328⟩,⟨Z3114,Z6838,Z3114,Z3114⟩⟩,⟨⟨Z921,Z4289,Z7729,Z921⟩,⟨(R u96 Z1647 96),Z5252,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),Z6126,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3326,Z6970,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,Z7016,(R u65 Z25 65)⟩,⟨(R u87 Z979 87),Z4509,(R (R Z7766 u34 34) u98 98),(R u87 Z979 87)⟩,⟨Z1796,Z5280,Z1796,Z1796⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6244 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩⟩,⟨⟨Z270,Z3589,Z7162,Z270⟩,⟨(R u87 Z1199 87),Z4839,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u101 Z2018 101),Z5467,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z2813 u23 23) u51 51),Z6434,(R (R Z2813 u23 23) u51 51),(R (R Z2813 u23 23) u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z3800,Z7412,(R u74 Z498 74)⟩,⟨Z1385,Z5000,Z1385,Z1385⟩,⟨Z2218,Z5750,Z2218,Z2218⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6721 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4083,(R (R Z7578 u34 34) u98 98),(R u74 Z703 74)⟩,⟨(R u32 Z1532 32),Z5143,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R (R Z5990 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3157 u117 117),Z6871,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3443,(R Z7067 u75 75),(R u65 Z127 65)⟩,⟨Z1018,Z4587,Z7832,Z1018⟩,⟨Z1828,Z5344,Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R Z6290 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z315,Z3651,(R Z7316 u75 75),Z315⟩,⟨(R u96 Z1247 96),Z4910,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5652,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u54 54),Z6528,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z522,Z3852,(R (R Z7450 u34 34) u98 98),Z522⟩,⟨(R u32 Z1419 32),Z5033,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z5785,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3046,Z6744,Z3046,Z3046⟩⟩,⟨⟨Z748,Z4175,Z7604,Z748⟩,⟨(R u32 Z1575 32),Z5189,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),Z6042,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3234,(R Z6917 u75 75),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z174,Z3493,Z7093,Z174⟩,⟨Z1040,Z4675,Z1040,Z1040⟩,⟨(R u101 Z1899 101),Z5365,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2672,Z6342,Z2672,Z2672⟩⟩,⟨⟨Z356,Z3701,(R (R (R Z7353 u34 34) u75 75) u98 98),Z356⟩,⟨Z1307,Z4934,Z1307,Z1307⟩,⟨Z2122,Z5692,Z2122,Z2122⟩,⟨Z2942,(R (R Z6562 u34 34) u98 98),Z2942,Z2942⟩⟩,⟨⟨Z618,Z3872,(R (R Z7491 u34 34) u98 98),Z618⟩,⟨(R u96 Z1457 96),Z5064,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),Z5855,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3087,Z6799,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4233,(R (R Z7696 u34 34) u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1628 32),Z5211,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z6096,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6949 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z193,Z3530,Z7127,Z193⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4719,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1970 118),Z5393,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2777 118),Z6390,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z404,Z3758,(R Z7386 u75 75),Z404⟩,⟨(R u74 Z1343 74),Z4951,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2178 74),Z5714,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2991,Z6650,Z2991,Z2991⟩⟩,⟨⟨Z650,Z3987,(R (R Z7529 u34 34) u98 98),Z650⟩,⟨(R u85 Z1503 85),Z5083,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2334,(R Z5891 u75 75),Z2334,Z2334⟩,⟨Z3121,(R (R Z6844 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z927,Z4303,(R (R Z7737 u34 34) u98 98),Z927⟩,⟨(R u96 Z1651 96),Z5258,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),Z6134,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3333,Z6986,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3399,Z7026,(R u1 Z38 1)⟩,⟨Z989,Z4531,Z7779,Z989⟩,⟨Z1800,Z5298,Z1800,Z1800⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z6256 u34 34) u75 75) u98 98),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z290,Z3614,(R Z7293 u75 75),Z290⟩,⟨(R u32 Z1216 32),Z4854,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z5588,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u87 Z2822 87),Z6444,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u74 Z502 74),Z3823,Z7419,(R u74 Z502 74)⟩,⟨Z1397,Z5006,Z1397,Z1397⟩,⟨Z2229,Z5764,Z2229,Z2229⟩,⟨Z3030,Z6727,Z3030,Z3030⟩⟩,⟨⟨(R u74 Z716 74),Z4101,Z7586,(R u74 Z716 74)⟩,⟨(R u96 Z1546 96),Z5147,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),Z6004,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3180 u54 54),Z6881,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z152,Z3449,Z7075,Z152⟩,⟨Z1024,Z4615,Z7850,Z1024⟩,⟨(R Z1844 u34 34),Z5349,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2647,Z6296,Z2647,Z2647⟩⟩,⟨⟨(R (R Z326 u3 3) u23 23),Z3658,(R (R (R Z7322 u34 34) u75 75) u98 98),(R (R Z326 u3 3) u23 23)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4921,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2073 112),Z5659,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 Z2882 118),(R (R Z6535 u34 34) u98 98),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3856,Z7457,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5042,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z5813,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3050,(R Z6765 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R Z773 u75 75),Z4191,Z7617,(R Z773 u75 75)⟩,⟨(R u32 Z1582 32),Z5195,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z6050,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3254,(R Z6929 u75 75),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z179,Z3500,Z7098,Z179⟩,⟨Z1095,Z4685,Z1095,Z1095⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5369,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2676,Z6350,Z2676,Z2676⟩⟩,⟨⟨Z366,Z3708,(R (R (R Z7359 u34 34) u75 75) u98 98),Z366⟩,⟨(R Z1328 u10 10),Z4939,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2134 u97 97),Z5697,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2962,Z6576,Z2962,Z2962⟩⟩,⟨⟨Z626,Z3876,Z7499,Z626⟩,⟨Z1473,Z5068,Z1473,Z1473⟩,⟨Z2305,Z5860,Z2305,Z2305⟩,⟨Z3101,Z6817,Z3101,Z3101⟩⟩,⟨⟨Z897,Z4241,Z7703,Z897⟩,⟨(R u32 Z1636 32),Z5218,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),Z6110,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3318,Z6958,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z247,Z3553,(R (R Z7133 u34 34) u98 98),Z247⟩,⟨(R u118 Z1140 118),Z4745,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1997,Z5403,Z1997,Z1997⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6398,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3762,(R Z7394 u75 75),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1353 74),Z4979,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2191,Z5729,Z2191,Z2191⟩,⟨Z2995,Z6668,Z2995,Z2995⟩⟩,⟨⟨(R Z666 u69 69),Z4015,Z7535,(R Z666 u69 69)⟩,⟨(R u85 Z1509 85),Z5097,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u101 Z2339 101),Z5942,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R Z3131 u57 57),Z6849,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z933 u81 81),Z4347,(R (R Z7748 u34 34) u98 98),(R Z933 u81 81)⟩,⟨(R u96 Z1655 96),Z5262,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),Z6156,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3341,(R (R Z6992 u34 34) u98 98),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R (R Z6999 u34 34) u98 98),(R u1 Z6 1)⟩,⟨(R (R Z960 u3 3) u51 51),Z4467,(R (R Z7755 u34 34) u98 98),(R (R Z960 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5267,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2485 112),Z6168,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z260,Z3564,Z7144,Z260⟩,⟨(R u87 (R u85 Z1186 85) 87),Z4769,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨(R u101 Z2004 101),Z5409,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2787,(R (R Z6412 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u74 Z488 74),Z3769,(R (R Z7401 u34 34) u98 98),(R u74 Z488 74)⟩,⟨Z1374,Z4992,Z1374,Z1374⟩,⟨Z2205,Z5743,Z2205,Z2205⟩,⟨Z3005,Z6708,Z3005,Z3005⟩⟩,⟨⟨Z679,Z4031,Z7550,Z679⟩,⟨Z1519,Z5132,Z1519,Z1519⟩,⟨(R u48 Z2350 48),Z5960,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3143,Z6855,Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3430,(R Z7057 u75 75),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1005,Z4559,Z7785,Z1005⟩,⟨Z1811,Z5309,Z1811,Z1811⟩,⟨(R u113 Z2604 113),(R Z6270 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3619,(R Z7306 u75 75),(R Z295 u69 69)⟩,⟨(R u96 (R u87 Z1232 87) 96),Z4889,(R u96 (R u87 Z1232 87) 96),(R u96 (R u87 Z1232 87) 96)⟩,⟨(R u48 Z2045 48),Z5615,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u87 Z2833 87),Z6500,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u74 Z507 74),Z3828,Z7440,(R u74 Z507 74)⟩,⟨(R Z1409 u75 75),Z5018,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R Z2239 u75 75),Z5773,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3035,Z6733,Z3035,Z3035⟩⟩,⟨⟨Z737,Z4147,(R (R Z7593 u34 34) u98 98),Z737⟩,⟨(R u96 Z1557 96),Z5173,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z6022,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u118 Z3202 118),(R (R Z6891 u34 34) u98 98),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z159,Z3456,Z7082,Z159⟩,⟨Z1030,Z4647,Z1030,Z1030⟩,⟨Z1864,Z5356,Z1864,Z1864⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6310 u34 34) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u87 Z343 87),Z3677,(R Z7331 u75 75),(R u87 Z343 87)⟩,⟨Z1290,Z4927,Z1290,Z1290⟩,⟨(R (R Z2107 u9 9) u57 57),Z5666,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2928 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u10 10),Z3862,Z7483,(R Z588 u10 10)⟩,⟨(R u96 Z1444 96),Z5056,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z5827,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3056,Z6779,Z3056,Z3056⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4215,Z7632,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 (R u87 Z1603 87) 96),Z5200,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u112 Z2430 112),Z6066,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3262,(R (R Z6936 u34 34) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z186,Z3508,Z7106,Z186⟩,⟨(R u85 Z1122 85),Z4697,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5376,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u49 Z2692 49),(R (R Z6364 u34 34) u98 98),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z378,Z3718,(R Z7366 u75 75),Z378⟩,⟨Z1335,Z4944,Z1335,Z1335⟩,⟨(R (R Z2158 u10 10) u34 34),Z5704,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2979,Z6596,Z2979,Z2979⟩⟩,⟨⟨(R Z639 u9 9),Z3881,Z7520,(R Z639 u9 9)⟩,⟨Z1485,Z5073,Z1485,Z1485⟩,⟨Z2318,Z5867,Z2318,Z2318⟩,⟨Z3108,Z6835,Z3108,Z3108⟩⟩,⟨⟨(R Z908 u50 50),Z4275,Z7717,(R Z908 u50 50)⟩,⟨(R u96 Z1644 96),Z5248,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2468 48),Z6116,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3323,Z6967,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3386,Z7005,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u87 Z969 87),Z4501,(R (R Z7763 u34 34) u98 98),(R u87 Z969 87)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5272,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2506 113),(R Z6239 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z265,Z3575,Z7159,Z265⟩,⟨(R u87 (R u85 Z1190 85) 87),Z4778,(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,⟨(R u101 Z2015 101),Z5416,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2801,Z6424,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z495 74),Z3793,Z7407,(R u74 Z495 74)⟩,⟨Z1380,Z4996,Z1380,Z1380⟩,⟨Z2210,Z5747,Z2210,Z2210⟩,⟨(R (R Z3020 u51 51) u57 57),Z6716,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4047,Z7562,(R Z694 u10 10)⟩,⟨(R u32 Z1523 32),Z5138,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z5974,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3153 u117 117),Z6867,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R Z7064 u75 75),(R u65 Z117 65)⟩,⟨Z1015,Z4575,Z7820,Z1015⟩,⟨(R Z1815 u97 97),Z5319,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2614 113),(R Z6284 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3645,(R Z7311 u75 75),Z300⟩,⟨(R u96 Z1241 96),Z4904,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z5647,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2847,Z6520,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z511 74),Z3832,(R (R Z7446 u34 34) u98 98),(R u74 Z511 74)⟩,⟨Z1413,Z5029,Z1413,Z1413⟩,⟨(R u48 Z2243 48),Z5777,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3043,Z6739,Z3043,Z3043⟩⟩,⟨⟨Z741,Z4167,Z7598,Z741⟩,⟨(R u96 Z1561 96),Z5184,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),Z6032,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3222,Z6897,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3465,Z7088,(R Z165 u3 3)⟩,⟨Z1037,Z4667,Z1037,Z1037⟩,⟨(R Z1868 u98 98),Z5360,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2669,Z6328,Z2669,Z2669⟩⟩,⟨⟨(R Z348 u69 69),Z3684,(R Z7349 u75 75),(R Z348 u69 69)⟩,⟨(R Z1304 u81 81),Z4931,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2112,Z5681,Z2112,Z2112⟩,⟨(R u113 Z2936 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z606 74),Z3868,Z7487,(R u74 Z606 74)⟩,⟨(R u96 Z1451 96),Z5061,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z5837,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3078,Z6787,Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4227,(R (R Z7693 u34 34) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 (R u87 Z1607 87) 96),Z5204,(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u112 Z2434 112),Z6090,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6945,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z190,Z3515,Z7122,Z190⟩,⟨(R u85 Z1127 85),Z4707,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1959 101),Z5380,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u118 Z2774 118),Z6378,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z400,Z3739,(R Z7382 u75 75),Z400⟩,⟨(R u74 Z1339 74),Z4948,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2166 74),Z5711,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2987,Z6644,Z2987,Z2987⟩⟩,⟨⟨Z645,Z3979,(R (R Z7525 u34 34) u98 98),Z645⟩,⟨(R u85 Z1497 85),Z5078,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u101 Z2329 101),Z5871,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3115,(R (R Z6839 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z922,Z4291,Z7732,Z922⟩,⟨(R u96 Z1648 96),Z5253,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),Z6128,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3327,(R (R Z6982 u34 34) u98 98),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3394,Z7018,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u87 Z980 87),Z4511,(R (R Z7767 u34 34) u98 98),(R u87 Z980 87)⟩,⟨Z1797,Z5286,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6250 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z287,Z3591,Z7170,Z287⟩,⟨Z1201,Z4840,Z1201,Z1201⟩,⟨(R u101 Z2019 101),Z5470,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2819,Z6436,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z499 74),Z3820,(R (R Z7413 u34 34) u98 98),(R u74 Z499 74)⟩,⟨Z1388,Z5001,Z1388,Z1388⟩,⟨Z2223,Z5751,Z2223,Z2223⟩,⟨Z3026,Z6722,Z3026,Z3026⟩⟩,⟨⟨(R u74 Z704 74),Z4087,Z7579,(R u74 Z704 74)⟩,⟨(R u32 Z1533 32),Z5144,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R (R Z5991 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3158,Z6872,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3445,Z7068,(R u65 Z130 65)⟩,⟨Z1019,Z4595,Z7838,Z1019⟩,⟨(R Z1839 u34 34),Z5345,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2628,(R Z6292 u75 75),Z2628,Z2628⟩⟩,⟨⟨(R (R Z321 u3 3) u23 23),Z3652,(R Z7318 u75 75),(R (R Z321 u3 3) u23 23)⟩,⟨Z1254,Z4911,Z1254,Z1254⟩,⟨(R u112 Z2067 112),Z5653,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2867 118),Z6532,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z531,Z3853,(R (R Z7451 u34 34) u98 98),Z531⟩,⟨(R u32 Z1420 32),Z5034,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z5787,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3047,Z6745,Z3047,Z3047⟩⟩,⟨⟨Z749,Z4179,Z7614,Z749⟩,⟨(R u32 Z1576 32),Z5191,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),Z6044,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3235,(R Z6918 u75 75),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z175,Z3495,Z7094,Z175⟩,⟨Z1041,Z4679,Z1041,Z1041⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5366,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2673,Z6344,Z2673,Z2673⟩⟩,⟨⟨Z359,Z3703,(R (R (R Z7355 u34 34) u75 75) u98 98),Z359⟩,⟨Z1309,Z4935,Z1309,Z1309⟩,⟨(R Z2130 u97 97),Z5694,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2946,(R (R Z6564 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z620,Z3873,Z7492,Z620⟩,⟨(R u96 Z1458 96),Z5065,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,Z5856,Z2292,Z2292⟩,⟨Z3094,Z6804,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4235,Z7698,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1629 32),Z5212,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),Z6100,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6952,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3531,(R (R Z7128 u34 34) u98 98),(R u1 Z195 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4725,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1977,Z5394,Z1977,Z1977⟩,⟨(R u118 Z2778 118),Z6392,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z405,Z3759,(R Z7387 u75 75),Z405⟩,⟨(R u74 Z1347 74),Z4956,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2181 74),Z5720,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2992,Z6652,Z2992,Z2992⟩⟩,⟨⟨Z654,Z4003,(R (R Z7530 u34 34) u98 98),Z654⟩,⟨Z1505,Z5085,Z1505,Z1505⟩,⟨(R u101 Z2335 101),(R (R Z5914 u34 34) u98 98),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3125,(R (R Z6845 u34 34) u98 98),Z3125,Z3125⟩⟩,⟨⟨(R Z930 u81 81),Z4311,(R (R Z7738 u34 34) u98 98),(R Z930 u81 81)⟩,⟨(R u96 Z1652 96),Z5259,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),Z6136,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3335,Z6988,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3424,Z7032,(R u1 Z41 1)⟩,⟨Z990,Z4533,Z7780,Z990⟩,⟨Z1801,Z5303,Z1801,Z1801⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6258 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z291,Z3615,(R Z7294 u75 75),Z291⟩,⟨(R u32 Z1218 32),Z4862,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z5597,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u87 Z2823 87),Z6448,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u74 Z503 74),Z3824,Z7421,(R u74 Z503 74)⟩,⟨Z1401,Z5007,Z1401,Z1401⟩,⟨Z2232,Z5765,Z2232,Z2232⟩,⟨Z3031,Z6728,Z3031,Z3031⟩⟩,⟨⟨Z721,Z4111,Z7587,Z721⟩,⟨(R u96 Z1547 96),Z5151,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),Z6008,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3181,(R Z6885 u75 75),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z153,Z3451,Z7076,Z153⟩,⟨Z1025,Z4619,Z7851,Z1025⟩,⟨Z1850,Z5350,Z1850,Z1850⟩,⟨Z2648,Z6298,Z2648,Z2648⟩⟩,⟨⟨(R u87 Z332 87),Z3660,(R Z7323 u75 75),(R u87 Z332 87)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4922,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),Z5660,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,(R (R Z6536 u34 34) u98 98),Z2891,Z2891⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3857,Z7459,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5044,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z5815,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3051,(R Z6768 u75 75),Z3051,Z3051⟩⟩,⟨⟨Z774,Z4203,Z7627,Z774⟩,⟨(R u96 Z1599 96),Z5196,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z6058,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3258,(R Z6930 u75 75),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z180,Z3501,Z7100,Z180⟩,⟨(R Z1116 u21 21),Z4687,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1924,Z5370,Z1924,Z1924⟩,⟨Z2677,Z6351,Z2677,Z2677⟩⟩,⟨⟨Z372,Z3710,(R (R (R Z7360 u34 34) u75 75) u98 98),Z372⟩,⟨Z1329,Z4940,Z1329,Z1329⟩,⟨(R Z2135 u97 97),Z5700,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2965,Z6580,Z2965,Z2965⟩⟩,⟨⟨Z628,Z3877,Z7500,Z628⟩,⟨Z1476,Z5069,Z1476,Z1476⟩,⟨Z2311,Z5861,Z2311,Z2311⟩,⟨Z3103,(R (R Z6829 u34 34) u98 98),Z3103,Z3103⟩⟩,⟨⟨Z900,Z4243,Z7704,Z900⟩,⟨(R u32 Z1638 32),Z5236,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2462 48),Z6112,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3319,Z6960,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z249,Z3555,(R (R Z7134 u34 34) u98 98),Z249⟩,⟨(R u87 (R u85 Z1175 85) 87),Z4751,(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,⟨(R Z1998 u37 37),Z5404,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6400,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3763,(R Z7395 u75 75),(R u65 Z449 65)⟩,⟨Z1355,Z4981,Z1355,Z1355⟩,⟨Z2193,Z5733,Z2193,Z2193⟩,⟨Z2996,Z6672,Z2996,Z2996⟩⟩,⟨⟨(R Z668 u69 69),Z4019,Z7537,(R Z668 u69 69)⟩,⟨(R u85 Z1510 85),Z5100,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2340,Z5943,Z2340,Z2340⟩,⟨Z3132,Z6850,Z3132,Z3132⟩⟩,⟨⟨(R Z934 u81 81),Z4349,(R (R Z7750 u34 34) u98 98),(R Z934 u81 81)⟩,⟨(R u96 Z1656 96),Z5263,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z6158,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3351,(R (R Z6994 u34 34) u98 98),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,(R (R Z7000 u34 34) u98 98),(R u1 Z7 1)⟩,⟨(R (R (R Z962 u3 3) u23 23) u51 51),Z4487,(R (R Z7756 u34 34) u98 98),(R (R (R Z962 u3 3) u23 23) u51 51)⟩,⟨Z1765,Z5268,Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R Z6234 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z261,Z3566,Z7152,Z261⟩,⟨(R u87 (R u85 Z1187 85) 87),Z4772,(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,⟨(R u101 Z2006 101),Z5413,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2789,Z6414,Z2789,Z2789⟩⟩,⟨⟨(R u74 Z489 74),Z3771,Z7402,(R u74 Z489 74)⟩,⟨Z1375,Z4993,Z1375,Z1375⟩,⟨Z2206,Z5744,Z2206,Z2206⟩,⟨Z3006,Z6710,Z3006,Z3006⟩⟩,⟨⟨Z680,Z4035,Z7551,Z680⟩,⟨(R u32 Z1520 32),Z5133,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),(R Z5966 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3144,Z6863,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R (R (R Z7058 u34 34) u75 75) u98 98),(R u65 Z67 65)⟩,⟨Z1010,Z4563,Z7792,Z1010⟩,⟨(R Z1812 u97 97),Z5311,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2605 113),(R Z6272 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3620,(R Z7307 u75 75),(R Z296 u69 69)⟩,⟨(R u96 (R u87 Z1235 87) 96),Z4900,(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,⟨(R u48 Z2047 48),Z5616,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2834 u117 117),Z6508,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R u74 Z508 74),Z3829,Z7442,(R u74 Z508 74)⟩,⟨(R Z1410 u75 75),Z5019,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2240 u75 75),Z5774,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3037,Z6734,Z3037,Z3037⟩⟩,⟨⟨Z738,Z4151,(R (R Z7594 u34 34) u98 98),Z738⟩,⟨(R u96 Z1558 96),Z5178,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z6024,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u118 Z3204 118),Z6892,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨Z160,Z3458,Z7084,Z160⟩,⟨Z1031,Z4651,Z1031,Z1031⟩,⟨(R Z1865 u98 98),Z5357,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2659,(R (R Z6312 u34 34) u98 98),Z2659,Z2659⟩⟩,⟨⟨Z344,Z3680,(R (R (R Z7343 u34 34) u75 75) u98 98),Z344⟩,⟨Z1293,Z4928,Z1293,Z1293⟩,⟨(R (R Z2108 u9 9) u57 57),Z5668,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2930 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z590,Z3863,Z7484,Z590⟩,⟨(R u96 Z1445 96),Z5057,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z5832,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3073,Z6782,Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4219,(R (R Z7688 u34 34) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z5201,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),Z6068,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,Z6937,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3510,(R (R Z7118 u34 34) u98 98),Z187⟩,⟨(R u85 Z1124 85),Z4699,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5377,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u118 Z2771 118),Z6366,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z379,Z3719,(R Z7368 u75 75),Z379⟩,⟨(R u74 Z1336 74),Z4945,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2159 u10 10),Z5705,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2982,Z6600,Z2982,Z2982⟩⟩,⟨⟨(R Z640 u9 9),Z3885,Z7521,(R Z640 u9 9)⟩,⟨(R Z1487 u21 21),Z5075,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R Z2319 u37 37),Z5868,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3109,Z6836,Z3109,Z3109⟩⟩,⟨⟨(R Z909 u50 50),Z4283,Z7719,(R Z909 u50 50)⟩,⟨(R u96 Z1645 96),Z5249,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),Z6118,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3324,Z6968,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,Z7007,(R u65 Z19 65)⟩,⟨Z971,Z4503,(R (R Z7764 u34 34) u98 98),Z971⟩,⟨(R (R Z1789 u3 3) u51 51),Z5274,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),(R Z6240 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3577,Z7160,Z267⟩,⟨(R u87 Z1193 87),Z4779,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u101 Z2016 101),Z5417,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2808 u51 51),Z6426,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u74 Z496 74),Z3794,Z7409,(R u74 Z496 74)⟩,⟨Z1381,Z4997,Z1381,Z1381⟩,⟨Z2211,Z5748,Z2211,Z2211⟩,⟨(R (R Z3021 u51 51) u57 57),Z6717,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4059,Z7563,(R Z697 u10 10)⟩,⟨(R u32 Z1530 32),Z5139,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),Z5978,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3155 u117 117),Z6868,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z7065 u75 75),(R u65 Z118 65)⟩,⟨Z1016,Z4579,Z7821,Z1016⟩,⟨(R Z1817 u97 97),Z5340,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2615 113),(R Z6286 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z304,Z3647,(R Z7313 u75 75),Z304⟩,⟨(R u96 Z1242 96),Z4905,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z5649,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u54 54),Z6524,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z518,Z3842,(R (R Z7447 u34 34) u98 98),Z518⟩,⟨(R u32 Z1414 32),Z5030,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),Z5778,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3044,Z6741,Z3044,Z3044⟩⟩,⟨⟨Z742,Z4169,Z7601,Z742⟩,⟨Z1572,Z5185,Z1572,Z1572⟩,⟨(R u48 Z2403 48),(R Z6038 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3225,Z6898,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z172,Z3488,Z7089,Z172⟩,⟨Z1038,Z4671,Z1038,Z1038⟩,⟨Z1869,Z5362,Z1869,Z1869⟩,⟨Z2670,Z6336,Z2670,Z2670⟩⟩,⟨⟨Z353,Z3688,(R Z7351 u75 75),Z353⟩,⟨(R Z1305 u81 81),Z4932,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2115,Z5684,Z2115,Z2115⟩,⟨(R u113 Z2937 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z611,Z3869,Z7488,Z611⟩,⟨(R u96 Z1452 96),Z5062,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z5849,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3080,Z6795,Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4229,(R (R Z7694 u34 34) u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),Z5205,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z6092,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6946,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z191,Z3527,Z7124,Z191⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4711,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5381,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u118 Z2775 118),Z6380,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z401,Z3741,(R Z7384 u75 75),Z401⟩,⟨(R u74 Z1341 74),Z4949,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2169 74),Z5712,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2988,Z6646,Z2988,Z2988⟩⟩,⟨⟨Z647,Z3981,(R (R Z7527 u34 34) u98 98),Z647⟩,⟨(R u85 Z1500 85),Z5080,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u101 Z2330 101),Z5872,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3119,(R (R Z6841 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨Z923,Z4293,(R (R Z7734 u34 34) u98 98),Z923⟩,⟨(R u96 Z1649 96),Z5254,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3328,Z6983,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3395,Z7021,Z35⟩,⟨(R u87 Z981 87),Z4515,(R (R Z7768 u34 34) u98 98),(R u87 Z981 87)⟩,⟨Z1798,Z5287,Z1798,Z1798⟩,⟨(R u113 Z2550 113),(R Z6252 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z288,Z3595,Z7171,Z288⟩,⟨(R u32 Z1212 32),Z4843,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z5505,Z2028,Z2028⟩,⟨(R u87 Z2820 87),Z6440,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u74 Z500 74),Z3821,Z7414,(R u74 Z500 74)⟩,⟨Z1390,Z5002,Z1390,Z1390⟩,⟨Z2226,Z5752,Z2226,Z2226⟩,⟨Z3028,Z6724,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z714 74),Z4095,Z7581,(R u74 Z714 74)⟩,⟨(R u32 Z1534 32),Z5145,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R (R Z5992 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3164,Z6873,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3446,Z7069,(R Z139 u75 75)⟩,⟨Z1021,Z4599,Z7842,Z1021⟩,⟨(R Z1840 u34 34),Z5346,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2645,Z6294,Z2645,Z2645⟩⟩,⟨⟨(R Z322 u3 3),Z3654,(R Z7319 u75 75),(R Z322 u3 3)⟩,⟨Z1255,Z4915,Z1255,Z1255⟩,⟨(R u112 Z2070 112),Z5657,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2878 118),(R (R Z6533 u34 34) u98 98),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3854,(R (R Z7452 u34 34) u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5035,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),Z5788,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3048,Z6746,Z3048,Z3048⟩⟩,⟨⟨(R Z771 u75 75),Z4183,Z7615,(R Z771 u75 75)⟩,⟨(R u32 Z1578 32),Z5192,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z6046,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3236,(R (R (R Z6922 u34 34) u75 75) u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z176,Z3496,Z7096,Z176⟩,⟨(R u87 (R u85 Z1070 85) 87),Z4681,(R u87 (R u85 Z1070 85) 87),(R u87 (R u85 Z1070 85) 87)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5367,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2674,Z6348,Z2674,Z2674⟩⟩,⟨⟨Z360,Z3704,(R (R (R Z7356 u34 34) u75 75) u98 98),Z360⟩,⟨Z1312,Z4936,Z1312,Z1312⟩,⟨(R Z2131 u97 97),Z5695,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2958,(R (R Z6566 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨Z621,Z3874,Z7494,Z621⟩,⟨Z1466,Z5066,Z1466,Z1466⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨Z3098,Z6805,Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4237,Z7699,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1632 32),Z5213,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2457 48),(R Z6106 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6955,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3533,(R (R Z7130 u34 34) u98 98),(R u1 Z199 1)⟩,⟨Z1133,Z4727,Z1133,Z1133⟩,⟨Z1987,Z5395,Z1987,Z1987⟩,⟨(R u118 Z2779 118),Z6394,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3760,(R Z7392 u75 75),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1348,Z4958,Z1348,Z1348⟩,⟨(R Z2183 u98 98),Z5726,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2993,Z6660,Z2993,Z2993⟩⟩,⟨⟨Z660,Z4007,Z7532,Z660⟩,⟨(R u85 Z1506 85),Z5086,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u101 Z2336 101),Z5918,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R Z3126 u57 57),(R (R Z6846 u34 34) u98 98),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z931 u81 81),Z4331,(R (R Z7739 u34 34) u98 98),(R Z931 u81 81)⟩,⟨(R u96 Z1653 96),Z5260,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),Z6144,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3337,Z6989,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3425,Z7036,(R u65 Z62 65)⟩,⟨Z992,Z4535,Z7781,Z992⟩,⟨Z1808,Z5304,Z1808,Z1808⟩,⟨(R u113 Z2557 113),(R Z6260 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3616,(R (R (R Z7297 u34 34) u75 75) u98 98),Z292⟩,⟨(R u32 Z1219 32),Z4863,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5603,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2830,(R (R Z6494 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u74 Z504 74),Z3825,Z7422,(R u74 Z504 74)⟩,⟨Z1404,Z5013,Z1404,Z1404⟩,⟨Z2236,Z5766,Z2236,Z2236⟩,⟨Z3032,Z6729,Z3032,Z3032⟩⟩,⟨⟨Z724,Z4119,(R (R Z7588 u34 34) u98 98),Z724⟩,⟨(R u96 Z1548 96),Z5152,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),Z6014,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3182 u54 54),Z6887,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z154,Z3452,Z7078,Z154⟩,⟨Z1027,Z4627,Z7852,Z1027⟩,⟨Z1852,Z5351,Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),Z6300,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3672,(R Z7325 u75 75),Z333⟩,⟨(R (R Z1280 u9 9) u57 57),Z4924,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2076 112),Z5661,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),(R (R Z6541 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z3859,Z7460,Z565⟩,⟨(R u32 Z1431 32),Z5046,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z5816,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3052,(R (R (R Z6769 u34 34) u75 75) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R Z775 u75 75),Z4205,Z7628,(R Z775 u75 75)⟩,⟨(R u96 (R u87 Z1600 87) 96),Z5197,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u48 Z2411 48),Z6060,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3259,Z6932,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z183,Z3503,Z7103,Z183⟩,⟨(R (R Z1119 u21 21) u54 54),Z4689,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),Z5373,(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨Z2678,Z6358,Z2678,Z2678⟩⟩,⟨⟨Z374,Z3713,(R (R (R Z7361 u34 34) u75 75) u98 98),Z374⟩,⟨(R Z1330 u10 10),Z4941,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R (R Z2967 u50 50) u57 57),Z6588,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z632,Z3878,(R (R Z7512 u34 34) u98 98),Z632⟩,⟨Z1478,Z5070,Z1478,Z1478⟩,⟨Z2314,Z5862,Z2314,Z2314⟩,⟨Z3104,Z6830,Z3104,Z3104⟩⟩,⟨⟨(R Z905 u50 50),Z4247,Z7712,(R Z905 u50 50)⟩,⟨(R u32 Z1640 32),Z5237,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2463 48),Z6113,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3320,(R (R Z6961 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z256,Z3559,(R (R Z7135 u34 34) u98 98),Z256⟩,⟨(R u87 (R u85 Z1177 85) 87),Z4756,(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,⟨(R Z1999 u37 37),Z5405,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6406,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3764,(R Z7396 u75 75),(R u65 Z450 65)⟩,⟨Z1360,Z4983,Z1360,Z1360⟩,⟨Z2202,Z5738,Z2202,Z2202⟩,⟨Z2997,Z6696,Z2997,Z2997⟩⟩,⟨⟨(R Z669 u69 69),Z4023,Z7538,(R Z669 u69 69)⟩,⟨Z1511,Z5116,Z1511,Z1511⟩,⟨(R u101 Z2341 101),Z5951,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3137,Z6852,Z3137,Z3137⟩⟩,⟨⟨Z936,Z4431,(R (R Z7751 u34 34) u98 98),Z936⟩,⟨(R u96 Z1657 96),Z5264,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),Z6160,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3352,(R (R Z6995 u34 34) u98 98),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3384,Z7002,(R u1 Z13 1)⟩,⟨(R u87 Z967 87),Z4489,(R (R Z7757 u34 34) u98 98),(R u87 Z967 87)⟩,⟨Z1770,Z5270,Z1770,Z1770⟩,⟨(R u49 Z2500 49),(R Z6236 u75 75),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z262,Z3572,Z7155,Z262⟩,⟨(R u87 (R u85 Z1188 85) 87),Z4773,(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨(R u101 Z2007 101),Z5414,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2790,Z6416,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z491 74),Z3773,Z7404,(R u74 Z491 74)⟩,⟨Z1376,Z4994,Z1376,Z1376⟩,⟨Z2208,Z5745,Z2208,Z2208⟩,⟨Z3009,Z6712,Z3009,Z3009⟩⟩,⟨⟨(R Z692 u10 10),Z4039,Z7556,(R Z692 u10 10)⟩,⟨(R u32 Z1521 32),Z5134,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),(R Z5968 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3147,Z6865,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3433,(R Z7061 u75 75),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1011,Z4567,Z7796,Z1011⟩,⟨(R Z1813 u97 97),Z5312,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2612 113),(R Z6278 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3642,(R Z7309 u75 75),(R Z297 u69 69)⟩,⟨(R u96 (R u87 Z1236 87) 96),Z4902,(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,⟨(R u48 Z2048 48),Z5628,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z6510,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z509 74),Z3830,Z7443,(R u74 Z509 74)⟩,⟨(R Z1411 u75 75),Z5020,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2241 u75 75),Z5775,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3041,Z6737,Z3041,Z3041⟩⟩,⟨⟨Z739,Z4155,(R (R Z7595 u34 34) u98 98),Z739⟩,⟨(R u96 Z1559 96),Z5181,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z6026,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3207,Z6894,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z161,Z3460,(R (R Z7085 u34 34) u98 98),Z161⟩,⟨Z1035,Z4659,Z1035,Z1035⟩,⟨(R Z1866 u98 98),Z5358,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2661,Z6314,Z2661,Z2661⟩⟩,⟨⟨(R u87 Z345 87),Z3682,(R Z7344 u75 75),(R u87 Z345 87)⟩,⟨(R Z1301 u81 81),Z4929,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5669,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2933 113),(R (R Z6548 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z591 u10 10),Z3864,Z7485,(R Z591 u10 10)⟩,⟨(R u96 Z1446 96),Z5058,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z5834,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3075,(R (R Z6783 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4221,(R (R Z7690 u34 34) u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z5202,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z6078,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6942,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z188,Z3512,Z7119,Z188⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4701,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u101 Z1954 101),Z5378,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u118 Z2772 118),Z6368,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z380,Z3733,(R Z7369 u75 75),Z380⟩,⟨Z1337,Z4946,Z1337,Z1337⟩,⟨(R (R Z2162 u10 10) u34 34),Z5706,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2984,Z6632,Z2984,Z2984⟩⟩,⟨⟨(R Z643 u9 9),Z3886,(R (R Z7522 u34 34) u98 98),(R Z643 u9 9)⟩,⟨(R Z1488 u21 21),Z5076,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u101 Z2326 101),Z5869,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3113,Z6837,Z3113,Z3113⟩⟩,⟨⟨Z920,Z4287,Z7728,Z920⟩,⟨(R u96 Z1646 96),Z5250,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z6120,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3325,Z6969,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z7008,(R u65 Z21 65)⟩,⟨Z972,Z4507,(R (R Z7765 u34 34) u98 98),Z972⟩,⟨(R (R Z1791 u3 3) u51 51),Z5275,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2512 113),(R Z6242 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,Z3578,Z7161,Z269⟩,⟨(R u87 Z1194 87),Z4789,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u101 Z2017 101),Z5459,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R (R Z2810 u23 23) u51 51),Z6428,(R (R Z2810 u23 23) u51 51),(R (R Z2810 u23 23) u51 51)⟩⟩,⟨⟨(R u74 Z497 74),Z3799,Z7410,(R u74 Z497 74)⟩,⟨Z1382,Z4999,Z1382,Z1382⟩,⟨Z2217,Z5749,Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),Z6720,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4079,Z7566,(R u74 Z702 74)⟩,⟨(R u32 Z1531 32),Z5140,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),Z5986,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3156 u117 117),Z6870,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R Z7066 u75 75),(R u65 Z126 65)⟩,⟨Z1017,Z4583,Z7829,Z1017⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z6288 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3649,(R Z7314 u75 75),Z309⟩,⟨(R u96 Z1244 96),Z4909,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z5651,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,Z6526,Z2865,Z2865⟩⟩,⟨⟨Z519,Z3850,(R (R Z7449 u34 34) u98 98),Z519⟩,⟨(R u32 Z1418 32),Z5031,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z5784,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3045,Z6742,Z3045,Z3045⟩⟩,⟨⟨Z747,Z4171,Z7603,Z747⟩,⟨(R u32 Z1573 32),Z5186,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R Z6040 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3228,Z6899,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z173,Z3489,Z7091,Z173⟩,⟨Z1039,Z4673,Z1039,Z1039⟩,⟨(R Z1870 u98 98),Z5363,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2671,Z6340,Z2671,Z2671⟩⟩,⟨⟨Z354,Z3699,(R Z7352 u75 75),Z354⟩,⟨(R Z1306 u81 81),Z4933,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2121,Z5685,Z2121,Z2121⟩,⟨(R u113 Z2939 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z616 u75 75),Z3870,Z7490,(R Z616 u75 75)⟩,⟨(R u96 Z1456 96),Z5063,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z5852,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3086,(R (R Z6796 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4231,(R (R Z7695 u34 34) u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5207,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),Z6094,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6948,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z192,Z3528,Z7126,Z192⟩,⟨(R u85 Z1129 85),Z4717,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u118 Z1966 118),Z5390,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2776 118),Z6386,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z403,Z3756,(R Z7385 u75 75),Z403⟩,⟨Z1342,Z4950,Z1342,Z1342⟩,⟨(R u74 Z2172 74),Z5713,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2989,Z6648,Z2989,Z2989⟩⟩,⟨⟨Z648,Z3983,(R (R Z7528 u34 34) u98 98),Z648⟩,⟨(R u85 Z1501 85),Z5082,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u101 Z2332 101),Z5879,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3120,(R (R Z6842 u34 34) u98 98),Z3120,Z3120⟩⟩,⟨⟨Z924,Z4299,(R (R Z7735 u34 34) u98 98),Z924⟩,⟨(R u96 Z1650 96),Z5257,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3331,Z6985,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3397,Z7025,(R u1 Z36 1)⟩,⟨(R Z986 u81 81),Z4519,Z7776,(R Z986 u81 81)⟩,⟨Z1799,Z5293,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3613,Z7172,Z289⟩,⟨(R u32 Z1215 32),Z4848,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,Z5508,Z2030,Z2030⟩,⟨Z2821,Z6442,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z501 74),Z3822,Z7416,(R u74 Z501 74)⟩,⟨Z1395,Z5004,Z1395,Z1395⟩,⟨Z2227,Z5760,Z2227,Z2227⟩,⟨Z3029,Z6725,Z3029,Z3029⟩⟩,⟨⟨(R u74 Z715 74),Z4097,Z7584,(R u74 Z715 74)⟩,⟨(R u32 Z1535 32),Z5146,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),Z5996,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3179 u54 54),Z6878,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z141,Z3447,(R (R Z7072 u34 34) u98 98),Z141⟩,⟨Z1023,Z4611,Z7849,Z1023⟩,⟨Z1843,Z5347,Z1843,Z1843⟩,⟨Z2646,Z6295,Z2646,Z2646⟩⟩,⟨⟨(R (R Z323 u3 3) u23 23),Z3656,(R Z7321 u75 75),(R (R Z323 u3 3) u23 23)⟩,⟨(R Z1275 u9 9),Z4916,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2071 112),Z5658,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2879 118),(R (R Z6534 u34 34) u98 98),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3855,Z7455,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5036,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z5801,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3049,Z6747,Z3049,Z3049⟩⟩,⟨⟨(R Z772 u75 75),Z4187,Z7616,(R Z772 u75 75)⟩,⟨(R u32 Z1579 32),Z5193,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z6048,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3248,(R Z6926 u75 75),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z177,Z3498,(R (R Z7097 u34 34) u98 98),Z177⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4683,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5368,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2675,Z6349,Z2675,Z2675⟩⟩,⟨⟨Z365,Z3706,(R (R (R Z7358 u34 34) u75 75) u98 98),Z365⟩,⟨Z1316,Z4937,Z1316,Z1316⟩,⟨(R Z2133 u97 97),Z5696,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2959,(R (R Z6568 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z622,Z3875,Z7497,Z622⟩,⟨Z1472,Z5067,Z1472,Z1472⟩,⟨Z2302,Z5859,Z2302,Z2302⟩,⟨Z3100,(R (R Z6808 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z883,Z4239,Z7701,Z883⟩,⟨(R u32 Z1633 32),Z5217,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2458 48),(R Z6108 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3317,Z6957,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3534,(R (R Z7131 u34 34) u98 98),(R u1 Z205 1)⟩,⟨Z1138,Z4739,Z1138,Z1138⟩,⟨Z1996,Z5397,Z1996,Z1996⟩,⟨(R u118 Z2780 118),Z6396,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3761,(R Z7393 u75 75),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1350 74),Z4960,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2189,Z5727,Z2189,Z2189⟩,⟨Z2994,Z6664,Z2994,Z2994⟩⟩,⟨⟨(R Z665 u69 69),Z4011,Z7533,(R Z665 u69 69)⟩,⟨(R u85 Z1507 85),Z5091,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u101 Z2338 101),Z5930,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3130 u57 57),(R (R Z6847 u34 34) u98 98),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z932 u81 81),Z4345,(R (R Z7740 u34 34) u98 98),(R Z932 u81 81)⟩,⟨(R u96 Z1654 96),Z5261,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z6148,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3339,Z6990,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3427,(R Z7054 u75 75),(R u74 (R u65 Z63 65) 74)⟩,⟨Z993,Z4543,Z7783,Z993⟩,⟨Z1809,Z5305,Z1809,Z1809⟩,⟨(R u113 Z2602 113),(R Z6266 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z3617,(R Z7301 u75 75),Z293⟩,⟨(R u32 Z1221 32),Z4865,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z5610,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u87 Z2831 87),(R (R Z6496 u34 34) u98 98),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u74 Z505 74),Z3826,(R (R Z7434 u34 34) u98 98),(R u74 Z505 74)⟩,⟨(R Z1407 u75 75),Z5014,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R Z2237 u75 75),Z5767,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3033,Z6730,Z3033,Z3033⟩⟩,⟨⟨Z735,Z4123,(R (R Z7590 u34 34) u98 98),Z735⟩,⟨(R u96 Z1549 96),Z5160,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),Z6018,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3184 u54 54),Z6888,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z156,Z3454,Z7079,Z156⟩,⟨Z1028,Z4635,Z1028,Z1028⟩,⟨Z1853,Z5353,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),Z6306,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u87 Z334 87),Z3674,(R Z7328 u75 75),(R u87 Z334 87)⟩,⟨Z1281,Z4925,Z1281,Z1281⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u113 Z2924 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z586 u10 10),Z3860,Z7473,(R Z586 u10 10)⟩,⟨(R u32 Z1432 32),Z5053,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z5825,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3054,(R Z6777 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z777,Z4207,Z7629,Z777⟩,⟨(R u96 Z1601 96),Z5198,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),(R (R Z6062 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,Z6933,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z184,Z3505,Z7104,Z184⟩,⟨(R (R Z1120 u21 21) u54 54),Z4691,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R (R Z1946 u34 34) u37 37),Z5374,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2679,Z6360,Z2679,Z2679⟩⟩,⟨⟨Z375,Z3715,(R Z7363 u75 75),Z375⟩,⟨(R Z1331 u10 10),Z4942,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2142,Z5702,Z2142,Z2142⟩,⟨Z2976,Z6592,Z2976,Z2976⟩⟩,⟨⟨Z633,Z3879,Z7513,Z633⟩,⟨Z1479,Z5071,Z1479,Z1479⟩,⟨(R Z2316 u37 37),Z5864,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3105,Z6832,Z3105,Z3105⟩⟩,⟨⟨(R Z906 u50 50),Z4249,Z7714,(R Z906 u50 50)⟩,⟨(R u32 Z1642 32),Z5242,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z6114,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3321,Z6962,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z258,Z3560,(R (R Z7136 u34 34) u98 98),Z258⟩,⟨(R u87 (R u85 Z1178 85) 87),Z4757,(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,⟨(R Z2000 u37 37),Z5406,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6408,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3765,(R Z7397 u75 75),(R u65 Z452 65)⟩,⟨Z1363,Z4985,Z1363,Z1363⟩,⟨Z2203,Z5741,Z2203,Z2203⟩,⟨Z2998,Z6700,Z2998,Z2998⟩⟩,⟨⟨(R Z670 u69 69),Z4027,Z7546,(R Z670 u69 69)⟩,⟨(R u85 Z1512 85),Z5122,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2344,Z5954,Z2344,Z2344⟩,⟨Z3138,Z6853,Z3138,Z3138⟩⟩,⟨⟨(R (R Z957 u3 3) u23 23),Z4445,(R (R Z7752 u34 34) u98 98),(R (R Z957 u3 3) u23 23)⟩,⟨(R u96 Z1658 96),Z5265,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z6162,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3357,(R (R Z6997 u34 34) u98 98),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42779 ok42779)

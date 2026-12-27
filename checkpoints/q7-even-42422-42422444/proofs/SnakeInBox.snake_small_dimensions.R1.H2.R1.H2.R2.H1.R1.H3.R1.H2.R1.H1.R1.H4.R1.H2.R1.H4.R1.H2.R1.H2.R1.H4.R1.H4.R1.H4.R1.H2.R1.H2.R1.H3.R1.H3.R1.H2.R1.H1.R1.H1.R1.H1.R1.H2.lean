import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32897 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3490133) (lf 9224263857341322543172) (lf 1335435)) (node (lf 855780697969049742) (lf 7600959357463881646096) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139655) (lf 9372080998813587701818) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523702319) (lf 1107960283043086344) (lf 8523702319) (lf 8523702319))) (node (node (lf 113811198828687) (lf 734170311808974864) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 9150666010240467468316) (lf 3825639449) (lf 3825639449)) (node (lf 14564384967) (lf 141303082745889) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957968363734) (lf 747675606824828942) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 120407194837147) (lf 1144006675268616232) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 9371864816135868874792) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1157559254988521498) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527069) (lf 111061009776666) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98967590576290) (lf 954875282128011340) (lf 98967590576290) (lf 98967590576290)) (node (lf 48933166948361) (lf 9371864819434403758126) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1157554859894734918) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 1107976775717503014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109962438246537) (lf 3260771) (lf 9076843030437243453514) (lf 109962438246537)) (node (lf 7583703057) (lf 9150287705672744402968) (lf 7583703057) (lf 7583703057)) (node (lf 113813011087502) (lf 9298086866831360507980) (lf 113813011087502) (lf 113813011087502)) (node (lf 7852679219) (lf 9224470989938833129480) (lf 7852679219) (lf 7852679219))) (node (node (lf 97316511015049) (lf 756694357796782104) (lf 97316511015049) (lf 97316511015049)) (node (lf 67624193450035) (lf 9371783745845017919518) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 1157559253780561928) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554777) (lf 891790796242960398) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164998020239958042) (lf 837765199141748782) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564833) (lf 9371729710346070769708) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 882796795087323174) (lf 8523604059) (lf 8523604059)) (node (lf 1153061708849987774) (lf 9224254827052323602458) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 57727112241161) (lf 1117010366271782998) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 7527091336166825705524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 1157560360539963508) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457321) (lf 134153572876356) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1207006484530069517) (lf 3441009) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7717969971) (lf 9298122867041077215256) (lf 7717969971) (lf 7717969971)) (node (lf 16309248215) (lf 9150666037728258162766) (lf 16309248215) (lf 16309248215)) (node (lf 68727329169461) (lf 108861046964236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224793) (lf 900809546141335580) (lf 12282224793) (lf 12282224793)) (node (lf 8389107771) (lf 9150666011339979096094) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 1157552656979132428) (lf 16711884953) (lf 16711884953)) (node (lf 69827243696219) (lf 9224263827654508593166) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 86441664369572614550798350) (lf 954862087988478004) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 8855355984270085161004) (lf 178125984563269) (lf 178125984563269)) (node (lf 14966972575) (lf 15570108449) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 111061680865316) (lf 3449251) (lf 3449251))) (node (node (lf 128104447385737) (lf 6198817656675055681552) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053955576194228362) (lf 9372026952319524274228) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16846266603) (lf 9224011622776840503304) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 137454523727976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93696104730989123407855654) (lf 9371765730346996776988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416773) (lf 9372081014206750490710) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511283) (lf 9224470992137856385036) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14563877001) (lf 927831144039825438) (lf 14563877001) (lf 14563877001)) (node (lf 16980091037) (lf 7379508369780556333096) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 1044923633766301710) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034555501002938) (lf 7305649328194964455450) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319071) (lf 927843788759089210) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 7379517380278345973806) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 141303082745906) (lf 2105565) (lf 2105565)) (node (lf 3375377) (lf 9076707901557701165092) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577765) (lf 6715398548333900709904) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 8043708259921224646714) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 7305658325498614562824) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342663) (lf 1062958370958917682) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 40133852274697) (lf 3440987) (lf 9076897070334237114436) (lf 40133852274697)) (node (lf 855780697969049742) (lf 9371846788543219826704) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 9298077857433082495048) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386739964330030) (lf 9224254817156718952456) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 927837191354318991) (lf 774708755769425936) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 8043537107742221467678) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 1157509775756574728) (lf 1827031) (lf 1827031)) (node (lf 9372063017957162926262) (lf 8560036925811680657422) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102815008776331) (lf 837764099630121004) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325167) (lf 9371873823335123632168) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 11006148641) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 135250265948186) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 161631296618535) (lf 1144026466477916236) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485861384) (lf 9298086850338686091310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108013067185733798) (lf 1157552661139882058) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3490079) (lf 9224480013630762303526) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10403029131) (lf 3211625) (lf 9224434997425697816650) (lf 10403029131)) (node (lf 16174686383) (lf 7895918115857467949080) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 8855419052257054507084) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 78074720927756) (lf 16577896691) (lf 16577896691))) (node (node (lf 792721505079378056) (lf 837759151089598488) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11585104751533025091610) (lf 8043699237328807100446) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 1157503178955145228) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 1098956382189010958) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684861595) (lf 954858789453594670) (lf 12684861595) (lf 12684861595)) (node (lf 1548449) (lf 7379517379178834346028) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 1157560355305472038) (lf 6376054815) (lf 6376054815)) (node (lf 1056889) (lf 9224281848650087874586) (lf 1056889) (lf 1056889))) (node (node (lf 97318121824421) (lf 1135026963804553306) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 8043618184630142189620) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465800) (lf 5239505895649074839560) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506477) (lf 127556637229126) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112709673787531) (lf 3178869) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 9372080980121890029592) (lf 64324987412517) (lf 64324987412517)) (node (lf 16242131158) (lf 9372062995410194464846) (lf 16242131158) (lf 16242131158)) (node (lf 13724936101522781667380) (lf 135249326424076) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12215107736) (lf 963859940924637212) (lf 12215107736) (lf 12215107736)) (node (lf 4094009373) (lf 7379472340983537303592) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 1157562552583929868) (lf 67626072629275) (lf 67626072629275)) (node (lf 114248065300118170422165562) (lf 9224281842053018107918) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14966579355) (lf 1116991674574110772) (lf 14966579355) (lf 14966579355)) (node (lf 116561924391109) (lf 9371873825534146887724) (lf 116561924391109) (lf 116561924391109)) (node (lf 778329) (lf 17248911468) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 137449960325156) (lf 3178761) (lf 3178761))) (node (node (lf 8560081976655523119240) (lf 7379454313390888255504) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388921925) (lf 9371846809433940754486) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 7305604282303086018568) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 135256305746036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577405111) (lf 9371783744745506291740) (lf 16577405111) (lf 16577405111)) (node (lf 16443449557) (lf 9298276025712291807322) (lf 16443449557) (lf 16443449557)) (node (lf 69826975031351) (lf 7305604285601620901902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612379) (lf 1080953531370700830) (lf 2080612379) (lf 2080612379)) (node (lf 4228341791) (lf 7527091329569755938856) (lf 4228341791) (lf 4228341791)) (node (lf 16846119067) (lf 1157559254183215118) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 9076536759274302636058) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 1080966176089964602) (lf 1351843) (lf 1351843)) (node (lf 126457663258823) (lf 9150404811357684154414) (lf 126457663258823) (lf 126457663258823)) (node (lf 1153043565163249824) (lf 1157533969039278148) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3490065) (lf 108862791794726) (lf 3490065) (lf 3490065))) (node (node (lf 130303739076749) (lf 9371729694952907980816) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629963) (lf 8043735281518988918842) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127393965) (lf 108860778528776) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195211) (lf 1062960569982206002) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1188989886728896521) (lf 3440993) (lf 8707773038774536716358) (lf 1188989886728896521)) (node (lf 3288719401) (lf 9371900831738748370960) (lf 3288719401) (lf 3288719401)) (node (lf 6375989263) (lf 9371873840927309676616) (lf 6375989263) (lf 6375989263)) (node (lf 132507057856689) (lf 8560199052099731406856) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175854093) (lf 837759150552727568) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622839) (lf 7600842271570151194654) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 882780302412906504) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528306077785) (lf 108861181181966) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 837756402579759242) (lf 954857689941966892) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516145) (lf 9372026945722454507560) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 1157536165915082788) (lf 14832803997) (lf 14832803997)) (node (lf 8523800671) (lf 909811792090644506) (lf 8523800671) (lf 8523800671))) (node (node (lf 127005875314855) (lf 1117005968225271886) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906183) (lf 9371909855430677545006) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 1157562556744679498) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 15570108466) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624369291) (lf 3244397) (lf 9076861061328427384936) (lf 13624369291)) (node (lf 11879653521) (lf 7895981166252251250712) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 9372026965513663807564) (lf 7583965261) (lf 7583965261)) (node (lf 2023667) (lf 9076437672385918910476) (lf 2023667) (lf 2023667))) (node (node (lf 14295474329) (lf 954852741401444376) (lf 14295474329) (lf 14295474329)) (node (lf 137451705696443) (lf 7896161313535881281566) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 9395511308) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 8560172033800502018062) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14832345229) (lf 1116988376039227438) (lf 14832345229) (lf 14832345229)) (node (lf 2105529) (lf 8043618180232095678508) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 13153894433) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 9224480007033692536858) (lf 2105593) (lf 2105593))) (node (node (lf 97318121824393) (lf 1144046257687216240) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246157188956235) (lf 7896107282434980642868) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117024664621220008) (lf 6124958618387998687240) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3506485) (lf 137452242026566) (lf 3506485) (lf 3506485)))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622757) (lf 8043492070646436053020) (lf 12416622757) (lf 12416622757)) (node (lf 1531287651155091524) (lf 9371927890719907987540) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 136905641074869) (lf 1062926485121548300) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14362787998) (lf 1144003926019784732) (lf 14362787998) (lf 14362787998)) (node (lf 12685107373) (lf 6715398561528040243240) (lf 12685107373) (lf 12685107373)) (node (lf 16846135515) (lf 9530515470) (lf 16846135515) (lf 16846135515)) (node (lf 140204713140411) (lf 9076861011850404134926) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 12819095695) (lf 918834390481076278) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 16509837430) (lf 729169) (lf 729169)) (node (lf 3326217) (lf 1107975676205875236) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 9371702673355143708688) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 90169080578056) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 909834881834975282) (lf 3227973) (lf 3227973)))) (node (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577388711) (lf 9371864809538799108124) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856315822150) (lf 9372063014101892137072) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13798732086116386258998) (lf 6125057700878335901710) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6107144219) (lf 819747502097350696) (lf 6107144219) (lf 6107144219)) (node (lf 8523341879) (lf 7527172394363048755240) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 10335035418) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 7231871359099246788634) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1315079681447624741) (lf 918844286085726280) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535120453701) (lf 8855274920576303972398) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 1157552660737228868) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 134151559610406) (lf 3473689) (lf 3473689))) (node (node (lf 1062952877965025420) (lf 7822230214356251344912) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793800333) (lf 9150566947541339553850) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 134149546344456) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391821) (lf 1108013059601662002) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 110512261177481) (lf 3539297) (lf 9224416980828165046342) (lf 110512261177481)) (node (lf 3288702993) (lf 9372080975723843518480) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 9372026963314640552008) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011597586608) (lf 9003056017858387312648) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 82209907429036952849072140) (lf 981874338628845584) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 8043600158137004769310) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 1157536164036034568) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 134149948997646) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952621706) (lf 1135001675037114412) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96718788214909369626001440) (lf 7527055302971760164908) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9298154428528259072156) (lf 11141390374) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204310257855) (lf 1125984577425653786) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1035927981531652258) (lf 1080980469741125716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502109321) (lf 9372026949020989390894) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 1157562558757945448) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227943) (lf 16778215474) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42333143965709) (lf 3285391) (lf 9224480049914646020200) (lf 42333143965709)) (node (lf 3691421747) (lf 9371864807339775852568) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 8855419053356566134862) (lf 7583965201) (lf 7583965201)) (node (lf 66528306159669) (lf 90169349013516) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14228357272) (lf 783715955829489692) (lf 14228357272) (lf 14228357272)) (node (lf 137451705688218) (lf 8855419026968287068190) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885013) (lf 882782501436162060) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 9224254820455253835790) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 837768497676632116) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 9371846803936382615596) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 13288611910) (lf 14967038159) (lf 14967038159)) (node (lf 3252619) (lf 8560036937906308562980) (lf 3252619) (lf 3252619))) (node (node (lf 97318121808009) (lf 5829855753602429288464) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410282221707) (lf 9371864822732938641460) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 7453124191697502322696) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 135253487173706) (lf 3391803) (lf 3391803)))) (node (node (node (lf 774704907479523466) (lf 3449251) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1098981675520925860) (lf 8043537106642709839900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1777877) (lf 9372062998708729348180) (lf 1777877) (lf 1777877)) (node (lf 1117027414004367540) (lf 9002902897670079692812) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10330573028833030774792) (lf 819744752982736926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058205) (lf 8043564134837543878696) (lf 12685058205) (lf 12685058205)) (node (lf 14967070923) (lf 882783600947789838) (lf 14967070923) (lf 14967070923)) (node (lf 140204578791643) (lf 9224480000436622770190) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270367) (lf 1116992774085738550) (lf 270367) (lf 270367)) (node (lf 179225630408775) (lf 7527082325669036064814) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 141300398063666) (lf 1827033) (lf 1827033)) (node (lf 3326221) (lf 7453376408669798318116) (lf 3326221) (lf 3326221))) (node (node (lf 11068532865974057410596) (lf 7527046280379342618640) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928551661581) (lf 9372080996614564446262) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749316948012) (lf 8560027915313891016712) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162439) (lf 1107993268392067122) (lf 3162439) (lf 3162439)))) (node (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655849) (lf 8855419025868775440412) (lf 3825655849) (lf 3825655849)) (node (lf 14564384967) (lf 2105377) (lf 14564384967) (lf 14564384967)) (node (lf 136905775440087) (lf 9002749776382260445198) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 50031738740763) (lf 927833893154439208) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 9371846801737359360040) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1157533966220705818) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792886373586534460) (lf 9224119719063502241818) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517413531813) (lf 1080973872671359048) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 9371846805035894243374) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 1157562556342026308) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 891803990382493734) (lf 3391773) (lf 3391773))) (node (node (lf 3288719399) (lf 7822239221555506102288) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 9298239979323086733370) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584178223) (lf 909801896485994504) (lf 7584178223) (lf 7584178223)) (node (lf 3457359) (lf 1126029657402867762) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1327242) (lf 3359063) (lf 9224281871739832057924) (lf 1327242)) (node (lf 104465417232550) (lf 7822320286348798918672) (lf 104465417232550) (lf 104465417232550)) (node (lf 44535523139599) (lf 7822338331533634011208) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523472943) (lf 1125974681821003784) (lf 8523472943) (lf 8523472943))) (node (node (lf 783713206245908618) (lf 734172510832263184) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 9372026939125384740892) (lf 8120639541) (lf 8120639541)) (node (lf 16577667287) (lf 141303619682337) (lf 16577667287) (lf 16577667287)) (node (lf 9372063017957968363702) (lf 7231871352502177021966) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 102814874558603) (lf 783720904101576748) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 7822347321140702724136) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1157562553523453978) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 127553684439066) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 1080976071694614604) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8043708253324154880046) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1157559257941311558) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 1125991174495420454) (lf 3408159) (lf 3408159)))) (node (node (node (lf 109962438312073) (lf 3309923) (lf 9224416983027188301898) (lf 109962438312073)) (node (lf 11879702701) (lf 9297861658262689251352) (lf 11879702701) (lf 11879702701)) (node (lf 122059683872910) (lf 9371873843126332932172) (lf 122059683872910) (lf 122059683872910)) (node (lf 8255365235) (lf 9224479997138087886856) (lf 8255365235) (lf 8255365235))) (node (node (lf 6493974569610265067656) (lf 783715955561054232) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624193450011) (lf 7600959365160463040542) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385289) (lf 1107974028146950152) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456473) (lf 909805195020877838) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280076) (lf 900815593925050414) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 6715425585324827770924) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 1157552658723962918) (lf 6376087583) (lf 6376087583)) (node (lf 2105473) (lf 9002902905366661087258) (lf 2105473) (lf 2105473))) (node (node (lf 57727112224777) (lf 1135024764781297750) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 7822239241346715402292) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803241) (lf 1157562559563251828) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522857) (lf 135253084520516) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1207006484530167821) (lf 3457393) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11289920815357227335731) (lf 8855419023669752184856) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14631485652) (lf 9298239990318203011150) (lf 14631485652) (lf 14631485652)) (node (lf 13724936103172250681428) (lf 111060070252556) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429708441) (lf 918823944650850332) (lf 14429708441) (lf 14429708441)) (node (lf 4094074925) (lf 9372026940224896368670) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1157554856002420748) (lf 1794139) (lf 1794139)) (node (lf 69827243696187) (lf 8560199055398266290190) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 10551960982613844549646) (lf 963869287243235380) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521434181) (lf 9150503889449974857772) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587295) (lf 17248878696) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 127554355527716) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160329) (lf 7379409277394614468624) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173263995018) (lf 9372062981116543303732) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 15906726091) (lf 84671522357256) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 134156257230956) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171471) (lf 3244411) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570728486) (lf 7600896313666168111132) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1745093) (lf 9150666044325327929434) (lf 1745093) (lf 1745093)) (node (lf 69827109511255) (lf 6125012664882062114830) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14564139161) (lf 954852741804097566) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 1157552657113350158) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034554964132026) (lf 8560027925209495666714) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319069) (lf 954865386523361338) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 7527091332868290822190) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810593) (lf 141303753916466) (lf 1810593) (lf 1810593)) (node (lf 3408145) (lf 9224471005331995918372) (lf 3408145) (lf 3408145))) (node (node (lf 130304007577741) (lf 7379481334988652527632) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 8855364999165921312826) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091597) (lf 8560036922513145774088) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457353) (lf 1098987168514752562) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 40134926016521) (lf 3318163) (lf 9224471022924181962820) (lf 40134926016521)) (node (lf 104465350049934) (lf 9371864802941729341456) (lf 104465350049934) (lf 104465350049934)) (node (lf 52232104534031) (lf 9371864833728054919240) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974385) (lf 7453376393276635529224) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354310794) (lf 783715955024183312) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639157) (lf 6862963501421172195358) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 9127075848) (lf 16577650887) (lf 16577650887)) (node (lf 9372058511608756486326) (lf 9002758783581515202574) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120407194820747) (lf 900814494413422636) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325151) (lf 7896161319033439420456) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 17248321572) (lf 14832853149) (lf 14832853149)) (node (lf 8523833463) (lf 137449289236506) (lf 8523833463) (lf 8523833463))) (node (node (lf 161631833489447) (lf 963883580894396494) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125765) (lf 9371873826633658515502) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 1157554860163170378) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 13153894450) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624254603) (lf 3309929) (lf 9076897073632771997770) (lf 13624254603)) (node (lf 11879686313) (lf 8043492068447412797464) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9150566957436944203852) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 639588116256112652) (lf 16846332147) (lf 16846332147))) (node (node (lf 792721505079361672) (lf 900809545872900120) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 138001394393243) (lf 9371864810638310735902) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 738678858970333196) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 1107963581577969678) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832345243) (lf 963865988708352046) (lf 14832345243) (lf 14832345243)) (node (lf 2105533) (lf 7527091331768779194412) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 409633) (lf 8523604047) (lf 8523604047)) (node (lf 1056881) (lf 9076843004048964386842) (lf 1056881) (lf 1056881))) (node (node (lf 101716168335525) (lf 1144034163059310682) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829174317131) (lf 7527172400960118521908) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465768) (lf 76974940848136) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3277107) (lf 129755660517446) (lf 3277107) (lf 3277107)))) (node (node (node (lf 95118293049483) (lf 3277173) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337380) (lf 6346391615862070296604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9372081009808703979598) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 137448349712396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14362591384) (lf 981874339434151964) (lf 14362591384) (lf 14362591384)) (node (lf 8389107757) (lf 7527046293573482151976) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185242) (lf 1157509776159227918) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114248139087094465260372026) (lf 9076842997451894620174) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 105014032031887) (lf 1135006073083625524) (lf 105014032031887) (lf 105014032031887)) (node (lf 13691846853) (lf 9298122878036193493036) (lf 13691846853) (lf 13691846853)) (node (lf 778321) (lf 16375513121) (lf 778321) (lf 778321)) (node (lf 3211529) (lf 909817289648783396) (lf 3211529) (lf 3211529))) (node (node (lf 8560118005452542083208) (lf 7527028265980833103888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162635) (lf 7822338321638029361206) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930667) (lf 8707556831907562078216) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 137455329034356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292327) (lf 7896107269240841109532) (lf 12819292327) (lf 12819292327)) (node (lf 14832804037) (lf 9372063002007264231514) (lf 14832804037) (lf 14832804037)) (node (lf 13798732086666477846614) (lf 7453178238191565750286) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 32437673631771) (lf 1116982328389730334) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 7822239234749645635624) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 1107974028549603342) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 9224110711864247484442) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1368227) (lf 1116994973108994106) (lf 1368227) (lf 1368227)) (node (lf 126458200129735) (lf 9371765740242601426990) (lf 126458200129735) (lf 126458200129735)) (node (lf 942187) (lf 1157536168062566468) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 111061815083046) (lf 3375385) (lf 3375385))) (node (node (lf 846773498580074636) (lf 6715425569931664982032) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 8855392020763685584954) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399416012) (lf 111059801817096) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3244363) (lf 1098989367538040882) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1188989886728962057) (lf 3473761) (lf 9002920943954426413126) (lf 1188989886728962057)) (node (lf 3288719377) (lf 9298122862643030704144) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 9371900862525073948744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663525096) (lf 8707773004689676255240) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44531361898509) (lf 900809545336029200) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622761) (lf 8043564129339985739806) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 1157532865501102088) (lf 14967038151) (lf 14967038151)) (node (lf 66528306077753) (lf 111060204470286) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 981871590655615114) (lf 963864889196724268) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 499769) (lf 9372062974519473537064) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 1157552658589745188) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634616894) (lf 1044919782925025306) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 819750800968704162) (lf 1135020366734786638) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 119310502125705) (lf 9371927869829187059758) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 1157554862176436328) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 15838576690) (lf 3326245) (lf 3326245)))) (node (node (node (lf 909811796654784651) (lf 3309933) (lf 9224435013918372233320) (lf 909811796654784651)) (node (lf 16174686377) (lf 9371765728147973521432) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 9298276018015710412876) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 84671790792716) (lf 2056435) (lf 2056435))) (node (node (lf 14295670937) (lf 1144003925751349272) (lf 14295670937) (lf 14295670937)) (node (lf 1126004373065261210) (lf 8043735266125826129950) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 10805673996) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 8707745986390446866446) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 1135002774548742190) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 7527172396562072010796) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 17248583748) (lf 14967070927) (lf 14967070927)) (node (lf 2105585) (lf 91270471270436) (lf 2105585) (lf 2105585))) (node (node (lf 101716168335497) (lf 1135043456478969976) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486246157188972619) (lf 9371846808334429126708) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1925227) (lf 78074452492296) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 127556905664586) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112710479126669) (lf 3277175) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685058213) (lf 9150296715071022415900) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 9298239993616737894484) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664330421) (lf 1098955282677383180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 756694358199435294) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 7527055300772736909352) (lf 12685107357) (lf 12685107357)) (node (lf 14832853147) (lf 17248141326) (lf 14832853147) (lf 14832853147)) (node (lf 139105067229371) (lf 9224434964440348983310) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14966579343) (lf 927841589735833654) (lf 14966579343) (lf 14966579343)) (node (lf 47834058006599) (lf 9372062976718496792620) (lf 47834058006599) (lf 47834058006599)) (node (lf 663585) (lf 17248993398) (lf 663585) (lf 663585)) (node (lf 3178765) (lf 1125990074983792676) (lf 3178765) (lf 3178765))) (node (node (lf 59926672416805) (lf 6420241635954756255760) (lf 59926672416805) (lf 59926672416805)) (node (lf 59929625469003) (lf 9371909859828724056118) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 7231862342004387381256) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 1044942872669356082) (lf 3260741) (lf 3260741)))) (node (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287311014) (lf 9371900838335818137628) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1540282755513507910) (lf 9372081028500401651824) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 140204444672231) (lf 90169483231246) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 50031738724379) (lf 837761900606865448) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 7600959370658021179432) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 10805788698) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658419804) (lf 7305658335394219212826) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 160531650773029) (lf 927851485340483656) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166964805) (lf 9371783754641110941742) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 1157554859760517188) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 135251071254566) (lf 3490073) (lf 3490073))) (node (node (lf 1062952877763625100) (lf 9371756716550672252944) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 9298140900131284402234) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 135249057988616) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3440973) (lf 1126027458379579442) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 110512261243017) (lf 3162467) (lf 9076861042636729712710) (lf 110512261243017)) (node (lf 7583703085) (lf 5829873772398985314328) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 9372062992111659581512) (lf 122609439662223) (lf 122609439662223)) (node (lf 1990771) (lf 9076842994153359736840) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849072136) (lf 1144003925214478352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 9371765731446508404766) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 1044923633363648520) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 135249460641806) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 1144008874291871788) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 7822203208151649861676) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 11141128230) (lf 1826911) (lf 1826911)) (node (lf 1153061709118619870) (lf 7305793443383040573466) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1384489) (lf 1117009266760155220) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 9372062977818008420398) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 1157559260491448428) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309863) (lf 108864805060676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217707533) (lf 3309935) (lf 9224471044914414518380) (lf 42334217707533)) (node (lf 3959857203) (lf 7896134288639582126104) (lf 3959857203) (lf 3959857203)) (node (lf 14698602709) (lf 9150566958536455831630) (lf 14698602709) (lf 14698602709)) (node (lf 68727597867093) (lf 91268860657676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116560313417880) (lf 810737553593761820) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124085) (lf 9150566932148176764958) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1157532865769537548) (lf 14564368537) (lf 14564368537)) (node (lf 68727732068443) (lf 7453376396575170412558) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 52231030431771) (lf 900818892459933748) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 7600977387255553949740) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 17248600134) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 11006263332) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289445) (lf 7895891089861657165840) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416439435) (lf 8855364995867386429492) (lf 120410416439435) (lf 120410416439435)) (node (lf 1007723) (lf 8559928836122088685576) (lf 1007723) (lf 1007723)) (node (lf 3506491) (lf 137452510462026) (lf 3506491) (lf 3506491)))) (node (node (node (lf 918820095555379338) (lf 3473785) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1499191) (lf 9371720694350722990108) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 9372081013107238862932) (lf 14832804037) (lf 14832804037)) (node (lf 1135041812513849524) (lf 9224263826554996965388) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253513) (lf 837759151492251678) (lf 1253513) (lf 1253513)) (node (lf 16980091061) (lf 8855220874082240544808) (lf 16980091061) (lf 16980091061)) (node (lf 16846151899) (lf 1157532865903755278) (lf 16846151899) (lf 16846151899)) (node (lf 140204578660539) (lf 90170288537626) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 1144014371850010678) (lf 270365) (lf 270365)) (node (lf 179226167279687) (lf 7600869301964008489006) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 108856349179937) (lf 2105567) (lf 2105567)) (node (lf 3162383) (lf 8560181053094384680996) (lf 3162383) (lf 3162383))) (node (node (lf 11068532865974057410572) (lf 7822194185559232315408) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947140) (lf 8043681238323460374586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845393964) (lf 9076536749378697986056) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3211591) (lf 1126007667169984562) (lf 3211591) (lf 3211591)))) (node (node (node (lf 96217938911371) (lf 3441023) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655833) (lf 9150566931048665137180) (lf 3825655833) (lf 3825655833)) (node (lf 16577667287) (lf 141300398063649) (lf 16577667287) (lf 16577667287)) (node (lf 136905775440055) (lf 9076536752677232869390) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 6107389979) (lf 981877088682983464) (lf 6107389979) (lf 6107389979)) (node (lf 12819325103) (lf 7600977385056530694184) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1157536165243994138) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 10335174682) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 810742502202319010) (lf 1117002669690388552) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 57730333745223) (lf 7600977388355065577518) (lf 57730333745223) (lf 57730333745223)) (node (lf 133056612319394) (lf 1157536168196784198) (lf 133056612319394) (lf 133056612319394)) (node (lf 3440925) (lf 909818389160411174) (lf 3440925) (lf 3440925))) (node (node (lf 3154436111) (lf 9371765723749927010320) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097464460) (lf 9372026955618059157562) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523751503) (lf 1044909887320375304) (lf 8523751503) (lf 8523751503)) (node (lf 3391829) (lf 1108019656671526962) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1122313) (lf 3424599) (lf 9224416979728653418564) (lf 1122313)) (node (lf 96768768655502) (lf 7896107262643771342864) (lf 96768768655502) (lf 96768768655502)) (node (lf 52232104534087) (lf 8855355999663247949896) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740367212622) (lf 7453367386077380771848) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 927828394321764490) (lf 734173610343907344) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 9372062967922403770396) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 141303753916449) (lf 14967038151) (lf 14967038151)) (node (lf 9372063017957968232630) (lf 7305658328797149446158) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 120407060603019) (lf 810742501865848876) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325175) (lf 8855364989270316662824) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 747687700647411745) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 129752707727386) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724216359) (lf 1117004868713644108) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 8855364992568851546158) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 1157560357452955718) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 9076680881059448520742) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900812294652559497) (lf 3342691) (lf 9003074068540780544074) (lf 900812294652559497)) (node (lf 11879702697) (lf 6641539518842936737816) (lf 11879702697) (lf 11879702697)) (node (lf 122059683840142) (lf 9371900864724097204300) (lf 122059683840142) (lf 122059683840142)) (node (lf 7986896947) (lf 5682236762817187397644) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 810737553325326360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924949019) (lf 8043681222930297585694) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 1157560353292206088) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 1044913185855258638) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020239958028) (lf 918829992434565166) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 7527082324569524437036) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 1157554857747251238) (lf 6376054863) (lf 6376054863)) (node (lf 1056895) (lf 9076689881661633511450) (lf 1056895) (lf 1056895))) (node (node (lf 89462576903014139050622984) (lf 1144031964036055126) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1044953874296242312) (lf 7896026217641687826484) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789159081) (lf 1126035157578367094) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391789) (lf 137452107808836) (lf 3391789) (lf 3391789)))) (node (node (node (lf 86321394720907) (lf 3482023) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 9372026936926361485336) (lf 1482805) (lf 1482805)) (node (lf 16242098388) (lf 9372026966613175435342) (lf 16242098388) (lf 16242098388)) (node (lf 13724936103172250681396) (lf 129751768203276) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429905049) (lf 927831143905607708) (lf 14429905049) (lf 14429905049)) (node (lf 4094074909) (lf 9372062969021915398174) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978123) (lf 1157559254048997388) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243499579) (lf 8707773007988211138574) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10671579279) (lf 981883685752750132) (lf 10671579279) (lf 10671579279)) (node (lf 178126521466949) (lf 9371864818334892130348) (lf 178126521466949) (lf 178126521466949)) (node (lf 9371950412022486253726) (lf 15838576673) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3514795) (lf 134151425392676) (lf 3514795) (lf 3514795))) (node (node (lf 6789194545579406164104) (lf 8043492064049366286352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053962173398212746) (lf 9372080995515052818484) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250187) (lf 693629112761401352) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 135255768875116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 25840603766799) (lf 3309947) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639143) (lf 8043618171436002656284) (lf 12416639143) (lf 12416639143)) (node (lf 2007253) (lf 9298239996915272777818) (lf 2007253) (lf 2007253)) (node (lf 69827109511223) (lf 84671925010446) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14563877001) (lf 963859941058854942) (lf 14563877001) (lf 14563877001)) (node (lf 4228341815) (lf 7822230227550390878248) (lf 4228341815) (lf 4228341815)) (node (lf 16846119115) (lf 1157554856136638478) (lf 16846119115) (lf 16846119115)) (node (lf 9298289549712696230074) (lf 8707601877799440515098) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319065) (lf 963872585778118714) (lf 1319065) (lf 1319065)) (node (lf 127008023109831) (lf 7822239238048180518958) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105561) (lf 891820489163980868) (lf 2105561) (lf 2105561)) (node (lf 3440913) (lf 11140481062) (lf 3440913) (lf 3440913))) (node (node (lf 103915460010125) (lf 7527055287578597376016) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 9298086856935755857978) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 9127215112) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539273) (lf 1126008766681628722) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 40134926082057) (lf 3375457) (lf 9224480030123436720196) (lf 40134926082057)) (node (lf 1450033) (lf 8855364976076177129488) (lf 1450033) (lf 1450033)) (node (lf 5302214671) (lf 8855365006862502707272) (lf 5302214671) (lf 5302214671)) (node (lf 7584194665) (lf 8707754990291166740488) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 810737552788455440) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 8043555122140730982430) (lf 12416639145) (lf 12416639145)) (node (lf 1761479) (lf 17248092168) (lf 1761479) (lf 1761479)) (node (lf 2039929) (lf 9529868302) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 918828892922937388) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 8043735271623384268840) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 882795691481792545) (lf 14832804045) (lf 14832804045)) (node (lf 69827243728991) (lf 882790193923768346) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 161631833538599) (lf 981897979403911246) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147973) (lf 9371900848231422787630) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 1157559258209747018) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 13288128562) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403045515) (lf 3342697) (lf 9224471026222716846154) (lf 10403045515)) (node (lf 11879686289) (lf 9150296712871999160344) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 9150666036628746534988) (lf 5436465169) (lf 5436465169)) (node (lf 2007283) (lf 8559928838321111941132) (lf 2007283) (lf 2007283))) (node (node (lf 417819) (lf 918823944382414872) (lf 417819) (lf 417819)) (node (lf 138001528610971) (lf 8043708244528061857822) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 1157515273583230988) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 1125977980355887118) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386186381) (lf 981880387217866798) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 7822239236948668891180) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 1318962) (lf 6375989279) (lf 6375989279)) (node (lf 2105599) (lf 9076897047244492931098) (lf 2105599) (lf 2105599))) (node (node (lf 92919941079177) (lf 1117024659922944112) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979639883) (lf 7600959377255090946100) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110232232) (lf 9002641686692668473352) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391797) (lf 134153707094086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112710479093899) (lf 3309941) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950966136882) (lf 6641539521041959993372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1531274456747122756) (lf 9298122900026426048596) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 139104933028053) (lf 891789696731332620) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959279768) (lf 1116982328255512604) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107741) (lf 7822194198753371848744) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 738668412871671822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140467) (lf 9224416950041839468558) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 122606218076303) (lf 1144013272338382900) (lf 122606218076303) (lf 122606218076303)) (node (lf 14228717765) (lf 9371909854331165917228) (lf 14228717765) (lf 14228717765)) (node (lf 761945) (lf 17248977012) (lf 761945) (lf 761945)) (node (lf 3227913) (lf 1044925280483164196) (lf 3227913) (lf 3227913))) (node (node (lf 8560118009301034123400) (lf 7600815242275805528080) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132458688581) (lf 9371864823832450269238) (lf 51132458688581) (lf 51132458688581)) (node (lf 59930564993069) (lf 9076491713382424199176) (lf 59930564993069) (lf 59930564993069)) (node (lf 3178821) (lf 137455463252086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1216014782356914191) (lf 3441021) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 135802505322663) (lf 9371846795140289593372) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416773) (lf 9372081016405773746266) (lf 16443416773) (lf 16443416773)) (node (lf 13798732086666477846582) (lf 9002704740385986658318) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 50029859676187) (lf 1144003926154002462) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 9371765736944066543656) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 1157560353694859278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019293) (lf 91269800181786) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1351717) (lf 1135009371618508858) (lf 1351717) (lf 1351717)) (node (lf 126458200178887) (lf 7600896323561772761134) (lf 126458200178887) (lf 126458200178887)) (node (lf 23757471850) (lf 1044942876494856260) (lf 23757471850) (lf 23757471850)) (node (lf 3408153) (lf 127554489745446) (lf 3408153) (lf 3408153))) (node (node (lf 1062952877965025444) (lf 7379508356586416799760) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871693) (lf 8855401027962940342330) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399415980) (lf 127552476479496) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3293515) (lf 1107996566926999602) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 92919001391241) (lf 3490145) (lf 9076707920249398837318) (lf 92919001391241)) (node (lf 7583703087) (lf 9372026932528314974224) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 9298122893429356281928) (lf 122609439695047) (lf 122609439695047)) (node (lf 140753663525040) (lf 9076707886164538376200) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 26939175854089) (lf 918823943845543952) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622745) (lf 7527082316872943042590) (lf 12416622745) (lf 12416622745)) (node (lf 16577716439) (lf 891801246032773128) (lf 16577716439) (lf 16577716439)) (node (lf 66528305946681) (lf 127552879132686) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 981886983952629915) (lf 981879287706239020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499745) (lf 9372080988917983051816) (lf 499745) (lf 499745)) (node (lf 14832738461) (lf 1157554857613033508) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889951) (lf 1098962979258777626) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1035923583082487970) (lf 1144027565989544014) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 128106595147913) (lf 9150666020136072118318) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098120) (lf 1157559260223012968) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162407) (lf 16375513138) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155085) (lf 3211631) (lf 9076897090125446414440) (lf 1155085)) (node (lf 16174686353) (lf 8043618169236979400728) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 9372062994310682837068) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 7305604284502109274124) (lf 2007157) (lf 2007157))) (node (node (lf 14295670941) (lf 734173611149213724) (lf 14295670941) (lf 14295670941)) (node (lf 1126004373065261210) (lf 9371900839435329765406) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 17248124940) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979507) (lf 9002893891570336563214) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1302559) (lf 1144009973803499566) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 7822320301741961707564) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 13288128545) (lf 17114587355) (lf 17114587355)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075))) (node (node (lf 128105521160359) (lf 1144050655733727352) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 7822338320538517733428) (lf 120410416455883) (lf 120410416455883)) (node (lf 893035) (lf 639585917232857096) (lf 893035) (lf 893035)) (node (lf 3506487) (lf 129755928952906) (lf 3506487) (lf 3506487)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443220149) (lf 9297870667660967264284) (lf 16443220149) (lf 16443220149)) (node (lf 14564368581) (lf 9372026969911710318676) (lf 14564368581) (lf 14564368581)) (node (lf 1135043461982863572) (lf 1107962482066341900) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1261056277933719577) (lf 783715955963707422) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091067) (lf 7600842277067709333544) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 78073983025166) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163867) (lf 9076897040647423164430) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 8191210140627843104910) (lf 963870386754863158) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468220762757857351) (lf 9372080991117006307372) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 16778215457) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195149) (lf 8560172045895129923620) (lf 3195149) (lf 3195149))) (node (node (lf 33538124849165) (lf 6715389541134645952528) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710733) (lf 9372026953419035902006) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 7305649318299359805448) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 1062957271447273522) (lf 3293509) (lf 3293509)))) (node (node (node (lf 113809185431691) (lf 3359103) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 8855401011470265925660) (lf 1515577) (lf 1515577)) (node (lf 1540295950055702615) (lf 9372081032898448162936) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 140204444672215) (lf 738668407570071566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3959676955) (lf 900812295390167080) (lf 3959676955) (lf 3959676955)) (node (lf 8523341871) (lf 7822320299542938452008) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 17248239642) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658288700) (lf 8707610884998695272474) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 160532187643941) (lf 954873083104755784) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259987013) (lf 7600959373956556062766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1157559257807093828) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 137450094542886) (lf 3522841) (lf 3522841))) (node (node (lf 8707709976289488437388) (lf 7379517363785671557136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464516) (lf 9371927876426256826426) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523751531) (lf 137448081276936) (lf 8523751531) (lf 8523751531)) (node (lf 3457357) (lf 1099008059235991602) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 92369178460297) (lf 3195235) (lf 9224434995226674561094) (lf 92369178460297)) (node (lf 3288670225) (lf 6862891440528599253016) (lf 3288670225) (lf 3288670225)) (node (lf 122059683872966) (lf 9372081006510169096264) (lf 122059683872966) (lf 122059683872966)) (node (lf 7986913395) (lf 9224416946743304585224) (lf 7986913395) (lf 7986913395))) (node (node (lf 82209907429036952849055752) (lf 734172511369134104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 8043618172535514284062) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 1157552656710696968) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955257345633878072) (lf 137448483930126) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537051025421) (lf 810743601377476654) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 8855220876281263800364) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 17248337958) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099733975230) (lf 9002893898167406329882) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 1135023665269669972) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 9372080992216517935150) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803303) (lf 1157560360003092588) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 111063828348996) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 9224480052113669275756) (lf 42334217805837)) (node (lf 7717953587) (lf 9371873814539030609944) (lf 7717953587) (lf 7717953587)) (node (lf 16309215445) (lf 9298140911126400680014) (lf 16309215445) (lf 16309215445)) (node (lf 68727597867061) (lf 9395650572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14228553880) (lf 819744752848519196) (lf 14228553880) (lf 14228553880)) (node (lf 4094124077) (lf 9298140884738121613342) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 1157533965281181708) (lf 16711885001) (lf 16711885001)) (node (lf 68727732068411) (lf 8560181040999756775438) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 10551960966121102983182) (lf 918833290969448500) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 46734412161093) (lf 7896125292435443646508) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 13556596769) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 9150269686876188377104) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398221003) (lf 9371900851529957670964) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 876619) (lf 8707502788712033533960) (lf 876619) (lf 876619)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918828891648401546) (lf 3506553) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772796967) (lf 7600842270470639566876) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482325) (lf 9372026971011221946454) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982617780) (lf 9224434963340837355532) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1515673) (lf 900809546275553310) (lf 1515673) (lf 1515673)) (node (lf 12684992669) (lf 9297942731852075089960) (lf 12684992669) (lf 12684992669)) (node (lf 14967070875) (lf 1157533965415399438) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034555501134042) (lf 738675004639838234) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270361) (lf 900822190994817082) (lf 270361) (lf 270361)) (node (lf 179226167328839) (lf 7822230230848925761582) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 108860308766770) (lf 1826977) (lf 1826977)) (node (lf 3211535) (lf 9224263839749136498724) (lf 3211535) (lf 3211535))) (node (node (lf 90673421238059478307602444) (lf 9371720687753653223440) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 9150485882748046737466) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 91268592222216) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227975) (lf 909835981346619442) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113810124955787) (lf 3506559) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639543) (lf 9298140883638609985564) (lf 8120639543) (lf 8120639543)) (node (lf 1777879) (lf 141300800765985) (lf 1777879) (lf 1777879)) (node (lf 136905775308983) (lf 9224110705267177717774) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 87421711769739) (lf 1080956280485314600) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325087) (lf 7822338313941447966760) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1157552657918656538) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 107762474844186) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 94569275629730) (lf 1135017068199903304) (lf 94569275629730) (lf 94569275629730)) (node (lf 57729259986953) (lf 7822338317239982850094) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1044943976006484038) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 1062940778772709414) (lf 3473693) (lf 3473693))) (node (node (lf 97318524477583) (lf 8043618164838932889616) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097415308) (lf 9298276008120105762874) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523751471) (lf 1062924286098292744) (lf 8523751471) (lf 8523751471)) (node (lf 3424597) (lf 1126034055449444402) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 22541666230281) (lf 3391835) (lf 9224434994127162933316) (lf 22541666230281)) (node (lf 104465417232526) (lf 8043681215233716191248) (lf 104465417232526) (lf 104465417232526)) (node (lf 5302214727) (lf 9150503904843137646664) (lf 5302214727) (lf 5302214727)) (node (lf 1648379043382935598) (lf 9002893888271801679880) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 927837190414786698) (lf 756694357259911184) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639529) (lf 9372080982320913285148) (lf 8120639529) (lf 8120639529)) (node (lf 16577716439) (lf 1157502079175065608) (lf 16577716439) (lf 16577716439)) (node (lf 9150697582724241866934) (lf 7453232281387094294542) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 120409073885339) (lf 819749701120606252) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 9150512894450206359592) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 747687706754334756) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 134150754304026) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1324087980348211239) (lf 1135019267223158860) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877768) (lf 9150512897748741242926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 1157562556476244038) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 9224254833649393369126) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597722763) (lf 3178857) (lf 9076861044835752968266) (lf 9597722763)) (node (lf 11879702673) (lf 6862900447727854010392) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 8855401037858544992332) (lf 5436465229) (lf 5436465229)) (node (lf 8255332403) (lf 6124958620587021942796) (lf 8255332403) (lf 8255332403))) (node (node (lf 792721505079378060) (lf 819744752580083736) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 94905178124558541550665754) (lf 7600977379558972555294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 1125988426656464904) (lf 5973385241) (lf 5973385241)) (node (lf 136905641107641) (lf 1062927584633176078) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361549) (lf 927837191689322542) (lf 10537361549) (lf 10537361549)) (node (lf 1548465) (lf 7822230229749414133804) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 1157559255793827878) (lf 8523604055) (lf 8523604055)) (node (lf 1056893) (lf 9224263834251578359834) (lf 1056893) (lf 1056893))) (node (node (lf 89464347826477860678565896) (lf 1080983768276009050) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 1157562559697469558) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457325) (lf 111063962566726) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95117487743115) (lf 3506545) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661834789) (lf 9372062965723380514840) (lf 33538661834789) (lf 33538661834789)) (node (lf 16242131156) (lf 9298276019115222040654) (lf 16242131156) (lf 16242131156)) (node (lf 13724918087124272185396) (lf 134149814779916) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14429905055) (lf 954852741669879836) (lf 14429905055) (lf 14429905055)) (node (lf 8389107765) (lf 9372080983420424912926) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195851) (lf 1157560353560641548) (lf 67626341195851) (lf 67626341195851)) (node (lf 67627683373115) (lf 9076707889463073259534) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 12819095707) (lf 1080962877555081268) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 8855364991469339918380) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 15838748780) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034123428) (lf 6420223621556246741008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 8043618185729653817398) (lf 1679437) (lf 1679437)) (node (lf 137454793089226) (lf 7231817306008113594376) (lf 137454793089226) (lf 137454793089226)) (node (lf 3506497) (lf 137454792163436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368581) (lf 9372026973210245202010) (lf 14564368581) (lf 14564368581)) (node (lf 66528440148023) (lf 7231817309306648477710) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 981874339568369694) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 7379517376979811090472) (lf 4228341807) (lf 4228341807)) (node (lf 14698504347) (lf 1098956383061966862) (lf 14698504347) (lf 14698504347)) (node (lf 9372076526007534436538) (lf 9002749782979330211866) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319057) (lf 981886984287633466) (lf 1319057) (lf 1319057)) (node (lf 117661570236615) (lf 7896026214343152943150) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 891820487016497220) (lf 1777825) (lf 1777825)) (node (lf 3457297) (lf 107763280150566) (lf 3457297) (lf 3457297))) (node (node (lf 130304812884133) (lf 7822203192758487072784) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9371873833230728282170) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 107761266884616) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162443) (lf 1044946171204288562) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1188989885655154697) (lf 3408225) (lf 8560199086184591867974) (lf 1188989885655154697)) (node (lf 3288719405) (lf 9371873810140984098832) (lf 3288719405) (lf 3288719405)) (node (lf 5302181903) (lf 9150512912042392404040) (lf 5302181903) (lf 5302181903)) (node (lf 111225898279994892218925104) (lf 9224263824355973709832) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9346855575561) (lf 819744752043212816) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639129) (lf 7379481342685233922078) (lf 12416639129) (lf 12416639129)) (node (lf 2023639) (lf 882794046778015752) (lf 2023639) (lf 2023639)) (node (lf 66528440393833) (lf 107761669537806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073868939) (lf 927836092177694764) (lf 120409073868939) (lf 120409073868939)) (node (lf 516153) (lf 9371900844932887904296) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 882795695575695396) (lf 16980353237) (lf 16980353237)) (node (lf 8523833407) (lf 891797393312727066) (lf 8523833407) (lf 8523833407))) (node (node (lf 100617059377319) (lf 1080977171206242382) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 9150548926545760272430) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 1157560357721391178) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 13556596786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 9224480033421971603530) (lf 13624270987)) (node (lf 16174686381) (lf 9297870665461944008728) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 9298239989218691383372) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 8707502790911056789516) (lf 16846348531) (lf 16846348531))) (node (node (lf 12147990681) (lf 927831143637172248) (lf 12147990681) (lf 12147990681)) (node (lf 104466222637210) (lf 8855364983772758523934) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384981) (lf 1157516373094875148) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 7453367389375915655182) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684861581) (lf 1080959579020197934) (lf 12684861581) (lf 12684861581)) (node (lf 1515681) (lf 9371765739143089799212) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 2105394) (lf 8523603999) (lf 8523603999)) (node (lf 2105597) (lf 9224470999834437779482) (lf 2105597) (lf 2105597))) (node (node (lf 128104447402149) (lf 1135039058432458864) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246156383649867) (lf 7822320306140008218676) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117020816129196200) (lf 6051171642093026263048) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424565) (lf 135253218738246) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552835723) (lf 3211639) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950966136868) (lf 6862900449926877265948) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1531287651155116117) (lf 9371909876321398472788) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 139104933028021) (lf 1044912086343630860) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14362787992) (lf 1134996726765027356) (lf 14362787992) (lf 14362787992)) (node (lf 12685107381) (lf 9371720700947792756776) (lf 12685107381) (lf 12685107381)) (node (lf 14832853195) (lf 9529729038) (lf 14832853195) (lf 14832853195)) (node (lf 140204713140459) (lf 9003074035555431710734) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 122608365592731) (lf 837769597188259894) (lf 122608365592731) (lf 122608365592731)) (node (lf 14228750533) (lf 9372026947921477763116) (lf 14228750533) (lf 14228750533)) (node (lf 761937) (lf 16509747233) (lf 761937) (lf 761937)) (node (lf 3293449) (lf 1098968476816916516) (lf 3293449) (lf 3293449))) (node (node (lf 8560118009301034107016) (lf 7822176171160722800656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710789) (lf 9371873831031705026614) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 9224065665972369047560) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 891820483057057842) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1216014783430770703) (lf 3473789) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577454263) (lf 8043699236229295472668) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 13798705064518622036022) (lf 9224065669270903930894) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 3959660571) (lf 783718705078321192) (lf 3959660571) (lf 3959660571)) (node (lf 4228309023) (lf 8043618178033072422952) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1157562552718147598) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 747682203894595610) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 29140078370853) (lf 1144016570873266234) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8043618181331607306286) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1044942874347372612) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 129753513033766) (lf 3424537) (lf 3424537))) (node (node (lf 1062946280693858444) (lf 7527082309176361648144) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960629957) (lf 8855419042361449857082) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 129751499767816) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3342667) (lf 1126010965704917042) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 110511187435657) (lf 3514795) (lf 9224281872839343685702) (lf 110511187435657)) (node (lf 3288703017) (lf 9372062961325334003728) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 9371909869724328706120) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663492272) (lf 9224281838754483224584) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 44531361898505) (lf 927831143100301328) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622837) (lf 8043591150937750011934) (lf 16711622837) (lf 16711622837)) (node (lf 16577650887) (lf 1157533965012746248) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 129751902421006) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983818403978) (lf 1080958479508570156) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 466993) (lf 7379481350381815316524) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 11140382753) (lf 16980353181) (lf 16980353181)) (node (lf 140204578693311) (lf 1107970178647736346) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1035927981128999074) (lf 963886879429279828) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 9298239972726016966702) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098088) (lf 1157560359734657128) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211559) (lf 16509747250) (lf 3211559) (lf 3211559)))) (node (node (node (lf 24740957921293) (lf 3244399) (lf 9224471042715391262824) (lf 24740957921293)) (node (lf 32439284441139) (lf 9371846792941266337816) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 9372081008709192351820) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867123) (lf 9224065668171392303116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12080873624) (lf 774708756574732316) (lf 12080873624) (lf 12080873624)) (node (lf 137451571470490) (lf 8043744273325080887326) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368585) (lf 882794047046451212) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 9076680867865308987406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 819754099167117364) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 7896107278036934131756) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 13288874054) (lf 14967070879) (lf 14967070879)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 128104447402121) (lf 1144052854756982908) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813212455051) (lf 8043699249423435006004) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 7231763262812585050120) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 134153975529546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154597) (lf 9371657643955939688476) (lf 16443154597) (lf 16443154597)) (node (lf 16443449557) (lf 9298276022413756923988) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982863540) (lf 1125976880844259340) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330573028833030774792) (lf 810737553727979550) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058221) (lf 7822203205952626606120) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 882794047180668942) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067032763) (lf 9224470993237368012814) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1318945) (lf 1080963977066709046) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 7379508373079091216430) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 17249026170) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 9224254832549881741348) (lf 3244301) (lf 3244301))) (node (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 9372062982216054931510) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408012) (lf 7453223270889304653832) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342661) (lf 1098986069003108402) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655861) (lf 9298122869240100470812) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856315822150) (lf 88520082333708) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204444672183) (lf 8560027918612425900046) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6107160603) (lf 918826693899681832) (lf 6107160603) (lf 6107160603)) (node (lf 8523341855) (lf 7896107275837910876200) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 1157532866709061658) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672121417788) (lf 9076545766473557393434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 160532187676709) (lf 963880282359513160) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1157560357318737988) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 882796790993535014) (lf 3375389) (lf 3375389))) (node (node (lf 1433647) (lf 7527091316375616405520) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 9150666026733141884986) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584178255) (lf 882780298319118344) (lf 7584178255) (lf 7584178255)) (node (lf 3490125) (lf 1108015258624950322) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 109961364504713) (lf 3228003) (lf 8707908148962381332554) (lf 109961364504713)) (node (lf 7583703081) (lf 8043483061248158040088) (lf 7583703081) (lf 7583703081)) (node (lf 999912930287337614) (lf 8855365009061525962828) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255348851) (lf 9224434961141814099976) (lf 8255348851) (lf 8255348851))) (node (node (lf 79724190736521) (lf 734173610880778264) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 9297996769550045495326) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1157554855733985288) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 882783596854001678) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237069837) (lf 819750800632234030) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 9297942734051098345516) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 882796790993436705) (lf 6376087631) (lf 6376087631)) (node (lf 1153061709118423230) (lf 9076680874462378754074) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 57727112241189) (lf 1144030864524427348) (lf 57727112241189) (lf 57727112241189)) (node (lf 972888033719779464) (lf 7379517383576880857140) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108608430249) (lf 1157562559026380908) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424553) (lf 129755526299716) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1207006483456327693) (lf 3408241) (lf 9224480056511715786868) (lf 1207006483456327693)) (node (lf 63225878470707) (lf 9371900836136794882072) (lf 63225878470707) (lf 63225878470707)) (node (lf 16309248213) (lf 9371927887421373104206) (lf 16309248213) (lf 16309248213)) (node (lf 66528305913909) (lf 107761535320076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14228553884) (lf 837759151358033948) (lf 14228553884) (lf 14228553884)) (node (lf 4094124061) (lf 9371927861033094037534) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 1157536164304470028) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 9076689875064563744782) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551960982613844549658) (lf 927840490224205876) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1459212463857270853) (lf 8043699245025388494892) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 17248632906) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 108862657576996) (lf 3416479) (lf 3416479))) (node (node (lf 128105521160357) (lf 9371648630159615164432) (lf 128105521160357) (lf 128105521160357)) (node (lf 981897982156300426) (lf 8855419039062914973748) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8255266891) (lf 9076437670186895654920) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 135255500439656) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828892453707914) (lf 3187075) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 9371729701549977747484) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810645) (lf 9372062999808240975958) (lf 1810645) (lf 1810645)) (node (lf 2023543) (lf 9076897039547911536652) (lf 2023543) (lf 2023543))) (node (node (lf 1777817) (lf 918823944785068062) (lf 1777817) (lf 1777817)) (node (lf 16980091053) (lf 9371729708147047514152) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 1157536164438687758) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134010) (lf 7231862351899992031258) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270353) (lf 918836589504331834) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 9371756733043346669614) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 141302814277682) (lf 1810649) (lf 1810649)) (node (lf 3244303) (lf 8560199067492894195748) (lf 3244303) (lf 3244303))) (node (node (lf 97318390243469) (lf 6641611572038928285712) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 8043699252721969889338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 7231871349203642138632) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293511) (lf 1044943972181000242) (lf 3293511) (lf 3293511)))) (node (node (node (lf 113811198697611) (lf 3539327) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825639465) (lf 9371927859933582409756) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 141302814277665) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 91268994875406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008792731) (lf 1116985077504344104) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 8043699242826365239336) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1157554856941944858) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245757) (lf 108861986488346) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 98967322140834) (lf 1144024267454660680) (lf 98967322140834) (lf 98967322140834)) (node (lf 44535120437257) (lf 8855355985369596788782) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1157552660871446598) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 1098969576328544294) (lf 3490077) (lf 3490077))) (node (node (lf 105015105872015) (lf 7527172381168909221904) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 9372062984415078187066) (lf 1695823) (lf 1695823)) (node (lf 7583948847) (lf 1098953083654127624) (lf 7583948847) (lf 7583948847)) (node (lf 3473749) (lf 1126035154961088562) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p32897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c39e834483f31cb43988bd7179212a43998bd5086a1cbc8b285c917b21c8c19a83230c7a0a0c6ca869d0b52160442b8d270e82210430781f904062daa3d3c7330e5e17842f585ed0e5a1cc45eb8bd912b60cc43d39162a2cf43ac5d347a78e621cbc2b2862d0caa15ec1a3859f0f4e0e728b2c5e10e5a1cc45eb873317aa256c39785650b16163c2c68aed1792459431685ed0bd619543d383470739458e8759162a2cb1cb43988bd70e5e1ccc5ea858f15da0cc42f085ed21d61cb43988bd70e5e2f648b1cba722bf18f46a6515190b221b28a7c72d0e622f5c3998bd50b1a2f242c78aed003643cc05e47758e8e1dd23d3c7310e5e0cd4198857b0cae161c0bc81c68bc31724396873117ae1cbc5ec895b0e46453c0b687a7174e060431e82c7050617841278bcd0f5e13fc3a0886d0df11e9e8a791510f4e170c2b7872d0e622f5c3998bd50e5e2f646a6863b17a2457c89085f302f22bb42d591618b1e350a8afc72d0e622f5c3998bd5179216a48aec58d1a8545462ba9140a29f453c2e185750e661cc43978561066a0cac0f585f307ee45442368654a2a345446a6514f8b861cb44ad905b229d340e07986bf1a054546396873117ae1cbc5ec8331065645423d3c0350b921cb43988bd70e662f543978bd912b605b40f48b2f0302086c16581dd0f4e1d0c3be8d4d0c762f4405980b5146629840ae915b8a0604928accda11aea368c3119157868245562b687cd22a7217c40d51518c7a09645d3514f8e5a1ccc5ea855b066a0c8c103842316d617fc5e7514d840e06628a5c6330561451e319914698571ccc3988c2b0b9e318a8a4c02d023141ee1e8907a8e93217c3a451478e5e1cb4857c6dd09d21ce23cec79d215e0d6a8a2c48d06d9450e0168002a2831cc439782570cad44fe396853f0ad144f62858105026544ee27b851d226d44e6115817903891a6e24f872904fa0bb433383190d3644343e15137a216049289ac3230ab60552081c103000544062aa910108a544ce2aa871310ea2032892c1630a164492898c7ad049d44be0b182d305f20ce2821c32d063a410a896c62b0af544ae11181f0a2530d1c1cf51278052000a892c5330ad14456299911f222a15a41da84b7069d32de65b8cbb0671448e2ad855d067144861a3850d07ed18663998618a23f1414283834ea23b1f0418c511b8c1a181a88ad1150ad12a8e22184450c6613b2547caa300d2019c5474aa3954601945ba511982f2073a88bc16902d6071288ac38b083d1a262e3857a8d0b1a142b88688a22700a402c51118c5e1a02887c7250e52291a40cc74710312c4e3928729162544363a08856a21715543bc886b101d2b4657682f515a144162789104a21321ac3d251058a3a4412883c1630a2a015c099510589361554881c44d2203203c87fc86b0ff520563a288150aa91fde40b87f690eb21dc43a50fd897a1aba87dc2a51f1543e62528452a1ef17042f850f58b4e1ac2516ca2f0c7a28b286bd0d70f4d32b62e085ee995708ac16b8179195a32ac19c50f384560b5c0bc81eaa1e30494127877b21df21643d750ed8c5e15ea875c17921d30b5c12c50e7868e0e92872c5c10af5438e6978d2d0671438668c8d1d0671437e17c82aea1bb05a412881ab02fd1d763ae88610fd121964058864a13715b484d8188a1b701bc86cc7dd0ebf21443af47b790ee1eda86bc8450ef943563938503063204943e090d390d61de2868c319108621143e250cf88c6111a866c86b107d218e4288862a19721dc401482f90be20ba864c2570301431e399872f0e5a312c2fe8c42a18b07ec66950c38c3e15b2860c631211d1e6e3cd83588fbf202c3ef50bf88de034285ec18902ea42ee8458794a173118c85bc0db01711cf639e87d6a16b41cc1ac50b38e7a1e72858c79d06ba42be39e87e0a15b123406850a78812429a855c7330e6216a42d5836f03360d640c4879b8fbe202c3cd50a986de0dd41a58d76a14f16e4830d0610ad9429642887eaa14716d42b650a18e7a1e4a84cc7330e5e426284fc3e7069d42762b6909b8f2e218440e509987ca17aa84bc19f02e942560fd818c8e731ce4397872d0c66417c36f5093880e3612848c37506b1423e398872d163d423639987310aca15fc1cf85b0a117217c3c6508990be1d4a843c463017d1cee39d83b0a10b411c3f550838e621cbc23286548f5720e43d55081813e009c043507f8b7a34fa83ec66917354186411905707652c76399872f20c22c7283dc3b120e341ac1a0505790161fb239dc7ed0ada1cec41147398e5e1cb42ba85c10b8a417c3708d491a7e16cc2b79057103e1ce43f584c307620ecc1e383cf07fe101c6998d3b069e10ec1b650579a7e130c2d985750ade1cc439690711a9a415c6a9868120ce11bc69d9079880e41de1d9907586ba41ce82887e8a0e31cc4397865508961184699906f879e41b61d8834520d71f9c834c85f0f99419e398872d09161a02832c19b0311418e12d818ca0c31ccc39785d30baa2e5a58fc48f0d012c7658f85cf1639417e191832b055d41762bb905b804e000a82cc3cf0689415e30e856ca0ab15b41ae9053903a414643087daa09f207c2b64b5b8e621cbc5ad8b870c7a2e22826cd83080e3632825c57520931234224504790a2207a822c8610f2d410e0b58200a0830cd4198818f038d) (ReplayFast.packedGroup 6 0xcd4198832b227205e400281f522ce154e01a872d0e662f543988bd709fe2f242c684a9086a1c8c144869d10ae1d0409c815d0eca298402889fb0442027209cc0350e5a1ccc5ea873117ae13fc5e4858d09521cbc5ec87230aa604e42e789fb00aa2f320b8c6351536112c396873317aa1cc45eb84ff1792163425481f90e5e2f642b08d930ba2173c5978bcd179e0ff401a805500ae27ec5308139050e0a0c5768ba702f205c25e7c46d153713fc1a6872d17a215840fc872d0e5e2f643998bd509fe2f2454d8bcd07fa0fd4015914e9537173c19e8d7289ff3204002856515360e8c2c58bcf06761cb43998bd5193e2f34218872f17b2173c27f895b0e460cdc19a8ce5006a0f843f8873f107e183c11089fb22d7416c0544a9b953633963968c9f179a32040028337066a33925e7c72d193e2f346408005066e0cd45e78ce5815645fc4fd4bcf990200142b2839f153745ac396873317aa1cbc5ec8c9f179a173c640800503f20cdc19a8029004e44d40548ce5153627ec0338bcf06be034264fc1f90e5a256c2b0917d0e5a1ccc5ea873117ae327c576858f050e07e43978bd912b61c8c2b08bd10c76129427d869d10aa1cfc3fd8453067645e264fcc9f03f246046cd856123160d1c8c383fca3171cc439791898c5a19528c3c1f90ac20d1c1fa802b22d546060fc872d0e622f5c3978bd912b6158431d8bd122fb0d1c8bc4c9f83f21cb44ad8561193e45e61fa83fd22df00ac001516b8e5a453e4ad800282731cbc3968bd9059a140c3998bd5087208840af873117ae1c8c19b869d10aa215c39f87410ef21d94408812301321554073813900c644d454d4c9f8e5a1cbc5ec91790e622f5c391833b068e2f4431d84a509f6327c2c5869d10aa1cfc3fd8452993f1cbc3968bd9068e2f443988bd70c761ccc5ea8c81000a174459783350662073c0bc865d0c1a3652640c1f90e5a1cc45eb873317aa1cbc5ec8565066a0cc4640858b0b1e2bb48a78c9f074a073c2e885cf165e2f340bc8347174e197431e8ca0a29f1cb43998bd50e622f5c640858f15da45ac8b7801b003228cc4fd815d095a10e48a78bcd22fa45fe396873317aa1cbc5ec85cf03f20cd41958cc3007607c4597514f8e5a1ccc5ea873117ae32042c78aed003227ec00d8a3322de45ac0fc895b0ac20cdc195917f07fa0fec1a39181229e2cbc01b8a61230b04cc8c1c03100054606397872d17b21cc45eb8bd10c7607e43998bd5066a0cac6618cc50ba21974597817903e945fe396873317aa10e43988bd7095a05748bec03522f702748b6c7650e821dbc06b5169809a000a640c1f90e5a1ccc5ea872f17b2158464085d10b9e2cbc5e6917922da45a41fe803500aa015c4fd8a6102be088428182cd22ca1d8c39f8779024945e6396873317aa1cbc5ec85cf179a174459781f90e622f5c4ad833506560a1c1418aed174e05e40fa9177809e000a8b6c72d0e622f5c5e884a50e5e2f6431d873317aa32042e78bcd0ba22cbc0fc8723066a0cac34e88570e821d948b68c9d211a32844fd82210cba19548b2857103ea05e42d5516d8e5a1cc45eb8bd1094a1cbc5ec863b0e461a7442d87430f42215c3a087650e662f5464085cf179a174459781f90ac20cd4195916b22ca0ff40fa839b02da36540d3865d02f22bb28b2c03500aa27ec0af9164990307e4396873117ae1ccc5ea872f17b21c8c64f8d93072a0e6c8b5916d10821d0442b916f19022f4431d84a50d393206396873117ae07e464f916f1b260e541cd8d731b020dbc2258c81093e45d61ad9173868645c683487d8a2df0a1c1448aed003628ca640c1f9193e364c1ca839b0e5a1ccc5ea916b22da21043a088570ede32043988bd70e5e2f64391869d0c7a2e9c06b9166a2db07e4396873317aa1c8c2b0855b0c1e10c42158439179a2f3c4fd83fd013e10928b5c21f04422bb400c89faa2d307e4396873317aa1cbc5ec8347179a173c64f839b1b25459621c809ca2b3088430750838eda03525e9c2210872183a2f0c2c70df1154e16685030d3a1be442a836390d621a20fcc72d0e622f5c0fc8aed050e1ccc39785e10bd617b48b28bd90e4645645e8908322d20d8c34e863d174e154c5e9908d13f6001c8b3c0b31465423619b833522cd2f4e3998731193a118c84685aa8aa71cb43998bd5043e1cc45eb828722ca17243918005034e1e7c3d087410e8621043b8860f0aa610d421c80d9179227ec00b8a3286c71c8c397872d17b21cc45eb916503f22bb4143915921062f443998bd5043e17842f585c912b615942a8849f0952183c5e98bc9108210f41a387410af61e7c1b181a7000a0e7a8b4c72d0e662f5410f873117ae0a1c39785e10bd617b48b285c90e460cdc19a885710b61d043a188410f42183c0d38439000a27ec8b3c0550155456631d84a509f61a7422790ff10a9420e0fc87330e5e17842f583c70bda07448b2872d0e622f5c5ec8bd1210611942318d951ae218f485d8344a1071cb45e8873117ae0f1c3978bd90e6616ac2be85b10ae20dbc1a39083048a18f432b91471b4616ec8ac5083a2c6420c8a38d751af216ec861881b0e6a1e340bb5163867e42ee3eb8b6ba14205da0fcc1f90fab18b484147a7a176062a3c9c7910e7b202c3ea41f98e5a1e9c399872f0bc217b419881f922cd05c66898d7102e2)) (q (ReplayFast.packedGroup 6 0x1cb46388a45162230642c9800d19392aae2e785d5169d29c639987310aca0cd419881c5073e16042d44a3988da0d3a505c2710d091ebe1cd834a8f270d143c981748ef71ccc3988581036e16aa1c4c33507121cb4530872f186e1ccc618832b03ea1dea3d2c007193913fe1c48a6109fe2984396872f186e1ccc618877b968a17446a4459fa0a615b21c4c77b04ae1cc43968c350e6630c42cf8b010b1e350c3968731186a1cbc61b8d4d0c7630943bd83890e6630c42cf8b01043e0a1c01a8a61066a0cc4191869b0b5615f41018b811a921bc405a827314e204e40ad82ed21a91dee396859f131205fa2cfc389006a05b43968731186a1cbc61b873318621c8c2cf8c0b095210d42c6877b168a05e45dc863d058e0a0c34e88550e7e44c23bdc21b0ba20b2c0ee860f219a1e922cfc389006a05b4396872f186e1ccc618877b000a0064505815f044210e404e87630e7e1e942cf8bb902f22d142e882cb03b9167e396877b003628e400c8a0b0e6230d43978c370c7a167a3bdc3890e5a1cc461a872f186e1dec31e863b177230940bc80b5066e0cd4030805f004e02a23bdc389006a05b4398872d186a1cbc61b8337066a1dec50580a9004e1ebc538805f0a060b340bc8bb905061f360ad90f08f5f0e24530872d13121cbc61b8733186201443e6477b94c21cb43978c370e6630c43bd8179168a174412b8d9a8ef71ccc3968c31087208840af8389006a05b43988c350e5e30dc3918bb9058e0a0c2cf8a39049e1eb43d7873f0e821d8c3e0877b01320c64555915b14e12aae03187310e5e1cb419b8127016244d432e8aab026e34022cfc7310e5a30d425682830e5e30dc163815f02da093c3d6873f21050e260b687310e5a30d43998c310b3e16342c78c0b16021e5c505838902be2f3c0bc8bb90e621cb461a82830e5e30dc16387331862163c580858d1816298412787ad0e7e1db45ea8005003628e45ebc4ad01b12f562c58565074a0d3c236860d1b352f3e1c4872d0e6630c453089890e5e30dc3e6cb450ba243246cd43898e5a1cc461a87331862167c2c68c0b0b1e2c043cb8a0b14c21cbc61b863d0c762ee46128179168a0e2405a8a708f2f0cdc19a80190155167e53087310e5a30d43978c370e6630c42cf8bb90f9a2f3c0bc8797168a29c42e88d9b016a18ec6124bcf8e5a29844c48335065607c40be47cd8e5a167c12b8bb88f2f1cb42cf8bb9179e29843978c370e6630c419b833502f207045a280ab0712282a34dc7330e6216040d785aa8b3f2f3c53087310e5a30d43978c370e660cc419182450c7a167c6cd86571ac215c431485ab1b3a06bc2e5c7371a49167e398872d0e5e30dc1228bcf0e6630c419883230b96167c32b85710c3618a42d585a9035e09cc09c856d06de091439787310cba112c40d87350f9a0cfc11c846d1ab1167e396873318621cbc61b85cb0e6230d414182c70c7a09145e7816d13121c8c3cb824b0f5a1ebc39f874110aa21b434e86970a9a12a437a8c0b0c4615b40bf859f0d351e5e5e787310e5a30d43978c370c7a1ccc61885cb0f2e1a6c2b68625218236823cbc331064616042be8d271b421cde139825f02711a6e40e87370fb61e5c40d87350f9a1cc43968c350e5e30dc31e8c83058e2f3c3998c31066e0cd42d585a9033607040d7836f0156349c5058189031608841a0869b1aea0d6c1c68d82979f0cac53083350e5a1ccc618872f186e364c2e881f116892a6e2b69085075d2986398872d186a1ccc618872f0be6298454d85eb0ade43cc2d5916116012a6e397872d0e6230d461b8bb91536457a3d1c7a30be52bb61a0879302e52a6e39987310e5e195c2ba85ea94c31cbc399872d1862156c19a83230bd6170c82e820708462e042ff8c2294671de4435876c90b71d0c42147e5808e000a3d1c335065607aa2a9c3350656000c27f81790042011c0f844ff866a0cac0f64389823607442e8803700c2330a0fcc7330e6216ac00d85a882e3325c6498375193904e6396873317aa13fc5e484350e622f5c2c6872f17b205c459785d10e46086c30788410e821dbc09c8a330512057425480d482e31cb43998bd50e622f5c27f8bc90b1a07e43978bd9066a0cac0b8863d174e0e245e685cf1b2607b4399873102f216c21c4c72d0e622f5c09c8a330512057427f8bc909521ccc5ea8a61071201544fd822122da45921c4ca610e5a1cc45eb872f17b205c431e8ba7027228cc144873317aa13fc5e4858d095210d40fc8561066a0cac1fe81f5067605b40bc838915da1f9410f81a70e8e1e8a0b8c72d0e622f5c09c8a33051205c43998bd509fe2f242c684a9086a07e43978bd90e4615846cd869d0b9e216c5e687430fc629841c4855306760ff2530c72d027228cc27f8bc9000a002484689fa82732a6c396873317aa1cc45eb84ff1792163425481f90e5e2f643918335065632045e780b301622e9c53082c705061a7409c885503ea1cfc0b69130979f2a6c396873117ae1cbc5e78bd8990305c454d872d0e662f543988bd703f21cbc5ec8b2f0ba2366c5e7c63d01662e9a0b8ca9b0e5a1ccc5ea873117ae13fc5e4858d086a1cbc5ec87230c6a05c42d485710cae2f3c597821b0ba20b2c307883f0e7e21a437c8503016a29825e7c1710e621cbc39984ff0b5215c432b85810b6218d454d81f90e5a) (ReplayFast.packedGroup 6 0x366a18ac15b01da148c885812286271ccc3968561066e0cd419583f7077200bc01883b718ce029c0999135188a28545418ac300ce03b466541f9902e1dca0b8cd331a760dd46a140438e661cc42b283310faa0c4c1cf80430b5216c40fc8581227215941cf81711a7634cc1bb8c8c82e31cc43968c1b22be2eca021c56506260e7c3ea80430e661cc43968337066a05c44bf8c191836304c41e8d950c7a2ecc0598a370e862be418a8a0922d602aa3a1c31302e215941cf872d0e62306c3ea883d1b2a18f45d987330e5e0cd419881cf0f4a1d0c2f6483d8ac20c4c3ea85650e5a0e7c0b88731183625fc399872f066a0cc441e81cf191a1d0c2f585ed211a1e940f48a0917660fdc31e8cc5011e33a4420c02f00051d0e39680430aca0c4c1cf8c130e62306c3ea855b0b8610746088743176618f4826474382da1cb43998c190e5e158405a817914da17cc59c815b0a060b341fb821b006a077486b8a848627159418983a30d290c4e189869588c60d32189c0430e621cb4189846318b10c4e2c580430e661cb43918565066e0cd45238b5314c20fcc89480ab18aa313c508815f08720884307883f1082210c39f87410e8621a43b788570f8a308c5de83130d2a29cc144827d147e031409c4a738e5a1c8c06a8a728d2b1cb439184ad0d2a29ce51f80af018603145398ab502720b34177831886271cb43918c23177a317c37c8313059a1a7453984ad18a1317e39687230a9a140c34e8a73051231460578a3e984718f414185e10a9a1a725a9c3c7158b118c1a74aab84e21a0a542c2cd0249291e02187d5148e118c2378444948f162c39987310e5e1cb439185650ae215d42d585eb0bda44a48468c55142210e4110860f107e210439f874110d2215c5428a47189d2a1639687230662110462890eb09ea2ef42f0c63d0bc1291e39687230662127c8758bbd0c7a0a0c34e4a1788da46220b8caab02e235a41be8d7080871cc4397844b008618ec8c48d4c907b1ccc396883d0b1a339241ec7330e5a320460c47a5866a0cc488c43158b1e1e920fcc7330e621cbc2d4856f0bd9010e021831503f11d4e215880c83f307e43a9872d0e6226d4225856107ee158419b832b230a02e23c0c76f10b220423a9c7310e5a26d40fc9169089602e218ac3150e621cb44da804303f213ec2b083370ea62a1416680030f022b1406d883d07ee013c0249113004e44d23c0c7310e5a158419b8335148e00145a983f700621e041db802f199631240538067142d2d4e39687310e6631c401a804f009204945a98a170efa086c21c809d17871d0c3b34a478e5a1cc43998c710e4615942b0855b073e306c2518435107a0fdc01a8027226e107c2968c48907b1cc43968565073e306c018878119ee33e41bb8c888f03039c398872d066e0ee40178c6b226a03b456247538e621cb44da8561066e0cac001804d07ee00c409943158e621cb40ad815d150a291c61180af190619045e1404383f2112c398872d066e0cd41f9834d00860c540ae815f148e285c00b80aa862b1cc4396804308960d340fc83f3062a15242a8849b094e317c523878101ce1cb4398873318e21c8c2b28337066a036c06280c301560e8c09c8ac5142e162c17787528f031cb40218731062a126c62f84a7148e15442a4873318e2112c1a681f907e60f9427d87230aca15842ad8337066a0cac0998a85059a1e0427686b30dee21a439f883f217202ac1d18a170b1645623c0c7310e5a31ac39687310e6631c43918565066e0cd406d80c5018602ac1d18139158a285c2c582ef01da1d4e110860f027e20f4215c8770f010c56398872d008626d43998c7103f20f9419d84fb0e46156c3a983150856155218ac1f906760f94021831507e6158419b832b0a96420c0998d82a1071cc439689b50ab6420c6359085158a14b420e8c48a10b042c00150838e621cb44da855b0a3e148c6248ac5083e01f40014d8389f61cc439687230ac2156c6c18c6b09da1acc22686f722a21ff26c1c44b0e621cb439191050a46317c56280c3017110ae21584391892285c20f807500051d4e27d9102862b1cc439689b506560b3416082cb150a2ffc5a98103220d010e22581f907e60f9419d83c709f61ccc398872f0e460cd4195863b094a114c3fd87fd0e7e1d04407886d0df21bcc18a82cd0596010c32e865504ae15d439ac1eb0bd9010e3918d831b1a33142df9083075e1f9c39a87530085420e20084050aa907e6225834f0faa1cbc39985f309fe112c398872d0ab617ac2b785770b8610746a6863b0c8231245e181f9210635a42038d6a83f31ccc39885650b5616a4879839f03f202e40258002a1071cc4396856506760cf41ce8c1a9aff03645198124909f2184427407b866e0664064807b1afd364e19b836d019601f46bfc0fd226935660d68c9e9a4b00a489a4bd581b6033a555c17107062f522e9c7330e5e1cb455585d318e5172e6b08d9d06620c8c2e54ce58b262c4264fc16902fd325e232865c992735dc1e78d8e9903163c57c4c238e621cbc05880af0cb928de2b283a50e661cc43968a45148e308c51b4c358e5e1cb43988c750e6631cc2b283a5183a16340048c9c98631cc4397872d18ea199c63045d38ba62d52612cb9d0bfe312a555c7330e5a2aaa611c58d02e235c45eac3771afd2f3e39987310b62))) (q (q (ReplayFast.packedGroup 6 0x1cb439982c1066a0cac04a809103d62d3a048c72f0e5a1ccc639850302b6024439f877910d22a1418982c113620cdc19a81d1006e2854053824f00050c4e04a82c10e661cb419a832b09fe0c4c0fa8b4f0ba600f46614313812a1cbc39982c10f450256048873f10d21de4397872d0e6631cc16685030e460c5c2e486f7012a17ac2e186b30e5e1cb43998c73059a140c0ad85610ab60cac19181210562039c5fd84ed14210256399872d0e5e31cc3988c71059a024439f88690a061c8c18b85c90df218ec62a8095058226c41a3831300050c5e04a80910e7e1fec397872d0e6631cc28182c10e6231c42b0831707fa0cec1a38c550c7643e218bc72d0e661cbc63980910e7e13fc3bc850302b60b0419a832b150a00f40f88b4e812b024439f88690ff61cbc396873318e60b3428182c10e6231c43918561183212a404a8c550c761be42e4834d07fa13fc19e8452862317242b08335065600c40f883fb0ba613fa127c72f0e5a1ccc63982cd0a060b0439185610ab60cac191802d005e0fec2e485ed0dee170427682b5146d025604a816d01221cfc3d687790e5e1cb43998c73059a140c0ad82c113621cc46388337066a0cac1918a850242039c1278bc106222854053800300e20abc3e18ac286231ccc396808d006e0c445a7424f8c7a0a0c127431182f202cc012409581221cfc3bc872f0e5a1ccc639850302b60b043988c71066e0cd40558a150622315418b863d17822a1401b8b4f02f202540598bce812b0b043968733066a0cdc0558a150e5e31cc281815b01221cfc3bc8a8500720e241888c550aca025487343178e661cb4048873f0622315443487790e5e31cc16685030e461be42e4872d0e660cd419b82c1015628543978c730a06056c2b08a8500720e2423183fc86231cb43998335066e0b040558a1510d21fec3bc872f18e60b34281815b0e6231c439185610c76129437c85c9150a114c01c833b07fa0e2204bc2cd0a06024a04ac72d0e660cd419b82c101562854048873f0fe21de43978c73059a140c0ad85610ab6025419d834709fe00e4219812307ba039c39c83a7199213b440040958e5a1ccc19a8337058202ac50a80910e7e21a43bc872f18e60b34281873118e21c8c2b28561073e15fc2d58093006e00e45a7838902f20ff45e085c90bc1024e0ad812481231cb4399815b0e6231c43b68091148a12b414480d481230b043968733066e0cd40488a1501b602aa048c72d0e621ccc638831118ba127c40787830e5e31cc281815b05821c8c048830f04fa04e406080db158614a42aa8143012e024c643409190aa1cb4399809117821cc4638831118ba127c04a880f0f821e0c3978c73059a140c0ad82c10e460cac19183191086036c34c866702720304561852905d215545fd82af01ce1f3409e8097190d0256399872d062e087410c8b11169e1cb4398873318e21c8c42180db012a1a72188c72d0e6602445e088550f821cbc63982cd02b60b043988c710e460cdc19a80c3018a2b0c09c827d05de0c6442180db016602ac62a8a15094a087410c869d16222d3c04ac58b0f4902463e087830eda1cbc396873318e60b340ad82c10e6231c43918337066a0a0c2918a450e86152424f8c5d01860314561813905de0c640a18063014e285404a87330e5a0c44048814301862b0a04ac72d0e661cc463887430952306424f8c5d0a921db42918a4505061f043c1872f18e60b340ad82c10e46030c0628ac302720bbc18c8143043a0254588801b190d1f3640787830e5e1cb43998c730a06056c160873118e21c8c19b83350cce04e40608ac30a52155409e80630126029c50a47438e5a1cc43998c7105061cbc639863d0e46215434e876d0a4629143a1872d0e66091408d82c113620cdc19a80db0156285401c8389017e000c23183128e87162c39687310e6631c4141872f18e618f4166850305820cd419887cd01b605b464381cf03462c42291c28302b612b406a42c18e5e1cb43998c730e6231c401a8743148a0574256828914661cb439989b100061cbc396873318e61cc463882c1178218f4025804d169e17cc27f87d50a451f0e0758bfa8f431dc442287a08e8305746bf42c18e5a1ccc51f8b110e5a1ccc5368ac30e6231c43a18a45051212b40ae89b10e5e31cc391832b06460354001876f00521d0415787c317f60b041748319043a085c50a8047169d28fe396873314da2b0c51f873118e21d0c5228289095a05743978c730e460cc43ea90eb169e0b2c06a80c90ede063c3a08b990f860bcc1078318942f1cc43978a16956b0c6406b87c314e721643b74a6d8e661cb44d88a47000528ce5418503150a28cc06a4a618f860c62523c337004e349251fc7330e5a26c400187330e5e1cb419b83350646009c0148a3f040244d45cc8ac300ca2854024804709fe17cc2e98d48947f1cbc396873318e615842ad832b0646009c014802b0e720ad42768cef146f2fec508c6bf18cd215e0ae917a907b315405a8bc09003132463347458e8a20023a1c7330e5a26c4001802700521d0c54188430faa20f2421c72f0e5a1ccc639873118e218ec31e8c5501662f023d9c8770f6520f63968733066e44d4561832b0646340407582af17f51d0e397872d0e6631cc3988c71009a012c27f85f30faa2d3c05885d518aa18ec6cd45238baa) (ReplayFast.packedGroup 6 0x1ec0278395015228640bf820902aa030c0608bd90d0a30c4652808f224e331a104ca5b00f6013c1ca83370e5a1cbc19a80a914320c8c5638065173a0824397872d158e01ec52d8335066e013c1ca80a91432019c625835f01a201945ce818f0f1505fe397872d0e6231d452484ad0512296c03d804f072a0cd419b80a91432057c2bf83510ab60c8c246914501aa3184065876b02aa21dc40184730a3a31b42738422809f01ec397872d0e6231d4048817f0b1e2c5402783350662073c52d872d0e5e006c0e385870faa26dc1958323000645348208a3704b20d7c6c980b682ff013c3ea8d951a261cbc3968331065609646af8249178901ee52d83510e5e1cb43988c750122307421a858d095201ec1c387e3108a1dc40bf8c7f0622292414480d886231cb439780910e6231d460e858d00f605fc06d8c9c82ff1cc43998a6914b501ee397872d183a013c52d87310e660cdc19a8331000a02a450c800b162a29a40e7404f94b61cbc396873118ea024419b83350a9e02a450c87a1009e3074536858d19c6023c53f8cc0809f01ec06987a114b61f54397872d0e6231d4399836f0622013c2bf838d0b56066c0bf8ce919b6004c3a887bd0fae0d041a183c70c7e2f140bc848d10d2174c2f985ca82ff1ccc027873114b615fc2d5838d06220dbc03d80d30e5e1cb44db80030f420cd419b854f015228640b68323011e05fc5238ac7040201945ce417f83361f54397872d0e6231d419883231976331400987510f7a1f5c1a08343078e18fc04a8cab1789013e188807b0e5e1cb44db80030f420cd419b854f015228643988c750122159419883a5039a2c540bf817d0b1e02cc671834f011e013c660431180f61cbc39689b700061e840488335066e153c0548a190872057c52d87d50e6231d439185650ab60c8c34d83a50ede0d7c630849f0ee6055407e81090182042c5438c010d0a31b415f8311011e44ea3b9c69b00f61cbc39689b700061e8419a83370a9e02a450c87d50e6231d40488ac701a209c4188808f00ca2e740c78b1502fe05f42c780b31982013c1a7476f8d36296c2c3807b0e5a1cbc19a83370a9e02a450c87d50e6231d4625836d0186125c5638067062333a4671868f19d901ee397872d136e000c3d08335066e153c0548a1914b629240048007183a2c541888587035e30d43b9835f146e063c064807b0edd1dce19a83370152032c6c9876f948e02e405b83470f4a093a188c72d0e5e0cd419b854f015228640af873118ea12b414480d50ede21643b28773102e211c3d08007162a002460e89b70006024421c822114b61c8c2ad8331064607342c5838d0c1e0c444df8209173a28dc0fd8423005632ba3d0c54f14b61e8434d8a0a947f0e345364a0b8f421234397872d06620c8c4348ca5186209cc5ec48698c6221a23d0c7d519421cbc396873118ea024419a8331193a163c3478b15194a073424b8a0a8a9f05b4397872d0e6231d40488005150629142a78019002e2c54524858f050e2b0c0ae84ad0f4203622a7c7d50e5e1cb43988c7501220cd41918a850b1e2c540d6854f1a4e28fc674454f8e5a1cbc541873118ea0244542858f162a006c52481ad1432057c2a78a45000a0cd419186930d2203643b788590eca026c1048b9d162307ec68e4311806a1cbc39689b70ac2172418883fd150e00e461b4a57962a006c52b8a4895870a1c0d34a8594b62a0c1ca8a85035a036c00e4a8599c61cbc396833506462a12541ca5b0e5e1cb43988c7501220cd41918c1d0b1a29b46718a83004206b4542cd23147f07ec51f4a83866e0cd40538a7f94b61cbc39689b70ab629fc00183670056108a53fc48d14b529b6399873114d315fc2d44a5f8c62419a52dc3350646156c2128207146d1d062038cdc86230cdc2b0832b02660c44001454f800a1cbc396873118ea024419b83350aa2153c21c8431143230dc0538019002e01540298035162a29245aa8a87050e0b243a04a5785122f5a522c0910e5e1cb410f8221162a006450c4a3f84122e7251bc72f0e5a312c04885ff173928ce4238a11902e1da24dfc2210872026206bc15d01ad21a6398872d0afa1a0242ac629108715f42bd483d8a062a143d686f8900315e400147fb891a032a04ac7330e5e025427f47cd871e0d2a3e1c16900051f0628182cd0df204843d6c8710eff205c3bf47a38afe0e923c5c7330e6215fc2d54389871229fc53480f914ad0e261c48aa101da2fd23bcc62d20911db667a8d57054a34ba189c72f0e5a0c4a3a3c72f0e5a15842ad84ed0b8218cc36f47438e8e1e2a39fc02f0ac20cdc19a83fb09fe093c2e980ab00ea362c661836907a20e3c6b945e18e661cbc2f645238ac20cac19b813301221cbc3968523150e174452d4523866e0cd405380910e5e1cb429185d114322e74625803700d232a2291c0910e5a2d242ff8b20849f1ccc39784ff0be6174c12743dda1a2183a1c4c0f301d62afa160c72d0582297a18bd0c51a390b06397872d173a2e4c6818b72849f1cb419a832b198607c412789bf007a2772127c0390076296a048c7d506560b042b083370e5a1ccc0488a83049e04cc4d8872f18e6000c0818311227a2fec6cd8c670d7e368c189c5c10dc5093e396873301222a0c3978c730e6231c431d863d107902562f985d31985010e2e480428123)) (q (ReplayFast.packedGroup 6 0x214440f82091aae430c8a08d4c841315c42b7872f0e5a1b7c08786dc80fb1ccc397856f049e35242f5877307ca34fc195855b064600b403e8d1d0b0e161469d841d1aa6101c16082af04110b0667a8d3f0e5a15842ad8d5709da13243858c3e80fb158419583370f0200b40998cf50e661cbc2b7824f1a9217ac3b983e51a7e16f41e387310ab60cd419181830e72080c6ab82b509da13241d887e910c21f6c03e870b1aa615f42c18d431a76107420383591872163461d407d805a1cb404882c1071217fc03e8c3e877315b48298358849f0cd43c0832b0b9207c43b985710ade1cbc39683370ac20cc419187a5005e00c4669820719ea04cc434824f07721b742918d570e16354c2c2858321c234ec207878a849f334c19a8337014e0cac2e481f10e66093c3e68d3b081e1f8c58e85fd1006431a3e6c733066a0cc419583230afe161c3e68d4321c232340e6860d218a068456d4869805e156c1db842510770d841a547a5866a0cac2e481f1196a15842ad8d3f07f60f541a587a50fc60d8420e47e389fe1ccc39787e3183d1e963d284071a8628fc69d47e38bf62cec2e88c208f031dcc2ad833506620cac191802b004e34fc6698423040e10343f18d49107618346a185810afa1e0241dca470e661cbc5c28aaf188601945068049008e307c401c5d5168d1f8e2b787330e5e1e861f985ea8ee71e840138cd3005634fc3b98d431a661ccc39685650ab60cd41918423040e10343f18d3b073a0dd43ffcb75182217f460647e3866a009c191820706620cac2c385830f0343843c08d528f431dcc6a18d330ade1ccc3978561066a0cc41958323196a1e8469f83f707a217ac27f8d4903e21f8c2c3858321c2080c6a9860d16fe1c2c8628d57005a1ce23f1cd431a661ccc39785651a760e741ba8c091666174460247a58e661cbc2b785eb1a9213fc19a83230c1a101c3018d3b16fe161c10147a18ee6350c398872d066e158419a833106560c8c0178031014e334c09987a50f42081c2078d3b0b0e160c8708d53218a1ce46ab870b17361f543478d4c8f4b15841958337006204cc19a802f014e15c42b787330e5e1cb41db83bb0bd61b740f88d57049e156c212870b0b06354a3d0ccf519a60cdc89a8d431a66159419a8323040e1e2c68e85871a760e741ba879d951e28023c5c337226a0cac19190c50e722a4452e82b501d62db23b9cd330e5a156c19a833106560c8c2bf85810afa080c69d90e11aa61e0465a878b1a7e00bc0188cd3084a431439c840f0ee51e2e39985610ab60e9c20383d1083a0fdc60f84ff0bfa2dea3c0c72d0ab600ac01380291a7e108c66990c50e7210343b9cb8b0e16355a06cc15b050a03623b8c22d014d1dbe2de8607075e415c41d47698a6a1c823b3cb6920fa2e3a3a9c23501511d1e17087068e7f141c2b445d38ca6143c38245b18e5e0a5c32786ac8a9f0b3437b444d896214e42b443e1867a10bc1f044318aaa1d4c0a14215886227a410a8a14886308841098b98824b057c01c850102490e1e0ad82c9006e0492189c72709f6190437c43118c5a11942234095851212b42aa878101a9013e04a804f004e0c4a04ac561062202541fb804f005e0c4a04ac04f0e5e1cb44db83370ac20cd41958c37070e07c45aa8095007a2a1c8a18132870f0244396872f186e10c41c3873118ea1ccc19a832b0b9217cc0f585eb0ade170c2268a190a9e00640e0915d1839153e188872f0e5a1cc463a80910e662c542d5858f0b6111361c38005009e018c397872d0e6231d4048872302be088404d87690ece205c42288470ee22f4c2c6858f14ae30721c3c3110e5e1cb43988c7501221ccc19b8565066a0cac0558a19070e30dc2a781f1089a0e942f58c1d0b8616342d8cd891ae20f44660454f8e5a1cbc61b8b5500760252226c58b0e5a1cbc1c38c37066a0cdc0558a1902be0c44027806301221ccc39185c917a617ac42385c3102e1da44df8d3307a234fa1c3c335066e02ac188804f0e5e1ccc2b2856106560c8c1fb83fd005e170c1c38417010e080c2c38369074a1a6c39a43878b920244396872f066a0cdc0558a19087208840af8311009e018c3988c750e4615941cf8c1d0b1a2f4c42388170ed234cc69d837701350c46396872f0ac2013c189802d06560cdc0138133150e0cd43988733062200bc1c380ab143202440ad80630e46162c2a785c917a6211c40b8769137e00dc5aa8039186e28fc2b28695089a16ac89490f3017d153e2b08335065607c41fd824e889b0244396872f066a013c1898311005e28fc2ad83230b02080c20e8c24870f0e6c2d8834b0b5207041fd856f0e690e163ce818a86230c44189c72f0e5a26dc00143118622013c031872f0e5a1cc463a8091066e15942b0832b004e00b40998a8702b6350c2c6858f183a2c541d18019000a291400d8a19149210e414484ad22da026a188c33b009e1cbc396873118ea26dc04883370ac20cac1a88311183a10d42c684a9070a1f8c42287ff20b6000c660802d19fa04cc543811f08c6113462d4311809e1cbc396873118ea26dc04883370ac20cd4198832b06460e3c6a1858f162a07342c3905b000600b40178133055e30043b6820903e21cfa104c747062505fe2c18a5e809f013c669407b83d60fdc2f9404f94b61cbc39689b70e620cdc2ad83350646) (ReplayFast.packedGroup 6 0x33de20483ae99eb036c00f4ced835e0652674c251193d339682d83fa99c707041ca85ac99bf0dbc237836a999705ac82d4cc98986316c2378c30998f0e6c1a64cc5891a0dac62d839118cd32ee2468c1e995f0a443564cab8986111a425c40910960d62654c3cf1943413c2b690a50e7a32261d884c319113276237835a9913111c2258344990f123462d4c8389d2111a640c48d06d531fe22f844698c311bc6304c738c66111a638c82f103531b631990ce98cf134426d856898c3130c62d4c5f8962111262ec4610889316e3198448836b16040da4c598ada102452241b5836a09940cb4c5582d6449a628c4071535312e3ef835a988b0e048854c3f8d5a16aa61ec68d0b5530ee3ac87d68dc70ffc1b788608dc31b8c2ba86e0986f06740b94c358b3e30c260fc57f183d30c6203835c984b101c1aa4c238f120c62610c4c307651eee3c487ba983f0e341b54c1d8b3e0d6a60cc44b069d30461e78a9a96e345545b84c0f89661ab2600d06b075d2fee1398bf5851e032a5f3c09f00412f9606d802297c70df41ad4bd98d1e191a5ebc40920ea0eba5e9c36f06b50ab615582ad06712f3e26080bc978b094c0c046cd8d9a15ea1f8c3f1069d010604780409783091432c4b699a1a1f220fec02d028a20d404281fd01552b560cd819490d70f3c430d071075d19be34787db109e19ba42fc2d103e12166374860b0bad21460b4912690970ebc1b783c7069521260148127022d21161ea83ae907b10241ae4839802e02a204ac15d012913de0ad883c862b13dc18a48318d662da23e0c15b0f81205e03e90aa901700c456a40d9894e03621f0c4f907c1153e393854e8087010c02747bd8e6243d234ec7290d391a5e39486968247056c091412182b60482389c7250e251a663948698813b057c04e409982be0262307c72b0c1d03560ae80d48deb1c9c37a46f98e4e1be2379c7270de51bde39386f68f13205c3c447598f7a1d623a8c7bd0ea11d3e405874e8ff321143fc47f5908a1fd2402c85910091ff642c87fc900f21ac40347f190d61fc23dcc86b0f7120a641c884a904f2144418475790a21d5a411c86110511d2e430874a9027217c424481190be209a2b6c8230ad915564098554901f20442aa480d901e15523e3c80d0aa90c663e383188f8b1f1418c46098e1616ec304413d82b204f209fc159027d05060ac81408137057c04d414382b2050a3b4c72d0ed1174e39785d28ee31cc487e47478e5e1d1a189c1670ee10b1e1638312937f057c4df4b9d8e562f4a5ccc07d20cd2e4e25b91289723058c89e4b8f852644e25c3c29321d52e1610490c68157059c05540a582ce0292051c167014502a60b380a8814f059c053413382c604ca30bc7330c2d185639986148c271ccc309419382d6064a0cac16b03292dfe2e190988e131cbc38446b18e621ac20cbc16b032d06660b581988e431cb439046af8e621aba356c7310d591aae39886aa8d531cc4354417d82d205f20bdc16902f506060b4818082ab05840aa471f8e5a1c7a38ec72d0e391c6e396871a8e0f1cbc38347058e5e1c12381c72f0e051d4e0b3875290330b74883479f90b21e7a3e4c3190aaa20643e447bf8f7e0c623e5c3190f961f225bdc14501092dd6013809f00b92dce0cf818a906f16fc2db8fb4906b00b441a420b8ada411c41b4205840a0c7c1054b71879e0d025b4c5610ab60cac19184ed05660cda538c44b06851dee34d807d0e661cc42d5877b14e12d9e828878e9037206c2b64b558b7a41da432c4c320c11fb6398872d012231242c68c108d971b2c43287ec969f2a142038cde969345c41ad4b1da0e60eca58ad17306b11e068b88340866f0cdc3d2878096130244399872f16111e06397872d0f012c265f186b918852c1e385809095e705148a44add80fa430250ac07d0e621cb4341868104b611bc40e4a0d8eda28545064adb8c1a360243bc73310ee2b6c2c9858f18192b6e3998731188216446074ad98342062a56ac4e707892b1e397872d09ca1b72429c83910a52b0e399873115aa2e1c2c78b84955f0244624858f16112a463b68a0c90ef1ccc3988876950f1bac0274a85881a103c6bd4a8382ee1e362b691530f1929fe399872f0122319435c8bee90c716d4410481f86ba181c53487dc8d93187c2dd86eb21461b24431881e8fff1ccc39687fe94db1e6c0c64a6990a220da52fd0450f9d29768aa834494b716fc26483b294af16ec82a4a4998922e1c2fe8c40948f1c2c39b4a458fbe0d7251bc72f0e5a2b7c56e86b715b128660a280d0942b0824399872d17c617f45f34a0d8e661cb45b68b730bf62dc2410c8210ad901f603e8a0b8ae6000a500d09d03151cde6a9833506460cc419590e10e6e438a43bcb05160e163457948698e16182209cc7310e5a04e23b3c7330e622e1c5c2858d16e904e63b381390cca198c5b341398e5a1cc43b381390cce2e4241ac145011520964308834903b42c40c648039b42285c6bb47eb904a15b23edc81d0ad91f3631186271ac51e9636286bf009d1e2e36186bd009d1e0619b8c3f0d7230f23b9c3c70e75148e2038d80866f1cbc3968be117ce1adc5f242c1879e33da127c3750681082630185ff012101f62b8856f0e661cbc19a832b0ee61e041278d490bd617b41f283c703d634fc2de807d19a600cc20683af0fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e2e31181391a7e16fc385868f003620843ed8853104619b42cd825b033601f419a8323032e080a5c1d12709d92dfe19a832304052dde1ba83b896db1a3c3354ac78c662b1a5adc5bb0ad9178685d8340842b1f7c1ac41398b86006c399872f066a0cac19185e10bd60fb40f58207005e1f0a00dc01b0b8604e403e87330e5e15ec2f583ed04292d3e0fd8188962323f448085fd11dd2c2649a85fb125d006e396872f0036170409c90ae8037006c6ab4ac3a0ba33ba557c5c11aad2a460b4857a948f0d8c4064a33973a28cc4df47ff8b52350a39bd1550685006e35987ff0272006c03e8ac3141e1cdc0cc8a4700f61acc2b0855b06620c8c139848d089231542764a478d3601f42b28195035a0e9464047ff8ffe096c54887d58faa35323ffc07d03322c243ff865f148d1ffe5848aaf027201f43b3857b0b822d3c3ff8b10969f04e403e87670af6170412d8a911623285c6d14a919612197c5484b099aa62b0e09c8b9900352abe00d8a3f1a851ffe398807d0e5a04e4341801b03321d9c2bd85c10b661a3c30e8a91211a1f6c03e8199155e283c3ff4aaf909e208c03e8a0f030a19ac66f859a94932e5439987310e5a2922548c01b147e350c09c807d0ece15ec2e085b31aae28f46a94a858bf62e5a51ec61f0d1e1c2c18bc66d0413214c410413982721cbc39985750bd60c5c1f283c70c3641fc1048a9b1a7d0c5e18b8d32946f11b41a641398e5e1ccc2ba85eb02720f9400d857900fa15842ad848d228a0dac211834722862a8a09cc01b062e04e40bf8d770e1618cc6bc413980fa04e40ca83170e661cbc2ba85ed0e621cb40278b9b146e18b46ba4a378c6a18f45c38b5e8fff28fc398872d1736024419a83310b1e163456f8d0116f104e6319801b06620c8c09c817f04e504e600d848d00360c5c39787330aea17ac2bc807d0e621cb42b0855b066a0cc41b681390d0a0dac6bb8da71a520e3c1f28a3f194a07342118d970342450c2768a36862f18cc18b4797892e0db218bc32b06460ac418b872f0e6615d42f587ff0af2000c01883b715211d0603e8c80862f006c3ff872f0e6615d42f583ed147a1e5c19d85ed0af201f42b2833506560c5c0f581ad0d361d023cbc07d005e105c043879706d128f603e81950ffe15e44208316941f355c3858d528fff0cec399872f0aea17b42f585790ac245dc1fb4741874a0da41db80028beb17d42b643378fb6208c2cd42b5950a0cda00dc01b0e6601f439885a906de1cbc19a832b0ffe0ad43a0869b03d617cc1e38d3b102f101c2de87a1a16a0eba3a0c01b0e6601f439885a916fe1ffc2de836f0ab6107439787410e6a34ec1ac87dd214a0ebc1e385eb0b8220d44188d568e831ffc3d0840d0e811e8600d833506620cac1918d3b19a6438419bcb11102d0ad6398873300fa006c2d585a916fe156c20e82b5066e07048408a0f218a1e8469d4a0f856a423219bc7330e5e159419a8331073e07141f981e90be50ad63ff873300362dfc397877b07e617ac1a785c11a76156c20e840718aa156c195832320ea0ad419b8d568fff2dfc69f47cd8ea21f823d0c7310e6601f42d583350662060c40b81c521022d3a00dcb7f003634fa3b3c7330e5e15dc3d082148037006c39ac4071a750856399872f066a0cac0b485770e69006e5bb807d0e661cbc19a832b003617042f585ed07e607ac0b48d88821f06b40ca401b958615942ad8b7f083a1d9c3ff83a30b7a1cc43968d3b1a86355c00d810f155d006e6ab87ff00fa006400d810f042a2c441ac819920a209c43e687da842b1ccc3968215000a283a087cb850e660cac19185fd0d6e263c584810f1871283e398872d012231245078a3d08721d9604d8289095a1d9453980d695872ddc2ad8b7f083a350c5618b5b1aae1cbc5c4872d1716249c19583230d721adc5b68b83021f0ad4087800296b7156c5bf841d124e01f4399872f0b8217ac2f6912d1a9a0fcc8798b5a8ecf2dfc2ad841d06de34ec20390a30ece350a851cd430ab62dfc20e8b851a76101c1b785bd0fda17f48518d5721731ad435b9060a1570f1c54d50a38e66263c03e8d998b823626319857a972b082439987310e5a2e542fd8b9a9af736246bd83751ad52dde2b2839d0ab62dfc20e8b769983361c6bc83751b3101ee399872f0ac20cd4195807a997b0cd4198832b0646330465e8375196d420e2e1802b07da0f025bfd0a3210615945bf839d16ef05c43ffc7330e5a1ffc1048b770bf62de2851cb7f0b8601f439987310e5e159419a832b0b5217b42f585ab073e0fb40e081eaa1072dfc841478186ea1e0284cd17106b1420e84183ff02e234cc69d87818f020d62846c33506620cac19190e0a1071ccc39783c70b8617aa3b1c7f10ec541f62e183c0a0ef04cc16c80bca0eb1414276507385ba07c2838c2290c29419e1838154a0cb183463885d899b7335c66d8568990718cc64150558d1e165a829c36f0b5941361809047851e09ca820c2270155365620383ae9b271d643f74d838c1a165433186049b03097c0c54d7f88de35c622584449ac713a48254d5f89d2316a697c0a900b9349e0568e6699130f3c6444d2585ae088c19c4d238d1e166a68ec1692191344e34786449a0741940be4d01871e073267ec22f0c29212e827856d214a1f7c4254ced8b0233b267cc3830b31) (ReplayFast.packedGroup 6 0xcac30684070122310462186930d22175431e86f10c6e2d1c5dd904f0fb607b40bc8a6920a22c1488d8c2504220bd42938c790f910ace2dc801b066a0c8c3308adb0566103466e90811996080a159c7330e620aca330c5b90e661cc4306840705671a24620410d821a35320b8c60d080e3032086c01b1a9234fc021858b00361ccc398872f0aca158419a832b021a285c1fa8d33073a0f3c6028c071666163c0f68af102f2325a086c58b0aca2e5469f8043146e006c2b083f51a660f3c399872f180a17446044043821a0cd419180430ab610745248203040e05ac00d858b0ac205c4672866082e31cd400d87330e6231043068d48821b0dbc3a0404382e20dbc03e83690ab6108c08684c30b1616342c982b300861cbc3968d570dc20cac1919143055d190e6a48d0b03ae32d20b8c17100fa1cb439886430c5e2c7a344c7330e5e310c31b8a9a8c8705c42c5858d0b260acc021836f003601f4398872d0ac2367c6c88cc11b0e16d41a583c707f618c42bd868108de2f5c56141718c861a3c2c58171142e3532330c36f069635ea321c55b083a1634048810d0a4212a402187330e5e1c8c6428d8f1b0a424c1bc90a918860f1c27a876f102a0bd443e8712821b1634048810d0cc2354c086861b00fa423a291c17f1aa50ace3998335066205a40b581c711f904362a985b506de04341e3834b1a7e0f3c699410d8e760dbc00d8561021a1a541fa410d808636442c6836f0b1601f439987310e5e30a41a58d7b06d618cc0bf843b0caa31246c7404386de1cc439786b3008602442a985b70f161ae435b86b50dda1bbc37582b3021a148c321873b23123632321c7330ac2006c1fa881b20d230a4048807d0e621cb4225843f08761a046138663068a35da291c34d08da1cec6c6410d8122006c39987310ac2156c6318bf7185a13b4083810d07f6039c5408ac1006a0bdc297812305831fb43bb42b38f16010c04886b90d661ccc39882b30c862fda159c78b0086024435b86b30ac2156c19583230582039c27682b314fd0b061b78043078e1e2c2a9834b0dd616dc04887310e5e1a24295870d192626141e782c10a4636324c2c091217235aa160c55306de010c1e3878b0baa0d2c04882c10d6a16dc1e783d9197e2a0c01487c31a211a262a9836f078e1e2c1a582c1135e12a421786ed0e46203434490d3130926be63d83cf18f90b061608cfa930b0dbc021855301221e2c35b86ed0dde2614375858b00fa1cc439789af079e35ec6c6862d0caa10ec1b549af812201f439987310e5e1cb46b58d7507aa18b432a812308761a0453a8663192526161e3873314f20d2c09183d907aa35aa344c5530f161bb42548723085e1f1c21588150dd6010c04886b70d721a243c5804301221adc399898501fe041c55c82f7027d26161e385530f161bac02180910d6e1ae41b787330e621cbc53f834b1926198c5f68441087619545f5833d1ae91a2642e86b3003601f4399865f0d320a241418985020e18c44b48688930b1ccc52180af177d1fb6215813e8f171cbc3988733008631bc1b789af0aa616dc2c5807d0f161fb42bd861b0c5a206c41785d7078e0d2c649868f1b1a0f3c6ba47ed8aea1cbc3998043135e01f42bd86b30036171a3c5c72f0e6626bc2db86b306de01f4398872d0aca15842ad817f0c621a042bd864317f21e2c3d2881b18ca20bc21d85d7069a314c19e8d7b1ad20f548538cbd20ba336a321c32b06460ac22a9c01b1a91148e12286290cad010e00d860d0086189c6b0404380860dbc2c685530c1a16fc2b69057003616fc2ad86430a46107485c87ec8c8716fc359832b0646190c85c83b309860ac45cc48778e1619aa418c01b0c461d9e0bf8d9c8c8701f41ff83688aa71634398872f13661cb463a801b0c1a154c3858d9c8aa71acc00d807d0c621a2209cc813103501fe0bc81ec80871634359836f0b16006c03e87310e5e15841958323008635ec6b583f5070632641b5807f18660cf462b843b18d21e941588bfc80ff006c6c587310e5e174437585cf168636344c284ff0d6e30ac21d85530cb9010e00d8d8b06de010c03f801b1b1616dc2c6836f104220a41a6844b0c8611b46c6407f8c3e3292021c6eb146e363200dc139003634fa013c19f0311006e021801b1736009c09c855b084601fc0014027804e0dbc03e8368808734ec203804283fb06b40be4043987207f4021802706de006c0fb87330e621cbc19a832b02e2350c1a583f306fa0f1c64688770fda06b42de876f03d616342f68c471536170435a8d5683fb04e42ad841c8087009c1b7807d0e661cc42d4402780361ccc397833506560c8c0138add008617b42f583f303d61a6c101404395ba009c399807d0e6216a41cd85ab027228fc00d872d066a0c8c2ba85c10406063c34181fd1b1e3644385804283fb009c56e8a3f0e6a1cc403e8733004e2b7400d8335147e0c8c1018aaf0272156c20e82070ece16a41cd905b03fa20c25c5c7dd06b12b7656e8d42804f2b740138d4280f718742b6402780f6006c19a8323040e009c5cd800280f704e403d869b18712b7656e8b8a99df0cd4198832b0646438a5c5cb8b1aae17048a34cdf8b7a1cea652ca171b1931263478d8c98732dfc00d4b9b866a0c8c0b582029717354c5c587d497331cc43968c6b0f4a2ffa5caca170739)) (q (ReplayFast.packedGroup 6 0x212576c377033a2bb23fdc16102ca1fea5efc6eb0c3e1a42160c2c102412efe06a8a7314c12eee16686f497371a7c2d74b9994e603525cbc38306ea32525cac2930516065a583c3830d1e0d0c583859a971707a40c04313872a0da20f9c313003907be0f7832703e52e2601184b105712e162079090970716f46ca4b7f87920f344074b7b851a08940c781cc96a312dc257836a968f155c2114b4383ce078415b41df83be079415b4b1f860a14ec33f87208ba70b6c2e94b078e7a20aa582c02f082e0f0256ec5810b592b6e2c290ec958f1d240084ac384d60662560c581032d2abe0d6858119da327c0fe8aab832e0c04145801a95431d7c5c54a8d814e0072545c3a506d529fe53f8a87881a103c7ee4a858616150c0aa4a818a121c1a53fcea1080e3a8a53ec1af052e327a36dc5350db61c7253ac2290c3129be29882b9096212bc1a647d58a621f52533c3d10681291e52386f494970f44600834494931d2c3e783428eb742243ad4a43837a327a51fc3830681283e0d68a0e942f3f7c1bb8fd2942b143415c4a0f82fa0b5c64f4a0d8a7e1c7a4d7c7510fad26161bb83408edb1db42cd484d8a6614e4224483189ca316a401c1b703291ffe33f87688fab12c419c47bd881a0eca3aec541084501be1d9875d00dd1e960b38165035a00723cbc5830f2d1e2e2f685ef05b61dee28987048edb1f7c41547678ade185c2f64741895e1cfe29c82b88e7313941e14735a08a41441ad866703151cce33e8cae8e6312cc357472f891e18c4222472d85361ef2378c2e504ee4472364d10903b51a6e29d83050cfe1c72330c3e520f9197611a80aa8caf12c425f80ce825f04bc05b464589821ac231bc5730b55172e2728c728ad30fcc1a545658a0e1434223456180be016c11680a88037006c692444d8036331219fc01b18cd0ab600d82ac8673006c39f433580361132198c01b22290cae00d91248647006c89742b9803615a215bc01b0671010e15b831b0571006e021801b0b8a2b1a159c3c7030f0ffc1e0404f8272191200dc04f0c62006c6a4804f0c5a0aca076c7e3157902460768a66809f006c0278d4880fb1cf4426404f9aae061c02786eb0d6e024432e833f0c1a174403e87330e621cbc6a68d430caa195c2d4844b048a0dbc1a38d3322c64504685404f9aae061c3d287330e5e0cac191804f0aca013c507807d0e661cc439783350646172c1018561172e0ffc30683310ffd172e398807d0e5a013c5558a0e866301f439687310d020cd4198832b0646080c8708561142a0d7c69d45658bfa0ac45fc4561970a19820c3cd5700fa1cc4396832b06460ac43ea86eb009e283c34086830d921db46ab85b70ac2010c3f5856d21661f7c0c384e714fd061e12d846f009e01f43998731066a0cc419583230c1a17f42fd8d430b5616a40cd836f030e0d548708d3b031e0d7c33045618de2355a086c4170789010e08680431aad156e30685d88a4714bc17b913289ff29bc55480eb17bd03ce5258a8d01e62a2a15ac09f003d05fe5e1877c821b043439c8d63228d010e086801b0ac2010c51f83f5056a05fc27f870b0ecd05fe0868043147e1ccc03e87310b520e5419a83310b56445c69f86b30ac2156c3a08b831a7e04340218a3f0e82006c15a873300fa1cc42d48395066a0cc42d5911702fe13243c5417f803604340218a3f056a35cc399807d0e6216a4418836f0b56066c69f85bf02fe1a6c68a876700361cc4397872d0e1615b440d804f18d61cf48458637068605d42b28d9a82ff006c15a817f1b3a1c2c2e5417f82fe043215ac561003604340218a3f07ea0cfc38582b4867f197427f42b58a460432021c01b1a9204340bf8d430036010c69f85bf0e661cc43978561056a1cd44018da106760f3c316865507ea13fc225833f0e7a183461786b50ad91cd66a1860d160d190e0d08188856b04340bf8d43008634fc2df861f0dd6354c34787db1042208c414859b1a26066c1228c9f00361cc43978335065607b4685816f16a104363bd8183066a0c8c10189af0ab60ad4086898520be1074506410d86560cd400d81ed0ef6060c69f807d0e661cc42b08331142e04342d585a9038a0e6c1fa8b750e82190c39a4a178ef6060c5bf49af856a1dec39c81830ab60cd4191841d040620d215ac77b0306043415a8d3a930b00b43e1477b821a0cd4198832b064643843bd873300fa1cc42d4836f1a7e41fc69d8407142e0d646a690510fb6188467742b5856a334a086c10d1a8521de0168b7a8fdb188c2b647e397e603ac53e478ba24e33fa3bbc5bf0992187c39d476f905e1f9a3a0c33506620cac191874107aa32dc1e78741803635cc1e88cc28c6f18dc31e87228e6b13fc58c85fd16811c8e3c681748e1b0f4454d46f1866a0cc419583230c4e438a105c6090c46082a104c623041221da377c81110351bb60148693824e017a348cc710bb51a262c881728cc3013c399872f150a2e2232ec0910b9e013a2b2c245089619722a9d09d21290f4e01884e707850f2e35b8aa08567355c5078a871a9905e6232844482e310243d0410d821a154c69f8043003615842ad841d02e20fec69d83350656006c0f8840702f21f8a0b8c55b083a043469f85530086162c399856505660e8c0b88d3a85670acc69d817987a60f2c2dc801b0e661cc43978723066a) (ReplayFast.packedGroup 6 0x1c5448b7b0b1616945ce85a281e702443f18c6701d60364077802518ea1d94256816102c60b9c54982e51532059c4e282bf00fe17242ae8157023e168c21c812501e617a455480390a0208844238a110fee205404c83df0816018c1d38423155908860b38161138a10e419983210c1e163c54481db831e080a092c439006e076c3d49109142220fc04e860f000a001c2c58b7b1511047e0b08167138a058c2f185e51552018401c8cb281df059c0b080910fc603ac4e2807f02c61cac39385a3157a178c2f28aa900c200e463b40d982ce058404887e301d6271403f855d02c60c8410c822101e6168c2ef85e501b21c7c390862f0dc903660b3816101221f8c07589c50442168c03f8163043203cc2f38aa90bca31a407682bf0b9203642a788710efe0492012c16101221f8c07582bf18ce055c0b183290ac600942a4854d0942129c25684ab156e2acc3b28aa518f631f41c487cb18de1acc54f864d0e0900960b080910fc603ac633807f0b92058c077827b05120a0454c8765152e31c41c4811f01da31a43708a9f0a9e21c4433887506be149c55b867d004a1c442d1435f82ce058404887e301d627140ab881508721c4c2d1865f0049047e03f85670652158c2d8864f185e1c12077c16702c202443f180eb138a0afc633807f0b92159c0ab8163223a0c640fc8c6b154a1b24077811f0f9231a428084fd09fe035c55985e3000a0d1c2d183a50b160f7208fc0910fc603ac0b08aa500c6058404887e301d6239c03f855d02c60c842088aad084610942e1835f06c22adc29383890e3e1c8431786cd0dc903be0ab87e3057e447436487cb10e61f145e1816702c2024407589c500fe17242ae81630642047c04c8547006e00e407984ff0bd203b437b86b301dd1b260b3816101221f8c07589c5057e01fc2e48163086610e427f85a30bce03cc01b86c8823f1f143e48bc3023e02623f1c09102c203a454e43dd844210e41ee45a382c2058c53c80eb157100960b0816301221574190871d0712159c19786af18ce059c0b285a30b4200944fe87e3000e003450349fd82c2058c52c80eb15111f8e653870b19451d96048876517e103b6048816102c603b23b2c16102c629ea366c5c10d99082e2dd820a8d9f18c424784488ce318c424584488797199440e436386660c8410342c58e1619c2142c46103eb18b4223417f82fe02720d3c1c102f904ee34f85a8826f1a7c2d5411d8b6e2f7a077c71f01b3036435f86b9157d03661e58a9c812305840b1811519e501fe0b08163022a33cc04880fb00fd024603f816102c602440788a4e812303dc03fc0ef0666069c0b280ef146a02445f884ad051207d40b18a6502ce27f40b08a9d02ae0ca42b18333044210e406c87e30e0e1c2409b813b058a0b2408e8ba91662215c003807f15dd04de4b38165146a059c4fe8161153a058c17b813705e60bbc1c4876516de2f1c3678005000e2dec577413b84422efa06cc221095a0a2416680d902762efa06cc50308720252048c1f501de059451a816314ca059c4fe8161153a02442b3832f02ae0ca42b18c7301b20a1413d828115de2f1c5d48c6518e22fbc1c484390a5e0d8c38486ad0e5a1f8c32f8bdb0a0612ac291436382ca28d40b18a6502c22a740ab86350ca2193c5f487e309fa129c52341f581de0ccc39581a78c2a2fba06cc0ef192a31cc6428165146a058c532816713fa058454e80910ace0cbc0ab83290ac60ccc18c911d14c228440fc8c6b06c61e7c5ed8c9315de001c06c8be9191a1c2435887e30b161684281854f034e2fbc0b684390ba20274598803503e9324e0778c9518e632140488c92992b058454e816305ee0bbc1c48c71178d31ce0b180ef14ca058454e83290ac60b141668ba918e61f8a649c165146a058c532816713fa058454e856702ae0c6488e81f906c631ac5ed872d191a2fa425380d498d707e42558c6a991b18d432687e30a061bd2642c16713fa08741108aef18ca2fba63ec56702c20a141408a89152e19443964c6f8ace0cbc0b0887f10e61c4c32f86ad0c6a19346374c7b8aba0c8463cc6750e4131d60b0816305ca0bac54c8c71071131ce32787088e2305840b180eb18e20e240b389c508720afc2b381570b6232bc6348abd0dc218d46d286f510e21c4440a4c718aba0c8433b872098df1bd455e4c6b8012035a077c0ef18d51b3e2ae83210d9e21543904c6b82c2058c528c0f514a1203e4078abb900a11d2048c6b30aba0c8438f809094f729ec0758aba98d303ac2818abc98cf05840b18165145603ac50f4c658666168c30c409182c2058c1c4856306521acc3838a9f0122058454e816301d22992631c27b1847308c0a14a9f82c2058c36286b901d902460b081630d6e024454f46cb8b7a0a942648a5b0e161b2a62dcb510571315e1ba8c1c98a70404624c50b0265311e01180a8988708b40554c4187ca0f0a037c40d03f601ba61cc6290af530ce16f822303d530be31785c10dcd30b62e0862b0df61b92615c50707f530a6411878e984f07bc4864c0d8a861c72537c50714dd302640584e7180f15d422447a38ab20db43d183668e8318cc2b2863318b61d042234c0586820eac1ac4c0188aa0d325fec45908fa110a5fcc53307851eee17482a90f7605025fbc1d702e52fce2dd909a97db059c0b08beb882e))) (q (q (ReplayFast.packedGroup 6 0x17345f7c6951ecd2a260b581690166007c011823117dd17362e6816b1ae63da41ff8f7106ea2a243ec8358951305ac0b48f331eca092431085791ae22a222e6c16b1ae63da41ff81691e663dc47b282490c4234642bb846f0a7228547b3837512760d543ec9051211641a44088a890fb605d40bb824f0fc6066c0e885cd078e37746c2c0231ede0a542f882db04b128561a6834b095e28526bdc1d7121535e60b580010aee0f1c1a58f6707820f3c7b54d77880e3daa6bac1110a6e045a6b9c573190135ae0b580029ad3075c0bb4d6384ae327a02cc12700b135860188eda8e670bbc39945238e4a148a56dc16b15b5355e2de8fb49aa70e9c633467d8b8a19f2537ca6f069d2db630e8b6c89ef1c9c27b4c35806230d21c8c57f07211ffe2bf87fe8fef160c3fb4c898b7232226a6c0311dd9177e01785de9a93049c0884d43852a0962270c4e1078934fe16882ae94171bec36e45df9416177a69dc5b51d2d34ce12280d3017934a62c081b7032d177e01784170bbd34960b5884099bb105c1b646078c0e337268ac6fb21ed344e1ba8f9099bb4144822835919ba062261ac5c51869344607282b89a173fb47fb90831ca91ede2be90ec85531edc1544ac1835e2b02680c4af0d0d33fe2d78cfb84661852679c5c310a92aae2c08aaa99df18a434f865499db3ec42df8fa699cb1bec2f54ce3a12a39923b4c23101511d9e2b886fb185a1b7c3b3831f0ed133760cd905299b70a341394cd386161c82665c023003e08c40e342a38b760a8a303c60b0c0d328e37d8ca31859331637d865a99873994660c25f212932fe0cd818a997b16ec7dd4cb78b7a16ec8144cb5854a3f1a633c5bd0b763ca2608c245182219625e0c22d178d177e1b485df06d921fe63386808f4b1a345e042a39042214c151410f8f4a043a39cc6290e711d0e3a1887e8e731a7c32c45df8bbe105c39c8b0499671a7c3404a0f89920ec2087ca0f021e06b40fe8197193e088c1808b95056d2aae67681af193e2aac0be4ca79f2e188c7cc4ca59d5a187c754401b972a006a651c6dd193b0bfc3904c998cb6195464bc2970e6132561b7836699270a947a44c8d8b8a3622642cf830c463e0263ecf1718f7188c78c4c778b7241ba63ac309141917661ec81d70bb12fae2da8bea98e716f43f54c7188360ae2637c31f03d931ae2de840d20c11eb637a87ad012d31a61528fb098cf1a1c1828a0c963b0a44358483d88122c7441e4beb8c1a2faa632c7fd089d2dae0eb8b6a9883310440d48738462029a3bac77510e5318e86d835898bb07340bd4c41a0d2093a61ac4eb078930061bb8c00830f0f1c0c38358984f0dd43f087d706b20acc1274c118d1a166a0dec1bd04a205ea606c5b51f25300684c898497e30dd46ec4bef8526071a3f1c1a30fc52fb61bb83588bb315b4827881b0e7a209c84585d906812fae3038221004d1a2611382b68bb31a242ec4be98a6641d25efc46f0b612f6e09380b880fb01f43234bd9845e08d402e4bc785ae07b25dfc25905b202e25ddc5bd18692ea63e08e9295330dd454c4b7b864e0b6416b8059815201625b8c2cf04b12dbe0cd817496633a4c2dc8e9695df16f4203906095ab04c405c4abf87ea017a55ec2f9056d2ae620a84850f452ade85081f715aa05d255ac5b906ee2dc2559c0ad1cc92abe2da83cf18a12ab6264873a8e7f1cfc1e24aa9815a39ac2038e68954b16d42b64a9f84e2065a54ec3090e3d2a661bb8dba952f0d0c39e8a938b7a15b2544d08b20d2204c0ba83430b26191a53dc4b5004529e60db802294cb11bc432844894bf0ddc1a14a598b7a3a4a1c8c39109020daa528c5050a1a0f0a354c4b90d51293e23e8a4788b21112416c751105928d63ec835a940f11f422249fd86ea348a4e2c37722e91d0622c82b88cfb139433e87410789216e25c8444907f117c15c47ff872a0daa3fbc49706d51f8e0ba863f0b351f2e12481748f8b297c1a147c18b7e3a723d4c3750e6d1d9664e84448e8f092474c43eb87d60ae239cc7d507891cd611482008e67057463142098b76082203fc15d00fd01be2de806e8e5b16d4832452382b2148a388c5b9182111362bf844c8d97189436546f185761bc237bc61d17b10256394809489ef0b3427b46e18c5a317236dc169184d1b4e39387c082af193c0ab413b8afa04ea09bc57d026d140e2818bba8397170c62041c983960cb40e446cd872e3002364c02f17d519f62e287388c8b0c143ff460f8afe338a2efc02f17d916c62c3836c862715fc18945a3861630322b1c58706d5153e3d28aae89ff12f43964411853a1912205c4b30e650f7617f86da8713145c3a3436186ea0d7e39a859a861f130c173c46f08910b161c183428547188c162422194d21e620c7c58504e206620abc2db052e0496382855f0d61047e284870481e70b54369870481e307a40be40ef9d7a101c76140ed844a0c040c7820081b314d438f40918b060e72012c091004a03ec012809101e20244012816102c603dc527407f895a0a2455a402582c60094532809102c22942012c09100fe17240b087e318ce03ac06c80ef004a0c3c1518c750eca12b407980ed18d2153c4368a7301ae02443f180eb02c2059c4e28c6701b203bc012830f00fe172415180f318d203b42a7887118d62a94437885b05ce2a4c1728a99000a) (ReplayFast.packedGroup 6 0xd323cecc8f0f3a359266bc5670746323c2358ceb19c2335c3128c569a6f1fec69b4c8f8f3a35b41be8c8e9b1f17045484d7d838a16b264dc16102c60594065843b01712e5e00e81b707392a3e207835c9387044c157446b82ce0584235479d972e326c1bb8d7c88d72a3c23589e300d6270a235c16702c21e72233c46708d60ae214dc29b039b08ac0e64bcf89722f3a6c6c37522e9362e1e8906c9a3300bc04547078d5e1cc442d4703832e08940cc445d8e062a0422e8706972312d425d844494ab0d3c1ce4a53846202aa526ce87080e3a12517c4af0a1e0ae2515c303019d289e1d484f3101a201c2664a2581fa0552511c8a90005287e16e81ea8d130c043444a1d845a07aa50dc105000526e6316865a91b7236c00148a5844e081a44ec2d3055d1d160298d1887630c0c66d41b9845641ca095c3b11b2600fa084c587021d040e09581091a56036c05e80b708be11946a582491a1205a43e181030e8a0c0c44e813320b601140258155003a06f40dc9122913b0b740c04745816e02f40ae815f02b226e40658045081614441708744820705740ac810301fa08ec513412b821234ac0ae8159015a33c406d88a5016e289407e8002821305740ad8159145a036c09580b5113a286c00180c70212042c6af8a1d143e35542e986bf144504ae51680db0516320c05c8d5505b202e4641815d02b21cbc095816b0f26227a095c127025605740ac8003020603f45c88a2714560c4435f8705145d28b669587b1815a33c23a2c15b02b21d140588a4d14aa18f4529474582ba05645168a2488bb11740fa424d833e0dd43c08359162a1f643f084f92116204485981750b36062c161827d094a18fc11c824d0f621d142274d8985e6050255ec28b157907ce06d81f28a2302dc05e85110265361e0ce90bc98b7316c2124d85891211221d6ca51075935e628383b509d935de29984229ae71c2c7744d118576344268dc5170265346628a81329a2309fc3df4bef846a029a544c30104520ada4c0c62b0cb6195425e82970d5d25162f785eb05be143c382493d8ae215bc1e18447089214341d6c4af0e7d01f61d6846500f922ee28284af0a620ae21d6c16b1a3222ec1d683790a6224f477684d3057124f60b5893b815a3d921c0c381069922ee2bc8a068d4f1a84353483f87a20ec23e9c5af0b5208cc88b46a78d4e130406780cb0f270c0c1394741a27e0f122e6c0430ac30ac417e8112875b0c4403e437f8002049c089437b8a761b9a03ec16b06f63d9c1bf807d1a3215e42318381869e1f54223437b80fa0dfc258816b1ee234647b281690af215dc1c0844b088e14c43ea833f05723dd4285850909a602e405f8eed00860a54152825912da0b5c375837a870305ac0b48f331eca3dc403e836f06fe12c412486211a320d0c3eb87d3214220a40bb86490702122441f43818dd207441bf807d02d634642bc8577088e1f544c085f10baa3dba1bfc16b1eca34642bc84450892117c22c82b909ba02b477643798af2111218ac535089101f60b581691e663dc47b282491a3215e42b983791eda01f449d83ad1bba0c541b58f691ae60ddc7b3834d069614342e6431580fa05ac2bc85730e823da41b48315088e11e419580be862b05ac1d68ddd1eca05a47998f71049201f449d8d190ae61d047b483690a7228547b3838106fe346c0008577095e0ae4288850f0a1a294428288bb129624f47b58945059a0f4471d83150ac2016c03b88d68e8305ac0b48f33075a37747b28f71049201f449d8d1906ee3d9c2448a14875b01f40b58f6502d23ccc7b882491a3200042bb8573075a3d9c3a08a150a7214c41b4893f078a35dc7b4474182d60eb47b3834d0696143403e83791eda05a47998f711eca092468c85790ae60dac7b48d730b9b112436684f58a660ae21d6c07d02d605a47998f711eca092468c85790ae60eb44a084f506d63da46b984490a6614143a044f582d63d940b48f331ee2092403e83ad128200042bb843b128a036c00f802303361e4c1e383c31ed60f441d48e3b127e027c29c8422875b05ac7b281691e663dc4124807d127634642bc844b067a24f42228447017a15942988d1080fb05ac68c857300fa3da41b583690a7228547b383ad02d605a42b9807d1ed20dac1bc8f6d146a096419391170b5e12cc24586ac80fb05ac5f7816b06f23db42b98a3509ea05a412c8327222e16bc3468f331bba0b647b88f65049218841bb85cd0172112c03e8342946b15cc14982970b5d17360b4816b06f23db42bc8573052a02cc12c8327222e16bc22284b30e5e1ab227ac16b0d2a3d9c1d6c0db02d205ac1bc8f6d1eca3ccc7b88249000215dc011819b170e070c12c82d905b602e42258793078e017c2f88e3b07b23dba1bdc5f11edd0de60b585790ae617341b48f6906f20d347b38375088a11bc51a816b1eca05a47998f71049215cc2e683691ed20de41a68f6706ea24ec6c38577211641a40ba8177049e066c0e883c71af236121bcc16b0ae617341b48f691b0e162c7b281691e663dc41248d1908962a2449d8d7306f60de41d68375142a3d9a1d6c16b1eca05a47998249127e188400085770a7614f4298894d11ae0f144a28f6b075a206c40986490dee1adc27a85229b0f162c0b581691e6607246ee837d034623d26b9c93b127e0d4c4a145cd82d6)) (q (ReplayFast.packedGroup 6 0x1354150cad51c95074e1f88e3e824723042bb8131137e17c42b282010c6a1b24461895f1132048c7e38f93054a1b4a091c89911821b244af8565118613bc51389bf040218d4000813100be15dc2f888c705961c9c2bc86550aae05a42e8898302461fcc0eb88951e763d2411a8bef054a186476d869f0222052c38e412392be392c15088c302b600040b4807d1c7238f40e982a5134e048c088877f0b460c6433b825d12a11b264df8565144e146426884ef040218d416585d50df221c43bf8a27137e1594000813100be15dc2f8851911820d3c7e388bf1c8a366c26b86c9054a3e4a463c2cb0af215dc36f88c70baa1be4438877f1f8e232c468803d1c89232e16586b9117f22fc01e8092918f05a44af89890d723f1c72581d71e9123064df8565144e146444c84d3008522664df8a270aca134428c4565944e142c2bc84468403289c2bc82010a07142c22343f1879e390a100c169137e289c2bc857701720a5412c82cf0402134437242018402140c0b48a2701720a5412c8327137e04c42b2911f07e20d3c1f789a9122a230444c80371c8a244472545658af215941008169144e02e414a8259059e26fc09880010a32017c46388cb19562f0401e81d7130e3d143758f4897832f047254cab92da17544af4bc19222261c56ace3f1c7a0f3c1528e4309ae38ca150c2a11c7924463758e469197231c2bb8131137e17c40b48a2701720a5412c8327121a24642e78615122d231e2bb8131137e17c4000805f040205a451380b9052a096419388c7121a24447228039111202ac00b890b067a3e7a463c577026226fc2f8800100be289c100816901720a5412c83271c8a00dc01e88951183036c05542018a0605a451380b9052a09641678327063626fc09880010aee22dc46588bf0a0e447c02f85f11b2e134410084d30d91080607382008d9305a44d38ee48403230c05c86c9118e23041008d9b1cba0a9472846c9a00e0a947ea4201918615dc56a80db116a157c0b580ab073e220c364803b040238bc03288b895ab157c2ab815501b62c141cf4503944e140a4dfc5091b3d231e463833d1185269e71981d71e091fce01b8039121904c60b487f30262144c28b87011b411fce16b8a2702d243a4196829515aa07aa098ca270262140e2bc8caa8263140c09885150a0e232a098c2d70af2289c32a86351b4e13bc0008577069e1df40988bc100b602e446388c30b9217ac4d387f31181140e16b8579144e195431a8da709de00042bb811b0172140c4d4899d0a0e447c4c3877d1782016c2e485eb134e25f43f9c4a3067a0f8422987fd0fe5269e2af80170b420e923bec57702d2368c0f745038236369c16b8557000205a427b80970b921df43bf81ef178e2f0c4388bc1063e08b4111822f0a06141c44c892d134e1acc4df82b100c6019408b815511cd369e16b803502d207bc0f5822f065a096438085770bd636962bc85649b4717ac11781ea9b432f040f74a278a0a367a28fc51f084e289a5e0c00102d2016c5e0805e9b3f15e463f4d9d87b20f547ce4d9b9f6a0f447cf4d97919e17544614d959bc6386c12f8dfa9b2712e405d4d9188c600926b6c16b0c6209c424780d1210a11226abc5330f4534de2d88d2d8a660ae2023c0db03e6011c00e4cd781b602dc02582dd0a2132de299850508aa0ae264dc36d18e315c42224c5b828a032a621c44b08de36325f4c11305a60ac25cbc57f228a4124246844d072214cc5a184d30571154e2dd85528367036c06541b1836206cc15b4b899c3237641248dfa968711145f48448966318b423080248fcb05a40d381c10fca2af61ca802095570c941498510906f20dc65b85b91f752a9e4a98002804b00942224971a16206221c0c9710af5009601283808037009400d4689804a1a2250ac0251429119e0128466945f00945174a89804a2a221d6c02507591d0601287408e7f009439f493d804a24f245dc025117529e60128abc94df009462d4a61804a2aaa525c02518e119f6012867c87d700941f541df804a077a422c025168520ee0128b888fab00943ea47fb804a29ba226c02508990cfe012833e855b00941564339804a0ce219ac02506690cc601283308f3b009489f42b9804a0ae215bc025056d16de06d8a788acf08bc30b455d8e4a0bc4530405580aa310a27ac56b149511ae1808088871f00941c7848d06ce0dac2b8883b069a41242b2845509e910f624484dd08910d8e2e08ada866716dc2b6432f8b6a355a194c40714b50c862048214839f18bc34341678b7221120b2c1fb0415058e0ce817482c301940348aa6804b34b469b8c9b06520c8401282af1ada1fec2ae832f02ce05840b1832102ca044c018802d083e032c064846f091e09cc5cb801f039e16041b1879d19ae11ac52c41cf82c2058c0898165065e032419080cb091e09cc0168333039e081c0ca41cf82c2058c089816702ca1fec6b6832f01920c84065848f04e62e5c00f846f1b2210f4018855d005a107c012832905620ccc0768567039e1e7466b8d8f08d62cc22b3c16502c2058c08980cb1b2210f4012832906420ac400090e50ff635b419780c9091e09cc5cb8567066618542d483110d592e5e2b3816702ca2e5c1cf4d9186520c84012914b088d35b60b1816508c602e26b2c4630e5d33ae1f2834a99c3103c1ac4c8f871a) (q (ReplayFast.packedGroup 6 0x3672863c375218b10241ac447b8c62111c22284cf08f60ae2604c53d0a8230224c2c3d913090cde30e868f066d0ebe20685bd07a20eba861c28b04e60c6c12c4aad8b7e2ab2860c587032d2b6612f8ad8a17b090411e87a6a177067c846c7db10364114845908d031509a646082690d0d42e61e88860a16b02f41458bbea15f206428a87c30302013485750b18b7a2a6a670c5b50fb6414467050af85b204ca854c36b0366032c06f83a4a14f101c1ac50a3891e20c283ed07d140e116483e4cbf84b632fa84cc6250c423cb2849c0ad1dfd4246561826b060e0322847c0ad1e0541be05e80b9038641ba846c23902e941f606d907ca10b0f6452e505f833a417a83fc0ad1df941f61ce8022a0ef036c2238445017a02e424482d90a160964149883a977f2efc05e506f85b20962832c19f20bf097c3d350538896320a826c6270c4240b2823c10b036540fe3138621207d30a6614859a8f4f1e9c0ba5015898641b2803cd7106853f7e261873a9e530c9c196825881fb036c05c80bd025203f412c8ee585160322735c4070f0117de0d185f69cbb16e41e78c409cab0f3c0b84a93880e0f3c3c04215880e085454945e187b2075c2f042b38fbe1cf41ac82b30681061e3ed8c4120a2061a2fbc1750f1a068c1be81750f1e414441183590bee1662728c6270c42402a70dc4d318fd191e09c86469c33189c312900c9bc302b47804ddf891e123480a4b4986ea2d241274dd988ca320a6ead0770171369e2b6837d18950eb61d684469b4b12d405c4d8f87aa0472407c527101d0e1e119828d056d05fe1c3803702fd07ae0f88d8f03d52d0613c818504c5019621b8064886b10dc21a89d9046a2d026d1c299038912ae004827b0956035a6d0c31b064e081a6cfd12b04460c6c1034d9d844e029a38ec3090e39366e22d834e986717ac61985ee97af15ac5eb41798c5a05e26cbc2330b4a185a6cac4a3067a44023b8c5a10ee10e5e1cb834c9aa31934358441b873e106c3d14ceb891a110a66dc5e30c29203e3318712894b1934356406580ca084c04d4283894a0a0a28ec51d101d32ae296843098cb143415c4c5f89820a743564c0f86a611da5f8c675181d2fa679f8fab03ae390237ac6f518ca21b25e0c16f15ab4474539d10903b9121e3188487089129460fd8e9c8cc30b3c17d82b6803706540cb8c9f02fa0c0400d41cb8cc2072c1988cea937f24f42468417082a110c5288a6e92e712f415c488192e626fc4404a47924e263c2fe8994892312441b64a3392ae28cc4474a2b91fa23e42fd890091830a7414880cf14560a7414888c094570a741488a278966033a50bc00911e926fe00588aa936705ac6ca49a9833e377c1ba8de0934f37545f88dd293130a946fa4973800e003444949518a761b7248cca1706fa0e0c7e7491591de05bc48148c18072230415c4911921e0d4c48948cf857e03ac16048cb89260db2463c0cf118314f406448bf82d6336a3a1c13f0e861c4a34cc72b043e1efa31fc5290a5e2692141c63f05061a62457c2f9208d207e000804305f62fa236dc40d124d1b260b582048cef15e436440d58af236447d18f9701aa18843138fc91f9a19dc18840d581aa0dbc2de80390af215b439e8343089611142e885cd89620ae206ac6db01aa15e42e6803905721eb436dc0d50db63ebc40f85211d35207e03e80d5103e3e5c0b48f470b7a2d3c3ca9045211605d411e87da8db7035440f8539074e0d4436d841e903f14e40b48f4700fa00e42b9819b033e3efc2d786f989660ae236dc0d507fe01f4237835d0fc242cc29c8f970316096c36d81450c311b6e01c80c90a8b037c15c4521807215cc1b58481149503562b983691f5e101c4b985450db637cc06a85208db70ddc3698fa28a4306cc40f8bd481ab15cc1b48faf080e25cc2a2807d1aa23e5c6a785bd08de0d7436d87dd03ee429437c8b830766207c0618cd3078e254c45789950696097425580d50a423e8c5398b7e91330c447e4481f82d23d1c03e816b06060304139828d11f2008c0ce8df28f5b15e452345458ae60da47d784070b7a151429885370bca1be603e8001124e022c0fd8e9a8a8b01f400086f9124e07ec74d808b0a7a150c2a246f98ae60da47d7816b03ee081436d846f0a8a150c2f246db80fa05a47a38573103e25c4305819b033e16b47df454582a61512369c46706991b2625b8c5e8cef13a430cc0ad1e1117960b580cb209a03422e8c579088a14c422345cf8af215cc242836d0b9b14cc224458d9366267431f894a81cb039405c456591fa23fc2c688f48a3308ac88b415594560552281c2d50561135e4b78603124100e622f803889ab123c2d140398af200e428180be87e317240eb83d50db50a060b4822b05010b360b4828185a207aa100c28101ad07b616f81690bca08bc0f641d382d6088c1014131934e3b6a01ccda50071048e00082cf0b9900e62b289bf0262289c2bb834f0a3217c44608123121a246445b890903a600e444482010b9e245c150c2350c2908061008f9f07a23e4c7e38fb5054a135c782420189aa36746cd41d3826226fc09189190aca22dc16688c11212289c48685770be2000402f8519069e080431a84ef03a61acc3d641d385423912091c8c10aee04c44df85f10002159402f8a270a320d3c09188cf130e25b401e8e4503a6) (ReplayFast.packedGroup 6 0x2eb21f0c4f909460f82131c26313d62e9c5918ba1174a2e7c0af872509f210bc01d849b07c315543fa83e084c7098c5958b29165e275427c842f0e4a057c6ca426384fe0b0c0b785170e4a098c5b18b6113c213e4217833d0946057c3e4870f1ead145e4fd8bc9179a10dc005803b07c21d8c04e42638e4a0bd413189f513ee128c27c842f067a2da2131c2f50e4a057c0ecd11d221207620d2c1a517a22cb45e58b6513f22e8c39282c302de00ec17a815f04fe2b520d2c17b04f217740d28b27176a2ef45ae89f1085e00ec1788185001602743b087b304c506962ee81a513b6002c0108516834b0b0c0b781dd030a2e340d289e683bb3cd479c83751e6d0696178872504f2057c005855d223a1e7c88481a503ba061401d8b7c8bbb09e459a8c131806280c5d782c30e4a0bc401d815f1781145e4d389a91bc6061458d816f16b9143e21987c88823185c119822f02fa184c37d84110c2e0cb435884b9064e193c05e404f8c42092402740bb935e02ec3178617064e0cb432586b10abe177438440bb935e055c45e8629082202ec19282e11b261ac205dc41102ae1c14287851701750496193832d024917762ee857a935f229c355864b8c9622f62bd85dd0c25229e1968616911f223c27984f91619223e57f84f115f9193e14b864f04b11f3617b87128f631fa48288c308ebf18ac662475b8a6614dc04547578c561704505474b8f2e125c2c186310e5e412465b874a8eab36442bc91828537095c68e8d6305361962381c5b51b0519863818199172a198237bc02f0cf9116e242845b057104e630e81390ded05fe10c817e8e9b15c432c44918b0612423a4c31d064a0ac2269c483058b125415c42b58c5e1edc2bd8583074504ae552840f1489003e3a482b5025601b469a815d02b6057c162800f228a1d3439784450886353c3168d571a96134c4b982b9072212fc6a080cb0d1e28844de810100ee0552269c12b0e9a110c69584d30f611d36162836f056a34c43a48c8b02ba057c2258a488e972d445459145172e412466e8ab9099e29ba007c2c506de0ad46988749191604ac0368d3502ba057c2b8857f088a3504225800e858b01b469a82b51a621d24645812b02ba057c1b585710afe11146a0844b0706003e16289af001d1d2609590e2856b01b469a838f0e9906263198d90825701b42468d34820711bc3ad406d820601b43af8cce80db1d24645806d06de04ac65880db0569040e3a48c8b02061d54698806d06ea35046948d1706de1d5c69e812b1962057c1ff8409199e027c8408be703ee066c0e081891a121e54845905b02ea223c11c8d2a80db1d24645810300da1f3c828835b048311bc5ea406d80da41441ac806d20a21d5c69e812b19621d546988409199e0d6c237905b0af2401a036c2410e92322c0958cb10eaa34c40ad815f00da333c04f905b1126225c441874b0cee0caa036c15f02b22a84036474b8af229c422342418e92322c08187571a7a04ac65887551a62057c2048ccf013e416c4478d2b068209041d587da8e931d5469887571a7a05740af8377001e1d2c3e787490fb230141a1835b089611bc222861b0fb50ece1bb8c0506ae0ecc23784c306861d6e22584428eaf1d54698812b196205740af875719160ddc0078b7b0e961d3c3a483ff0f9e1f64841835b1a8a11bc55283430c3635c23abc12b196200ac0818757000634ac2bb8579007202b467884e70e7e11223abc47d01c2033a095ca2d0eb604ac2478d4e82571d6c095846f0eae333c3aa8d310f9a322c081802d02ba056c6b580031a2e34ac12f88a7016222f2400c0db019104ae3ab8ccf005a1d546988c831aaa04ac40084468f9b0ddc3e6475b8eaa34c461d844b0eb633c464184430256355261dcd2b0f621d546988d5f1aaa189c0958449187634f41e885bf14b904ae0ad815f0986139c69e83d10b7e04aa3abc75714591d7e3aa8d3102be0564036875f0fba0d745f6846f21c6322a3abd0e508961d5469887571a7a057c0ac84e718761124237840f21b130ee0ad815f0aea0f4c1e3803f18760d12872c7551a621d5c69e8a2d09ce111c221857508de202c1ff90e48eb702b4695475782b6057c0ac83d1081200fc3ad806c8eab118c3a687571962439c667834f078e0d341cc836f02b6057c01f875520a20d6c1ac846f0812110c69e84d90671439e231834f078e009430d85790c66450c4208d5519e22ab469e475788c634ac056802519e215e4893474d99161d34658846302ba057c1a6834f213e00941b783f30c6218b4319800f106e353c6a5874f00f51d36645815d02b6057c34a836f001e1d343ab8b53007d121e26e84868f9b05740af835b0f9a003a872c15f02b2436603690d906b9438e0818bd49493292400750e1835e358a5bdc15d02be003c3e68bec803715c400d404b9a3a095c232804b017d2b0e5bd82588667187c19941ff83fe2b0a86dc53109d939562dc8e54a1571024855834e809306dc02447bd8b7a1ef2833c53720cd0436017810ca1af160c24590d588922d6e22287b986da14cc2828b5105711bc63118b5a854f0aec11b86f10f720a9a53cc21705860c623e3c2cf14f111ce3e390cb08e5434625e86aca19b15fc30a85aaa19314e415c4d01805619f2659c4b91a011ebe2be8cb2809316040ca839b0f5e00846b580730092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2442e085eb0e5e325c35786df1302078c04e82d707ea09520f1c7570df6170431586df0ebe024432a829709d60ab451b81e307c110be0838818885300e415c441191a222e430188c487eb0c7c69f43e18abe0fda0ecc52f03b10f762ab850719450ad62838531057105fe25e839c817714c40684097812e0ae2048c5c10df617b431586550ebe0a5c0bf857b007202443ab8c2d05fe0b3c15b861101760ae43508ca28177156405d40918c5617040bf857b007205ac048846f0df619543af82b50dbe0b3c1ee82af21be0bf406843dd89c6041c15c84c101710ad6237862b0df6195429a86a7057105fe2e086fb0bda18ac32a859d02fe1b9436f867307b905fe31586fb0caa17042f6859d1a2a1d7c167817f0982027433987570a0e0ae427183f482ff02440bf82fd05f211bc066417f8ebe0b3c31586fb0caa17042f6859d052e0ad40bf8756856b10bc1574255856e1f1c17e80cc82ff19cc3578559194502462e086fb0bda18ac32a875f052e09541f0849901221d5c61682ff056e184405d86af057219cc04bc0390af502461f0854d0a9212643af82551a2a170437d85ed0c56195414b85c90c6a1acc28382b90a6a14dc2988091189a2ac462789970de615ec433859d10ea1abc32f87cc8123126428382b909be14c429b84e31a5a15442a682970c5618d435984a3094e05fc379886d10de21c43fe8bc30efe114419d83f7006a025c04880af0e8a28c45148a3b1376019c10c809881232324535857b0ee21684048417f852e30545a589a314821dc415a80af002e001453b817f14250f863af825508221d7c12a8d150b821bec2f6862b0caa18d435984290a0e0ae435284c109661a841f0857b07ba1b7c1fa842f820e02e21eec5c107ba1d9a214c5c10df618ac32a86350d661d5c61682ff0e4219d433983e10af510462e086fb0bda18ac32a875f052e156420887570e2e02ec30882b68823170437d85ed0c56195431a86b309c614d429886df07c215ec2ce83f58c2e0c7c15743e1932e268c48982cb09f61bd21efc40f14ad04ee677885902750e2662587ec8703137415c432b8b6a156a0e7c7f7092e15fc138818f153e03442d38307039d0bc62e284e507790bb63188448830f0dd40c342c784ae02fa0edc2250602076a14ec587032909e60939112839f1e5c24b8583039e283434242638df61bf41fd426190f6201423b424b8332071a0b0c1610eea0b1a11cc2350c2d0496289812481771c5445386ae80cb01940b480bb04030b6c32740bb80ca230401c85790ae62f3c3578d51057202f405f8201017614f4060868a817723045e786af1aa202ec35841258bc60fd205dc039057202fc10082e10a3605a40b580bb03da00042b986170c260c7c1068229046a17242f186fb069e2f641588d1b02320cac298836d14aa08cc092890111f2180c4774233929a24fc301891c824b00842b9836d0af205ac2bb816904fe05bc092890b12fe25d4449838112461c9417a83de82df24540b7891b0c06243a100c2e10072000438a85350a861c641c482b10c2e178c08c8bd90265077606980c8817708cc0e340658176019430b41a588521c9429583e0824b04944d3838306ee3d6a0b0c4a7040104966e98f5503423cd2032c065024a0cb43988c7082af055406541258c9a1aa204ec4c1053a1aba032c65f0ce619e42c285830cf6185c309820d045e08a411a82330b92178c2088157024a18d4350864d0e0229541a782b90a36019404e81dd02c22b245708af515f22b9c57b89c904ee0b0c27c87250936057c287416183ba027428d842f02c22b345858aeb161e2b5c4e78ae5093a1c940af827705861f2444786030a662c0a0b0c33d034a08e40b041dd83ba2b4211cc7251a42359c6b78acf15be27440fd837d007633646488b751971077617882ed15bd06960ac815f1382271c4e886030a8227320b0c4f9085e146c6ca409d8a362bc457e89cb15c62b4c5808ae91596128c0af843704ee0b0c17687250f92223c301853315f5019628d863502f608340d2826304f2019404e872505e208e45998b2513b22cf421a8b190946057c0c281dd049613c459f85370a6602240b08b3b06a63a12125c8150f921ed4123826084730bc4392851b09f208e44eb8b37162e057c219849b102a1ed45a0423989f210bc19e8d9502be347c0c289d283b310bc27c8d94813b2d345908b39168a277424d8185085e0cf427c815f1a424402032c51b00ca07646058b81013a2ee20ecc27903b20cf411c816f16be27cc17681851a420f7a11cc33d085e07746878d0d030a0f8401d89e883b313e413c8a091766305c5bc815f08660b0c0b7849b05da061468387c880cb09e428d872505e201940ec84f90472278c4f68a05030a0b0c0b7849b1e6a34143e4911d07ae29ca11cc4f904f2128c217833d0472277c0c281dd1a3e0f840ea87c884730b0c0b78b6883b327fc4f789e5013b05bc0c281dc80cb0bc439282790a36057c1ef8239086e002c0ec8b59030a077403281d5013a1d843d98b4080cb10dc251815f0a360c643e48a1109e201945db8537152907660af82f10e4a09e4161816f03b108e613c8bab058605bc2ae90ef0472092a1efc15f09f210cc01d83e107be126c5d882c317810f7e01d843302be155440a8bc30fea29e404c83df16ae018c03483a70842) (ReplayFast.packedGroup 6 0x2aec43d409180ae15e42bb813d0122024c373413d80ae15e42bb80930dbd03b60b581e2812705ac06588af01a10246472849b11da1c9429380010d661b5c46d82eb012223ac331880f10f221ec43e90d321fe443414188d701960b6c01c8169052a02bc12c88b50c6a1bec0ad82bf09fa20540498453006a0f5c19d83fd11bd024647680570bca032c46a84c1027a180c47040578af215cc32f868b2222129c076805711ca0244471821f046604f210fc49b11da149c2bc85770d661b9c47382d505f20abc27880e709962aec404409181da129c2b991110af21a2c000857701221b9c16a82f9055e044c05880ca812312e409e405781da15cc888803901961304696865f0ae615e434591111182129c07680570602032c2608261043e00042bb86b30dce0b5415780e70226125c0484261860200e42bc85770d660ae429986e705aa0abc3448a8901ce125c4d884391135087e2b985790d164444460805706020564253865f0aee1acc10f86e705aa0abc54480e7092e26944d589b1093613c4395851c843f15cc88880cb098203b409ec0391a59015e07685732222129c2bc80390aee015c16a813c82df130415c40578c7e03b42538573222223042bc868b0cbe00043598057043e1b5c17c82af056e039c08980cb02de125c4d5893512020bcc118813f01061e0c2108807074e13342788090843f15cc88880ed007215e42bb813d84c21b9a02bc5732222129c0768169040223042bc868b0cbe00e400085770d6605bc02b80630106087c3d786a100ca0ae409e826f8a661b9a10fc0ed000205bc2b99111094e015c041806302d2080446085790d16197c01c86b30e12087c09e8c2f04c314cc15c82338982032a09ec63f02b20be415782b701ce08b424b813d129a24d44d8891b0f1209fc179872b14f1087e03282350d460adc15c82f90a6630ba0b7c63f01da15cc88885790d16197c01c80010aee1acc1a8836b12e614cc37382f9055e039c08980cb092e269449a82f3027e1e14402847709360246058899e80af15cc88884a701da05bc21080910c7e056407681690ae6444425382010af21a2c32f80010aee1acc1da86e705f20abc0738113092e253449a89b104fe0bcc395813f0f1229e448d85e900ae07ba0b7c0390ae6019434f85a10e120dac2f1809081db05a42b99111094e080446085790d16197c00085770d6603b437382d505f20abc07382610116087c11981590c7e125c4ca893505e601ac09f878904de240413f845103da246c0b78ccd14f109be17c82d684c305ac0008689010a081210fc8e111da180c46a40ed8ae615e4345826f094e1b5c0b485732222080446085790d16197c0b586b3043e09840ac863f01da0b0439282f70f9a21f443a87890286018c102841104660b8415b820d05d2180c4b08d1111f10ba64908d1111dd0b06000816912de26544a688d112020ba415d82e104fe0b040f68a89126a022c0b7806b1ce50b064ca815902d626c434c842b0286018c0358205126903b613084a70ae6444446085790d161acc07688d105c20b0415b40ed8c7e15cc2bc868b0cbe0bdc3e6887d0f12050c03180ed08220b8416bc38708a109860b485732222129c10088c10af21a2c32f80010d66236c47288ed116a238446b82eb0a4e0b8438982b710ea098446982c1870e08942284261841a1c941758d1102be17ec442823511d1087e2b991110196129c36b81690402197c00086b30236056c13082c10e4a13dc29382d709c6236c175871310ea087c05f44e38cbe05ac35982f70f9a03ac43e89610f12180c0a1892100c6081210fc4c1118219346a880b309fe168446b88d311d2087c68842d78d66197c27b852704c215cc1b68001092e236c15f82eb0e2621e486981b30242140427e88df1726238a160c4a70dae2694476896f0a520ba415f80eb05ae153416042d78dae25bc07582e9134a14a409f8785100a197c23a426184c22694476896f132a25fc29482e901d60d4c24e813f08ee20143c2426185ae13dc130895d09c6237227bc8e512ca138e075849684c3000424e84e311b62384175835304c21c4a271c49d092e1f34075887b12c2201460744df820e227216bc5470a96149c29582d712ed129e2b985770af21b7488880cb09820cfa24bc63f05ee1d0a228ca4708672c2430185ff13610b5e4c588e1132a127429142978e8e3a320d2c16916e1027684e8b72812f1cac39489ac812300042bb842517f2108202dc62b0df61d7c2e08655052e024416b809d045e0adc22882ff0eae016c299809680b7024404e822f0c561bec32a8433013a1d7c048822f0c561bec32a829705ae0adc22887c705fa125c02d82ff0b8210d42f385c90c6a15ec0f5803500a210440ad84f7133a25f44c98987034a26da24bc0910c561bec32a809d045e168430b44518b821bec31583dd012f185c352859d012d10d618482fb0dbd016e37d875f01220b5c04e85e7086a00043be805b015e032221ac091013a18ac37d8655045e17042bd84338b3a185a1f0c53b19390f7637285350dbd027631586fb0caa02743528cef0b8217ac1f083dd07ea0ad43ab43f58a760ae21eec5c10c560f721f0c62b0889078e17c8272813b1bec3af862b0caa0a5c39786af013a325c2ac81e319a61c8418280cc84ab0c2c04541e38c561d7c37d8655052e)) (q (ReplayFast.packedGroup 6 0x7b41ee82b900a212bc072403d80aa0584117805100ae15e42bb816903a60c7401e82fb061210d437d86e721d222ec05f422f82c208b4054805502c201442878057007200040458539057208762578da482c3143c02b8573045e12cc25a84b1003e058410e85af0a320a9e14680c8843b00040fb808302d605a40e48567050e12b474a416180ae08bc25884b5003e12cc257849900aa00d40b581690ae6087411581c90a322e3c2d4831d03da185414189330b92222c4918929114624740048160843b15e40b585730b5e087411181d3040a185c01e83010612018c2e4868309550a1e1538564843b125c44589231262228c477821d086e0a1c42b422f80ae00e4864822f03da143c0b58001010a0814228805700720fd2140c05700724322117c03907ba0ae209fc16b0002021410281690a3e04fc28e8daf033e36c20f5c5790aee1b7426f86de80cf144c02b405583d605a40f785e907ae015c033822f00aa29ec166422f80ce07ac0b481ef0bd20f5c1ee850f00ae00e42bc80010aee10bc11783b50dba1b9417f872103a6020c15f406782d207bc0f585e90af215dc14090f300ce1b92217c16b0002143c042820503d605a40f785e907ae179c02b85790aee15cc2d6823b118212cc35886af00b619d432880670db90f5e02b84b107ad0afe212847f057108ee01086370002020c28f852b11de23f42ff88f8845f28541fb406780ae05a40f781eb0bd20f741178529143e0c7c390867f18f2143c16e8a1d0002088c041881901ce08ac10685e70d6610bc27587d51aee008431b8001010615cc1b4823b057e019c2ff88ef0a570a9c28e452982d207bc0f585e90af215dc36e842f0dbd0f7602b85790aee14c44a8422f845e10a2166c16903de07ac2f480390af215dc11682cd07ba0ae21ebc057007215e42bb87d512a20ae2117c057095e02fa0f5c50f00ae00e42bc857703d607b411782cd07ba1b9436f82b9096a191406441eb82d207bc02b8577186607ac29c853b08a107ae2bc857302d207bc2bb85eb05be07ac19683d700ae00e4291c2b9145e12d45df451f80ce12b4493400b8002020c0b48573004216b43588b11054e1474256891d1246222c0058b888a3b04fc6dd4517857212d405380a5046220ea287c05708fa143a289c4b5095e02f2287c0570a7a10a2280c573146a1f4a27fc16b1c4e38ac12f8e308957007c2558881054e26cc51944fd82d605a42b988c1096635f435844fb80ae00e402d84f9895e0ae2255c16b003e05a42b985a9039223c447a88a1110e159447e8b9d108e07e425544f782d60c1c101415f91f22c4c0af40578072015c278c7ad0571138e25c84cd8d422efa265c953123e180c4ad44ad83f601f2253c4b90171127e06f80ce887305ac3c9405780ae15e42bb85370a8610e436e82fd05aa0524157449b82920ae224bc881110e285c4504477896e02f2229c4b704c110e62bc85770a6e150c373441182d2350a01ec169063631ba01dc03b007a24321ebc57719c90e1e10080b685e705ac174c20508a10b9617080b685af2d9c0b942c1860622fa034c16b060e01a2153c2a7135a16444bd42a78b1e164c4bc400d801a0a9a0afc8ff110e228447b88fb095a057a01ec03b007a22da15dcec51d660f44717403b807600dc15d403b910600ec461415f82be147a11dc89702be08ea15fc421131e255c4b48947046e29fa15dc895007b1fcc01e8888855305ac0b48231002a0712134c5790ae609a2153c5931bd90a0e0b582290405098606e80cf051602f211dc953131e258449f872b05ca0a9a034c2250405019e03388d500d22212033c06b00ce222a0eec1dd1141015e02b80d0844f05ac0008203040a089c042421f82d605a4665405797ea015c182803902d609cc06587150a89084613082b8827f05ac0b4813f0342068c738413f82d605a473b819d1d11024603e81fb1d19015e0488211134a0bdc09f821f0c7e015c2bc857700fa097c4aa80cb051e03b436f8965050608ec4a1428382d60a3c076896502d2430c05786531192265c27e88ce84ff24d4331893084df25bc331896a842305e402b816b01a2179409f827f0cc624d4065828f01da25bc3948579088a15dc36f8b91094a09cc18f82e3012205640b486b3218606cc13781c501620aec480821111a109fe02b8579088a03440b580cb051e15dc07686df17221294139831f05c6179409f809102b205a4359896b136a24c43928179218606cc13781c501620aec47f88cd0423084468880eb055109be4a686631291087e0b58057027e087c06880cb051e09cc076831f04de05a403e8f3b036607146f2819d1202198c47f426f8aee15e436f84c1094a111210fc0570af215dc10f80d101960a3c07686e703c63e3209ec57306d612f409e421f9062087c130c0df0195087e02b85e50122087c49583511d1a01ac210898a843f015c01c8579000215dc2f280d10196022c14780ed04de0ae209fc057027e3e5a0f1c57303c504fe2bc813f0889078e1b584bf027904fe06885770af2078c36f809100ae05ac35980cb051e12ec13984a505c602b431f8497027e26944da8785093e2aea0f1c0570125056e0588112827b00e42b98d2d06d9024604888e311da239429380570af215dc35985e501a2032c46a828f09760bd407686df094a23ac331849f101e) (ReplayFast.packedGroup 6 0x19042c6403b87ba0b540b0401580ae005401d8b1f00aa0c74147803d00aa0cb40b5831d04060054147828d064a015c20580170a1e00e400085770ae61c2403380830bde185c2d783350b9a022c0b080a70d260aba041c16b0406143c02b80390002020c04580a9014e311c41d80530faa270c0b0408380720cd429c8023188e02ac1f685210839019e02a832500721c24196816b063a080c00a8057163e00ec04185e308a214e403382b88107143c02a832d02d60c74101800101060054146828f003a0c9402b8b1f0816005c01c85770ae61acc2f786170b5e0cd4258851f057214c40b082af01ce057c6d9809f033a01f202ac057002a2c7c01c816b00aa0c7c269827280ab005402b80390af215dc0b48055056e0be40b085230dbd0176297814280ab005401d8057018a0b9400a831b00ae031401d803d83d602da01dc0570af205ac2bb81691e520a2c86187c704b219fc16d86de806f12b471440158a1e015c00a853901c9005628780570072005411382fb02c2015200ac0170a1e00040b4808b002a039c01d803d00ba240c46a8927123e222c0ac82ef0a5a10b410c81410f0e10ac5e18099006e22e40648097123a0b0c13b87bf19ce33541248ccc80bb00f401d801501ce0004287808b002e1acc048809f0146017415580c9082224fc46b8937120a22340ac82ef0a5a083c2168d890f0e10ac5e1809903aa01f4668825d0f7d0176000808b013e028c073811100ba025c064405d927224fc46b805d1209025e16c8410807b00ec00a8c3501ce0004287808b002e015c01c85730d6600f408c811102c2130c2e6836903a6070c04b809e838700e42e68169123e248411b891d1e520b6412c8293146a02bc460883b11de185c29540978ae600e42e6836914b205ac74c80a30c42025c0e18a4d20c23a1a0e1ca59030a1c8a04bc8d9120e254c4a7805d8a5a0af43dd403d8a1e005401d80e7055600f413a88c100ba08b404b405d8002143c045803b02d239cc01e88c100760054000850f0116005c051890311aa249c48f805d12622454161852d0e520a6439988a281471d1c04840978a1e005c48e893f11ae24dc482894902b20bbc296820f0e52362421587bf0596252c3688603129900f601d801501ce0004287808b002e06941568231046a00f404b8e99013e09244a385ff127d027e0b48e72812f240c46a8927123e2474477892f02b20bbc296827705861a642158140807b05a473a8091122a247201dc015186a0004287808b00ae00e42b9851f013e00ec04881d3124e0da42e6853b07ba058424882d50e12172401e82ad046a10ca01ec0010a1e022c04880570072147c2e6853b126a249c19688c1014e24c401a840d0cca342a01dc50f013e147c00a8001011605a401d829f046e044401e8f2905b2104412c812705262a34051403b802a12b401d405d802e240c106821704360ab4477892f0ea6070c30b403b924e248461a8057007215cc207840d00760f742e683691f4d00ee287851f0002022c36b86d108a20dfc5f740158002143c0458057007205a42b9803b02c2005402e851f0ea608d42e682b90c2e12bc25984b520de16ba02ec0010a1e022c74680010a1e022c55940158076143c00b801500ba092c11781ed012e249c4a9823700fa24fc0c2829311f1092e000850f01163a32117c03b002a0174000850f0116005c0b481ed012e23844a982371cca24fc075825905b2231204bc097045e23a44d6891712ae24bc0ac852d05de09f415e820f184508be2ff890311aa24c448f82bd0436056429682ef04fa08dc18c8733123a1e244518141015e03ac45c41ed92d224842ff896080bb015c4608bf108a1005601d81610a1e015c01c85730a3e17340f68015118212cc5f886b1061a16b411882b6802b143c02b8017007600e40b0851f0b9a07b402e85730b5205ac0b48015039101762b985a9013e0a1c02e803d045b104406441ed8ae600e402b803b02c2143c28f85cd06d2000404580170af215dc0b4831b064e0c940f682db05b217b437286df18f216a4125822d056a12d4623422d800205a402f84ad1206249c2078be883db0c9419385730072015c01d81610a1e147c2e6809f002e00f40f684b309fa1ac42d68015802a03220f6c325064e05a42b985a904960a1c02e416180ae15e42bb853106f5017625681691242245411b8f4c80770004287808b002e015c0b0805d03da114417f82af064e0b4c02f80a70002017c045803a83db000404581ed00be2fbc01dc51f007638ac0568e2483db00e416982af063a069428982b880bb0584287801700ae156429d83dd05aa0abc18e805d092a1ab202ec4510002132c04580390af215cc34181ed026601743a980db118d07b6000808b00be2fbc28f803b09fd058602b803902c214ec1ee845105aa178c38441618a1e015c072c03900ab0ae4028c4b5019100f648e893f00d6235a00bc50f00ae00e42bc80010aee01540b0822d00a200f419a84b1057214c429d83dd0dce044c16f82af21be0bec04580a9002e032204fc8d912a601ac48f403d8a1e027c01e802301ca0a9c10f409f80aa058401e809f00ae00e425a82b90a7214ec1ee86c903da1142072c05502c200f40288057007205a42b980e50b5a16a400a84b305720e1c1ee41d394fe024449340e580aa058401e80570072))) (q (q (ReplayFast.packedGroup 6 0x9ee2bc8449088e12bc006803907e2173c15c41c98af241247ee41619b1a3e4207dc15f095615e4224846f088e112c0b080fb131a101c7c740fb88f609ec363856d14ba1f7c1ae83a901f63c420b0c57902be111c22584ab08f609ec006804312c2259c0b081c884f716fc7c741c994ba0ea47c74161801a010c4b38579088e112423d86c10d7625bc4b6853b145d057e0068039098613b429a85370a62173c2e88f8f0896146c255847b001a010c2df815f134a25944c588e50e4a1b0c17583f10d7205642048401134609ec32689a114ba1cdc1e684a90861057e23d85bf0896146c25584a5001a010c2bc80010ae6058432f8681118207240af817f0522134c39384df11b625740ac8353093a11c44028b7f20d9134e006804312da25f41a983f0839311ec2df84ab001a010c0e4827b052213ac4b689b707e21b0c26944eb801a010c23d8291095616fc26f896f0d6a134c7c644df88f600341f886bd09a50a464b089950d72264a13dc00d007205ac000870506360c9c101808b03a50586225847b001a010c06a827b12c2265435c86690cc6264c4a989910522058213dc47b0c4616fc25584d31ab6357439d873707920f3413d44d386a61cda255cf8b094b15e46c8448b82d23cea242c301044d11fe2bc8b9108fa055a23dc00d1f3111ce1be879b0c85116e7c98cb51e0911563408b1d0d1510d60e8817c885f0b8468d43e987d20f4a216c63108f6136422343dd980e0f4a1c5c5c312890d7e74981fb1ed50d261af845507160d221afc42d07ba10541af442d870e15d42228419089110462088b04802320b4008442988360d1c1c58381088510761f684630a0e14cc551441b8a0e1434221441988aa08b2086c10d082315bc66e43f19f1a31a477f43ed88c6110a1f4c575088d0e1e2428479070e116c1a743dd845a0ef2115c22b10bd0f5e3168c990a120a121c3c3e305710e0e3858fda86f702ac529865d065a30fa1afcd9b05710cfe31982b9067e361218cd049091a15c41b643178e5e123c225901505d90c363d88b8285031fbc14041ed8b0e11140f6844885e71614338848b03da1112177c03109ce24f2116c4d904590ba67d282e5a1f63bf216fc1a10b310b6e83f8f8a810738a40418e72859b06a40d582b685971ab462f8a2685872044845838303461f8c58342bf8c4616fc3f542bd83d62d9c5f142bb83460df43b68be28527036c67a8023046201c40e3831d0526289405b42af889645d2156c46f02f101ce00e80731b390aae2df8e42854f18c422480d98afa0362151c46f17a50a86018867c853f11bc261883c850f189440d42818fae322213ec4b505690506296814084f714941a9849d08e509e6016808a84ef3b4c80e8409205109d60148d4884c71a3c30e831684b30f0c125c3e9057108be20c82b8845b133c15c40d98d3e0724343830501b1089612481ea843715040aa421986fa0684411835e842f38cc71e82a51c9501962d08064841f050c1a3841a841b09c406841ed8a0a2d4469b41eb834605d20ecc61d0cdd074e21081d283ab16f483c405580aa060201ec44b0079017617b805c839318a43d741c38c4a40fa0b0c4b90949057e25c8d5082bb14cc6bc4143896e3192092c581100501b60368d3481cb188c15140998d3e18a432a82db0e71015e2b483f303d203c45c58d97195a015200cc0190ed101560be834f0696174c6cb85f28077075c61b401780aa227c45588b1221e22cc0ec88ac802b09ec1448958801b015c00b84810002005c2ac800d0cfa1072006c057002e12cc2ac84b1096a00e404c80e5002a20ec25685730b5e24c44518923001a23ba00ac0570a1e005c00a855909f612cc2bc84af0cb200ec258816b02d215cc1498231038e33ec2d440e580ae005c28780150ab213ec2598579095e196432a86ff0076026403190430d12014204cc0570a1e005c00a855909f612cc2bc84af0cb200ec2588573096a0264051ccff0b5102661228039013220ec149821e813305ac00081690392026404581f714ea0a1c0b48f4300fa361c6f6409982d605a40e48753050e3a5201dc4b1096a12cc0b5800102d2021400f85010392125c01d80678a3e36ca01dc16b02d212c42598501039229d41438dec802f005400b80671a2a0264140803b00c6143c01c82b902c2027c150851e813f05ac051406781320a0401d806300ce00542878057007205ac00085770ae60ad415c873f0a760f740b08757024a184c04f87530146147a04fccc7073619342d74099850200ec0318057007205ac15c853b05d100ee02b80392192143c02b8001007610a429d816105e6022c04bc2fb044d00ee01c82b9013e00542878057007200042bb851b0a6214ec1ee816100761cfc3ab90710c2a23540458927126a0c7c106823505ee0abc44580e7085a05043c38bc3013200d4131809681470bec39a409f8002143c0fb8281011612b402b80390aee0ae4298853b07ba058401d873f013e114402b853b002a14c43ab8017000218545ec8a39006d027e00a875703ee005c13184510c2a0c7c11a8279055d025e0b48e731d263a5c1f88e28806f027c01b8083121a0aec1ea83d91d5d020e0eb8e9680cf019c00a8057085214e4298853b0eae33ec2284067807205ac112820305f6058415c405582b2057444f403d807a163431d8948807b) (ReplayFast.packedGroup 6 0x25bc09e84d680ff014c0a9805d000e01fc068406b800e01740298579000215cc035807f0d16150c38c8227011501fe029807782a603aa035c00d0086001c4b0805d00a615e42b9800912de1a2c0758303027a00340218053000e050c004c00d00021c7c54e8254800f017400680390af215cc003800910fe1a2c29f8a0d06160da415c4009801a010c02e8965000e253c035896f0cd20024029803900ee08bc06a407780ba1304067406b8a7e1c6a004c00d0086001c4b58009115201744b2894f0cce014c01c80d501be08ba004c05d01a6033a003c00d008601744b28053004a05ac000816900d6020403b83031242224450680c1042625bc511872505ea002413988bf11820a2c479801d12d609bc49c800700fe091c6ed4009801a010c02e8965000201ac0608a230942014c0408921060628344b7852700ee2244109854100c600e42bc85730cbe21fc4b9895d086e002404d8761219611d20acc16b17f501ae02e8579019601ac22440eb80021214045405d80fa003402181c90a7625bc0298063000214f446d805d0f1221f43c387f90f0a44343c187f10a7203ac4908227063e25842fd89690c2a172430b858b0602253c392831b05ee056429889670a36009401c825f04ba1c4c35b896d0e0a336c31a895f0d2e109c1d484f312d6104c1ed8cab0b420dcc4ae41c980720b9209ec283076903ae0298063001a010c00081f701d61a6c063896f11b603e424c84b50966288c4b5828900ba2e643c240eb83ee014c006804301d622a425a80c301f300e400090c9011503ae01c80d3118e0b9206ac0d51f71014e075805301f2014c29c80390572120421240fb890609ca07cc21b019503ae09e805301d61b24732800d1e1601f41ff8043007200042bb806b01f21d040fd81c881f315dc00083c3078e15cc25a84bb097e0dac1a68eff1dfa03846008dc281d7014c03280390ae60ae420f84b5097e0daa035c53301f501962bc884c80a7014c035806503c6085c11b80f9056a174447080eb0162231211bc21703c6003478581691db6009402185790ba208dc49f85d30522122418a423784921194783421780d6003410b83f100ca009411b8e6508123c0211bc00d054a3eec2048e9c842f078c2b988ca83c7009405681e300ca01ac00685731cca3c04204914507e1078e01c800d00ca13b407c898d00d600942bc844708923c2c00680010d8a1afc4ca89930d36174c5538237127d03e64c6806b00a603e417588e080cb078c0358025001a1b2449384ad00ca3a720f1c57700020f141e0806b00a600342bc816b0ae609f407d836d0ab214d429b83f101a20a3c364845103c6085c2d0868104e60c7c30a81cb03660e7a10bc001073a072c30941e3842e180c200406b80a603ec006804312c201ac0008577078a1b2429a84d681f700e42bc8b91057101ae364827f001a014c07d81e30002010c1a988db12c20094490806b155109fe0298039075a12d41fa816b040a09fa1d6c57908910d4e15a805305d715e4061844880a7003402182eb0d92014c0a142b5801a00e429b84ec80a7014c15a42eb801a2a14065869b01910ad6012800d00fa0ad41528fbb1d3a294436d42b59e02399425686da84ff0034021814389ae258209ec0ad004903ee006803921b501961528e6480a715dc00083c507821364029803907d6375421d815680a715dc00083c509b211fa012c02501220eb41758039004a07dc27880010eb500961758065000203ec2bb802507820ad423e8064804b0034021805305d6019401c85310876258c2bc802508de248407d816b07fe057463a833512be25bc4ae82b9085a0cf423c84b31eee3f3c7ec83cb12d5019617580390af2019409e853310b60ae209ec00d0086014c0a1896f05d6019409e80fb000215dc1e0896104fe0d4c0bf85a1076b17ec4b4435382d20f9c1f281ef12123cec7c981d71c7909fe029800d008625844b282eb00ca04f44ae83531f19050e1758065027a0034021805312ca248407d8579000215dc0b4853518ea0f044b08445028612e44ae824b07d60d4c5f481ef12110196006804300a6248417580650a6a2a72032c00d0086014c4b285790ae61a041378f9680a70eb41da806500a5085e4d2835312fd0196175800101f615dc1e082170a6e089c18080d080a700341d68573076a0db41f8805308f6249c49a840104fe1ae4499806508650ed61d683b484ff0eb449580530af215cc340827f1f2d0ed61758533007213c21d6c2eb007214c4172c47d0571028e2b985a90bc6028a029c2eb01f6003429a83ad0876014c216871c80a7000407d857705d60eb423d85790072003429a843b004a0b941da83c109aa346446a8efb1d1a03ac28f88b900a6145a1dac039001a10ec0ae8c75066a2494494833d12450eb677d800d000203ec2bb82eb0a6a085c1e08c75075a03d446a4217801a15cc1758579088a1ee41f8848b01f605a41da81430f5a092c1f5843108b6085c0f781d7122110c6006816904960fac22d821703de35ea200c92712560d4c49143ad861628321b4c4c101910bae07d827b8af200042bb83ad0891072649a892d0d8a24820afc00d007214cc27640fb81f6003401c8579168614e427684f9088d03ee23d800d008615e42b9815f088e03ec0e4827b12c2259c26483a91e1e257c2e7814306d1)) (q (ReplayFast.packedGroup 6 0x53404dc27901420bec1014093802a168401c84bd057201dc01e800d012602141584093800a00e40008577064e0b4c16880a70bda2afa01ec007000200f408c8039093600f400a84b30972001c0008119118205a404d403d802a001c01c8093020214dc01e409380720054048c0cb010f14c437c40818292001a029c487000d005600280070af205a400a80530202020432a80bd1dca2efa040c007002a014c08088bb019501f60108007014a410413c4053800e014c0008119007215e40a48065949e0ae2029c007002a04a400680ff05620be40644015800e003401c80b7002a0ae4028805d0246053c0324051800e00046ba4015817202dc0b58169043a11a400a90c3093d00562b98559001a15e43408cb3060a1c7a002c005002a0144006871e80a3150c29a8080802b15e40298573010e1a0c0288021000e05142bb86c9002a0004228807d0782035203ec0930072014429e82b900a612c42f180a30c25005600a8091002e097c03e4093810e014400380390292127c15c408780a200140298007001a00e40498325010e1c140a484570571024e2bc816b0ae609cc0638680810f003401c8579064a0a2c32c870480a300140438053000e003401c857902d6000408882e10e0a02ac15c8093145e1964028828b01f5014602880938af215cc04940ab800a020402985790ae614c4049c68102b20342043c00d0a050206003800d0002044c08c82e10561001600380390002020404380050572032c2988119010b0be446340178042132a00ac9351262199448f4005810e020400284af0195001624c8087010200e4006831b0e0a0c7c02980070af219645ed8093000a029c00f850102d205ac18e831f003e071401080c90602185c11d40058102001c18d831d00a600e4006870517b6021c31a831f05c60084073800100c6021413c80ab06020c24002821f0b16028c00b801501ae1dac0fc842b10ba1a744c8814111d5024e25880ca810f051c0034081800e051c01c800d06361c1402980390a8a0c7c0038579000201fc32c80b10222044c29882f901a101fe0038001015e044408987c7017501de0108007000215dc270405380a6193401c80770982174415c4079880e1c3203bc0530c9a05a410080bc80cb14c4065405382d20804003800d0072000438282e105aa044408b8537179e0ae201ec4a7057100860298039004214e437c40218042014c4608007007205a406580cf029210e427182b88043014c26080392192014c260803900ca008405782b9000e000401e406580a613040038039000202c415c803d829214cc089402180a613040038039017e04a415c8007001a052401080d105f20ac2012c03d004a2502029c06508fa01942ac8053000e15cc1b5807718b6109203bc0df00cb001c01c849b00720194004807680cb00e4032807780420ae2032c03921920192035c31f064e0ac2032c00d0af215cc068887f01d9014e00380390af215cc19a80530f3a0ae4340814901260082029c00700720cd425f80cb028e195c006857902d615cc029828b10fe09ca02ec00d059e0ac2029c4bf08ed009601e858d0c7a266a010c007000214cc2a08118801300343a4400780ba014c004808107fe07dc03e8007001a00e4010836f066a0344065825b097e29b452583f08043014c02e800900f20ffc03f81f700fa001c006852107e20194237897103360674010802480cb0194029805d001202040068c75007215e42b980cb0bca05bc3404065800e003402980090a420fc402e807901020ffc0fb807d0ae614e4068830103b60a0c01085ad004a11cc032400980a601ac03b800880d70024029815309120342034c0ad1e1500960038025001a021a004c05d00a600e40008573001208a414184f7063a0c040428617057201ac07c85af0b9a0342004c05d00a6000403480eb044e021418e80f900a6002407140f985520322034c0530012017403480e3945601f401c857300fe067c03285ab12e616b2043c9891b8501960038025001a3c0c1528fc080bb014c0008065010e022c02e800908a101fe0038025001a05a403f408787fe021c0038053004a00342bc80e307e204f40af8b43088e11bc257835d01f2414406384d5028617f42fc895b047e1f6a0a1c00700fa0d743ef8087004a207449a823f0be904f60298039045e15e4503805300721164117408780ca001c029800d0072021c09e822f04f619dc0ae897913060d2c174833d08b2266209ec007001a021c07183f107fe01944978053004a15e40af8b43088e11bc257835d01f2414406384d512ae26c411f86010fb5038e029800d007215e42bb85df149611e45a1408780ca014c000808b131e0174004843280ff324c76d4065827a15cc0a1800100a6021c11a808b0072019415c807f0af2002430b868101c616bc32b84b704c210e2071c2c1019e038c154413d8072019415c81c908fa04f20e4c06500fe050c01c82b901be00e400685790ae621fc15c80cf08720b04196861708a616ba0a1c03900ca0b9209ec03904210196029800100ba0194045407f80a601fc0a9807f118200e40b482b9097212cc260809b819e133421c407f80a6003401c85790002022c03580f9045e2d0a035c4b3046501760a98052800f014c02e800700d603ac068406b80d6003403f871b000e010c4b0805302a2) (q (ReplayFast.packedGroup 6 0x118c34a834f191e0dbc1e388171dc106960c4806a8317092482f417f898611bc0ea406b9dfa01ac784416fa1763c5a0b5cf170c4e1fac8509097049212340bc8f2c82d30f3c67b41418c5a052a035c12d1e0201ac0a08eec82c711bc0ec414182823b6a0afc8231e263c3c0cf836082833c2c15f90b31df6097c0a0415987a2093a035cf01025a01ac77681591db50516000814482b3096c6a98f0b0c460afc3ed90b3104a213c0ac8eff0316066c38584070c0a19b43058c3c82b3053477d848d1e0e1ffc124905f1b8501ae7768f0102b2057c6a98edb02ba3c1c7858efb1dfe097c1248a0120be066c6e18bd500d611bc1b7838882bf3b6c7838efb0492417c2468bd51b85057630e86231e5d056678081590002354c0a787db208a18b42bd814b02b7338c82e8e3282b3097c77d414f8c4a31ea0a6c48d0121052e1e88ca0828b39a482d8e3482871f6c822814196e63c0a09fc6251ddd04b67848129025904f60cd8be4826f16e4782412f9df63c147818eff0c4a3972042c0851e0d04b677e8f0102463bfc77d8f050c4a2aba094c6330101027677d8f051e06097c31285b90139021677d80851e05048e0008d98822f189430e8f14820309240b140ff833a03ee12f8a0081f3067450040ef8fd6206c39b90a11022112c608817481db161454f40eb853a43040fb825b041603941ff8bde81c7047437583c718321922004c00101b6000c236834f216e02f416c800881c3103c0fd897080771e3401d407583820c4c3f2860f157a01d45f740d799ea2f9406b8231051a071a06bc00100062f544008493052503560cd8012819300042c286310e5e09c4176868b0af614d436c9074818f000442140bb97aa06cc181827304a2335c0de40ab881e01fa054c0db17aa118c85a4045800206cc06d800317aa0c0c00e90c304e601c405b832d008a2a32052c5370365028e15d87a505790286231907680ef18b464c844700b601da04fc001032e15ec0cd85b30e45026e1b78694812f118c66340938ae23642048c62d16b61de2045c45f107502161249064810718e42cd4081891a435203fc5bb04162adc3f5407d8c5a2e5a03bc50909d901ae0118c5f0b5d019e31882f280bf112c2618cea80bb12340848bd503660c0c139805384a2290a028c00119e500f60ca9071026d00e61ba8e54806f10343884025800245ba010c1fb17e5005e1cc82b8802b189c76e400d878e0dbc40b400b83160dd43e240098a2a013409940078002000a002c0ef081e10348074001802a036c00580210ae6002401e8015000a001c01c85790002003400b8025057201dc040805104ea0464057812900fa14d432d86810d92115428f8037069a16842284037807a001401c857702d20fdc3be85f1010600dc481402581be005200bc01500721514033800d0012002c13480150102034403f8323017d00360058015007212ec02982b88017002400a80070072002c25d82b90292034414780ed01620142005c379001300540028007001a00e42bc816b000205a42b984b5057214f4298853b0232044c0048067103e0c8c0578017004a017c32d805d1b46002c24a82cb0b5e185a02fc039002a12d415c85310a7a001c000815a80bb00e400a84b5057214c429e800700020464033800902260c8c40040258072005425a82b9007a14c429e800700020464033837f014d005e01c8015096a0ae4298853d001a001c0008119103e019c01e8021002e20e428f40178072005425a82b900ee00f4298853d001a001c0008119103e14ec24981d300ba002408980af00ce0c8c002857902d602c400b865b18be0094745825f1da9017601c8015096a0b1201ec0150042001c0068039000200f425a82b90a7a14c413c881f023100f600a8021000e00e4000805d007a130415c814d023209e429a85e5004215e42b980eb0d1500f602e80150042001c01c8579000215cc01e86870d020a3c5798145106a21dc29a81110d120ae409680e100f900f601080070002017c01e814b011500f602f83010079017e00a803d051e10e40ac405d80ba00842b98015000e003401c8579028a20d42f2881f0d0214d42a2405d802a00e42608097057100f650c8006802b001c01c8015007a017404b82b90966316a02ec015118200f403380070072000402e84b3010e0ae429e81130646231a02ec05f002a05ac4608169007a019c0e385a700ba00f417e80ca80bb00f4033816902d60054460805f038a007c053800d056201740974067801a01aa02fc03d002a00e402f82b9096612e4065800701fe02e202fc03d002a0084003800d0072020402f82790122207a02fc08100be008c01e8021010a027c3a9849700cd0216040805f007a00342b985ad010a0ac402e82d3016d021602f8023007a008418f82f9015204fc0ee405f807a0054010800d007205ac25e82b900be02142d0809701261a7c102809b05a60ac417f845081370054460803d034a02da04bc021000e053404b8278812700e400a84bd057200f446080ed118d021601c84bd0572230401086af09220e8a02fc039002a12f415c803d11820014010801d01261abc358849102fe026c042800d0af20004158805d064e0b4c168865b014e0d1c02f409b802a00e425e82b9010200f4010800702d6026a049c039002a12f415c803d0042001c0b5839b0126) (ReplayFast.packedGroup 6 0x6ca0aec15d0c66293c19f415d8c660572120c7e121662d3a074c0f501d2298a0b4c5b902d108fe2be8b9a812f103c0fd8096847700cc0034231868a41ac1d7421f8a720d9421242178492361a102c4e5190d07ae41882f108fa12241254191958e1f620c2c37d05bd05ce1c9833882df066c1b7802282d71394636415f9062172c6218f90829f139431985cb08b231fc19f40fb8b6a1faa042cd811f5d00562b890488017096c1204003800602740058585010a005477c86271ddd005604e80850422000c0058583040a3c0400a823502b62cc479086271e19021604e8f010006002c6a985830b0a08d42b880851de6087c0f54085800615c478082350016021404e8d530b0608c485d8172810b027478080030016354c2c182350ae2085a005c235013a000c2b88f010016354c07780fb010a3c9410f8184810b3c04001812d013a08d4005808501f6354c07785710b12364441088530ae23c8478d8407044e1c2c6e3907d01b60644067906108de130c5b683111e39021607d8d5301de021207dc5871dd9021610f8efe801708d476d809d025a000c2b88f01010a3644077800b1e6216fc0b7400b81de067c0058f211e1a16fc07d400b81de067c2b8815f04be42ec2df8f2706ea002c6bf8384810b000c049808481df31f40a786271e61021604e8f011aa63b6c11a816b029e027411a8edb1e02354c0b5812d01de02120b5c16b1e6103be11a8edb013a3c040778d5321763c32077c2351db6027478080031aa6067c2b880ef06de12345a18366842f3b8410b840716ed08d60968f02844b08940d1837d185105ce0ad8f0e82bf067c78b8f0f02be0dd43c787cf0fb60d040b983ab049908c611a8230846f12340bc42358b7a42ea118cd911e1906166c88f1e813b3c040018edb025a08c404e8f031df6061477685851e1216f4312821e830b0d440c2409d813a160c77f423389861114830844b07fe325439b409d9e123bfc2c38eed010a013c04e42318ae2364477e422786fa085210fc3750ae215b43d487df089611142378c24842f364476f41eb9b223bc20bfc1fb0c11058e370817f050904fe27a8d7f061904be188817f02f104b600180931e02000c0978efd0b023bb42be8f091df6053c2de87db208a04b4661412f9e02000c2bf857d1dfe16f409784070ada41843ef8cc8827304fc77b412f9df61894784412d839216f42b8814b1c65013e232805a8007000c0318f09027204b40978f011aa6058c02741979fbe0fb20b1ceff1e0e01ec82b8463069e05161e38b8282732cc4027412f83b2013a096c189009d045e08b90991e2d013e02780630005032658a835908961f7404fc447214a308200ac0151dd501f620483df20c211bc26182ec80ef41445f64063891e0322027cf091dfa3c04027807d03d604ba027cefd00fa04b476d81eb1e02000c0a78d5310421eac3f590a11e063bec03185750c5a3c1c3478249009e2a0c0ba86e903a2066c2f88197078e096c62083f10485018e780814f1aa63c0c2b687df042e01dc031809f1e46431c736409f849204e404f844b04b6058c222406380c60514225844508de3c1c10ec68f041101de2328445091201da10bc14b0ada1f7c7938375218a085a0f5cf01000604b476d814f1aa61fac85080810c5a08720a2c14b0f520512096c12d1e11020e0d187911056020c0f5415d89a231fa096c1230c6601f47808efd010204ba03ecefd00fa04b40018f091e023c2c6a986231dfe1fb43ed87df104a101c3048bed03ee04946e1407d9e123b6c001812d1e0201f40ae8d530fd6428410ecf0b1e0e3bec075824916dd000e0018eec84370fcc1a740a98f1a0892001c0a91aca000a10bc2171cdd086678386211df502a60548efc842308641088f2e8433187c3108f18842f072471b42138c4e1884797415b833e056a108c6271e2902a60018edb0152080478081859e06067c77f815b86ea101c1ac824d05ad02a600180a91db608047808d530406206c84587db0c62052c0c281371df63c1c0ad87ca840b3c9c3138f0e84073c2c3138efa830b1194397415ba08a3bfc0ad8407030a025a100c631010107e63188b96800300048bb41e38002286a0eec0012305076e000884083a7000464641c98002416a0e2c001187106f60009142834b000442a41438002449a09bc0010af502a605480030c5e3c0409b80010af6170477e8f05079e3c0c7358efe826f000c3178080815302a4780844d000236640a18efd026e0f3c77f8f071df6188462841438002366478240a9800600043db846506221b546774097904a181a035c4890885000e776806b1e0206940018f311dd216fc78b8627012e42ec79540979e2e3cc43138f010b7e2cc479682490152025c6e640a9833a1c8a001c1bd034a01ac0e981c51e0207646a981c902ba050c000825b04be3c4c78a8dc5033e0cdc054800310020dbc2448292839305740e481db0b7e097c3ed8f1304323c3a0edc15d039216fc07c41d9958a123420e9144838b069403581bd038a074e65d8b31029e3c040e981d90b7e1f6c828869506de0e6c8538dc883b3025c6e741d3833a1a54231836f03920afc3a890a1002634cc0ba41c9833a3c64797825f04921e9a0dec1a51dd63c042df806b037a3b8c76e825f038a3b9c6b98262838b1184370828507ae436a0decf0100d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d614b80070b76189c3f590b3026a02b46608f08826b02b46a64069804e02440ee806881bb43442d540678b0e009c8a28007082a0eec675845f14dd009e0008f4100ce024400080dd00023a4c000806701223eec14b85bb0c4e00043f590b3026a07ec0568cc1004e000c1469020826b00047b540dd9ef63fbc75185bb03f60a5c7f686230416426c1ff819f228a15fc7f340678122019c000848d0ac616c41b78d770886112c7ce83430e7a3ee43788fba81230814048848d1abe08ea048cd010002050c128800280bf18cc24681ed00bd01be18c8c9b0f4641d200ac62d08ca0a6a000c297012200040c1801500bf12346af86332092136c0ab8445089a01ba00ac237074e050409c80150f8202440c183a700be3ae475b8e9f1d6a1c2c12f80ad04c6399c1468eb08177182c4a24015802a04a405d406f848e01ba05dc0150c6600040488183091a11348248d5f088a136c0ab87c3017601be05980dd193e07340c04015852e02441d38141026a00540dc8779098601ba00ac5bd074e3f6c03784c30992005209ac1f9074e050404880ad00de16f42618015802a0592037c1fb0f7a01bc3f48135208a418c85641f9891a05e40dcc5bd029b04e402fc48d00be15c40a64165891a060c8a2816507fe108c3cc854114d242a41468f1f1e4207ec4344165a28a108c2a090ad04b642520a0c0930281053611984488217327c0dc81808003057400040e58b7e3e9206bc5bf1f81032e2df8f48816335c482c40818c4a189c76c4001846e02440c180010ae2160c2bf8139010216f440d881101623aac7528ead1cea3aa4347819f0412166c237836f088a035c6c8844b1b6a2c1c74f40b1800202042de857f0b0604e404880b101963d440b28f52819702443f590b303f6009a058cff102ca3fca040c0010b0604e42bf8571012205340408c73016239ec73c8e7d0b7a097c51e40b1a1664284048819f02ea09246c08ed481030e9c7658e771d9a16f412f80e501f211bc6dd80ad0892001c001810b0485000610081f9016202440c183a7091a020464091450aea35dc2118b4719d6150485680cb051e09cc18d831f0e0a185c2f585ed000244820fcc3a703f202440c183a7027212348a28c1f07fe0a3409680ad0b7a418402f84c91fb502c610082d70122060c1d3848d228a35dc2118ceb0a8242b4065828f04e60be4058811505250b5e1d381f90122060c1d382d682cb10340b242d7891a0e448a287ff0846150485680cb195e0a3c139831f1b46433216ac5b90b7e40f2169cf950c3e3e62168cf4f0c3e3d4a167c6270c423b5a148c5b90b7e3fe209cc1c30575024609c858701220e9c8a282910eba0a4e24681d921510a461d38587228a320414982908597188c7ed42b5897e055a09cc2b502720b2c0948f80859704e415a8633091a062482484450986112c2de82d10c3a05e47bf4139856a04e4094c583025104e605682b50c6612348248d5f0986398c09c8c6a856b0a5c15a8e811f0632142df82cb0ae20b3a165c5bf190245141ff805f20c23ddc26482931ddd0ad615a82cb0ae216f42469049088a130c2258d9105a3206c830906907fe0d9c1b7834318d63a0a165c2cb091a32048a2833107d90b2e16582b500be3d9a167d049081a21920a6c571029a4122165c5bf1ee90b1631286211da90b06312862120690afe2df8f98857b2a2c2ac842285770aec30f861d1ffd0aee7fd86231ff9017e2b6873d190245141b783ff0686017c8304047808e05f20a6c4c318d5024604880750e960e9c0488a61057611340a642bb8afe32041c68f77015a0a34778414d829a16e42bf83cf19021b8c8a2414d874e0244530857f029a32048a283ff051a0e347788f771f0a1b2c7c3414d874e0244530857f067612340408c81228a0534146857508462d1c6bb854119d6032c0598c9f0b4a0aec5c583f712890aee7be80ad1de90ad631286271f110aa61e8814880eb01d400340918b16113404840598052016214cc29915550a764df831881e71acc07942598b860962107c4b7041d0a5e31890d6846b139c1ee41cf87c6366a0a4c5bf141d0506246836b05260762048c091074e0a3449d8234812332ec1d38091046a15fc246836b06de0db4040861b039e0ffc1d38d7719d6112c0a08a971f49050652d87e720d20d0c7c586cb1f4503ce3138ca68123024479d8f3d1e9239cc31385bb081a2a6c075c3d1028638e2048c067074e024474e8e9b1d1e29647468625057e03ac850819b028605d47148141052d0246033857f074e1234040836d06d602442ba861b07fe2d1c2118d7706de052467590ad0196050c225826b0162448408a80f305620b442f8829d1f4a00dc7e3429d874e0cbc14e834321721cf43788e48853b3e8471f8f9f03ae363a149c48d08522b12148c48d084615640a4824315150a365cb8631091a15fc8a28d77084633ac0a490ad01960a3c058827305f20452144c1431cc10a16056827a850716f46c5427f815a000a13ec1c91c7d09ee0de800284f342f4846427580f61f7c5f642718c4240aa137c46f04c30dbc1304269872a33d44398be484c32f9465f8bd484bb30b41f0875681930ddc064425588de35c452f40c9880e16f40644251829e093e0568f8e838f071c546424d864e3ca428842478c66412424680db0486136c0aa4243891a) (ReplayFast.packedGroup 6 0x947848e330bc23c142fb8f030b02048c0558f0a844b3c1c6e18269041e3c24781868f044908c62078bec80ff38741bb900480bf017c0008f3e80bf00047c680011d2201fc0008305015a000c1188fa71f62189c62a8e41003e3e6c5a9805e80ff00041828231015a000c7d38fb11bd2189c67681431c8201fc3168b3102963e6a03fcd6d1f5e33b47d682490c4e103405482d100fd08ce0148127166208ca182c001015a35ac0188efe860712fc1d140c58b7616f470b40758b822b6c03a40738cfa20c40628072846308c417a42819fce3fa47e88df90c1a068c67c40938b020bca046cb6b0501007e06d83d10b7a10341d790b90fce0dbc8449069003e0d14046844b012600fa118c231015a00047d382a11dfd08c600083a7060602b4001818919063e6c2258e9107a208c213dc62504f50c0e1d3827f0002050c72042ff805e3e3a17cc04905d7076c0de8062850b139c6e1422784ba111a024c001050a3e341428049039238f417582f91f2e009c5988f8b07a215ac2038e6b21723e441b785b680930a146f280490c660bac11380c91f150bee48c835885f30bac14281c91c7a01242de807903123e2a17bcdfd01923f52113c00d05d5056615d861b02b2188c70080c902c63f620acc16302b101261428ca70091056670180c91fb5012614280011f1a012417583a7050a0a6c0de8003044e07242b6873d20ae08d41948ff31fb6056472b4227874e0a6c2b6822720ae0ca2113ce03044e3fca024c28500920bd60008f8c80930bac1d38049037a08840014049850a0bac1d3829b080e15b43ef873d20ae012470183b3001a3f6a024c1c90092395c03c8fda84a3094418842f38c5a04da178c4070c110bae0ed8f8f050b076c14242e58b023eca171c3771abe097464142e188ca1962100c2011fda0b7e1008627205d03ce07986251f990b2e70c82ca85b300040758f3e85af455451f40838fbe020a168c5811f510af62de8f9c856b0cac3b78b8282cf101c0b342af8b6a3c12155c3831fb10a766f48a3f1f510a6e15f8f8e853316ec7cc40dd81ba16b201ec1b700790a5e1ba83771c210a4e2dd8f0a851f182c3c5428d844604a213dc5bd195108ce2318233210d08862648aee841b2a9439e898483f30b4431086271ec5044e273880b07a610942ab8c090eaa044c09383fc83db0dd40b840eb82ba03aa0c7c37702e31f6c828835b1afe1cda075cf4903da3cec313818f1e82083473980eb1e6606c403e8f4681d73d042038f490c4e07e479e81ed16ee3d0c075800300c61b2c7a340eb9ce607e479e824b1ba20ddc0758170841b063c7a08f491e76189c10682510d9d08367a084071e763d247a386cb04f506c6660822102fd063e79d80ad1ac2001a091c581024503b6247818f01da083418381b084e30d141ae83c707fe0efa0aac0db091e1b3c0d984d902a909a6247818f0d9e419c106425d88de0aba128c4c315dd092e06d8d29036e049413588a5003907162e181c4836336840d842478b3e2fb2121cb3108c603f211bc571012d07e60fc800d1e8108d623180db216e375428a834e801b118c1a7800d069908ce5ed8295158508be3188446841f1b340e782b9045a12241f641f99e761d540568eda82ff103c0bf41ed8b763d220ecc37d07710736231909e838f170c017822f04960f020a6c44b0b95046e0ae8f98821b0f447194093823642da037c15d1f8d017e20690b080bb09340e3829915190006246800100be017420b8cdd08220d9c2b8820f088901760ec805d1e020174127405f80ba00040de805f1e020174127805f891a000420b810d00be104202ec05d02ba16f414b8237029901761d381d9012601740ec81cd1e1a05747ed84c9052e0e9c11b82bb091a16f483083ff00dd07360e681d9837a00020e6c3a7012641fa0dcc46b04e501761c78f8b00020a5c0de805d074e09fa049c09303b105ce7b08f5f1e962b646eb41418556392a06bc0d71f65032e0658f40825330cc3bd85ec817702ec302410987a22ab2048c5bd1979009e312861d1f29000600080270212399401380ad1d19009e00081cd004d017e1b384d902e5009e14b80270122017c000810901de3bec00081091dda3c2c0dc8f088213139c018904b0539009e14b809100be02b4013848d1f323e5c7b28ca70b7607ec84d85530416066c12d83ff019e326c0598c9e812300040138587091a02448a28c81021208d453083a5082a0ad208fc5ef0bd6079c08f40678b6a4212000c06700023a4a03acd5f09d20972033c141000207b40fc8027025201d42bf8fbb0e9645140fd80671f7107e6094802714c200047bd828d1bc107b62268129852e07e4000812903da408481780011fda189c01380210342017470a4129800207e41a88ddf1abe3c0409480ad1fd908161388fec8403188c3128fee83f300040f6805f1f1e097c7c78fbb0c4a154a0f6c001004e12347b58587021e161c15e85b080bf017c01340698c4a01a2013c027039a050401341cd86920e1c048857120921064222409186da0edc00340698c3a3faa033c3ff0415009e0348e8d00d23cec0348067004e02447cc8f65039a186c31190d71f2d07360fd85bb213606740cf80251bca09a47c841b984be154a034c02700d204d20b2c4e7062104d60ee8ab280d3019c013806903ba04d20abc46f0885)) (q (ReplayFast.packedGroup 6 0x49409183011b420244103832d0452088c2d58add06de01cc316817080e712f4094840b21a215d41768e1b0701013e7d9840f06ea2ddc58a9053012100f61028363205900e600f805f002200e4056803d0b86186c09b858505de03bc0279098807b103c2e1803d03ba036201ec3750f022ddc58a83c70b76112c1e985cb1e1500e603b80a2803f007c7c9801f007a02a403b801100be3e2c1a88a7f1f1e00e41e78f9110c216040db8d29024a0dbc1808207045216b201ec077003e017c0088025181a3e2c04680251c7a103c1ec87811f22160403982d3007a329a039c1251a5206dc0128072811b38f407d812b03ae0f6484290a108de1a4422581770c8211143168f94803f004400f86250c42189c0468113015a000c09e8fc6811b028400f86270c42189430d8011022602b411e800318aa04f47dd808d1c9504f627480ed1131044e00f86270c421894008811301da3f32089c4e50b8a2b6c44c40a1803e189c3108077014202b40018fa51bb23e82050c01f0c4e01dc0568fa505423bf200fc05f00ee004408980a1027a02b40018c55065e103c5bb8163003e39120b1c24b203d04f605080ad000631541fc8aaf03de0cbc72183510842075c1ec8c411676092c00240a19f3e02b40018c5519c203ec1b790a1027a02820acc4090e19044e08980ad03ba3c12089c011004a02b403b80a303ba0abc71985d901b3092c78140a3815a077477e40a197ee38fa03ec83d1f1d01de03e80771d19026e729861f1cad01de03b861b00222cc4050407780fa026c051807700be027c05d40a380fa017c05180a90177212c7c740a383ba026e051807d00be0d4453f809b0b92027c42582248137026c054c5bd05cd028e00880250469027e2de8f8e80fb004403e82431ad501f600880ad1ad6000c015823480ef00c40e5401181520e9c02f80a3002236d41a88a7f0b7a058c0418e9e8023017c03b840901b2058c05180111bca01f42de808386ee2fb458a82470fba112c30d809e80fb102404185bd00fa18b40ac407d9fb616f42048fd70c3e0ab454d906118b21f6c03e8575078e130c2378825055602ec221408386a201d431981231fae02ac7e9891901060bea03bc01101b2058c02f80a31bca3e2c7c785c3058601dc40540d982c6017c051801101b2044a0accd6d1fb20b2c15640d98b7a095431682f7050218b46fb8039079e2abc6fd8bd708de357c22480d902b109562de840904aa0a047ea8ff505ee09d43188ff685030afc7c542559bee37fc6fe83cf155e2f5c30f846f1abe380a128c20102e1044e0b180a300be00441a881130c5a0b8c6f2825105e23f44543820106ee095458a882b0896026414042f189ce11242378a8f0fb241a41618f8a84a309446f242e78b6a3fa2089c1630146004402f82e302260b4c12842e59fd6187c7f74251881e0942089c3511bfe37e46fe8e030062139c089861f0aea0b9c09542e3854237e41718fd084a330342b687df17da3e2a0bac46f098605962de883c82c7017c00680a8813715b43ef809b06b1052e04d8ce08153004405181dd1f1d028e0b280a30152004402f81630c5a37643e0814b04a2063c312862702e9052e6ec87c10c5a36dc6e086270296050c6d442519d72189c128416382ca02a40b1805e82cb02a400880a302ca3a4a051c0a900be04bc05142ad8812299462c40ab97760c3c57740a38152004402f8b3101562cc40b280a30c4e0ab41ef40a38c5a400c70b8d6d02f21194100846f0346028c049902281331a7c31686550132117212ac3770fbe1cf412a835681570a847ce82e31bd502a605583050022017c0548e9882eb35b476c40a98c42092474983130f82206c827908b14d205d40cd8db31d3a02a46b68e951d3616040ca81f705e102ae02f82e500220c341248621062610242de8aef1776206c3ed8a9b098611bc845881320a20f1c224844305da05dc0ba90c50ae215d422581d103360dbc32386490d1a164c37485d50b5e17c481980ab20610c4e6af846f17750c3602f82e500220c3418983159ada04e2189c5bd0ada1f7c82b800d062608c47d043139c0e0ebc0a18dac861b18cc6f8818901923e82172c05f00220c147db8deb061a35b47dc8fbb0c42092404880ab01520b92186c6331abe13a464190cf08de112c4e28f9c8617167c11843098b7a212a182c305002101de1ff8076860b00c46b542c386ee139c52f834108960f1c1f4407780ee1f3a14fc179053e0c4215fc40906ee21aa112cfe908c6001c10d8032804f0f945624011844a3a34112805f0022009c7c78de516623e2c31680c8804f004402f82251f1e37947ca8409060a3e2c0318f97004e2fb455a87d920a23e4c16187db1f22048c15f430580be08940088f8f00c6001c7cb84630066009c10d8f930b7242aa12ecfef06663fa2008c05f044a37940088b311f160ddc134817904ba11bc7cc8ca707bd00461128de500be00447c582691f2e009c182425d8b960974418430586ee103c1188b1520a2112c3ed85cb0531068e2d98575031d00461128f951bca017c13480251f2e083c71e8f91011e0df40d180111a450aee13482ba844b2acc112827e85a30ddc6f54225815a017c6e1822516623bf41bb840f04622c543ef844b04d2172c7848f0b05261fb2112c0ad1b86017c78382190492089477e837704d2) (ReplayFast.packedGroup 6 0x1363668d65010e118c1a68ac51b2215c4598837b00ba005c1b781831e0200e420d804f08de0d6c3ef80ad00d500e602e804d0071021e004801708c62b140de90af216d00ee3ed873b20a2130c0ab835a802f00242318001069a005c562803b074603b405e84b107da157c6ea80b9020e094c6298105013e01746c8809104b6130c30d83c70e7602440c187db208a0d7c0c6403b8012118c562801700ba00ec1fd8515017e094c07b80b9018630ac0038033022a0ac418f81f102fa066c6c88001106e186c1e38d651662023404387db153641140428a7e810f404480b80871d7500ee231805d009e00ec01c408d88c60d3400b805d1b22186c1b780f7106e11bc60e4081829202b482b8fe106663f8a035c25d1fd5017623181cf0eaa375410780ec802f118c1a68ac500ba005c23180fe80bb2b14046848900b9002600481c900d600240ed8b3108c600040c180a903f2032c0668d91009e2b141a685710c620f1c04083a309620fb426187db208a1cec0b9408183b62cc4366803906f60202066c00903b603dc2378b31015207e423180010d2a0d3c1b783c7037a033400140a980d60024231800101b202a4027834d060603d60de8dd481d30b4c31386211f950366035800903b62cc40c186cd1b2235942b8837b0152013c15c8081837a0136231804d02a612240688081037102a66c8861b0d2a0dbc035800903b62cc4000883701ee11bc3ed881b20a2422c1ad80a8819b032c3ed80cd20a20d6c7ae84c91eb1033639d8f4080d700240e481bd046901361928dd502660a5405f40099662118c000800904360d34026806b01da0e8c5df90b501722ff4258832518a60332035c009158a0f94027803905b2013424480011b2218c4048861b0ae22cc407a80d8809b118c004834d158a0f9410d8017809e005c01dc23b09ba01aa004c04d001200ec074404d958a00240808463000e013485b410188c62b1407fc3fb0a2a42da07bcac518560fb2004c03b00121d540e78b3108c603b45df80bd1baa0cb45e3802b07ce34ba076c00106061a52004c03b03060094004405d8d2a0fb41cc822c80770b642318b311b22186c6b28cc7041e03b407f8001007603dc02e40ff841e20da07dce5b0c3e3962074c46300020d3c1a683a30abe156406f84b107f62f6c55140e3a09a0b9206cc0d90b761f6c07180971d4616ec3ed809701d203fc76340f7815a08cc09640f588c60d3c1e38d910c36065a076c2d9000203b407a80f71fc2212c75340f785b203dc8558e0d01fe406a07bc2d91da23b3c0c58dbc81eb16fc14882d51c3e062c81d40ed9fd24094709818b204d03a66dc81b11c29038e7058ebb033a008206cd02d1fde3b2470b81fb042d02ee04781912189017605d8f8c801301740ee800880bb076c0ee80db00b900ee40d908b01b2075c01d81771bca09246f840d99c7a391c0808daa817702ec74640a99f5a37a40808f8c80ab0f941a780550716078430b40a19bc23f7204fc111023202d405787fb019902760be802503e5021e0439012811b0f8c00b86d2810f218c01088290336016e64f817d048a074402d405982fa06ec02c40798b7a01e2040c41d158901a6034820480fb053c04e407781e6329a03ac2cf194901ce17c801080930124008405f837e33a202dc61f01c5013e1f78d9a807b1024830403988ce0e5c15c401f88b23752008c05f01d6007c746801101da017c00f8039007a01dc747827f18aa02047498ba900f238a201ec01f026900e601c801f1d1900e600880ed00be01dc00f80391d1e320c22582a114b23154027812300ea00f416287a8809f007c03b80391d1e0a843198e931d3609ec74b4039807209fa01ecec31c5a3b2c31280788073017c03b801f1a4e00e40e985850b023a5474d83750c4a053439b40399a76074c0f5821f1061007e01e805f002201dc00f8039009e077402d8c5506a20a6c53f80870b0206dc694812506023684103832d0452088c2d585ad06de01cc316807c810f0a6c62a80870c36344c03ecb1508961114223846f098601f2043cb771fce01e4727405b8246357c641846f089605847c5404f8072007c008805f06a200f40278a7f0842000c04f805b008602342c081b71a52049418081f7040e08a42d585ad06de2c541ac8c630896414407b80f501d21f6c5f0850b0c36021c222408d813e0d4453f808d1f21016e02f835114fe048c02d8f90811b0dd45bb8b150c36112c222844708de130c41e826904a1016e3198375162a112c02d9076809f00f401c801f0022017c2e18025009e0234694812501260c046d0820704520a32046c04f05323e442078b77194e16140e282ba809f048c0af403d807201dc7c5403980be00e40568003003e004402786250c4200f409e812f062900f631386210c4a00f403a8d6d05bd013e02f8039015a000c0088c55003e013c0468581036e34a40928123060236840488207065a08a411185ab15ba0284039408d811a017c0278409007202b4001801118aa007c03b8d6b015615d4319862d01fa112c22f8b1506de33d41fb823912890236027803900be004400f8077015a000c62a82bd011a028631682ac811b102454d82ad20c21f6c62c83c70aea18cc261905108de110c1ac894506de2fbc67a404f80be00e405680030022315400f80771f3a013c2c081b71a52))) (q (q (ReplayFast.packedGroup 6 0x37d201bc61b044e112200ac37501fd002e0ae80170012002c00a80299ca23f6c30f8fd6802f028401f805d023210ba00ac00b002a00240008f9a802b00240ae800b005200dc00a80530096013400b8006809b0024747404b801200e60ae803700d63e72014c00b03ba027a005c15d00160174074802900023e34014815d002a002c01c829b03921f6c828804b01e207047c78e8d1a264312025c02902ba002c01c829b0ada415c0e480891f1d00e6012800b805200047c6804b010600540ae800b03b600e401d81388073002c014815d002a076c14d800700a6005e01d81830fb6414400b825b04e628040a8819b03660a8c5f2401797aa2004237807106b60dbc67a400b8096020c00a815d001604e40aa803a801700a402580170476012c00a8039009e066c005404b8232012c0ae80e8809700a40008f8d002a06f40ee802902ba0a6c026803900763e3c0cd81c10fb601ac4118ea91d5627f4752403b800e1b3c2479047011d007e2af801e805300a400a803b00960724000815d1f62189c67687eb2166001c0a18047011e066c042404b80520574048804a80bb03d412b8311007e2e2c540404b802a00ec0e4802902ba001c02580e9008e066c0e0805c807700a400a800102ba0234676803b1f4d013608c80828077000472083d102ba3ec43138aad062e013401d8fae811b00a400a815d011a06f404180e9013602b4633409b82ba06f404780db0fd615b4859873d015a3c047198f0914ce05bc6c0408f8d9e1cbc24780a520e9023600a80070052057401980390232066c0e080e901220176500825b04be2f54247805c805300a400081dd017500a60128028807f119412b89b8805300540ed804f007207740cd8155010618646c08795102202b478189fd1e0d002e0468a010016315a00ac0290029005e0ae8298802b00540048f8b002e076c0e481bd002a00040ae8083011e00fc7f28e4d1fba0424787408f8272026c06180e2807f005c0ed80151f1e37942038246802b00a400a403781ca3e72014c01702ba076c04840158012005400b81bd20fd00560ae8001002e060c014801503b607240de80e9007d00a60148017037a002483f4029802e072401480370107347418880a10216079c62440378052005c0ed800102ba00dc063803f813a15b439e803f06ee02b41a0810d1e0100de01b806d815a01060008efe806f057401b81a3007d00a60de8017802e00247c5815d002e002401480e501463e72014c009002e41fc00480171d1e00240ae8fa50c4e1fac859802919823e8a014c0011f3618c436782ad09ce3e7200bc029002e05746f282991d1a00047c680411a3a0c44050829f05ba312402cc0251f1d01060008f8d02ba03a41854029802e05740148d1d062205e405082dd0a623124285802509d900de0568210805305740748017000202ec01b8028807f02b46e1403782ba02b414940298fb641440568e650462370a00bc017006e05740c181010052139c01f84c3002a000407480910ada010439e80b503d203da020c183002a05743ed803d0082208c6d98e9503d22e2c0c281a3051d00fe0008fa71d2637ac7d981a100c100de0c18017002a039c0ae81dd007e0a6c01b8f8e807f05740ee801701ce00240898001006e33b45d480c5020e050405480d6806f03a4000803f010603ea00bc00102ba0464065805901ea00a40f484c309ce005c41b8f8f01d201047c6401782ba20dc00080090b8e031c00b8037008300f46d98ab51d2d005e0008009002e3e9a01fc06d01d23a447208d391f6237a41e8808f0e762a6c3f5856d098a131c20187590e7a010401f8a670592311409040fb81d236cc0ac8daa81070ddc041856d08121cf45338e28819705740ee8091000204640658a7f01f63e340418de481f7057404880011bf23f7407181108197057404881130246049400081c3019603ea092c0010ada415c74883af1c81048e203815d0106048c31086271c41048e203808301561f6c11b8db2818f186c06381c282330c440f180a0822700040ae8091209a37ac7d38111848e103c749410b84ae042c0504107852e0dd42df807e82030c9c192825303ca317207fc3771bd903de01486ed09861dca014c1270052158442440f584a607940c040d987a20dd45a48c6120f503362258c830431032e2b580c387a20c5a05ec3d5056902ee8498f8c816b3eac1e7829c8153068405d40a188ca0b1a04fc00905b50276056804c811b423c7c840899d1a05a47c9408780123e2a040c1df02f901ae3ed90450ada1f7c62c826f218901861208b8480bb3efc74d8fb908122dda01bc0371f4d013e0e0809c806f3a447d580371f35005e7ce82d1002d00260c48008809b06f477f403b84be28040cd803983e605f200cc0b50032018200bce9319c23ed2004c009158a005c1f38057078e2cc40008143007202040048ac5002e0f9c02b88371b22186c231834d06de0f1c01d8039849e3c0200bc463069a000400b808700720e8c076855f01e900e60268ac50306359400b80870d9a36442b88b3106f606f401c800100ba013c1e3806b01033bfc0408fb080d70004050404d80122b140c18463069a359400b80870d9a36442b88b3106f606f401c841b0a2a02e406180bf04a60174027883708de0dbc1e3804d06b61e843f083ff216602240fb912b1a05) (ReplayFast.packedGroup 6 0xc00f800d14c202e46b680170232050c00986210c4a04e403482c11cbe0364804400594c20234002814704d642fa00bc00d000604640008017003a35b400f802b02ba0234016814704d603442378faf1f5208747d6402b800600740068013003704cc2e3801b0ae210f470d80648037046409b801b035200ac0c08253059a05540a390910cc203440578441022900ae0de8143170e08ac8398d9f016e02fc0cc80c1087e045200ec003001604ea00bc0010006002c5308f688027003400180310f85003600180ad00da0034009858b003a005c01c85750c5a18c4319804101fe038c05a83ff078e00ac1de84d9099e027c15c40418086162c00580011de23c7478f82e921ba007c34786ab0742371c1be8bdc8073028477e4017801a02b400b90a30b96119408b4017800602b400b8212803b07340e784631baa036c0764013800602b4781800b14c23bb2006c0ad1e02000c00580ad1dda000c86e8a61003a003431987070026095c170401380da02b484c80aa801b000c53080ad1e0602b4001806d002e00740778013001a007e530810f035a15c46c8814c801b02b4036801f06fa00346e3401f815a03bc10a401381be028472e80e301fe0dd406980cf08de14942b8857500360f1c1e483cd02121d44408810f0336112c2cd8599088602543058013023e372a00ec06303b6028a001c0ad007201040758073015a00e40018d650c623bb477e807d091e080c0698075021a42cc1308dc2800701cc056803900063c24776825f0c4a041c07c819b1b86036c012801f003a076c11680a70622093201cc03900023cfc0a18e4100ba3e6c04e8f690106189c0358faf04be041c07c819b1bd202f406d8045000d01ae000872f0d9e112c26184e705063e9a02ec001001235940248f6880730b6403f815d020e067402e800901ae379c0de8e8f03ba00e202ec15d00d600c427386cf01e6031c06a87df0e7a15d4224805d088d01ae03f8107033a066c0ae807301ae01ac6f58007017a036c01d8045808a03f4244808a81af03a405e803e80d7041c0ce8079028636ac0de806b1c5101fe03980ad024e050c71d807f1ece001c6a680791ed502f600384650622041485b407f8eaa04947b5402d80163dd46b681c3000221440168e0f1cb61f0c0188a61202e406405c900107a2048a016c02d14c201fc0ee80b9200501fe01681bd14c235b403f80b92016403475c832100f502e60008463069a0e8c0768bfd03c602e203fc36f14c206f403f837d1c120c246e0407f8d2a4012016cd6d00020cec3e18031005a298406b80f1017a0dd403f40f1a06e04bc14440bd817a40e476c8e230812044a05ec07b0fbe02f41ac90c5079e004413b40d794c2408c817902d052e0284078819b0035035605d905110160f4c27383ff078e0d7408180d480cf033c84581d707b2019c0bb864101ad0556132826b056d04a609481af0b0233f406e412999fa04a2058c409079e05a43888bd70fce186c23790690161054e30f8220827f0f44203813f015504a60d585810251027e2af809e82a30574528407d801601f20a7c00b1ed5011600c8044829b000483e414988c60c2430d844502ea111a0a0cdf11662379a09ecf6716623dc209dc0011ed104d60058f3a8267357c641845f08fa0cfa097c3d101c504b61e880bc825329f42d5408f83122b141e38b311ee23e0c30f808f037a2ab4777408f83122cc47b88f830c3e00040478f78824f18843138f711bb23dd2092c1bd011f0c2473f403d811e00f2091c08f05ad036604780d880d7023c0354121811e3162089c08f03b1044604782ac821b023c0b84097811e025a085c08f20f504260478736820f023c13c40f9811e03e2080c08f062d03fe0478b7681f7023c14340f7811e20fa07ac08f027501ee047807a81e3023c19b40e5811e41b2071c08f1881037e0478c5681af023c34840d5811e2972069c08f0fd5033e047881a8197023c82740c5811e175a054c08f0bb5029604786048123023c1234075811e063a00ccbd5076206ca008c0191d32029400840198022032c047815d0c6a01d406280a91b7620844298dc101220d440518dbf0e161a3c131866b04b611bc06880cf0032168c62f83a11b6e2a6460d40a9811e03140ae863500ea024400880a900aa00642378da7001a3b0a00cc01100320154003803301a609ac04640d381a2051c04640a9811e0244062815d0c6a01d400880a90ada1f7c3a7835b08de023413580d1019e0c1c06980d50325031631a8011035e160405180c4819706b40fe80f103e5031e047856c818b06540da8ac11b422a2406e40918002028c0488ebf0c6a004475e868f1d4243743558011011a09ac0ae8ec104121c2c23780d1028e2a1417e8e69054a2ffa061c08f0dde4152046d0dd108a023205ec08f22ad02ee04787da816b023c0c340a986ee0df475840a582ba005a00ccb8b01e215a41f981e90032086a051cd6d04d1028604781ec813f116406f8dd4811b02340be409d9ada012204dc1a902f902465308010811f0574048808f03ba0a4a047c0ad0531023616688451789022600582d8810b425c0cf82450b361a343a6408382ba3ec2038c1d701790176237844b04e1014e01781c7099e0962027c5c31521012e2df84c920f500161ad835d000a0dd45f18db7081a381201fcde50c4e)) (q (ReplayFast.packedGroup 6 0x340028d6504ce06bc13680810015003600090e100e5002e0158003000e3e4c7c5800d1c79001602481af0b0204a404d817b0516185406e40018002004400c80050c363642002c0191aca001c00c80c720ae0054075800b002e00740028e9b1ee63f140e48d251c92059c7dc4005802e00540758019000e2cc400e800b000a3dbc7e18e97037a34947828fb502a606247e34005802e00540758019003a003c0658a69019e204406387df1662183400280210b2a007c34784071f6e349474c40218c1a0dbc1be834b078e1cb40e8817d03fa066c82a8140803f1c0c1aa40058c1a033c4098811018e415c005813d1cfe1a3c061859503360dbc02d834b028a001200ec00b000e007c7b7801d1ee5007e18480cf10262cc4003801f1f923f147dc840f02d6044c7e68df3035a016a00fc0c70fbe001c00e840f02260d646f7836f035a008c6ac80b3069900760658a69019e20442078ce102561834052836f0cc60d2c2cb83c7033610d43964019801e006200ac017001e05b40398015027a002400c4015803a00547b38e7f003e3dd40b581491ed5007e0038f6f0c3e052a00ac19f002a187c010804c802b057474e8151002a103c5f5401d8c6a001c00e8f9f1ece067c0ae8029019e422c5fb827c803b001c0e4801d00123dbc03881db1ed500760048e3a801f003c00bc0031f21003e00b800f000638f200bc025002e2a4c0174017800e0072007c003001a001c7c9400d804e18d41ec800f006a00342618031002e007c033803309ce00b4776403381123daa018c3d919be31dc06680e8803f01cc00683d9001e005c071820d003e153c1428dea805f000c7c7402d800e002c03e8131023a3c2a006c00d001e000c77d400d804e00b42238c830c36019c006402d87b2112c1a2802d004e1cf403d810100063e5a016c02707b2112c1a2873d00f61b3c7dc82a106663f32013c02d08ca009a00bc02f002e139c3138f8e805f3c042728202804f0f6401783410f9e414439e87d1214a009c3168764804f003c7838027006e1bc41178fc8805f0f641bb8375005e1ba40188fbd1be200cc05481d103ae069c7a24031805e1ba41ba837707b207d401880a903a2075c01c83a7007637b47a1800b03fa3db201dc00700761b542e3403987b21ba401880a903ae07440fa800f003e00e401dc09301d6002c0d38ddc80731b54006c003001a03aa018c1f50986003c0038833104e415c07b801f0062026436a81a4806300c40fa402f86ea003c0178833104e415c01981f5098603dc00f8cef006300c406540339066415c417800f1e0e00dc1178fc901f63e52017c02f20ae00cc01640378986139c07b8fb680670dd41b783d9001e07d426180f7003e03d401889b9048a003c00180d3214235a40758033001900c60188f091e02188c2728f0a8063320c2738200805f0dd40078aa50c36111c222846f005e00c400180770067320c77d4031898633bc0ea801e805f186c222846f088e130c78384e703aa3eda016c0031f29005e2748016804f3f2c6418f06803f3ecc2738f02801f000c007811a802b001c037400f81ce001c3598015074e0aa41e884c90fce20bc00780e50096337c3bb844b09460dc430d8447088a11bc2988b5509da1014277844f21fe20343958727018a351a00ac007002a00760018f92802b000c1ec86b301ce00d47c7800d00e63cec7b281d715da04746f28f9508ca0c4406d84cf1ba900361ec800b1eca003403b80e31f2208342a78de4800f001c015401180063e32003c003000d003617580a2800f00340038f3b003a3e2c09a8f6502ba186c03b8585002a043c7c780c9007d003600381351eca3cec00f8f8f001a1f0c017840f002100360038f3b026a3d9400e800d1f15007e00e8f8b000e04d47b28f3b080e003604880ff1bca153c7c840078006001c7ca815d01d200747c58f99001a3e3c0a980791df6050c71e400d803e000c0ae8f99001a3e4400380e90176009c0ed8e8c804f209404b817f0afa3e5a003c01f000600347c8815d1f32009c1b780071d1a07ec207820b1f2e0a9c11f846f03360382003c003003a3e2c31681c91c7a04fc17f8006804f18b4001800d1f2200747c5815d021a01dc01b82a700a2130c2378f8f0216059471e801383923a32006c01f000600747c5815d033e0dd40ad80611f1e3a342e1802f184e003415990a101d200dc41582f30026115c042401f82da01cc00d401d804e007400f8072804f0074039815d1662298402a800700ae364404680b90ae207fc019401d8012009c00e402b80060bd200ecf6b0006023a00dc0031ec900660018f8a802f139c7dd40158c621614027401389b2014a006c0b50aea0282002cf6b0dee3dd2001c013001a000c0058119037a005c002814f1cfe3dc42048621002a017c00c80cb018e044401e8a690fbe15c431984c3218a3dd45fe836f0d5a16a430580a50e163dca00cc00d0006046400580051ee2188400b8013029e06f473f8631022100560068003037a002c0028e7f0026053c00b8149001a000c08c800b000a3dc431081bd1cfe004c0a7801700360054003803b008e00642378120802b0014001800b001a005c009814f02323dc431081430029006e3198110802b3d9c71d80150259001600b80010006003400981bd003e298405c801d018e1f7c002801a803b) (q (ReplayFast.packedGroup 1 0x2b0403940078006002400580071f150016001800d010e0012006c33b0006002c003c059067600ac001800b000e3e4c0588012800b006c0398001000e) (ReplayFast.packedGroup 0 0xe001400080031eca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32897 : (runProg 6 (evenMask 217) (s32897,get4 s32897 0) p32897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h104 h105 h114 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s32897 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3713,Z7740,(R u65 Z29 65)⟩,⟨(R Z1195 u85 85),Z4860,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1978,Z5752,Z1978,Z1978⟩,⟨(R u55 Z2802 55),(R Z6837 u89 89),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z346,Z3974,Z346,Z346⟩,⟨(R u32 Z1425 32),Z5187,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2224 75),Z5934,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3046,(R Z7096 u89 89),Z3046,Z3046⟩⟩,⟨⟨Z648,Z4310,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5389,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z6340,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3201,(R (R Z7426 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4594,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1833,Z5558,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R Z7586 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3771,Z7806,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z4918,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2026 u104 104) u119 119),Z5794,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R u49 Z2902 49),Z6882,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z385,Z4058,Z385,Z385⟩,⟨Z1479,Z5267,Z1479,Z1479⟩,⟨(R u48 Z2249 48),Z6020,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3081,(R Z7119 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z694 u10 10),Z4378,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1646 96),Z5430,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z6411,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3262 u119 119),Z7452,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z999,Z4682,Z999,Z999⟩,⟨(R Z1867 u104 104),Z5589,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2671,Z6704,Z2671,Z2671⟩,⟨Z3512,(R (R Z7649 u21 21) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3828,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u9 Z1270 9),Z5045,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u105 Z2121 105),Z5832,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z2965,(R (R Z6973 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z544 75),Z4150,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1523 32),Z5307,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z6080,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3117,Z7144,Z3117,Z3117⟩⟩,⟨⟨Z748,Z4442,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5477,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,(R (R Z7504 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1031,Z4768,Z1031,Z1031⟩,⟨(R Z1920 u97 97),Z5649,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2712 113),Z6747,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3615,(R (R Z7677 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3868,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨(R u105 Z2170 105),Z5862,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3000,Z7035,Z3000,Z3000⟩⟩,⟨⟨(R u75 Z600 75),Z4222,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1561 96),Z5342,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,Z6146,Z2336,Z2336⟩,⟨Z3154,Z7402,Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4522,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1797,Z5522,Z1797,Z1797⟩,⟨(R u112 Z2479 112),(R Z6516 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3392,Z7544,Z3392,Z3392⟩⟩,⟨⟨Z1134,Z4814,Z1134,Z1134⟩,⟨Z1950,Z5727,Z1950,Z1950⟩,⟨Z2770,Z6809,Z2770,Z2770⟩,⟨Z3651,(R Z7700 u89 89),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3737,Z7766,Z159⟩,⟨(R Z1199 u119 119),Z4867,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1990,Z5759,Z1990,Z1990⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6847,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R Z351 u67 67),Z3990,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z5203,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z5972,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3050,Z7101,Z3050,Z3050⟩⟩,⟨⟨Z658,Z4326,Z658,Z658⟩,⟨(R u96 Z1607 96),Z5396,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3210,(R (R Z7432 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4618,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z5564,Z1844,Z1844⟩,⟨(R Z2626 u119 119),Z6608,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3465,Z7632,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3794,Z7811,(R u65 Z225 65)⟩,⟨(R u96 Z1236 96),Z4931,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5807,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),(R (R Z6889 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z404 u104 104),Z4078,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1490 u21 21),Z5280,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),Z6032,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,(R Z7125 u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u74 Z703 74),Z4394,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1650 96),Z5444,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z6444,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7467,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1016,Z4702,Z1016,Z1016⟩,⟨Z1873,Z5603,Z1873,Z1873⟩,⟨(R Z2675 u114 114),Z6713,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3533,(R (R Z7654 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z277,Z3842,Z277,Z277⟩,⟨Z1316,Z5056,Z1316,Z1316⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z5836,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,⟨(R Z2971 u50 50),(R (R Z6980 u21 21) u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4166,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5317,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,Z6100,Z2315,Z2315⟩,⟨Z3130,Z7151,Z3130,Z3130⟩⟩,⟨⟨(R u75 Z763 75),Z4458,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5487,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3351,(R (R Z7511 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z1038,Z4789,Z1038,Z1038⟩,⟨Z1925,Z5671,Z1925,Z1925⟩,⟨Z2734,Z6784,Z2734,Z2734⟩,⟨Z3619,(R (R Z7685 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z310,Z3874,Z310,Z310⟩,⟨(R u75 Z1396 75),Z5147,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u74 Z2178 74),Z5866,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3018,Z7073,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z619 9),Z4238,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1575 32),Z5354,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2340 105),Z6160,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3158,Z7409,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4538,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5529,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6536,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3397,(R (R Z7569 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1140,Z4825,Z1140,Z1140⟩,⟨Z1958,Z5733,Z1958,Z1958⟩,⟨Z2780,(R (R Z6820 u21 21) u85 85),Z2780,Z2780⟩,⟨Z3663,(R Z7707 u89 89),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3760,Z7771,(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z4888,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 Z1997 55),Z5767,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2879,Z6857,Z2879,Z2879⟩⟩,⟨⟨Z356,Z4006,Z356,Z356⟩,⟨(R u96 Z1446 96),Z5227,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,Z5991,Z2232,Z2232⟩,⟨Z3066,(R (R Z7109 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨(R Z665 u73 73),Z4342,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1629 32),Z5414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z6372,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u55 Z3228 55),(R Z7436 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z971,Z4638,Z971,Z971⟩,⟨Z1852,Z5576,Z1852,Z1852⟩,⟨Z2647,Z6628,Z2647,Z2647⟩,⟨Z3495,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3813,Z7835,(R u65 Z238 65)⟩,⟨(R u96 Z1244 96),Z4960,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5813,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u105 Z2933 105) 113),Z6899,(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R u74 Z498 74),Z4094,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5292,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3104,Z7131,Z3104,Z3104⟩⟩,⟨⟨(R u74 Z715 74),Z4410,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1654 96),Z5459,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7488,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1021,Z4718,Z1021,Z1021⟩,⟨(R (R Z1896 u5 5) u33 33),Z5611,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),Z6735,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3569,(R (R Z7659 u21 21) u85 85),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,⟨(R u74 Z1347 74),Z5068,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2161 u10 10) u41 41),Z5846,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨Z2988,(R Z6987 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4186,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1547 96),Z5328,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2327 105),(R (R Z6123 u21 21) u85 85),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3135,Z7165,Z3135,Z3135⟩⟩,⟨⟨(R u75 Z767 75),Z4478,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨(R u48 Z2465 48),(R (R Z6487 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3359,(R Z7520 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z1095,Z4798,Z1095,Z1095⟩,⟨Z1931,Z5692,Z1931,Z1931⟩,⟨Z2749,(R (R Z6794 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3635,(R Z7689 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z328,Z3878,Z328,Z328⟩,⟨(R u75 Z1406 75),Z5164,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2210 u41 41),Z5870,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z3025 u51 51),Z7082,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 Z625 9),Z4266,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1579 32),Z5373,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3176,Z7413,Z3176,Z3176⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4554,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1819,Z5538,Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3436,(R (R Z7575 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R Z1145 u85 85),Z4831,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1968,Z5744,Z1968,Z1968⟩,⟨(R Z2785 u114 114),(R (R Z6826 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3672,(R Z7721 u89 89),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3764,Z7786,Z186⟩,⟨(R u32 Z1215 32),Z4903,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z5785,Z2018,Z2018⟩,⟨(R Z2892 u104 104),Z6871,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z377,Z4030,Z377,Z377⟩,⟨(R u96 Z1456 96),Z5253,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z6000,Z2242,Z2242⟩,⟨Z3075,(R (R Z7115 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R Z670 u73 73),Z4362,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1642 32),Z5422,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2399,(R (R Z6402 u21 21) u85 85),Z2399,Z2399⟩,⟨Z3256,(R Z7443 u89 89),Z3256,Z3256⟩⟩,⟨⟨(R Z988 u67 67),Z4658,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1859,Z5583,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),Z6672,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3501,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z262,Z3823,Z7842,Z262⟩,⟨(R u9 Z1257 9),Z5028,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2050 48),Z5828,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2950,(R (R Z6947 u21 21) u85 85),Z2950,Z2950⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4134,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5303,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6063,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,Z7136,Z3109,Z3109⟩⟩,⟨⟨Z739,Z4426,Z739,Z739⟩,⟨(R u96 Z1658 96),Z5472,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R (R Z6459 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3322,Z7495,Z3322,Z3322⟩⟩,⟨⟨Z1027,Z4734,Z1027,Z1027⟩,⟨Z1906,Z5624,Z1906,Z1906⟩,⟨(R u49 Z2687 49),Z6740,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3591,(R (R Z7665 u21 21) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3861,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1355 u89 89),Z5083,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z5851,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨(R Z2996 u114 114),Z7006,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z591 u10 10),Z4206,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1557 96),Z5335,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2332 105),Z6131,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3145,Z7172,Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4502,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5512,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6496 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3380,Z7531,Z3380,Z3380⟩⟩,⟨⟨(R Z1117 u21 21),Z4804,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1943,Z5707,Z1943,Z1943⟩,⟨(R Z2757 u50 50),Z6800,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3642,(R Z7695 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z336,Z3882,Z336,Z336⟩,⟨(R u32 Z1418 32),Z5183,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2217 105),(R (R Z5906 u21 21) u85 85),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3033,Z7092,Z3033,Z3033⟩⟩,⟨⟨Z634,Z4282,Z634,Z634⟩,⟨(R u96 Z1599 96),Z5381,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z6316,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3184,Z7422,Z3184,Z3184⟩⟩,⟨⟨Z920,Z4574,Z920,Z920⟩,⟨Z1824,Z5550,Z1824,Z1824⟩,⟨(R u113 Z2519 113),Z6568,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,(R Z7579 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R u55 Z1155 55),Z4842,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z1973 u104 104),Z5748,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u55 Z2791 55),(R Z6831 u89 89),(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3684,(R Z7726 u89 89),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3716,Z7747,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4861,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1981,Z5754,Z1981,Z1981⟩,⟨(R u55 Z2807 55),(R Z6838 u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z347 u67 67),Z3978,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z5189,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2225 75),Z5942,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3047,Z7097,Z3047,Z3047⟩⟩,⟨⟨Z652,Z4314,Z652,Z652⟩,⟨(R u96 Z1604 96),Z5390,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6348,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3206,(R (R Z7428 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z936,Z4606,Z936,Z936⟩,⟨Z1834,Z5561,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3462,(R Z7587 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3773,Z7807,(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z4919,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2027 u104 104) u119 119),Z5795,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R u49 Z2904 49),Z6883,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z400,Z4066,Z400,Z400⟩,⟨Z1482,Z5269,Z1482,Z1482⟩,⟨(R u48 Z2253 48),Z6022,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3086,(R Z7120 u89 89),Z3086,Z3086⟩⟩,⟨⟨Z695,Z4382,Z695,Z695⟩,⟨(R u96 Z1647 96),Z5431,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z6428,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨Z1005,Z4686,Z1005,Z1005⟩,⟨(R Z1869 u104 104),Z5591,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2672,Z6708,Z2672,Z2672⟩,⟨Z3515,(R (R Z7650 u21 21) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3829,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1276 u17 17),Z5047,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z5833,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R Z2967 u50 50),(R (R Z6974 u21 21) u85 85),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 Z545 75),Z4154,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1530 32),Z5309,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z6084,Z2295,Z2295⟩,⟨Z3118,Z7146,Z3118,Z3118⟩⟩,⟨⟨(R Z749 u11 11),Z4446,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5478,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,(R (R Z7506 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1035,Z4774,Z1035,Z1035⟩,⟨(R Z1922 u97 97),Z5651,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z6781 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R (R Z7679 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z300,Z3869,Z300,Z300⟩,⟨(R Z1385 u11 11),Z5140,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z5863,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨Z3005,Z7069,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z601 75),Z4226,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1572,Z5343,Z1572,Z1572⟩,⟨Z2337,Z6148,Z2337,Z2337⟩,⟨Z3155,Z7405,Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4526,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z5523,Z1799,Z1799⟩,⟨(R u112 Z2480 112),(R Z6528 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3393,Z7565,Z3393,Z3393⟩⟩,⟨⟨Z1137,Z4816,Z1137,Z1137⟩,⟨Z1955,Z5728,Z1955,Z1955⟩,⟨Z2774,Z6812,Z2774,Z2774⟩,⟨Z3656,(R Z7702 u89 89),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3756,Z7767,Z160⟩,⟨(R (R Z1200 u85 85) u119 119),Z4875,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1992,Z5760,Z1992,Z1992⟩,⟨Z2840,Z6848,Z2840,Z2840⟩⟩,⟨⟨(R Z352 u67 67),Z3994,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),Z5211,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2229 105),(R (R Z5981 u21 21) u85 85),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3051,Z7104,Z3051,Z3051⟩⟩,⟨⟨Z659,Z4330,Z659,Z659⟩,⟨(R u96 Z1608 96),Z5397,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u55 Z3222 55),(R (R Z7433 u21 21) u85 85),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4626,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z5565,Z1846,Z1846⟩,⟨Z2628,Z6612,Z2628,Z2628⟩,⟨Z3467,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3799,Z7815,(R u65 Z227 65)⟩,⟨(R u96 Z1238 96),Z4932,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5808,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),(R Z6890 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z405 u104 104),Z4082,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1502,Z5284,Z1502,Z1502⟩,⟨(R u48 Z2260 48),Z6046,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3100,(R Z7126 u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z704 74),Z4398,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1651 96),Z5445,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7477,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1017,Z4706,Z1017,Z1017⟩,⟨Z1874,Z5608,Z1874,Z1874⟩,⟨(R Z2676 u114 114),(R (R Z6719 u21 21) u85 85),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3559,(R (R Z7655 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z281,Z3847,Z281,Z281⟩,⟨Z1329,Z5058,Z1329,Z1329⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨Z2973,(R (R Z6981 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4170,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5318,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2318 u41 41),Z6112,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3131,Z7161,Z3131,Z3131⟩⟩,⟨⟨Z764,Z4462,Z764,Z764⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5497,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2458 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3352,(R Z7514 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z1039,Z4790,Z1039,Z1039⟩,⟨Z1927,Z5673,Z1927,Z1927⟩,⟨Z2736,Z6788,Z2736,Z2736⟩,⟨Z3620,(R (R Z7686 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z320,Z3875,Z320,Z320⟩,⟨(R u75 Z1403 75),Z5151,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u74 Z2180 74),Z5867,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3020 u51 51),Z7074,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z621,Z4242,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5356,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,Z6162,Z2341,Z2341⟩,⟨Z3163,Z7410,Z3163,Z3163⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4542,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5531,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2499 49),Z6540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3432,(R (R Z7570 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z1142 u85 85),Z4826,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1959,Z5734,Z1959,Z1959⟩,⟨(R Z2781 u114 114),(R (R Z6821 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3665,(R Z7709 u89 89),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3761,Z7773,(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z4892,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1999,Z5773,Z1999,Z1999⟩,⟨(R (R Z2887 u104 104) u119 119),Z6858,(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩⟩,⟨⟨Z357,Z4010,Z357,Z357⟩,⟨(R u96 Z1450 96),Z5230,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2233 75),Z5992,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3067,(R (R Z7110 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨(R Z666 u73 73),Z4346,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1632 32),Z5416,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),Z6380,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3234,(R Z7438 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z983 u67 67),Z4642,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1853,Z5580,Z1853,Z1853⟩,⟨Z2648,Z6656,Z2648,Z2648⟩,⟨Z3496,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3816,Z7836,(R Z244 u85 85)⟩,⟨(R u96 Z1245 96),Z5001,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z5814,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 (R u105 Z2936 105) 113),(R (R Z6934 u21 21) u85 85),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4118,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1515 u89 89),Z5293,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z7132,Z3105,Z3105⟩⟩,⟨⟨Z721,Z4414,Z721,Z721⟩,⟨(R u96 Z1655 96),Z5464,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7489 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1023,Z4722,Z1023,Z1023⟩,⟨(R (R Z1897 u5 5) u33 33),Z5616,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2681,(R (R Z6736 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3572,(R (R Z7661 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z288,Z3855,Z288,Z288⟩,⟨(R u74 Z1350 74),Z5070,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2162 u10 10),Z5848,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2991,(R Z6989 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z565,Z4190,Z565,Z565⟩,⟨(R u96 Z1548 96),Z5331,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2328 105),(R (R Z6124 u21 21) u85 85),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3138,Z7166,Z3138,Z3138⟩⟩,⟨⟨(R u75 Z768 75),Z4482,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1770,Z5507,Z1770,Z1770⟩,⟨(R u48 Z2469 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3372,(R Z7521 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z1108,Z4799,Z1108,Z1108⟩,⟨Z1932,Z5697,Z1932,Z1932⟩,⟨Z2750,Z6796,Z2750,Z2750⟩,⟨Z3637,(R Z7691 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z329,Z3879,Z329,Z329⟩,⟨(R Z1408 u89 89),Z5177,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2211 u11 11) u41 41),Z5871,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3030,(R (R Z7083 u21 21) u85 85),Z3030,Z3030⟩⟩,⟨⟨Z628,Z4270,Z628,Z628⟩,⟨(R u32 Z1580 32),Z5374,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3179,Z7414,Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4558,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z5541,Z1820,Z1820⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3437,(R (R Z7576 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R Z1146 u85 85),Z4837,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨(R Z2786 u114 114),(R (R Z6827 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3674,(R Z7722 u89 89),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3765,Z7789,Z187⟩,⟨(R u32 Z1216 32),Z4904,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z5787,Z2021,Z2021⟩,⟨Z2893,Z6872,Z2893,Z2893⟩⟩,⟨⟨Z378,Z4046,Z378,Z378⟩,⟨(R u96 Z1457 96),Z5257,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z6006,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3077,(R (R Z7116 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨(R u96 Z1643 96),Z5424,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,(R (R Z6403 u21 21) u85 85),Z2401,Z2401⟩,⟨(R Z3258 u119 119),Z7444,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z989,Z4662,Z989,Z989⟩,⟨Z1860,Z5585,Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),Z6680,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3505,(R (R Z7643 u21 21) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z263,Z3824,Z7847,Z263⟩,⟨(R u9 Z1260 9),Z5030,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u105 Z2110 105),Z5829,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2958,(R (R Z6959 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4138,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1520 32),Z5304,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z6064,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3111,Z7137,Z3111,Z3111⟩⟩,⟨⟨Z740,Z4430,Z740,Z740⟩,⟨Z1712,Z5473,Z1712,Z1712⟩,⟨(R u112 Z2433 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3326,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z1028,Z4745,Z1028,Z1028⟩,⟨Z1912,Z5628,Z1912,Z1912⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6742,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3595,(R (R Z7666 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3862,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1360,Z5101,Z1360,Z1360⟩,⟨(R u105 Z2167 105),Z5852,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z2997 u114 114),Z7008,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4210,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1558 96),Z5336,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2333 105),Z6132,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3147,(R (R Z7399 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4510,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5513,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6497 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩,⟨⟨(R Z1119 u21 21),Z4806,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1945,Z5712,Z1945,Z1945⟩,⟨(R Z2759 u50 50),Z6804,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3644,(R Z7696 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z340,Z3883,Z340,Z340⟩,⟨(R u32 Z1419 32),Z5184,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2218 105),Z5914,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3034,Z7093,Z3034,Z3034⟩⟩,⟨⟨(R u9 Z637 9),Z4294,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1600 96),Z5382,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z6320,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3189,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3189,Z3189⟩⟩,⟨⟨(R Z931 u114 114),Z4578,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1826,Z5551,Z1826,Z1826⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6572,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3454,(R Z7580 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R u55 Z1167 55),Z4848,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z1974 u104 104),Z5749,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u55 Z2795 55),(R Z6833 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3708,(R Z7730 u89 89),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3719,Z7758,Z141⟩,⟨(R (R Z1197 u85 85) u119 119),Z4862,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1988,Z5757,Z1988,Z1988⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6840,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R Z348 u67 67),Z3982,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z5191,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2226 105),Z5946,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3048,Z7098,Z3048,Z3048⟩⟩,⟨⟨Z653,Z4318,Z653,Z653⟩,⟨(R u96 Z1605 96),Z5393,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),Z6349,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,(R (R Z7429 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z941,Z4610,Z941,Z941⟩,⟨Z1839,Z5562,Z1839,Z1839⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,Z7595,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3774,Z7809,(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),Z4924,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2028 u104 104) u119 119),Z5801,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R u49 Z2908 49),Z6886,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4070,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1485,Z5272,Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z6024,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3092,(R Z7122 u89 89),Z3092,Z3092⟩⟩,⟨⟨(R Z697 u10 10),Z4386,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1648 96),Z5434,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z6432,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7459,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1010,Z4690,Z1010,Z1010⟩,⟨(R Z1870 u104 104),Z5592,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2673,Z6710,Z2673,Z2673⟩,⟨Z3528,(R (R Z7651 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z275,Z3830,Z275,Z275⟩,⟨Z1307,Z5053,Z1307,Z1307⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),Z5834,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,⟨(R Z2968 u50 50),(R (R Z6977 u21 21) u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z548 75),Z4158,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1531 32),Z5311,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2303,Z6092,Z2303,Z2303⟩,⟨Z3121,Z7147,Z3121,Z3121⟩⟩,⟨⟨(R u75 Z761 75),Z4450,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5480,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2453,(R (R Z6473 u21 21) u85 85),Z2453,Z2453⟩,⟨Z3337,(R (R Z7509 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z1036,Z4779,Z1036,Z1036⟩,⟨(R Z1923 u97 97),Z5652,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2724 113),(R Z6782 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3617,(R (R Z7680 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z308,Z3871,Z308,Z308⟩,⟨(R u75 Z1394 75),Z5143,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z5864,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨Z3006,(R (R Z7070 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z606 74),Z4230,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1573 32),Z5345,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2338 105),Z6152,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3156,Z7406,Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4530,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1808,Z5525,Z1808,Z1808⟩,⟨(R u112 Z2482 112),Z6534,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3394,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1138,Z4817,Z1138,Z1138⟩,⟨Z1956,Z5730,Z1956,Z1956⟩,⟨Z2775,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2775,Z2775⟩,⟨Z3660,(R Z7704 u89 89),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3758,Z7768,Z161⟩,⟨Z1201,Z4879,Z1201,Z1201⟩,⟨(R u55 Z1993 55),Z5764,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2841 55),Z6851,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,⟨(R u96 Z1444 96),Z5217,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),(R (R Z5984 u21 21) u85 85),(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3052,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z660,Z4334,Z660,Z660⟩,⟨Z1624,Z5398,Z1624,Z1624⟩,⟨(R u112 Z2385 112),Z6361,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3223,(R Z7434 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4630,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1847,Z5571,Z1847,Z1847⟩,⟨Z2645,Z6620,Z2645,Z2645⟩,⟨Z3488,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3800,Z7816,(R u65 Z231 65)⟩,⟨(R u96 Z1241 96),Z4934,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5811,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 (R u105 Z2927 105) 113),Z6895,(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4086,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1508,Z5287,Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z6048,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,(R Z7127 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z705,Z4402,Z705,Z705⟩,⟨(R u96 Z1652 96),Z5447,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7486,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1018,Z4710,Z1018,Z1018⟩,⟨Z1885,Z5609,Z1885,Z1885⟩,⟨(R Z2677 u114 114),Z6728,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3564,(R (R Z7657 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z282,Z3848,Z282,Z282⟩,⟨(R Z1330 u10 10),Z5060,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2158 u10 10) u41 41),Z5841,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z2984,(R Z6983 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4178,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5320,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,Z6115,Z2319,Z2319⟩,⟨Z3132,Z7162,Z3132,Z3132⟩⟩,⟨⟨Z765,Z4466,Z765,Z765⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5498,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2461 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3353,(R Z7516 u89 89),Z3353,Z3353⟩⟩,⟨⟨Z1040,Z4791,Z1040,Z1040⟩,⟨Z1929,Z5679,Z1929,Z1929⟩,⟨Z2744,Z6791,Z2744,Z2744⟩,⟨Z3632,(R (R Z7687 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3876,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1404,Z5156,Z1404,Z1404⟩,⟨(R u74 Z2182 74),Z5868,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3021 u51 51),Z7079,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z622,Z4250,Z622,Z622⟩,⟨(R u32 Z1577 32),Z5362,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,Z6164,Z2345,Z2345⟩,⟨Z3166,(R (R Z7411 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨(R (R Z1817 u67 67) u97 97),Z5534,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6546,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3433,(R (R Z7572 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R Z1143 u85 85),Z4828,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1960,Z5739,Z1960,Z1960⟩,⟨(R Z2782 u114 114),(R (R Z6823 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3668,(R Z7710 u89 89),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3762,Z7774,Z184⟩,⟨(R u32 Z1210 32),Z4900,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z5777,Z2014,Z2014⟩,⟨(R (R Z2890 u104 104) u119 119),Z6861,(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩⟩,⟨⟨Z359,Z4014,Z359,Z359⟩,⟨(R u96 Z1451 96),Z5238,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2234 75),Z5994,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3068,(R (R Z7112 u21 21) u85 85),Z3068,Z3068⟩⟩,⟨⟨(R Z667 u73 73),Z4350,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1634 32),Z5417,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2389 112),Z6384,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3249,(R Z7441 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R Z985 u67 67),Z4646,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1854,Z5581,Z1854,Z1854⟩,⟨(R (R Z2649 u50 50) u51 51),Z6664,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3498,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z247,Z3820,Z7840,Z247⟩,⟨(R u96 Z1247 96),Z5007,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z6937,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z504 74),Z4122,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1516 u85 85),Z5297,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2275 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3106,Z7134,Z3106,Z3106⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨(R u96 Z1656 96),Z5466,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3318,Z7491,Z3318,Z3318⟩⟩,⟨⟨Z1024,Z4726,Z1024,Z1024⟩,⟨Z1899,Z5618,Z1899,Z1899⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z6737 u89 89),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3578,(R (R Z7662 u21 21) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u74 Z1352 74),Z5071,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u105 Z2164 105),Z5849,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z2993 u114 114),(R Z6990 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4198,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1549 96),Z5332,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R Z6127 u89 89),Z2329,Z2329⟩,⟨Z3139,Z7170,Z3139,Z3139⟩⟩,⟨⟨Z774,Z4490,Z774,Z774⟩,⟨(R (R Z1786 u33 33) u51 51),Z5508,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3373,Z7525,Z3373,Z3373⟩⟩,⟨⟨Z1112,Z4801,Z1112,Z1112⟩,⟨Z1934,Z5704,Z1934,Z1934⟩,⟨Z2754,Z6797,Z2754,Z2754⟩,⟨Z3639,(R Z7692 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z330,Z3880,Z330,Z330⟩,⟨Z1413,Z5179,Z1413,Z1413⟩,⟨(R (R Z2212 u11 11) u41 41),Z5872,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3031,(R Z7084 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u9 Z630 9),Z4274,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1581 32),Z5375,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3181,Z7418,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4562,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z5543,Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,(R (R Z7577 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z1147,Z4839,Z1147,Z1147⟩,⟨(R Z1971 u104 104),Z5746,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u55 Z2789 55),(R (R Z6828 u21 21) u85 85),(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3675,(R Z7724 u89 89),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3767,Z7790,(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z4910,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5788,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u49 Z2895 49),Z6873,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z379,Z4050,Z379,Z379⟩,⟨(R u96 Z1458 96),Z5263,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z6008,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3078,(R (R Z7117 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z679,Z4370,Z679,Z679⟩,⟨(R u96 Z1644 96),Z5427,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3260,Z7450,Z3260,Z3260⟩⟩,⟨⟨Z992,Z4666,Z992,Z992⟩,⟨(R Z1865 u104 104),Z5586,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2659,Z6684,Z2659,Z2659⟩,⟨Z3506,(R (R Z7644 u21 21) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z267,Z3826,Z7848,Z267⟩,⟨(R u9 Z1264 9),Z5035,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u105 Z2112 105),Z5830,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z2959,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4142,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5305,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z6068,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3112,Z7139,Z3112,Z3112⟩⟩,⟨⟨(R Z746 u11 11),Z4434,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨(R u112 Z2434 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R (R Z7502 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1029,Z4748,Z1029,Z1029⟩,⟨(R Z1918 u97 97),Z5637,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6743,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3613,(R (R Z7675 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3863,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1362,Z5107,Z1362,Z1362⟩,⟨(R u105 Z2168 105),Z5859,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R Z2998 u114 114),Z7030,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4214,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1559 96),Z5338,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2334 105),Z6136,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3152,(R Z7400 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4514,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5514,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6499 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3384,Z7538,Z3384,Z3384⟩⟩,⟨⟨Z1121,Z4812,Z1121,Z1121⟩,⟨Z1946,Z5714,Z1946,Z1946⟩,⟨Z2762,(R (R Z6806 u21 21) u85 85),Z2762,Z2762⟩,⟨Z3645,(R Z7697 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z341,Z3885,Z341,Z341⟩,⟨(R u32 Z1420 32),Z5185,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z5922,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3035,Z7094,Z3035,Z3035⟩⟩,⟨⟨Z646,Z4298,Z646,Z646⟩,⟨(R u96 Z1601 96),Z5383,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z6328,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3190,(R (R Z7424 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4582,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1828,Z5552,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,(R Z7583 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1180,Z4854,Z1180,Z1180⟩,⟨(R Z1976 u104 104),Z5750,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u55 Z2796 55),(R Z6834 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3710,(R Z7731 u89 89),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3735,Z7762,Z158⟩,⟨(R (R Z1198 u85 85) u119 119),Z4863,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u55 Z1989 55),Z5758,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6845,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R Z349 u67 67),Z3986,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),Z5192,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2227 105),Z5956,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3049,Z7099,Z3049,Z3049⟩⟩,⟨⟨Z654,Z4322,Z654,Z654⟩,⟨(R u96 Z1606 96),Z5394,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z6351,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,(R (R Z7431 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4614,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1843,Z5563,Z1843,Z1843⟩,⟨(R u113 Z2617 113),Z6600,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,Z7596,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3793,Z7810,(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z4926,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z5803,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2911 49),Z6888,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z403 u104 104),Z4074,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1489,Z5277,Z1489,Z1489⟩,⟨(R u48 Z2255 48),Z6026,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3094,(R Z7123 u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u74 Z702 74),Z4390,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1649 96),Z5436,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6440,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7460,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1015,Z4694,Z1015,Z1015⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨Z2674,Z6712,Z2674,Z2674⟩,⟨Z3531,(R (R Z7652 u21 21) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z276,Z3831,Z276,Z276⟩,⟨Z1312,Z5055,Z1312,Z1312⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),Z5835,(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,⟨(R Z2970 u50 50),(R (R Z6979 u21 21) u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 Z557 75),Z4162,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1532 32),Z5312,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2309,Z6096,Z2309,Z2309⟩,⟨Z3124,Z7150,Z3124,Z3124⟩⟩,⟨⟨(R u75 Z762 75),Z4454,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1749,Z5484,Z1749,Z1749⟩,⟨(R u48 Z2456 48),(R (R Z6475 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,(R (R Z7510 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z1037,Z4785,Z1037,Z1037⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R (R Z2731 u85 85) u119 119),Z6783,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3618,(R (R Z7681 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z309,Z3873,Z309,Z309⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨(R u74 Z2177 74),Z5865,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3009,Z7072,Z3009,Z3009⟩⟩,⟨⟨Z618,Z4234,Z618,Z618⟩,⟨(R u32 Z1574 32),Z5353,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2339 105),Z6159,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3157,Z7408,Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4534,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5526,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2483 112),Z6535,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3395,(R (R Z7568 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z1139,Z4819,Z1139,Z1139⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨Z2776,(R (R Z6819 u21 21) u85 85),Z2776,Z2776⟩,⟨Z3661,(R Z7706 u89 89),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3759,Z7770,(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z4882,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1996 55),Z5765,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2866,Z6855,Z2866,Z2866⟩⟩,⟨⟨Z354,Z4002,Z354,Z354⟩,⟨(R u96 Z1445 96),Z5225,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z5990,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3054,(R (R Z7108 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z664,Z4338,Z664,Z664⟩,⟨(R u32 Z1628 32),Z5402,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z6363,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u55 Z3226 55),(R Z7435 u89 89),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z967,Z4634,Z967,Z967⟩,⟨Z1848,Z5574,Z1848,Z1848⟩,⟨Z2646,Z6624,Z2646,Z2646⟩,⟨Z3489,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,Z7817,(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),Z4935,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5812,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),Z6896,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z497 74),Z4090,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5288,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6052,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3103,Z7129,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z714 74),Z4406,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1653 96),Z5453,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7487,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1019,Z4714,Z1019,Z1019⟩,⟨(R (R Z1894 u5 5) u33 33),Z5610,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2678 u114 114),Z6734,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3566,(R (R Z7658 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z283,Z3852,Z283,Z283⟩,⟨(R Z1333 u10 10),Z5062,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5842,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z2985,(R Z6986 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4182,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5326,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2326 105),(R (R Z6121 u21 21) u85 85),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3133,Z7164,Z3133,Z3133⟩⟩,⟨⟨Z766,Z4470,Z766,Z766⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5505,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2462 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3357,(R Z7519 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z1041,Z4792,Z1041,Z1041⟩,⟨Z1930,Z5686,Z1930,Z1930⟩,⟨Z2748,Z6792,Z2748,Z2748⟩,⟨Z3633,(R Z7688 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3877,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u75 Z1405 75),Z5160,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨(R Z3023 u51 51),Z7081,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u9 Z624 9),Z4258,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1578 32),Z5368,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨Z3167,(R Z7412 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z894,Z4550,Z894,Z894⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z6547,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,(R (R Z7573 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R Z1144 u85 85),Z4829,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1967,Z5743,Z1967,Z1967⟩,⟨(R Z2783 u114 114),(R (R Z6824 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3670,(R Z7711 u89 89),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3763,Z7775,Z185⟩,⟨(R u32 Z1212 32),Z4902,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z5778,Z2016,Z2016⟩,⟨(R (R Z2891 u104 104) u119 119),Z6862,(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩⟩,⟨⟨Z360,Z4018,Z360,Z360⟩,⟨(R u96 Z1452 96),Z5242,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2235 75),Z5996,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3074,(R (R Z7113 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R Z669 u73 73),Z4354,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1636 32),Z5421,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3253,(R Z7442 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R Z986 u67 67),Z4650,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1858,Z5582,Z1858,Z1858⟩,⟨(R (R Z2650 u50 50) u51 51),Z6668,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3500,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z261,Z3821,Z7841,Z261⟩,⟨Z1255,Z5020,Z1255,Z1255⟩,⟨(R u48 Z2048 48),Z5816,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2947,Z6945,Z2947,Z2947⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4130,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5298,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z6062,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z7135,Z3108,Z3108⟩⟩,⟨⟨Z738,Z4422,Z738,Z738⟩,⟨(R u96 Z1657 96),Z5467,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨Z1025,Z4730,Z1025,Z1025⟩,⟨Z1901,Z5620,Z1901,Z1901⟩,⟨(R u49 Z2686 49),Z6738,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3589,(R (R Z7664 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u74 Z1353 74),Z5072,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u105 Z2165 105),Z5850,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R Z2994 u114 114),(R Z6991 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z590 u11 11),Z4202,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1556 96),Z5333,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,Z6130,Z2330,Z2330⟩,⟨Z3141,Z7171,Z3141,Z3141⟩⟩,⟨⟨Z777,Z4498,Z777,Z777⟩,⟨(R (R Z1787 u3 3) u33 33),Z5511,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3375,Z7530,Z3375,Z3375⟩⟩,⟨⟨Z1114,Z4803,Z1114,Z1114⟩,⟨Z1937,Z5706,Z1937,Z1937⟩,⟨(R Z2755 u50 50),Z6798,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3641,(R Z7694 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z335,Z3881,Z335,Z335⟩,⟨(R u32 Z1414 32),Z5181,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2214 u11 11),Z5879,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3032,Z7089,Z3032,Z3032⟩⟩,⟨⟨(R u9 Z631 9),Z4278,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1582 32),Z5376,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6312,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3182,Z7421,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4566,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5547,Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,(R Z7578 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1148,Z4840,Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z5747,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u55 Z2790 55),(R Z6829 u89 89),(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3677,(R Z7725 u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3769,Z7803,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z4916,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2025 u104 104),Z5792,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2898 49),Z6877,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z380,Z4054,Z380,Z380⟩,⟨Z1466,Z5266,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z6012,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3080,(R Z7118 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z680,Z4374,Z680,Z680⟩,⟨(R u96 Z1645 96),Z5429,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z6409,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3261 u119 119),Z7451,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z993,Z4670,Z993,Z993⟩,⟨(R Z1866 u104 104),Z5588,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2664,Z6688,Z2664,Z2664⟩,⟨Z3510,(R (R Z7647 u21 21) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3827,Z7852,(R (R Z269 u2 2) u5 5)⟩,⟨Z1267,Z5041,Z1267,Z1267⟩,⟨(R u105 Z2115 105),Z5831,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z2962,(R (R Z6972 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4146,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5306,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z6072,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,Z7143,Z3115,Z3115⟩⟩,⟨⟨(R Z747 u11 11),Z4438,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5476,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,(R (R Z7503 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z1030,Z4767,Z1030,Z1030⟩,⟨(R Z1919 u97 97),Z5643,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2698 49),Z6746,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3614,(R (R Z7676 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3866,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1375,Z5114,Z1375,Z1375⟩,⟨(R u105 (R u74 Z2169 74) 105),Z5861,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨Z2999,Z7034,Z2999,Z2999⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4218,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1560 96),Z5339,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z6140,Z2335,Z2335⟩,⟨Z3153,Z7401,Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4518,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5520,Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z6512 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3385,Z7540,Z3385,Z3385⟩⟩,⟨⟨Z1133,Z4813,Z1133,Z1133⟩,⟨Z1948,Z5720,Z1948,Z1948⟩,⟨Z2764,Z6808,Z2764,Z2764⟩,⟨Z3649,(R Z7699 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z342,Z3886,Z342,Z342⟩,⟨(R u32 Z1424 32),Z5186,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,Z5930,Z2223,Z2223⟩,⟨Z3044,(R (R Z7095 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z647,Z4302,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5385,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z6332,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3191,(R (R Z7425 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4586,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1831,Z5555,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,(R Z7585 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1191,Z4859,Z1191,Z1191⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R u55 Z2797 55),(R Z6836 u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3712,(R Z7732 u89 89),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32897 ok32897)

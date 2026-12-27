import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29539 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 3288719405) (lf 9150566931048665137180) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806795) (lf 1157555955648282638) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773255855) (lf 127552879132686) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1187857) (lf 954842291477176336) (lf 1187857) (lf 1187857)) (node (lf 135802505322675) (lf 9150404808059149271080) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 2105418) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 10067279894) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119859250970779) (lf 1117010363385823267) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051474) (lf 141303753916532) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105597) (lf 115461874925636) (lf 2105597) (lf 2105597))) (node (node (lf 100617059377319) (lf 7526974227183351070744) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757849154) (lf 9150666037728258162766) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16242262244) (lf 127552476512360) (lf 16242262244) (lf 16242262244)) (node (lf 3506473) (lf 1071965570347909190) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13490069641) (lf 3309933) (lf 13490069641) (lf 13490069641)) (node (lf 16174686381) (lf 8855220868584682405918) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770998018190) (lf 17248206870) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731607728) (lf 945833992576909326) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 29139004497941) (lf 837756396606275614) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 9372026945722454507560) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 17249026170) (lf 122609976631447) (lf 122609976631447)) (node (lf 138005018534075) (lf 108861986488346) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696870935) (lf 5829873768000938803216) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 9371909859828724056118) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1107963582786486286) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 15570108490) (lf 3449251) (lf 3449251))) (node (node (lf 128104447402149) (lf 6420178592157042720796) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 9372063014101892137072) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 115458116829196) (lf 136905372803273) (lf 136905372803273)) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 42334217805837) (lf 42334217805837)) (node (lf 133053390700723) (lf 9297996769550045495326) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948557) (lf 1157540563290570778) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 891802890870751252) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 1080958476085461027) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455804051482) (lf 9150539918246993887276) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901717) (lf 141300532330566) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 108862657576996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 7526983229984559317008) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 9371927876426256826426) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 891795198718820374) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 137454523727976) (lf 3293461) (lf 3293461))) (node (node (lf 1417261) (lf 6862963500321660567580) (lf 1417261) (lf 1417261)) (node (lf 43435877294091) (lf 141300398620740) (lf 43435877294091) (lf 43435877294091)) (node (lf 8255266891) (lf 1044912086343827468) (lf 8255266891) (lf 8255266891)) (lf 3342661))) (node (node (node (lf 43433863553039) (lf 3277179) (lf 43433863553039) (lf 43433863553039)) (node (lf 103366442524836) (lf 9150566932148176764958) (lf 103366442524836) (lf 103366442524836)) (node (lf 46734814781461) (lf 91270270238758) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028513516011702) (lf 945863679390810132) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738724379) (lf 981886979388497978) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 9298077843139431333934) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 141303753916490) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889967) (lf 11140956198) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1315079681447600162) (lf 7896026197850478526480) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 11953868503918762827842) (lf 9372081006510169096264) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1826977) (lf 15570370664) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 97863783235634) (lf 3490079) (lf 3490079))) (node (node (lf 61026049777679) (lf 7600896313666168111132) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 88520082161676) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574827) (lf 9076473702282449567758) (lf 69826572574827) (lf 69826572574827)) (lf 3342667)))) (node (node (node (node (lf 1237129) (lf 3514795) (lf 1237129) (lf 1237129)) (node (lf 3288703017) (lf 9298239962830412316700) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556239) (lf 1157560353694859278) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788145326) (lf 135249460641806) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10035389090458612408334) (lf 963853888912646168) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 105015642742935) (lf 7600959370658021179432) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 15570313320) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979483) (lf 1044917583901966358) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 51129237069845) (lf 1117024657037197347) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309023) (lf 8043618185729653817398) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1107962483274858508) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 13154287684) (lf 3187075) (lf 3187075))) (node (node (lf 100067236446375) (lf 7600770210677578252312) (lf 100067236446375) (lf 100067236446375)) (node (lf 14430101703) (lf 9372081009808703979598) (lf 14430101703) (lf 14430101703)) (node (lf 127558718357668) (lf 9127755884) (lf 127558718357668) (lf 127558718357668)) (node (lf 3359023) (lf 108859436662854) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466419) (lf 7896026205547059920926) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 1157552657650221078) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8781695092272004923406) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243039678521868309) (lf 954849988058570782) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622839) (lf 7600842279266732589100) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 1157560356110778418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501002938) (lf 10335649818) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52231030431771) (lf 6641530507245635469328) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 9298276005921082507318) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 91268592222228) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 16509747274) (lf 3383707) (lf 3383707))) (node (node (lf 97318121808009) (lf 7379409283991684235292) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 2105377) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621449416) (lf 9396191244) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3350935))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 9150485867354883948574) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1157532867380150308) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 13153894420) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301653) (lf 927837185984806947) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393267) (lf 7600878309163263246382) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 1071965573770756166) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 11006738468) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270353) (lf 6420241635954756255760) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 8855355999663247949896) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 891797397742075930) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 16778215532) (lf 3326231) (lf 3326231))) (node (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033081278475) (lf 17248092268) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792478797) (lf 9529622542) (lf 68726792478797) (lf 68726792478797)) (lf 3260743))) (node (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 9298239963929923944478) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 141298385190950) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 7785512980) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738707979) (lf 1144024264971190307) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 9298086850338686091310) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 141302814376040) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204310388927) (lf 137450094542886) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125906229502117) (lf 7600959357463881646096) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 8855401037858544992332) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 16509894774) (lf 1810593) (lf 1810593)) (node (lf 3260709) (lf 1107983372787744818) (lf 3260709) (lf 3260709))) (node (node (lf 131403519221927) (lf 9150422815860589019164) (lf 131403519221927) (lf 131403519221927)) (node (lf 59929625468997) (lf 1157507577135939598) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438094895) (lf 693632412906897422) (lf 69826438094895) (lf 69826438094895)) (lf 3195219)))) (node (node (node (node (lf 1368207) (lf 3228003) (lf 1368207) (lf 1368207)) (node (lf 7583703081) (lf 8043537107742221467678) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 141302814277652) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946225) (lf 801718806245687310) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697059469) (lf 918820090991108124) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 9298077839840896450600) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 2105452) (lf 65427317907479) (lf 65427317907479)) (node (lf 13946306041455445885018) (lf 1107967979624677398) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 85837127663781805736280076) (lf 1135043453861691427) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9371864823832450269238) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 801718808124735502) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 115462009143366) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 9371765728147973521432) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 9150666042126304673878) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 675616914885754892) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195187) (lf 127551134302282) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5033271307) (lf 3441009) (lf 5033271307) (lf 5033271307)) (node (lf 1378133375436873762) (lf 7379535385880762466334) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7583965257) (lf 141297311449110) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 1071934784022609934) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650343447) (lf 1144001175226703902) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 8043618180232095678508) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 1157552660737228868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 137449289236506) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 7600761199080276983824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 8043699252721969889338) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 9127411732) (lf 8523604059) (lf 8523604059)) (node (lf 3244303) (lf 130855977467986) (lf 3244303) (lf 3244303))) (node (node (lf 128104447385737) (lf 7895918118056491204636) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 141296774742030) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 882782497745174540) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473729))) (node (node (node (lf 94568470151309) (lf 3424633) (lf 94568470151309) (lf 94568470151309)) (node (lf 64324987297813) (lf 9371864810638310735902) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 1157562554194542628) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 15570108436) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 828750302635278472) (lf 963869282075574307) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 8043618181331607306286) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384921) (lf 127554154201162) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728959) (lf 7305712384087305895972) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1319057) (lf 7895981161854204739600) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 8855365006862502707272) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 1044926382142717990) (lf 778329) (lf 778329)) (node (lf 3490073) (lf 16509747316) (lf 3490073) (lf 3490073))) (node (node (lf 97318390243469) (lf 7527055294175667142684) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 137449759113338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930605) (lf 1044913185855012878) (lf 68727060930605) (lf 68727060930605)) (lf 3424585))) (node (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855654) (lf 7600842277067709333544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400518164) (lf 13154656324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306077753) (lf 97866601611286) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 102815008792731) (lf 1135019264605519939) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 130850541650028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099197104318) (lf 115460666966066) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125356406538405) (lf 9150503874056812068880) (lf 125356406538405) (lf 125356406538405)) (node (lf 125358554284229) (lf 9298239989218691383372) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105553) (lf 97865662562354) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 1126007667170033732) (lf 3211559) (lf 3211559))) (node (node (lf 131404458745999) (lf 7600977378459460927516) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114897932) (lf 17248141326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735787) (lf 90169483231246) (lf 140203907735787) (lf 140203907735787)) (lf 3342675)))) (node (node (node (node (lf 1630375) (lf 3178857) (lf 1630375) (lf 1630375)) (node (lf 11879702673) (lf 6862972508620426952734) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378695822) (lf 1157516373765963798) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 111225898279994892218925104) (lf 882783597256802318) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114910844559497) (lf 783713199668355102) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825639449) (lf 8855401018067335692328) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 1056884) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 1107967979624955926) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 846764701413228684) (lf 5756068777307456864272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292335) (lf 9371873831031705026614) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1044913188003184654) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 13288505414) (lf 3318163) (lf 3318163))) (node (node (lf 10920940896786848227364) (lf 9372026936926361485336) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 119310502125765) (lf 9372081014206750490710) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 97865930522636) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391797) (lf 127551134335080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 102266796671155) (lf 7896044219945569435678) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448521) (lf 10805788698) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 10066509844) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1252047977422454807) (lf 1134999473395925027) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624059232283) (lf 9371864818334892130348) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 141300398456900) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 84669643702298) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191075032088930599054) (lf 9371648630159615164432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564849) (lf 8043744288718243676218) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 9127755796) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 15570141288) (lf 3490065) (lf 3490065))) (node (node (lf 8560081976655523119240) (lf 9297870667660967264284) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769480) (lf 1114145) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255283307) (lf 891789696999931916) (lf 8255283307) (lf 8255283307)) (lf 3178821))) (node (node (node (lf 918828892453732493) (lf 3539321) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915996995749) (lf 9371873817837565493278) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538446547) (lf 17248337958) (lf 133055538446547) (lf 133055538446547)) (node (lf 135805995245751) (lf 16509747220) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 963870381587218467) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 8855337970971087274030) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 130852689133642) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634747966) (lf 108862791794726) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 7527055287578597376016) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 9371909869724328706120) (lf 614467) (lf 614467)) (node (lf 1827037) (lf 13154451524) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 891810587720859698) (lf 3391773) (lf 3391773))) (node (node (lf 846773498580074636) (lf 8043591149838238384156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 10805673996) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314407980) (lf 675618014397382670) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162443))) (node (node (node (lf 13892837519) (lf 711647908310794256) (lf 13892837519) (lf 13892837519)) (node (lf 101717107859607) (lf 7379517376979811090472) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776315090) (lf 17248600134) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775456473) (lf 115458787917846) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102265185861787) (lf 963886874261880867) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091053) (lf 9371765743541136310324) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 141303753916524) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 135251876560946) (lf 1056893) (lf 1056893))) (node (node (lf 10846928735012546469922) (lf 9372080975723843518480) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12027664488512367419458) (lf 9372081008709192351820) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 194620672196642) (lf 127552476479562) (lf 194620672196642) (lf 194620672196642)) (node (lf 3326247) (lf 1071964470836559940) (lf 3326247) (lf 3326247))) (node (node (lf 1071961176731410574) (lf 7896161312436369653788) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120960239378572) (lf 1157533965415399438) (lf 120960239378572) (lf 120960239378572)) (node (lf 140203907735727) (lf 107761669537806) (lf 140203907735727) (lf 140203907735727)) (lf 3539287))))) (node (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 3288719401) (lf 9298140883638609985564) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 88520216444942) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374734) (lf 9530343438) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10035244966473436872716) (lf 711652306357305368) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 100617327796375) (lf 9371765736944066543656) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 14093533217) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058409375531192) (lf 135249997512726) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 1135024762163740707) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 8855364995867386429492) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253867162) (lf 141304022384756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105593) (lf 127556503011396) (lf 2105593) (lf 2105593))) (node (node (lf 11745435815) (lf 8043483061248158040088) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 9298239990318203011150) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 1071984263790706792) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 108859436384326) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11342651529) (lf 3211631) (lf 11342651529) (lf 11342651529)) (node (lf 11879653521) (lf 6862999530218191224862) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1157522970835828758) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 1044913185855455246) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 46731190542357) (lf 900806791724818462) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 9372062974519473537064) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 141299190153266) (lf 135804116164807) (lf 135804116164807)) (node (lf 138004481663163) (lf 10335371290) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52228882915351) (lf 6198808649475800924176) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 9150666024534118629430) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 82472499068948) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 884810) (lf 3482023) (lf 3482023))) (node (node (lf 128104984289447) (lf 6641539521041959993372) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 9372081028500401651824) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 127552744914956) (lf 136905372803241) (lf 136905372803241)) (lf 3391803))) (node (node (node (lf 9887652997286160605194) (lf 3342709) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1482805) (lf 9371783745845017919518) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 17248321572) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 11140382740) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429905047) (lf 1116987273641295907) (lf 14429905047) (lf 14429905047)) (node (lf 11585104751533025091634) (lf 9298140892434703007788) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385241) (lf 1157552660871446598) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 11006459940) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270367) (lf 7600770206279531741200) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 9150666026733141884986) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 1044917586049695766) (lf 17114587355) (lf 17114587355)) (node (lf 3326229) (lf 15972810860) (lf 3326229) (lf 3326229))) (node (node (lf 59926672416805) (lf 7527046286976412385308) (lf 59926672416805) (lf 59926672416805)) (node (lf 58829979623499) (lf 141300532838470) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846282987) (lf 1044912086612508684) (lf 16846282987) (lf 16846282987)) (lf 3162439))) (node (node (node (lf 25840603750411) (lf 3309947) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 9298140884738121613342) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 1157540564095877158) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371592886) (lf 115454224449556) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673615371) (lf 1116994970222805027) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094009373) (lf 9371864819434403758126) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 141304022384714) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889919) (lf 130853024677926) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 99517413531813) (lf 9150404794865009737744) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299714) (lf 8855365009061525962828) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810649) (lf 1114220) (lf 1810649) (lf 1810649)) (node (lf 3522847) (lf 1044932977333436466) (lf 3522847) (lf 3522847))) (node (node (lf 11142328850567662002190) (lf 7896044218846057807900) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 42336231399437) (lf 141296640294924) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 84671925010446) (lf 69826572574799) (lf 69826572574799)) (lf 3391821)))) (node (node (node (node (lf 1368201) (lf 3539297) (lf 1368201) (lf 1368201)) (node (lf 3288702993) (lf 9372026939125384740892) (lf 3288702993) (lf 3288702993)) (node (lf 61028197523471) (lf 1125988427059118094) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696787118) (lf 137448483930126) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10035389090458612408332) (lf 1116976278524944408) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 7010591510958326464662) (lf 7896107275837910876200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 17248878696) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979451) (lf 82470620446742) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025421) (lf 1135039055815114787) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 8855337975369133785142) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 78074452541454) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 135253084520516) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 8043492068447412797464) (lf 1384489) (lf 1384489)) (node (lf 117661570236615) (lf 9298239993616737894484) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908841) (lf 78074720927756) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 1107994367904022598) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900812294652559497) (lf 3342703) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 32439284441139) (lf 8043600158137004769310) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 88520753250326) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 1044913186661007374) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039680132481045) (lf 963857187447529502) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622761) (lf 8855220876281263800364) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 1157533969039278148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034554964132026) (lf 130852219371546) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 34636696838159) (lf 6715317483540607893520) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 9372062982216054931510) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 1114132) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 16778215498) (lf 3178765) (lf 3178765))) (node (node (lf 128104984289445) (lf 7526983236581629083676) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 1319041) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449384) (lf 137448349712396) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375425))) (node (node (node (lf 112710479126669) (lf 3309943) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412501) (lf 7600977379558972555294) (lf 64324987412501) (lf 64324987412501)) (node (lf 1522263958689046594) (lf 141298250629156) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684415537923153974) (lf 13288128532) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107210772) (lf 1080959575597105187) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015911276699) (lf 7896026214343152943150) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 1157555959406379078) (lf 14564384981) (lf 14564384981)) (node (lf 140754468700348) (lf 130852890460196) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1319071) (lf 6715389541134645952528) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 9150503904843137646664) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 1044919785072951322) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 15972860014) (lf 3408153) (lf 3408153))) (node (node (lf 11068316686594672459788) (lf 9371720694350722990108) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829174300683) (lf 141303217193070) (lf 58829174300683) (lf 58829174300683)) (node (lf 68726792478765) (lf 801718802353127438) (lf 68726792478765) (lf 68726792478765)) (lf 3293511))) (node (node (node (lf 9961593097067841052682) (lf 3506557) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633258023) (lf 9372026940224896368670) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045589) (lf 1157560355305472038) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393817) (lf 135247849947156) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10404368998033204142090) (lf 1080976068271767587) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685107373) (lf 9150548926545760272430) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1157560359734657128) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 107764085456946) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 98967590600869) (lf 9150485859658302554128) (lf 98967590600869) (lf 98967590600869)) (node (lf 125907840344261) (lf 9298122895628379537484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 16778330234) (lf 1777873) (lf 1777873)) (node (lf 3309861) (lf 891820483325509700) (lf 3309861) (lf 3309861))) (node (node (lf 131403519221903) (lf 9297996768450533867548) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 9529729038) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584177088541573198) (lf 8559982882616152113166) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3227987)))) (node (node (node (node (lf 1630351) (lf 3260771) (lf 1630351) (lf 1630351)) (node (lf 7583703057) (lf 6862963501421172195358) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 10805411860) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184944) (lf 8781451897892126474254) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 97316510998665) (lf 981870486714081308) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 9371864816135868874792) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 15973228654) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445884986) (lf 1125982378402594838) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 85837127663781805736230924) (lf 1144050653250650147) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 7896134305132256542774) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 882783601417551886) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 127556637229126) (lf 3260675) (lf 3260675))) (node (node (lf 10920724719606218145828) (lf 8043618169236979400728) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12101532535098593321030) (lf 9298239994716249522262) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500509225) (lf 84671790792716) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277107) (lf 130849266565194) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812062219) (lf 3457393) (lf 1812062219) (lf 1812062219)) (node (lf 102816619602099) (lf 7527109338470707314718) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 1157560354231730198) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 78073111085070) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836387863) (lf 774711497837576227) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 7527172396562072010796) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 107762944933956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 882790194326568986) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550798350) (lf 7895909104260166680592) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 9371864826031473524794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 127552476479508) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 14093811794) (lf 3408145) (lf 3408145))) (node (node (lf 128104984289417) (lf 8043492070646436053020) (lf 128104984289417) (lf 128104984289417)) (node (lf 7969930299079227113608) (lf 17248092180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 7748515293456293724172) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506497))) (node (node (node (lf 112160656195725) (lf 3449251) (lf 112160656195725) (lf 112160656195725)) (node (lf 93091568025198314593337380) (lf 7896134291938117009438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119861130461395) (lf 11140382753) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672183) (lf 884756) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454294) (lf 1116991671687872547) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1126004373065261234) (lf 9297996778346138517550) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368585) (lf 141302814277706) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 891802893958037540) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 303139) (lf 9150359758868735950864) (lf 303139) (lf 303139)) (node (lf 9445588753034933305504) (lf 9150512912042392404040) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 91268592795686) (lf 778321) (lf 778321)) (node (lf 3522841) (lf 16778215540) (lf 3522841) (lf 3522841))) (node (node (lf 103915460010125) (lf 7600842270470639566876) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 88520081440780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722466349) (lf 78072573493262) (lf 62129722466349) (lf 62129722466349)) (lf 3457353))) (node (node (node (lf 11745239183) (lf 3441023) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 8855220874082240544808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 17248583748) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 107762206408726) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407194837147) (lf 1080977167783411747) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 141303216980076) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 11946262578) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125356406571173) (lf 9371864802941729341456) (lf 125356406571173) (lf 125356406571173)) (node (lf 125358554316997) (lf 9372026965513663807564) (lf 125358554316997) (lf 125358554316997)) (node (lf 1712289) (lf 1071954576976756786) (lf 1712289) (lf 1712289)) (node (lf 3227943) (lf 945863681135755332) (lf 3227943) (lf 3227943))) (node (node (lf 855780697969049742) (lf 8043699236229295472668) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724033677) (lf 882794047180668942) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090831) (lf 91268994875406) (lf 132507192090831) (lf 132507192090831)) (lf 3391829)))) (node (node (node (node (lf 891803995751956616) (lf 3211625) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 16174686383) (lf 7379481342685233922078) (lf 16174686383) (lf 16174686383)) (node (lf 1071971074416623758) (lf 10066599958) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074449) (lf 8560172033800502018062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252850316) (lf 810734797835231262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 9150548923247225389096) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 2105460) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578791643) (lf 9224443976037650251798) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 990895282853224602) (lf 6346364587667236257808) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292319) (lf 9371900852629469298742) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 78074453262350) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 135253218738246) (lf 3326211) (lf 3326211))) (node (node (lf 97318121824421) (lf 9372080980121890029592) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 9298239996915272777818) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 107761535320076) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424565) (lf 130849669234796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 24740957921293) (lf 3178869) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620331187) (lf 8043618172535514284062) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948559) (lf 17248239642) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 82470620020756) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033116695) (lf 1144006672784883747) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67624193450035) (lf 8855364991469339918380) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901719) (lf 1157560357318737988) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 91270471270436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104918) (lf 6346391609265000529936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564833) (lf 8855419042361449857082) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 135249057988628) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 130857453863016) (lf 3522833) (lf 3522833))) (node (node (lf 8560118005452542083208) (lf 9371657643955939688476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 1319048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 891789699281633292) (lf 7315742795) (lf 7315742795)) (lf 3227973))) (node (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 846777897163571364) (lf 7896161313535881281566) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1744981) (lf 1157522971909570598) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 16778215444) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 1116992771199516707) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 9150485876150976970798) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 141303216980042) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 11140677670) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 8043564121643404345360) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9298239987019668127816) (lf 680003) (lf 680003)) (node (lf 1827033) (lf 13288669254) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 891810590002561074) (lf 3440925) (lf 3440925))) (node (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 17248124940) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429734148749316948012) (lf 8559964868217642598414) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3195211))) (node (node (node (lf 13892968591) (lf 783705503086960656) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 7600878305864728363048) (lf 135802102669479) (lf 135802102669479)) (node (lf 118761551708356) (lf 606241) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905775456441) (lf 127553416003606) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119857371906203) (lf 1080980466318344227) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 137449758998636) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 137450899849266) (lf 1056889) (lf 1056889))) (node (node (lf 1324083581899038754) (lf 5829873772398985314328) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12027664488512367419458) (lf 8855392031758801862734) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1925349) (lf 130851011412042) (lf 1925349) (lf 1925349)) (node (lf 3375401) (lf 945864778902487110) (lf 3375401) (lf 3375401))) (node (node (lf 8781505959783715618958) (lf 8043735265026314502172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989720716) (lf 141296774234126) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507191861423) (lf 108861181181966) (lf 132507191861423) (lf 132507191861423)) (lf 3391835))))) (node (node (node (node (node (lf 141841429446666) (lf 3473761) (lf 141841429446666) (lf 141841429446666)) (node (lf 3288719377) (lf 9371927859933582409756) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 1107974028549603342) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374702) (lf 130851414065166) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10035389081661512728588) (lf 918817891967852568) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135801968418983) (lf 8043618178033072422952) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 14094180434) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 137449020801046) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 1144031961552699427) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 9372026952319524274228) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675162) (lf 9396355084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105585) (lf 13154222148) (lf 2105585) (lf 2105585))) (node (node (lf 12282306727) (lf 6420178589958019465240) (lf 12282306727) (lf 12282306727)) (node (lf 13893181639) (lf 9372026966613175435342) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 1108013060809736296) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 945864780647383110) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490266249) (lf 3244399) (lf 13490266249) (lf 13490266249)) (node (lf 16174686377) (lf 8043591150937750011934) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 88520752971798) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 8781596013080202592270) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 918821190502735902) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 9372080988917983051816) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 141299190431794) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501134042) (lf 115459056353306) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 34636696870927) (lf 6346382602065745772560) (lf 34636696870927) (lf 34636696870927)) (node (lf 9371806279240076607646) (lf 9298239977124063477814) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 84671522357268) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 15972810826) (lf 3514795) (lf 3514795))) (node (node (lf 128105521160359) (lf 6715326497336932417564) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 9372081032898448162936) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 9396125708) (lf 132506789159081) (lf 132506789159081)) (lf 3473723))) (node (node (node (lf 9887797112474236461066) (lf 3211639) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538661834789) (lf 7600959365160463040542) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 1157522971775352868) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 91266713174036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419859607) (lf 1135001672419213347) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11585104751533025091610) (lf 9372026947921477763116) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 108862456561734) (lf 8120901705) (lf 8120901705)) (node (lf 140754468946140) (lf 115459727441956) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 270365) (lf 8043492064049366286352) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 9298239979323086733370) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 10335879194) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 950380) (lf 3211543) (lf 3211543))) (node (node (lf 59927477723173) (lf 7600833263271384809500) (lf 59927477723173) (lf 59927477723173)) (node (lf 50032947060747) (lf 17248092234) (lf 50032947060747) (lf 50032947060747)) (node (lf 16779165931) (lf 76973599457292) (lf 16779165931) (lf 16779165931)) (lf 3211591))) (node (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772796967) (lf 9371927861033094037534) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 141298385125414) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144050111280234678) (lf 7248363540) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 50029859659787) (lf 1117002666804314147) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107757) (lf 8043708253324154880046) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 141301337915474) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578824383) (lf 11141021734) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125905692598437) (lf 9371765723749927010320) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463588810818) (lf 9298086866831360507980) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810641) (lf 15973023854) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 1071954575231909938) (lf 3178789) (lf 3178789))) (node (node (lf 91277957943850287122137102) (lf 8043618171436002656284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59929625469003) (lf 88520082227212) (lf 59929625469003) (lf 59929625469003)) (node (lf 69826572574767) (lf 7231817309306648477710) (lf 69826572574767) (lf 69826572574767)) (lf 3457357)))) (node (node (node (node (lf 1630345) (lf 3162467) (lf 1630345) (lf 1630345)) (node (lf 7583703085) (lf 9372080982320913285148) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1318932) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 801718803963985934) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 711654505380560924) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 9371846801737359360040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 1319020) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727731871803) (lf 1071939182068842518) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069837) (lf 1135039055815114819) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 9150485880549023481910) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 675618018558132238) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 137452107808836) (lf 3219847) (lf 3219847))) (node (node (lf 26940786663461) (lf 7527046284777389129752) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 9372026969911710318676) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 9395404812) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 115455969345610) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 1378131176279400482) (lf 9150404802561591132190) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 7583965261) (lf 1157555956185153558) (lf 7583965261) (lf 7583965261)) (node (lf 16846315699) (lf 9076842997451894620174) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243039680132513813) (lf 1116979577059827742) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622745) (lf 9371729710346070769708) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 107762944655428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 10335715354) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52228882882575) (lf 6862891436130552741904) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056831) (lf 9372080996614564446262) (lf 1056831) (lf 1056831)) (node (lf 6376087639) (lf 107761266884628) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 127557442535506) (lf 3244301) (lf 3244301))) (node (node (lf 101716168319113) (lf 7600770212876601507868) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 17247928353) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992018976014504) (lf 801717704452358156) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408193))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 8043699237328807100446) (lf 31339638464533) (lf 31339638464533)) (node (lf 1522266157712302146) (lf 1157552658589745188) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684412239320891446) (lf 606228) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330573028833030774806) (lf 1144009971319816227) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001528610995) (lf 9150404811357684154414) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384969) (lf 115459526115402) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 11006804004) (lf 2089087) (lf 2089087))) (node (node (lf 1319069) (lf 7527046280379342618640) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 9298077857433082495048) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 11006967844) (lf 17114587343) (lf 17114587343)) (node (lf 3424537) (lf 135255903092846) (lf 3424537) (lf 3424537))) (node (node (lf 11068532865974057410572) (lf 6715398554930970476572) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 58829979607051) (lf 17248092276) (lf 58829979607051) (lf 58829979607051)) (node (lf 59930564993069) (lf 882783596853755918) (lf 59930564993069) (lf 59930564993069)) (lf 3342663))) (node (node (node (lf 9961593105863934074890) (lf 3539325) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633258007) (lf 9372080983420424912926) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 11946696754) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393785) (lf 90170020102166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10404369013426366930954) (lf 1117004865827602467) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107357) (lf 9371909855430677545006) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 1126027460996972648) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106302) (lf 108863597101106) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026919682631073957) (lf 7600977371862391160848) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 116561924391109) (lf 9371927886321861476428) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 97865662283826) (lf 2105561) (lf 2105561)) (node (lf 3326245) (lf 945863679390859332) (lf 3326245) (lf 3326245))) (node (node (lf 131404458746023) (lf 9371783744745506291740) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 10805690382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666798638) (lf 693632415188598798) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3277139)))) (node (node (node (node (lf 1368215) (lf 3309923) (lf 1368215) (lf 1368215)) (node (lf 11879702701) (lf 7527046288075924013086) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491791) (lf 17247862804) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991998988336) (lf 9076599803072016171022) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114908697043081) (lf 1116978477548199964) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 8855364989270316662824) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 17248927854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946297033705294348346) (lf 1044917584170647574) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 103914386186381) (lf 1144052852273938467) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 8855364996966898057270) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 891790800672309262) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 13288439878) (lf 3285391) (lf 3285391))) (node (node (lf 10920940892388331929636) (lf 9371864807339775852568) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12101532535098593321028) (lf 9372026971011221946454) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361844068098120) (lf 90169349013516) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3309875) (lf 137447141638218) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 133602945179827) (lf 7600896314765679738910) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965201) (lf 1125988427595989014) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 1071934784425279502) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447000599) (lf 954855485616750627) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 7600977387255553949740) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 141300398391364) (lf 1777753) (lf 1777753)) (node (lf 68727732084797) (lf 7748515301152875118618) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572614550765582) (lf 8043483056850111528976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 8043708259921224646714) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 9127690260) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 135254024044626) (lf 3440913) (lf 3440913))) (node (node (lf 6789194545579406164104) (lf 8855148809891132719132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560226109437932765320) (lf 141297311612950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 882782500026875916) (lf 1925227) (lf 1925227)) (lf 3522881))) (node (node (node (lf 112161729937549) (lf 3473785) (lf 112161729937549) (lf 112161729937549)) (node (lf 93091568025198314593222676) (lf 8043708244528061857822) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133055269994707) (lf 11141390374) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905775308983) (lf 15972810772) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161576584) (lf 918834384642424867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 9371783754641110941742) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 10805411914) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227967) (lf 97867675353126) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 319523) (lf 9371720687753653223440) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8855401035659521736776) (lf 565315) (lf 565315)) (node (lf 1056857) (lf 1107976776926019622) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 137455463252086) (lf 3244315) (lf 3244315))) (node (node (lf 103365905588388) (lf 8043564128240474112028) (lf 103365905588388) (lf 103365905588388)) (node (lf 99740291233316286277107722) (lf 1157507577001721868) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792233005) (lf 82472901722126) (lf 68726792233005) (lf 68726792233005)) (lf 3490121))) (node (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 9150368779262130241576) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785989) (lf 13288128545) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445145505848) (lf 108861718052886) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073885339) (lf 1135020364117164067) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 9372062977818008420398) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 10805477484) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 130853829984306) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9298276018015710412876) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 1107993269600436292) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260711) (lf 9224317900536851087428) (lf 3260711) (lf 3260711))) (node (node (lf 1071961176731410598) (lf 9371864809538799108124) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121509793800333) (lf 1157532865903755278) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 747675608435441678) (lf 132507192090799) (lf 132507192090799)) (lf 3424597)))) (node (node (node (node (lf 10268844169) (lf 3178861) (lf 10268844169) (lf 10268844169)) (node (lf 11879686313) (lf 7600842271570151194654) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200782) (lf 10805755926) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507192074417) (lf 882783599538503694) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252850312) (lf 819741997224189982) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 9150666016837537234984) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 17248993398) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578791611) (lf 91269800181786) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 990895282853224588) (lf 7526956208386795044880) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325175) (lf 8855401025763917086774) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1071934785767456782) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 137452242026566) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335525) (lf 6198817663272125448220) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 9372026973210245202010) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 108861046964236) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 1126030756914511980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42333143965709) (lf 3195253) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053122248883) (lf 8855274911780210950174) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448465) (lf 1157533966220705818) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 10334978068) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782161559) (lf 918828887084204067) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450011) (lf 9298086849239174463532) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 1157562556342026308) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 97867541135396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104910) (lf 6862900443329807499280) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9150566947541339553850) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 10067443734) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 15570206824) (lf 3178773) (lf 3178773))) (node (node (lf 8560118009301034123400) (lf 6862945485923151052828) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50033081294923) (lf 1114241) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255299691) (lf 8781541968785162420236) (lf 8255299691) (lf 8255299691)) (lf 3260741))) (node (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 846777897163571364) (lf 8043744273325080887326) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 51132995624981) (lf 1157532867514368038) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144050661371822294) (lf 891810587452260372) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50029859676187) (lf 1144014369366392867) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 7600977388355065577518) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 17247928394) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 115459861659686) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1315075283132653602) (lf 8855220860888101011472) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1613893) (lf 9372026963314640552008) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 1114186) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 891810590539431986) (lf 3359007) (lf 3359007))) (node (node (lf 26941189316623) (lf 8043600157037493141532) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162635) (lf 882794047046451212) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788191944845393964) (lf 8781325797102559870990) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3244363))) (node (node (node (lf 113811198828687) (lf 918813493921341456) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642841255) (lf 7896026211044618059816) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960574963908) (lf 1318986) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153058410315186360) (lf 10067214358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 981886983952629915) (lf 1117009263874179107) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 7527172400960118521908) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 1157560360137310318) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056881) (lf 108864805060676) (lf 1056881) (lf 1056881))) (node (node (lf 1324087979945549858) (lf 6346382606463792283672) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1468216364308684866) (lf 9150548944137946316878) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1990885) (lf 9127755850) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 1044943972181033030) (lf 3424553) (lf 3424553))) (node (node (lf 1071961176664227982) (lf 8043744272225569259548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695823) (lf 1157552657113350158) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 9530064910) (lf 140203773485263) (lf 140203773485263)) (lf 3318163))))) (node (node (node (node (node (lf 1171593) (lf 3490145) (lf 1171593) (lf 1171593)) (node (lf 7583703087) (lf 9150666010240467468316) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330891) (lf 1107963582316724238) (lf 61029271330891) (lf 61029271330891)) (node (lf 1080995317913600174) (lf 9530408974) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 82209907429036952849072140) (lf 954846689523687448) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968418967) (lf 7527172394363048755240) (lf 135801968418967) (lf 135801968418967)) (node (lf 52232641470535) (lf 17248698450) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979499) (lf 801723204292198422) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 33537051025429) (lf 1117012562409111587) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309039) (lf 9372080995515052818484) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051418) (lf 76974941356044) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3162371) (lf 130855037943876) (lf 3162371) (lf 3162371))) (node (node (lf 12282355879) (lf 6862900447727854010392) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 9372062995410194464846) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 1126027459319251048) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 1071965570348187718) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686353) (lf 6863008537417445982238) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 1044923634303172630) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 1044913186124136462) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243022086335823893) (lf 927828389891694622) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639129) (lf 7527055302971760164908) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 141299190497330) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501134010) (lf 127553684439066) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882915343) (lf 6420169578360718196752) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 9372026953419035902006) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 90169080578068) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 950346) (lf 3547567) (lf 3547567))) (node (node (lf 128104447402121) (lf 6862900449926877265948) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 88520216551438) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 130851279847436) (lf 136904835670185) (lf 136904835670185)) (lf 3522875))) (node (node (node (lf 9887797121271134789642) (lf 3252619) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 29140480991253) (lf 8043681222930297585694) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 882795697723179044) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 11945787412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 900815587817930787) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 9372080991117006307372) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 141300532609094) (lf 5973286937) (lf 5973286937)) (node (lf 140754468946108) (lf 127554355527716) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 270361) (lf 7527028265980833103888) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 9372026955618059157562) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 882790198487318554) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 16509747308) (lf 3277079) (lf 3277079))) (node (node (lf 59926403915789) (lf 8043555121041219354652) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829040082955) (lf 141302814539880) (lf 58829040082955) (lf 58829040082955)) (node (lf 68727060930667) (lf 675618010907705358) (lf 68727060930667) (lf 68727060930667)) (lf 3227975))) (node (node (node (lf 43433863536651) (lf 3416479) (lf 43433863536651) (lf 43433863536651)) (node (lf 34638307680295) (lf 9150666011339979096094) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045637) (lf 1157555957258895398) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 130849266565140) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 1135017065582231587) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 141302814310504) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204310388959) (lf 135251071254566) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 125906229469349) (lf 8043618164838932889616) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463857246274) (lf 8855392030659290234956) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105565) (lf 1114228) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 97864320385074) (lf 3195173) (lf 3195173))) (node (node (lf 97318524477583) (lf 8855274910680699322396) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710733) (lf 1157562552583929868) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 7305604285601620901902) (lf 62129856700463) (lf 62129856700463)) (lf 3162451)))) (node (node (node (node (lf 1237135) (lf 3195235) (lf 1237135) (lf 1237135)) (node (lf 3288670225) (lf 6862945487022662680606) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 2105364) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 8560090969007209201678) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316511015053) (lf 837755297094647836) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651826838) (lf 8855355982071061905448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 1056876) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243499579) (lf 82471157317654) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 1144046255204073507) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 9371846809433940754486) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9530572814) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 13288161350) (lf 3227907) (lf 3227907))) (node (node (lf 31338833174565) (lf 7600842268271616311320) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 9372081013107238862932) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 82472767504396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 127550597431370) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1812045835) (lf 3408241) (lf 1812045835) (lf 1812045835)) (node (lf 1378133375302656034) (lf 9371765731446508404766) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436448785) (lf 88520753315862) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 9224416950041839468558) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1134993975837745182) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9371765739143089799212) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 141300398112836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372076526007534436538) (lf 135250265948186) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 52231030431767) (lf 7526974222785304559632) (lf 52231030431767) (lf 52231030431767)) (node (lf 499769) (lf 8043681238323460374586) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 108860778528788) (lf 6376087631) (lf 6376087631)) (node (lf 3211535) (lf 14093746258) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160357) (lf 7822131141761518780444) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 141296640524300) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020815994978472) (lf 801717706734059532) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3440961))) (node (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661720085) (lf 9298077834343338311710) (lf 33538661720085) (lf 33538661720085)) (node (lf 1522266157846519874) (lf 1157560355171254308) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537855774774) (lf 14093533204) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10330573028833030774804) (lf 900818886352863267) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 138001260109979) (lf 9371765740242601426990) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 141301337702474) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 135250937036836) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319065) (lf 7600833256674315042832) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 9371864833728054919240) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 11141185574) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 137454926381166) (lf 3473689) (lf 3473689))) (node (node (lf 90673421238059478307602444) (lf 6862972507520915324956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99740291233317385855918146) (lf 141303754063990) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 78070291791886) (lf 68727060930637) (lf 68727060930637)) (lf 3375433))) (node (node (node (lf 9961593105864873598986) (lf 3359103) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65424633159703) (lf 7379481348182792060968) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 17248436274) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077785) (lf 91269531746326) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10404369013426501148682) (lf 1135019264605519907) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 1157562558757945448) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099733975230) (lf 11945984050) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125355869667493) (lf 7896125277042280857616) (lf 125355869667493) (lf 125355869667493)) (node (lf 125358017413317) (lf 9150666036628746534988) (lf 125358017413317) (lf 125358017413317)) (node (lf 1777825) (lf 1044932979212484658) (lf 1777825) (lf 1777825)) (node (lf 3162407) (lf 1071964470836281412) (lf 3162407) (lf 3162407))) (node (node (lf 131403384938639) (lf 8043681221830785957916) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 9530515470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538449985582) (lf 8781343811501069385742) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293523)))) (node (node (node (node (lf 1630359) (lf 3342691) (lf 1630359) (lf 1630359)) (node (lf 11879702697) (lf 8043555122140730982430) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200838) (lf 17247928340) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 111225898279995991730552880) (lf 7305793436785970806798) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114910844559501) (lf 756691601501478942) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639465) (lf 9150512894450206359592) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 1319028) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946306040904549089338) (lf 82471157596182) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 121506572230797) (lf 1144052852273938499) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 9150512902146787754038) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 78074452983822) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 130855172161606) (lf 3293443) (lf 3293443))) (node (node (lf 10920940896786848227366) (lf 9298239960631389061144) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912455614661) (lf 9372062999808240975958) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098088) (lf 91268860657676) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326259) (lf 1071984262045859944) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033385995) (lf 3506545) (lf 5033385995) (lf 5033385995)) (node (lf 133603213615283) (lf 7822257243650597011486) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 1157516374034399258) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 9224480000436622770190) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 1116985074618007587) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232307) (lf 9150503889449974857772) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401685) (lf 1157555959272161348) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019293) (lf 9224254827052323602458) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7010483411371519295630) (lf 9150287701274697891856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564857) (lf 7896161328929044070458) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 130851011411988) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 137453047332946) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034123428) (lf 9150296715071022415900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262138234951729288) (lf 141298385354790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 8781532961585907662860) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 112161730035853) (lf 3506553) (lf 112161730035853) (lf 112161730035853)) (node (lf 101716973740197) (lf 9150512888952648220702) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055538430163) (lf 11141128230) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204310421719) (lf 950292) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878685320454280) (lf 954863182198259747) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124085) (lf 7600959373956556062766) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 17247862858) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 107763280150566) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 417827) (lf 7379481334988652527632) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9150548940839411433544) (lf 581699) (lf 581699)) (node (lf 106390194915959185433296928) (lf 11946491954) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277083) (lf 8781532982476628590642) (lf 3277083) (lf 3277083))) (node (node (lf 103365905588364) (lf 6862999529118679597084) (lf 103365905588364) (lf 103365905588364)) (node (lf 99740291233317385788735498) (lf 1157516373094875148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408012) (lf 6567716508253387145230) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539273))) (node (node (node (lf 11745353871) (lf 3539327) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669491) (lf 8855247895680004816936) (lf 135802102669491) (lf 135802102669491)) (node (lf 990910679573217476) (lf 13288874054) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955257345633878072) (lf 10066935830) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073901723) (lf 1144027563506122787) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 9372080992216517935150) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139035) (lf 17247928428) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056895) (lf 11946328114) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 9372026932528314974224) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9372062994310682837068) (lf 47834058006599) (lf 47834058006599)) (node (lf 876579) (lf 1044943974328762438) (lf 876579) (lf 876579)) (node (lf 3309863) (lf 1044942872938086468) (lf 3309863) (lf 3309863))) (node (node (lf 1071953480082833550) (lf 8043708243428550230044) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120960239378628) (lf 891801246435426318) (lf 120960239378628) (lf 120960239378628)) (node (lf 140203907735759) (lf 97866064740366) (lf 140203907735759) (lf 140203907735759)) (lf 3424599)))) (node (node (node (node (lf 11342585993) (lf 3244397) (lf 11342585993) (lf 11342585993)) (node (lf 11879686289) (lf 8043564129339985739806) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 10067386390) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 8781532962685419290638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252833928) (lf 837756396002107422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 9298239969427482083368) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 16778535034) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578660539) (lf 107762474844186) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044242358287) (lf 7600743184681767469072) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 9150548930943806783542) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 78074453327886) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 14093533258) (lf 3416479) (lf 3416479))) (node (node (lf 92919941079177) (lf 6346391615862070296604) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 9298276037806919712880) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 9395847180) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408183) (lf 135247850012780) (lf 3408183) (lf 3408183)))) (node (node (node (lf 42334217707533) (lf 3277173) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053390684339) (lf 9150422816960100646942) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432137) (lf 141297579540506) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 11006148628) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12282224791) (lf 954857684640038947) (lf 12282224791) (lf 12282224791)) (node (lf 67623924949019) (lf 9371873825534146887724) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 108862456283206) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 107763145932836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 7379409277394614468624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548473) (lf 9298140900131284402234) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 882787999464062998) (lf 14967070935) (lf 14967070935)) (node (lf 3277077) (lf 135255500439656) (lf 3277077) (lf 3277077))) (node (node (lf 8560118009301034107016) (lf 8043537106642709839900) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 58829174317131) (lf 141299190661170) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960523) (lf 945832893065281548) (lf 7449960523) (lf 7449960523)) (lf 3293509))) (node (node (node (lf 43432789811215) (lf 3244411) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524850) (lf 8855419026968287068190) (lf 103366442524850) (lf 103366442524850)) (node (lf 64327135158341) (lf 1157533967026012198) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822262) (lf 97863783038996) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 50029725442059) (lf 963872580610506787) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094074925) (lf 8855355985369596788782) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 135250735710282) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711701987074490430) (lf 127554489745446) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1315079681179164706) (lf 7527091316375616405520) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 46734412161093) (lf 9372062992111659581512) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 14093975634) (lf 2105567) (lf 2105567)) (node (lf 3440927) (lf 1044932977064755250) (lf 3440927) (lf 3440927))) (node (node (lf 34637770711055) (lf 9371765730346996776988) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458688581) (lf 1157532865769537548) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 675618017215954958) (lf 1957999) (lf 1957999)) (lf 3293515))) (node (node (node (lf 927837191354318991) (lf 927820693310300176) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642841239) (lf 8855256902879259574312) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960776315076) (lf 1056842) (lf 120960776315076) (lf 120960776315076)) (node (lf 1153058410315055288) (lf 130851950936086) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119859250954395) (lf 1135023662652096547) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341815) (lf 8855355988668131672116) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 1126030759531855982) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 13153943620) (lf 2105599) (lf 2105599))) (node (node (lf 1324087980348203042) (lf 6862891440528599253016) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1468220762355195970) (lf 9371909873022863589454) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1990891) (lf 135249057988682) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 108858899513414) (lf 3457321) (lf 3457321))) (node (node (lf 1450033) (lf 8855419025868775440412) (lf 1450033) (lf 1450033)) (node (lf 44535523139655) (lf 88520216379406) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773485231) (lf 115458251046926) (lf 140203773485231) (lf 140203773485231)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p29539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b42b3847ea13710d4045509989de333a84bc2e10d85425617385170cee1b0c849c84f2123219c432508f81ae26423dfc7fd0f7d42362d48ce8a10f1c0437f8b2d0e06421c59547538e4e1d4a845c3630f7315e43dc908990b62032843cb1b0c62326a842c56d06a20d2c069800901ad420e2b38351068a0472840c62d059e090283fc359006a0f4a3f6c44f0e2700143f688270e25401e16780f88ef31de4803837ea0fb0d3c19e8019002607ca83dc34f067a005400781f2a0f309440b049c9843a058c0da49c193820b7416c89c89383270417289eaa0ef414c3d750758abe1062839c33d0abe04f2838c629051541be0a6811aa0db155c36d886f0ffd41ae82586dea0d30534176831106a52616030805f1309419e10a81d6a0cb0c4c827506389a611e2830c54120be29125efc18303692f765ee8bdf06a5188e3828622a0bf146428d83729313262402e898ea0b71eb41994ad78c1e17b2522c43920b615d2229c45308aa18ac2834a1b948a018402f8a1a948b291402e8ad6a097412c199505d8cc6197c31383870955416e1cc8418a0b317142c050578c5208fa82ac7271015414e3908850a0a3155c3ac88671001413e0c181f2900f1c944038556a09b156c20c504b8f5621be438886e8e8b21743a25049837a312600c83b88eab211c3aa4c479892311c1a950478b060dc2822c2cd04fa410e3168240a06f169c341479b829e40dc2b683528eb7044c12a875b10a61e6a820c6250b0109760b182f104b940fe2c383f681a3053c0684c6f98de31b41a9503d98aa31641a94fd59faa1d1281dc5bb1ca540e66068c0f06a540de0a780d4826f052c18a8136a06b1f743f550338dc219923d0c8710f4140c62e185808dbf1bdc29c86dea05f1bdc36f502d90ce1d62815c6fd0c2e0ccc41988350f6140a637c86fd0bb1409e433882e90bf211c42f50258c521602811c6290cc1207642d881ca0431dc40bd480f901e15e280fc7750e8f209c3a34fff8e0a1c0437f8b890bca2e0a7e2c6271ffd08b60ba87050e021bfc1a7833d045a170c7e2862d0d4a1374301860507fa07cc2098c3b203e32042dd8c908f971ff43e5501f9f5a055464080371fb1407600381bca02b1c1438190148e3b1c743bc501b8ef20e04803c71d0f993fd61ad8ff48e5f21743974a9d86ae101454e4fc5867a08b42e187010dfe0d148038fc4a0330d5c0aa87050e0616a42d5838d03160df40bd87938f961ff43bb47158f261c5480bc7130009401e19e822d0b861c0437f85670abe0d14803850296471c1438185910b262c8a806c35b201940562c885931721401e3159006a0271c1437f8602a01b12247fac381089e3f5e3e28fd590ba1fa27e2c2d10d552a762dd8fd88fbb211c3ee422d8e021bfc1a2833d1f8a08b435586a50c5a0b4253bc02f10270d9c384c7b90e121c1e3838004889b05547fa422d9fae08b42268c948edb1c743b6444d990e13747d3835b02aa15e440987150fda113464d845f18e508b61168fc514ee16043168c6e94ef3f147eb8c8709ba1c0437f857d0d4e160c6458c91068a0cf41688175069e07d42c1834b0b0e06dc2be81550e0a1c0c37f8c9519363ea47d3860f153a19a48068c9d1faa29da808c35b0899403e7e687e69f8700147e181608e7b216c39e40ed805e0414076417f82aa05fa3f7c7fd0fdd40361ad8635201540268048578a01715e4226900990262ca641387ec845b3f5c8048625190e326c805817504520cf41a5828d192a0d6c0aa84dd045a1c544098fa70af108b61ad87030e021e4c3f6822d165211323b8c5790ee22174407500b84d63272804c2291f8a1c0437f8345067a401e16886a6a00b0d6c227823120071fbc3fe879482ff07840bf4fd79f8a18ac7eb5001832205f27f2c15504d615e47f282309fff1c0c37f834b067a197432f84a505153ff6201860f16c52ca631a863716513fee08280ac9ff33ebc3c84ff784d230ca7fac26b04613fce40985789fe3216c3b24fef86b205543884fed849208ba395c85b0e553fae1ac85bb0e213fa67d987dc9fcf092c2bc822f1fcb204c7f1c8270f251c3e423870e9fc3008404e4fdf8c922bd27edc647170d3f667dc83d69faf13740aa8581192a3e9c7eb85831fb11f7e3fe87de9faf3f5c7d484dd02aa161c7ed4fdd86b20f841ea4fdb9f4e3f6661d8c81192231cc01b835907c21c427ebc7050e061c042b885671fae161c1fb8c811922322c64d8c730c1e0f845b88b6f151e18cc0b38afe9faf0d2c1a78175036e0cf40fa87050dfe15c42af8c911916183c5508a7303c217a45f88a950026105a54ec7050e061bfc5518a9d0bca29d27eac2330cbd1c461ea87dd0e223f4e38780049f733ee43ee4fd19f761f6a7e7c7d91f9b216c3dc4fcb8e061bfc251865c9f930d642bc4af18e0a1c042e985d515e13f1e0bf870d8e1a1dc27e2cc811f8a30ea38cc579102a1c5e38c871700093f1601b83590b6a05542bc88150e321c5c0aa80049f871d9442d87069f8300dc0e383e7020a011a7dfc3810f8a1c36386870b8e1600127dec80f1f7721743e24fb19f6231e27dcc7111f6f20442bc4fb58cba0a1c2554fb3908e20427d8c40319013ebe42e87709f5b0d5c1ac8cc09f57055462c4fa9991606446214fa78b6e32427d2c15502fd3e8e0ab822c9f4315c42b683830761) (ReplayFast.packedGroup 6 0x1c9c39d41cf869e009c37f870116f21c145b9834503b22ae42e88c90804f1bfc3818b770e022de43828b73004e2a4c2c781cf157205bc2e8858519cd09561bc82539f7a15e20e7c7030dfe2ddc3828b73004e2a4c2c781cf19150836316825e839f1c0c0e781690e0a009c2d541cf8e061bfc5bb870516e6009c549858f0e022de458081710c6616146744027932200e40ac86ff0e062ddc3808b790e0a2dcc37a8027169e10c42c681cf1572058c0b28b010c6642320e7c20d0ba20b940e78619204e1e12013c9910072056437f870116f21c145b98255004e25cc0a48213086a022c399871f0f0a094c58081631572174417281ce84a71bfc12a8029132a009c4b9870316ee1c045bc863304a5095637f870316ee1c045bc870516e609543198b0102c60aea12ac9910072056438186ff16ee1c045bc856d06a20d2c12a89730f3227d402b851705ce058c580829b0eb60284557475b828a1d6a3ccc9910dfe1c045bc870516e6012415dcab90ba22f2212ac991010209540b1805484ab1bfc2b6835106962c0455782538e061bfc5bb829b0e022de4170870516e6084c0a481590dea159c1a883450992095405089f502362c8438f879910ca094c15d83330f5e1c8442887ac857708a437f870116f21bd45718a5101e203cc5998b6d0576142c35f4ae38dfe0d2c19e830b06122b8c097818320f60a2a590c7030dfe2ddc14d86f5109e1eb633b858b1635095638186ff16ee132414d870116f20b843828b73086a084c0a489910072056437a855f06a20cf412a87990e3e1ccc3a587ad010e032c199805b015e04ac09f8a5093230d3c1a281d713212c6e2b8856d069e0d2c012904893231bfc3818b770e0a2dcc4c8858d169e163c5498b2112e61c045bc856706a20d1455c85d117c600ec58d4b218ae20d441a78027013d2c6e08e89f493232c8437f85850e061c142b38351068a04744fa85ab0dfe2c6c5808b210e022de43828b730ae20d441a7816303622ae404f899112e52c9e2c287050e0606842d54b1b8e061bfc5bb870116f218cc67b86ff0e022de43828b73069e0d1458d4b21868a0d3c37f870516e61c045bc8ce7163717440eb8ab896331ee41b3480d901a15e2588c5791fd20f4a587c7030dfe2ddc3808b7906960d14319826116012be63918832955f035c4ca4a8386960d141304a2f802202724efc34f068a07524c8c1030382174401d805917c525965e18bc107222f1a418c8350fa51e0e314865e87df0044108c34f06964072097c7050e061c0437f86f50ada159c5968b2716560fbc5878431098a1634843812f155e08342e8861910621c843e88211072912460ac8260825f1bfc3828b270e062cac1f78b0f0b1a1c04596834b068a12443198af9025e2c442e78ce704c216ce382870302d2058c2d9421186ba11fa097c6ff0e062cac84289910542051c1f78b0f098a1c145938431042200e4027804d13be2594109909b0e661cd439b871f0e421c8c3ac874d0f62201409780cc84231bfc3818b2b0e022cb4248863315f242144c882a10e0a2c9c1f78b0f0b1a131421885710ace0d3c1a283fb03b20d740ac8163072a2a0c3eb821103321c9c3c144918dfe1c0c595908513220a843828b2707de2c3c2c684c508621c0459686f50ae2159c67b86770b9e215458887230fa60e54248835d07f51c960d8816e8c27058c0ea449180721bfc3828b270e062cac1f78b0f0b1a131421886f5054219dc42887210922051c39a89df00922594109808a892300e437f8705164e1c0c59583ef161e16342628701165a1bd484a84910b9e25940268b1089231c0437f8b2d05ce145c3828b27086a084c0a4870316561bd41a88677109e214438f87210eb21cd44018111010e155c06c812700b641cc5174407803206f21f7c6ff0e062cac3828b270e022cb41a7834b0c26162c2c78a8307de2f240df85d1155e058c57c863317990fbe37f8705164e1c0c59586130b1e2a0c2c58701165a1bd485090a50052009c4c88965028e132421a8b1b1622144c2e790830072022c39987350e6e1ce438f87210e461c943f1874d100a20dc1f883ef019a155c30a835d080e2c647d08b210cc6124467c50838dfe1c145938701165a173c5f1803d21052c6e37f8705164e1c0c59586130b1e2a0c01389650052264485290a10ae2159c58d83fb06d2421a841d08313bd2c6e37f8705164e10d43818b2b0992051c3808b2d0072022c39987350e6e1c7c39087230eb21e143a687b1100a033409789df009e2abc2e882e5039904be05787010dfe2cb437a855f06a20cf428b82e70aae0444199812f01b204ec51746139636184c84f909c96371bfc3818b2b0ada0d441a582a1214a423a309c6ff0e062cac58d8701165a18c45e686ff0e062cac58d84c10e022cb431886f50cee214439087350e0a2c9c30985cf1622174455785710ace428484d83fb075633a284dc039009a25940a4909a8c271bfc3818b2b0e0a2c9c3808b2d0dea2f2467383a10756428430988310e42214485290a3163618c42608676a14f3f343e150a5853e0a8454180291321428e5e48ce707564272309c6ff0e0a2c9c37a85710ace157c30c8613085a109c21a85df16222c644b283fb011a107a850c21104262a0c0138964a13f1bfc3828b270e022cb41b48b110b9e2f241d58ce6a13b)) (q (ReplayFast.packedGroup 6 0x1c0c5d086f515722a0c582409b807a00844bb4029813604443ae871f0fe61c0437f87051746145c0388703174215c42b3834f068a10bc1fd835d06d2161c5c68631098211c405189990052075c0b7442f804e01c41a78345085e0fb45f1442f80e21c1437f834f068a010421743ed83ae1cca0e5c58706e1026e37f870507da072c04d8b0501421d32217c1d71589072e08887050dfe1c0c5d08a8d0b620024614409b822205643ae871f0f0a1bfc3828163158a001c38086ff0e0a2e8c17380710ae20d441a7809b12ee00ec10581ca87db0d3c1a58345067a40e2088c7050dfe1d7438f83ed171a15c41a7835100e2027c4bb856d176610bc08883bb06d21dfe013803d175d10be37f870506a20d2c2b680d7133202845828571069e01c404f8977132a10bc0b1803b15890fb637f87050ae20d3c1a88071013e25dc3f987590e022e8c28b81450e062e842b3863109820fb40898471007a0d7455043ed8e0a1bfc2b683510696028c1f6442f80e22eba1f6c0d71331044659386ff0e0a15c41a7835100e2027c4bb875d0e3e1f8c3ac870117460b9c28b81450ace157c3bf835d06d2009c01e842f02222f5c1f680d9045a2f9c28390268eff1bfc3828571069e0d44038809f12ee15b42b383b30efe00f4550c3fb039d1dfe00b8bd48ebb1bfc38281450e062e843a590851332132415080cc8e9b42144cc4737828e145c05081128e531c0c37f82850f051c8e41a877e8423214c3a6411b8f5e0cca03bc5830b5101ce83b833280e301dc108800f18421bfc3828077210a2664108807114d601d45c2853b00e62bcc1858013000e0044839858b001e016c3818ba1054213240a380390e022e8c37a856706a20d2c1a2833d20a202c4320812f0cea0a2c426884f0e521c7c3ae87590266036408d8a0b0a2e036c0898b47014208cc58242118dfe1c0c3828ba10ae20d441a7809d0042007c54685b1191501de03b8007001a2fea03cc7050dfe15c483a860880ef2a8437f870512ee42144cc8571188a01dc03c8bf881071c1438186ff069e0d2c2d4857b0b0a2f7c30240798e0a1c0c1a7834b0022084465481b480ef2a845ae86ff0e0a25dc3818ba1210a266415084c9028e1c045d186f50ace0d441a583451636162c7fb805b001e004403c8b8508521cdc579807714d614ec041832b04162b144e48b050c66028433b8a0b109a046c39480d91641020e37f87030e0a2e848428999054213240a380390dea0d2c19e80870e6a1c8c390830901051cde37f87030e0a2e848428999054213240a380390dea0d2c19e8205010e1cd43918721060e020e428812f0cea190414740799fee004402d8aa11636162c37f8705210a26644bb8147007201e403d8a6b15e60c2c10280830e471bfc381870517420a8426481470e022e8c37a834b0e6a1cdc390872310a21ec433b83330c660b9458289c915893fde37f8705210a26644bb8aa1188a2fee2b88bf9a0ea2a8437f870512ee2e146538af30c1201846008bf908062fea653c34f067a413a622c7050dfe1c0c2af8351069e0d2c19e80170026006409f81bd036a29ac2c28ff70b522e541c280b3170a017c5f44aa18dfe1c144bb90851332051c01c8aa1041e31144ca908d0e421cd404580830852016c5c28385194d423610786ff0e061c145d082a10992051c37a85710ada1d343be8851019a02bc84683b90b16065c33a81750c824142846c7050dfe157c1a8833d070a004c5c28bb1027e017c5354c458dfe1c144bb8aa1041e42144cc870317420a84264814700721c045d186f50ae215b42b3855f06a20d2c1a2833d000e0024006800b005604fc5358c4501161cd4390874d10a2033482880b3016219045ca812f0cea19cc255828b0b1618c431983b1171a2c141b484510466014c080811a988b1bfc382857118892d7637f870512ee15c42af908f211a10a42198b8516ba0e145d980070831423e37f8705069e0cf4102820f15e62a840c18bb3000e07ca846c6ff0e0a25dc3818ba1210a266415084c90072421e0a380cf0116420e3a688530e6941ce2b8856d069e0d2c0de83b91329414638286ff0ada157c1a5833d09620a3c5ca80b5025d409e2778b9c9fef1c1437f857106a20d3c1c4800d170a02744bb8fe980be2ec2654c5850b51329e37f87050ae20d3c1a8809d12ee31162af842908322e123cec8710f3930c61a8834b0ada034a5e0d05102212dde42b8b7390121d425b6cc7318f20e446454b4f8e0a1bfc0f7860482270b9c0894ab98c66425a1bccca718d20d2c19e8c3105160de2546c7050dfe2a342c68ab8951b1c1437f8a8d16b92cce58787fe96571c8c39b4b218eba04ca587c8710eb92c063c8884590ba2112571c15302ae3112253c7030dfe129c32e49f5998e33942448cf88e671c1438086ff0e6627d45d14ab98b262a82557ccbb07c23382546c58f15192a4e38086ff0e062e943828ba30ae215b41dd8a5196c216345e34a2f8e061c0437f8ba50c8e2e624fac5d3158d1cce38286ff0e651e6e1a7834b068a0cf400580150f35265638287030b621bfc5d08aa116ba164c5e3499199523fdc63547338b9e17545624027804e1bfc3828b730e022de439985d113be2ae23d6c57106a20d3c1a5801f145e06d23ccc34b068a096a3adc3ab06dd1cce0138b0f19ed0de6134812e8577) (ReplayFast.packedGroup 6 0x20447e4474d92b225b403489408e970554810473b8e722514034895a8e73017c0308a1e8e6315e47de837c8e43009c382870116c6178c55a85d116c91c7e3348c9a8e1f047c03780050e1e1cc231ac5bf0bda0f4c3ef88288c2f150c37945b3959a3f7c57543b7888e089c04e43b5876a15ac1db446b887e146c2ba44278dfa185a1f8c5230d9104760a6811c86f318a422c435185ce1b02087c5830eb503562ac855d07f1020e1af842b07e1012e2ab8b330269008e12482511cb9008626880d2803b043c00e80070e021bfc2b680d50ace11fc5c783510696035c4cd8021141a028c5d940218dfe1c042b680d50ace11fc5c78703174a2f3431a8b070042007401c857100262a4c1d98b610b66008c56389790096020a087c01d000e1c0437f83510ae20d3c1a2809f12f20de40eb86ff0e022de4563803f021d0de62b880d50ace0fea06ac01d0e021bfc1a58345000e004400780d504be0de42358b0704962efa06ac6ff0e020d2c00e800f000e004421380a50b06245448b87050e060cf406a8263051e18a42d585a90e3e062c1c6848117862edc282c77902f9035637f870106a20d2c00e800f0ada001c06a899b084e02943818b2d0a0a1c0c37f856d0abe12ac258862f0cbd11ae37f870106a20d2c00e800f0ada001c06a899b0022109c052858b0e062e942af833d05162cb423580b5173212ac7e284b088d7132415081470dea032c6118c190ea209ac40488570ce910c600383b8884f00742138007178d109e21387010dfe1c0c5d280290ae215b42c6858f16c22a94012c0250771109e009801c814b1c143818077873601da010c7010dfe0d442b6856706960d1413080d7004211fc583899b182e02945c7441f853e06621f6c6271f95008e37f870106a20d2c2b680d713361c0c5d2802907da2f340118bb287db132421a82130292163404583950e761edc3eb40838dfe1c045bc80290ba633dc65a8c1500471c0437f856d0ace0d74236872080431c0437f8703174a15b42b3834b068a098423f8b070c6a2e3a00ec7010dfe1c0c5d280290dea0d442b8856d0abe0cf40108b61086216342628083001a002409f8a6d084e33a45fe8cc3185204b4235899b003a008c4bc8aa50426017c14f8b89083e177c30b8833106a21541f6867488d7050c38086ff0e062e9426280290b1a10c437a856d0ace157c15080b3173212c4320867510a2215442b8853106a202440187d30ea2155c1ca80cf08d60d74390c47f171d109e38086ff0abe0cf41a88083001204fc5368143001600340148703174a00845b0858d08621c1437a8571069e007c2d889790046084c4cd87210c2e177c20f81fb084d1c8638086ff0e062e9415084c50052163421886f50ada157c4198837106a202442a874f0faa19d4066839307db19042498720810700a438086ff0e062e940108b610b1a0d442b8855f069e0cf404e897907da006400b813f14da2ec45e3805d010607ec57b43ed87da1bfc3808571069e0d4404e897900421c14381855f067a16c4041841f084e060c0fd44278e021bfc5c4802915ee179c39c43ed8dfe1c040148703174a008452840838e0a1c0c04185b0804315c4010838520e9008637f870107da25e45c48021084e41ec39cc7010dfe2e243828af70c12018460044278e021bfc5c4842707da25e41a8855f067a04fc7f48a6c884f008401484270dfe1c041f68979042605243818ba50dea0d442af833d0012009409f8aa514da163c02f8617011220dc399c8090e710fb61a88571069e3f82010c7010dfe00a4381856d0abe0d3c19e85df0bce2bdc0fd879b030e005400c899b165a41741f6401f8e0a1c0c1a88571069e0274010801f0b611c9e1098435010d1c862588b988e3f1c0c37f865c87db12c41f646598382015a282c66307d911c638287030ae2157c20c83850b51043e087802688df0e741b743ed8e021bfc51783ed173110be1aa908a87db02d4619409b813628144f680e71375026e04d8a4301ba2d020e7c36907f5044639387628137038406d8a6480e301c449c804112a901c601e803f139500a638286ff0ace0d441a2807100520474505402980e21bfc382857106a20d3c014809f12ee026c3bf410f8e662f8a04dc57100e2159c1fc402980e215c42b3802907f2073a014c7010dfe1c145d1851705ce043c5c6802908e226643818ba109920a84282856d0ace0284582834b068a098423f858700e20f641b7811101362f8a088c34500e20d3c1f64029805202bc38286ff0ada159c2af835106960cf406c813b14d6036c06e8b47173a141c3518110821f00a405787010dfe1c145d182e70a2e1c0c5d086f50ada159c2af835106960cf431884c1021e036409d8a6b01ba2e7428385030d0a112435f88690e421fd423780a3085d043e37f87030e0a2e843808ba3005202bc17385170ada0d441a5842f0982051415080a3021d14160a2810f821e1d6438f874b019d11c601480af18610446088842f81a62662088c6ff0e0a0cf42af8029015e0d4409d8a6b0e022e8c3818ba10dea15b42b384c9054202cc0588b95025e114425685050c8219643428581022218cc23b8b050b0e08cc3cc411185ce145c35f90930ce500a60388bdb02221bfc3828071068a0d3c01481d9158a071c62141118dfe1c14014875d0e3e21943808ba30a2e))) (q (q (ReplayFast.packedGroup 6 0x15d25aec58307360dba5adc81d10192d66315845896af023c0284b559f9a0d8a5a9c70906c52d1e2028b418f960e02599c2431f451d461e987dd0ea12cb6220862096471f2c1bf4b218c1e166258ec0fb029a045c2ba4b1388c6112a588c3ab208d2c3613780ba8d571b34354c6ab0afe1aa2585c43706dd2c1e201838086f7100c1bd4b0586b21c5a57bc26f1f492bce3a280ba8ec31d841994aed9fa20f5a423c84710952bae129837e95cf0f6422d837295b70d641f08b1095b3160c823836f099614842ba4acd8b5a16a41588acb899e19fa563c5830b012b161248fa295870e3422d837095730e441bf4aab831605ba554c6690c792a964238578954710141e98fd107012a867eb844a953f1c5c54ec7951f4520c6164823e872720c41c94a9b84963e8a54cc58702e52a5e221809c909f213c84886be95270fd41b94a8d863604fa545c40510a12a261f0846106cd2a0e22590031f452a06422864c945f0bac0eb498988be112a4c2c80710e9219e2c3837290bb0d6c002485b87c20d9a429c62d059e08fa423c7ef089520fe1e9838d07b20dba41dd03507a920d61f383d28f4f1e9c2ab482789d6113a40fc4050701206e0ab8fe68c6b0d6431a47638bd21d8a404c98513111ff67e28a2e8107143c04143518df20d42089c14502251ede10e90648f531c0c81b436786aa0d9a33bc6fb0ced19d637d86748db71bdc36d46dd8dee1b7236bc6f70dad1b6637b86d8810b0524042436186aa0d821b2c35506c90d8e1aa83628ce71bec33946bd8df21af20aec15302b90dee1ab837a86ff0d5c1bf415f82a6057a045c1490115021e0a480868c331bf430c40cf828e033a065c147019503360a380cc8d7f1be435f46c38df21b0a360c6f90d810f4e1ac83d287ab0d641ea43d186b20f421e7c359079d0f5e1ac83d68c2b1bf430a47a78f6e1e9a3b0c8090ec100163d480048f2f1ea43cb47498f521d223a1c7a90e851d063fe87408fcb20d43f2478b906a1e2a3c3c8350f0d1fde42987f68fa3214c3e847fb90ce1fea3d1c8670f452066413883e8eaf209c3ab473f904e1cfa40ac847103d1cb6423872c9017217440d480590b620ea401c85b103115e640a85788aaf202c2ab4801900a155a3ffc8030aad1ece40085568f631ffc2ab43338f660cca38dc7b10665001638d800488970d6c225444f86b6113a098c143026104ce0a18132811305240444a7d82ae3fb2117c157045d05f60aa817c82f305540bc417b82aa05ea1c0c357070104d60a181348c2f1bfc30b43f18e020fc2010c14f004129e617590668e4f05243934a7582a641e24e4c2ab13910976155825c94e71d647ff409f82a2027a04ec151013904660a68118827f052c09f413b829604ea310c7050c41035e0a780d681a7053c06946cb8e021b2a341c7030d051bce37f86f28d031c0c340467f8e0619fa33ec7030cf904e60a58138827b052c09e46f18dfe1bc2377c6ff0ddd1bb637f86ec8d931c0436446c78e021b1a362c7010d890ede0a883b694df0e342ca47af86661ebc3bec8530ef91ed6199855720aa1ed23d5c7ab066529b619987b70f6929ae0468054904b055480044218b8216e4791441b8af23ecc41241fd8842157420d41f783ee0ce40fe4a6583c2102c3874a51806e29261f08fea948700d454e47d78b7a1f5a438c9170eb216ca416c1e3105a1e2643887889443055c8024a0d8e061bfc2b6855f1441245e50687030dfe245a517c7030dfe15b42af834b067a0a2c2558662932b054c4ca4a2d8b0a0982514c493070128863148fb50cbd266e4cd87e292c328a402f89608e1f00cc3874a0d8e061bfc5068fdb025d28363218649162d282e3f98c8a940b332c3078cc692c728b402f896293db19a4326496b9492017c4b547f38e0a1fcc4f685930b1e2d424f6c7050e062e042c88b529337266c3e949bb86ae0e0432687c91093209c424416182a60582430c82710c1266e3248816922f245c5bf48658e0621923f9c7050e061fca4ccc99919391fd638287030fe921a64dd899b19952196432886914ea163453749cb98b2078464a4999990e122463c47d38e061f4c4cc49bb8812102c660491592c2017451447d38e06245480a87d29337101466d423182ae08c23e2c85d0f8a0df61ab837c933324545ab858f151526560b087658af242243b2499193224264620499189da13a461f49798b6e3fca3e3c95d0f8d25de1ab901b1f492576423882492b7173c01348658e0a1c0c432495999fa124c6164955970e2b9c2f28b8092731c0c37f8029172e16345ac4917962619145be49158e0a2452411c823183226441368c5a8f331c1438187010f31245654c901516a91f8e38186ff00522a343f1859116bd21a62c7859115b521965778a730b262b62428c3571f7d20ce804844e902f1c14381881716462c2c2c78b0c90472644135826f1845205e382870314fe2a042c68a7890231dc40be47f5963a29f42c78b1e8fe72a5454b858d15111f8e38186ff151a2a8a3ebc6cf0bdd16ce38186ff0b661f5c322864315951f5e37f87030b6604bc3238aec8fab217441147d38b1a2a6a3cdc8170af11e665cf8a9f0b262d6a3c2cc6519f209ac652477f8d1e1a3400e477999e6100c66347638bc6257402f8a208ebb2aac2f18aa88eb72ac43458ac28eb317a42f380288ea3) (ReplayFast.packedGroup 6 0x16042e18417036e1c143818869170224e44118cca92731c0c3828aef170121a62b880bd0abe1e6431685810b86105c0db87030ada0d3c19e8a0510462df425888690c1e25545e4890d800e07e2434c0091795208e434840312191f4e31687010dfe159c2af8fde8f07157c05e856d141a12a43cc862d036e0e3438287030ae216042e18417133224e45be8b910bc63252209c38d0fa60ddc3f940bd817a104c650471f8e061bfc3c144138e3e170c8098413206218b4648834f06960d1419e8c8118de2fc41ac85bb02ae15e401a8b048e3f32540db84a78ae2157c4b28ff6877b162c3db87f2836f1c7c1de858d036e164c05e8ca109ba1c0c38086ff06960cf43548c8110460fb4312865f094e0a2c167822d186e13ac63148238b16208c1168c6b0cd231a2411c70506960cf4167828d002e208c3db8a7e92cb004c20e471f80320ef21f7cc911886071c5ed43bd9922326c63c85710abe1e6437f8701036e137438f86250d4a170c20b87030cba12042da85930b1a0e342c5839119021c14380834f068a0fbc4b283bd17062a5431985d51606184c55d49658e0a2d8c1b7896487df1c141ec8997006a0f245f883ef1529265e3828aa3121a100c4c8c8f30ea12436600800717951e6605e8ca0880f02f41c6845109fe0dc41168c5d0722317a0dbcc910b1a0e343828701080e06dc486890b101a20743cc85d6836f101c1c681b70f330f641b7879892cb100c65b479999021dfe1f08c72880f16ec64041b78b1a0e3464083590efe1e6c40687431f9a20742ed82e5036e145c288879906ce31ca0dbcc8106b2163401484c50b260e342c587050dea15c42b3834f06961dfc388879b0af200dc3a187df079e14e40db879907ee2db42038a8e8f330dc422d8c9b181e18cc056477f86960d1400083d50fb220742ed81c10da22b8c12f81728da33eac394871e817b32447ff80bc836f051438883cf006210945e04133801a2f12088c019096102f664885b91fda00a4342838d0e0a1c0c38086ff0dea159c2af8345067a24345cf890b098a06dc2808b9b0efe14c44c8880d168a036440e85d70bb20f64215850906de02f43208133141203c453481110cba18a41694133828a0b8c0208bc082231bd42b8856d0abe050c18788070f6221d4587902f026604c42ef805b015e10742558a7303f62bc205ec7050e02159c342855f0a022e6c284899101b200a42988703173e1bd42b68aaf0da219143218b25172612b405780bd0182265c5348147026204442ab41b78e021c0c3828fed173e242c486838d0f3232442dc858b036e203440e85d707b20dbc557866919ba0f8465c47b7869e0d2c203c00d080d06de3808705121624342dc8685071a1c0c37f85710ada159c2af83ed0c4e19742c085c5036e2d143bf880d173620747f385d706e22e2c1af8aad12ca32ac521800717e506de38186ff0c4e197c1f6834f06960d1419e82d30e5208cc0db81bd02e6001c3db80789fdb3fb46488fff8d66326a7fbc1fb12a93fb6640858d071a1c0c38085710ace3fb464885d316ea0fdc1b8845b0e021c0c48885c106b22034402863919353fb664887030e0224442e083591fda2d6e5ad85dc9fdb0f641f0836f18e5317662e822d197931a6634822d1a053fae0c8817a80f701ec20c4fe9833e05ba608c25102bd1d963b28a7518213f9e2b3855f08a21402388c3590e213f86131824304793f7e35386a5059e140a5d9c18b17652a8655083809fb71f2c1be4fd183f23f2e00881f483f70d3c19e8013003207ea7e4c45f15493f160f0817a9f7f00cc38b4fbd8f720d9255fd0910f65255655f87050e061bfc4aa4fb589d2113a7d9c1551f6d17862f08578836b00640da4e5d8ece3ebc0be4cf78e1a05f24e5c869139533061e987c58f8a1f6a4e5c9cb20311d7638286ff0eb92bd61dc836e95df100c63c4abf8eb21c1438186ff15de178c57a4aad99a633041c88cae8ebb2afc3ae8aac957f1d6438286ff1576179455f486590ca1d643f9471f8e3e32725e3cfcd06c631ca5aac39116a92ede853837c96ab0df45aa87c28da70e4484546c3978e06445db41bf869e0d2c0df800b036d1866109843505ce145c0a2886b106e1b0436186150c3219c436983328663052440087ff165608440448331019d330e28c850699530bdc0eb4ca584361882643c4d309960e2a5fac60f16b6176a5f9cbf317ea15d2632c62b09fe115a62dc6690b2d31661c685ac988b100c1e94c2989120e022a6c54d082d309e6148c2706a5310635f909120b530fe246844a96ff0f845bf4c3388b6137422b4c3184d605f2611c26f02f930662408c1788b6115260ac45b0c7d2fee27f8b58955707045554bf986820d1c12f4be7843a075a5f1c2f1042a0d4a5efc6af0d4e14745c44bd78c4216aa0bcc26b02f12f5622f863e979b09ac7d148318c5a09644184bc389ae034a5dfc2210c412ece1218170966709ac0be818b166605c25d7c6bb0a161ed25d2c1c102dd2c362468b0c974712241bf4ba1a0961b725cec7dd07a92e6615581bc972f08840b7470986b21c245444b9588da216a5c7c4810701125e315845708aa125c5af4b8d8d5a1a9c18e861697130bd43654b87855219fa41fc405107e0df25c2c39106c52dfe1ea84dd08ae116c1b34b7989ba12045ac4b61856219fa5afc4f309f2)) (q (ReplayFast.packedGroup 6 0x2a445ba88ef083a0e0c03e829f0cba2dac5278643097614d40a1830f189e19d4426885910de29b436d81c50f090dae2b8856706d60fda217c7050e0616c464a8c910cde00a62b8855f0e021c14013808d170610740098412804f02342098c9105ca32542be87050e0615c42b3842f07ee32042c485b1004e00a4253877f16de2d8c1c18b690adb190c64e44a78e0a1c0c37f856d0ace19741f6838308ee2e045b18b7b07c218c465c4027871a15c42b383f70afa1c0c37f834f068a173c013865d0706075439040278ba2173c2b8856707ee009c7d384a70d86340c65e877918a11b0e2be857b0e021bfc35284dd079e2f1c3ec44a786b23e9c3678689189e2abc0a981fa885f104c64882e5192a160c2178c4b19a633740a986b319c61b0c6708669094d1b0e37f87010af615f435382b50d4a1374381865d0cbe0fb42408263199e1f4c8028ca2885f326c64a82e51922104c0468583085e322c38285710abe1acc3688c51001a006400986c3083a2a52368c3591f4e15f42bd87010dfe0d3c1a58345067a1a9c15a86d1059e2b8c3cd8797188629f463746d18dfe1c042bd857d0d4e0d1419e82d10da21bfc380857d0af61a9426e83591f4e3edc61d87dd0eb300dc1eb46d18e0a1c0c3688908885f160c0468c9105ca32547d3857d0af61c0437f860f0b9e31346698ce902a60d643598cef0d4a13740fdcfb9079d02362098013011a160c64a813308120ff42098bfd0f8a0e745d8408d992a1c1438085710ace0fdc046802703f6178c5b8408d885e15c42b383f7192a04cc20483fd08263244172856d0abe0d3c1a58345067a0f841f38bf319622f743e283bb011a277c02a41fb992a32442b8856707ee1e643ac84130e0a07ec56f442f8ae2159c1fb8133082632441728c950e0a1c0c2d8838d0fae1e642b8856707ee10247d38705069e0d2c1a2833d1046311c1f088eb085d208e7d3815310460f8421748238ae215b42b3855f00262fca3f9d0530ffd1f5e3828701003a178c3bf8b708f8b07ec43247998bc6256a3bcc35502a61e6c406876d1f9a058431b8364826704cc209cc951f620b941a2834f03aa15c42af84171922325438287010ace1de455e8b830c1e174c2098b648ef30b941a2834f03aa15c42af8417192232542b387790baa1c841fb836b0b06282a3bcc2e5068a0d3c0ea85710abe105c6488c950e0a159c55d860f0b9e1c84209c41307ed106e20d87d68dab3fcc7f18fa285cb0b942c385850daa00345e446d599ce335c2b8856d0abe105c1d887790fe50b966408c950d760b94200c3e10b0e31ca172c60f00520d642b88567207e16142c38fa70afa1c1438186ff0dea15b43cc8b6f151e23ac14f859316920ec43e28bad10462d9c260851105ca3404339865d10ae3e845b185390802201a172c29f0d9e1b545fa82e504123102411ccb908b61ee41b047c58e0a23ac3818b6f0ada159c33487c50c6211dc40683ed1f9a0d8465d47c58e0a1c0c5b7863116cd1e6638287030e022dc4548858f16e908b61168ab2836b0d3c1a5800d03691e162db880d103a17743598d008f07183c0c58c5a8e6305543b8817e8e53123441946bb8b0a322a338ca39144e02d44c3466f8c1e322a203c57107b216ec2af841d0e0a00d4203860f1321101e2b8856707ee101c209c5831915101e2b8856707ee0f642dd87050e06322c05285a918f20e3421843e58b761d421eec5710ace0d3c1a281d707f22f6c1f387211929094e35d87b4836f02f42c587050dfe3eb46408c91036e326c1ee8c79080e180c2e1841307b20f9465085bb0e021acc5f8840506fa23d412944138b76104c5f88431880a1f1483f44138dfe1c1430185c30c12076c2dd858b03de3eac1a7834b068a0cf4650903d0d663edc3a5881503163ea45d285dc880f31e40db8c81192216ec7d680bd0b1615c42af83fd08320f941ec8cc100021cc21f2c5710ada10c41b743dd8ae2157c20b8c9b036e32046488fad017a101c63c8c9507ca0f742dd87050e061c0437a834f068a183c201802911e62e045c186710cde175431986bb15762c0c7db880f03aa058c4ae8fbb152a2b5c1bd8203061a14d45d487b4880f1c142038c791ffa3252203cc790e0a1c0c3808c950c1e100c5c08b8316a218c41b48b7a836f02f464885710ace0fdc2b6858b0762320464d877f0e0a1c0c380834f068a2d245a68b4b045a18cc2c78ab3036e2bf212ac80b101d08b63828701169217445a641b78c262a1a0bcc64304a902f638286ff0ae2157c0db80bd1f5a1e6411684070b86181430181db08322d3c64087030ada157c1a5833d0b0218ac3128179095227d41468785163d05e62dd8fab0ada157c1a7834b068a0cf43158625101e12a47d7899918de327481e901502f1101e05e834f067a06dc2b8855f082e32547e88954845b1e6405e81b70e061c0437f85710abe0d3c19e862d0f0616042e1841708261ca432e840703ea1aa44aa82cf045a319a209c8690ae202f42af87990c5a1e0c2c085c3082e06dc411848108b21a8c27f8241045a104c6658c6705062562209c481071a1c1438185670abe0d3c1a2833d12aa07d40c082830fc61fcc209813b0bc630f45338b4301b641bc50348698ae202f42af87990c5a16042e18417036e0d3c19e8cdb12aa24345e24823817a15c42af87990c5a) (ReplayFast.packedGroup 6 0x245e0e083d9029605346428c7d191a04bc2dd8c9f192e000400189158d662d6a486c211023523de17386be91eb02c460e47158e2a08c2479c62d05921a9a478c0f90a3e0472477cc6104de3092475c40b07220df2473c5bf1889236e1098435084d12ce15084c9019a420c04444af8966156c25748d580ba0c2c09a48cf87b60f7c3ff413d8a9e04fa09bc35506b23daa060c62f0182090409b8315027a128446740c18c5e0c6c060813d119f151422c41d183a2074c1a948cd863a152432d86f287e30bd41f848cb8916112a464c21f02dd22160ab8885118b002c6ab489b8b0e05c243dc8ad10f6226a460c6c70d96156428e86f30d5d1dee3ce877a914f1474364487f8cd226ea43dc633115d219643d88a710ca21e243dc8c110f601a443f48c180ba219446448a5834216141578170910b055c0aa8ed48bcf117c37a45e38bce178c46585e911e5178e2f285e3119122062a1869f0ddd179e47b890f0bce233243ec4d909aa072a3d3c6cb0d510b0e18287a7058521c6305821b0c4521a629f83bd099a132c0e544018a7e1002432c06100be2262419c6b30c7d208e55f86be902f14a408e48118a4a04720d6c1ad02e11ff626584b08feb067c3f1c16f05e205c23ebc1a102dd1f4e3c387a48f8b1f1447588bd0ba223ba3e2c7c50ba6173c46247c59182175448547b78cbe19943d7c4cf0d051eb645288d501622212324c8db1202192448947a987220d923ccc15302aa0a743d7819288031334200478585da03d483740c1863603042a5813e8eff087417583528ef311b41b24765834216ba3aec11f020a2232390c38308311c7e08f88828e0b0d340aa833b06920d0c81e870380162eea37ac6f506cd1c0601d887c8dff22fc01f88808deb403c80846d185a603e2361c62f08a91aee2a581388cdf02ec1c087490f99198e370865c8c2318b411f45f5862a151407b813a8bb70d647ec45b38c5a08f22cfc15504d233da2cec655170d162626786808aeb12942b8c62708a915b615887a88acf0a6c31986728abf152418e865b0ddd141617c86c8813f089c04f44bb897616042fa86208977167431144a78b0a05b224bc51b0a42115a238c05700a6087c04e401d803a2f8a235c01d15b110be00e8b1c8827007424b4407803a2d7a200c01d08d50fbe00e906087db007483443dd803a29121dec01d0ae90d4e00e8352871319242f74387804e298a1c2c0dd13d50dee016871686d72b4c56a868915a10d3e3df884086971fbc42043458b322aac2ed433d831605c2172c3550e3109563178458845b14f4187906c80f701ec1b341bf8d4603e20dbc86f0db906d64f98a4d01b62cc2097c4ff01f502f64cf8a1701c2284a052c0c90f6901ee0a987b880f30554408401f86b2402a00ecc81003a1c14381834f06960d1419e807b014a06dc63c8c91207a322c00885ab164e11c400f8bf103060754202807907ba32542038054814b01ec1a7834b068a0cf400c903c80f7320400e87050e061bfc2b8856702ea02f42d585a9036a005c00980a5070a0e1c00f8ca707ee01ec304812f181233e467e8aaf03c2102456e412f86960cf40ba807b051e1c1437f86090abe04fc48b85b310e230b4600826f025e24520dac01d0e0a1c0c05e85a9071a16ac0c5817502aa32041ac8c79036a003c61081bf193a1ff403d871f0902098c28241bf82aa124c1378504836b31e43818705003a02f42d58175194e2fc403c89ca817b007405e81b7191502f60ba85710abe0d3c1a5833d002e0034009813f013a06f405e8385070e06d45d8834b067a05d403d828f037e08b43fa41bf86960cf40ba828f037e08b65da826f179d06fe3828703025e2c5453d858f162d04be09787030ada258a0dac34b067a05d403d828f0abe04fc381834f068a2ff46138ceb122e09bc09789610c86258a05ecc8b02ea005c05e807b07120d3c00987050dfe0cf40da81f30c1106d61a7834b001a06f43e28bca817b0d3c1a58175001a06f42b88013013a005c00e833d051e06d41c48c8b017a0ef43f18817193a157c19e813f0e0609bc322896b17d106d61a7834b02ea00340de801719160d2c19e8175051e266c5e7413384d23e8a03dc7030dfe0d2c19e866320e21972013cb3f01b6280a00ec57b0e0a1bfc00e86050c0615c42af907d00f50076013801d0b3e2c6a046d06f00b1009e640801d0ae2159c2af834f068a0cf401385830b0a0fdc0ea8c950f5a06d402a841707de1d740c181f480fb3fc40af402780fa1aec00e807d02ce15c42b3903f02ca161c64d802719e632dc1f0808d0266163411641338e061c045ba85d1156d009e64d801d00fa059c2c38027031604cc65a81bf06b215f438187010dfe09543348cf90cba120417285790f960dec66383ed1f923392172c8cf0c66239a12ac59b11ca09520dfc3910f6e331a099cc9b003a01f40b385710ace40fc3078401011b1c14381870116e22dbc3198afe80fb06fc00e402989d64042013c5bb1f4e33ca00ecc91005200742e98c950c1e0b947d3813306b2009c62681530eca33a2013c5830efd007664a80270052324430782e51f4e1c1438187010ae2159c00e8c4b19a6054c2c185b107ee32bc1c688f12115007664a8027003a00a42f28c910c1e1844046841305ca15f438187010dfe1bd42b8855f06b210bc1b58b6515c2)))) (q (q (q (ReplayFast.packedGroup 6 0x190412e858b0cea213442c886f14da082c1028213138e27544ff8bbf0bf2177c36c809a84bb19040428cfb0df205340a889350ade052c0a085730ad20d343118ced13fe183c109858d0b1e173c2e88a6d13de26fc0da89c710ee216436c8a4f0ace026c4fd89d904ba0da423b82b98c52090432d8378816f1ac405b86a9010a05340a589b302f32f4400380091816047c61a40b78ade0d2433f814b029a26cc198814f0ca619444ee80c511e902162b0814b029a0cec0a78685010a1bbc0bc86530ca2031415c83870662125406d89fd13ba02dc60e44958296053c0628a2b14ba02d460e43878296053c062856906861a143648a3b167e2ce458480b718561acc61742b98d0a158419d86ef0c821bc42b483430d92052c0a0814f09c213b427382b9065a0e1437c861501ba0e1c3388a39097a1ffc3fb84948c2b052c0a689a713b6278c0588293097a12543fc875301990ae60a5814d0c2905e6042856906861a14364814b029a05e415c861581ce038434689b885731a142b0833b0dde19043788151029a168c15c8615070e037449684350852279c2fb89e08c2b0cb426482a10ad20d0c34286c9070a1be427384e102a205040a68573069a07e4403858b10ae188c33986b50f6a14dc06e892d0426279a29bc151029624f41098a3c857315a41a186850d920e14196856106761bc42ef86ef0c8214dc15c45a38296053451f80dd13d10e160a5814d070914de0a8814d070e0374185892d139e10d42fc89e6870f05440a5893d086a10a451e85f714690cb60a5814d029e25fc06e898685730cac194832d09ce13840a58141029a15cc1a684c903f2201c2c58857106e188c33986b30c2a28f406e89e682f31a142b0833b010a1bc42ef86ef0c8215a41a186c902a2052c0a08573069a053c0bc86230b460ae451d8967167e264c59e8b3b0df20b9c15084c9042610d41c382bb0ea629b40928121057b1c9c08280ca857305440a5814105720af419880db14c2298c4a2853714bd168e0a88141029a053c4f28a03140224d44c189ff05720af429bc6f905421324109843514da0e1e42c88390ce61acc30a41798d0a158419d80850dde1904378856906861b240a5814d0b1605e415f82b9057a0e1c29b8a0101b6298229bc3310c8205440a0814d0df60a842648675109a215442c879d15f229b42d181f90d0e036c29d8537024624d44fb89fd04e60814300865b13991a1e2ef81510296251446d820514be17e450f45a38bbe05440a585a301b6251446d842914be17dc52a45a38bbe05440a6893511b610a44ff85f713ed0e1e2b483430d0a1b240a5814d06d6280c35b8c8c86d7036c28b8a628663052c0a6814f1316036c4c141f98df60a8426487f30ce905e62ef8151029605040a6814f1476259c59f89e513262cf437c85170542132433a885510ae2be446d8b3b0bee2cd429d8429100d02162b483430d0a1b240a8814b028205342b9834d029e026c37b83870d1228ec4b38b3f13ca264c29e851703f205e41058213041e08143ad8b3b150a0dac5df86230b4616942fd8b3d165e2cd4264843300be20041988b2b020a02120bcc14d13ca15a41a186850d922cfc28b82e7029628ec29e830f029e264c0a889670dee05042b9834d155e0ccc536887710b240bc3208ab31676188c2c58179167a16845978433098e1ed20bcc14d13ca15a41a186850d922cfc28b8687029628ec29e814f132605444b388e10dee1c140a0864309922ce44038677086610a43598b2f02f22cd41c18cc4956705045368839029e264c0a889670ade0d2421a88db0f6a162c264868116792abe0a58a3b0a7a053c4c9815112ce1bdc2b78141053a0a8414c8a85167a2bec3478b3b086a29342c585a7084e2cbc41b84c7100d1a3e2b9834d0b46188a0fcc56906861a14364814b029a026c1c3868913ca2cfc1738a3b0a7a0c3c0a889670dee15cc1a685df0c422cec2f28213086a0dac0a7899302a2259c0a58a3b02820d3419d81f503f2016c3478b0903022a1414e876181122cac38d468f81620a4c3b08134870f052c0a6868f0d160e1a344c14b029a1a241c2c38514812aae1a1834d03a928b61428629047a18a414285c30dc22aac32f9033055e133c2c08a2d0d052ab6314824095570b2447982f504752a56151828e952312245894a8f944e1f341be4a878a3e41ba389c713202129fe163823e94f714fc2554a738eaa03aa534c35707222baa533c2ad09ae035a527c4c10c6219ca526c2af0d0529160198004944f055400245cb8b9618fa28dc51b07f1285e3f083d68a9f153c37748698a36072c21f8868877f0d8c1df837c942711cc8234a0d88c24042505c5b7101928261668281048101ee1aa807a940f3edc4ae8ad693eb0d6c80541fb89ba15a42b081fb0892140c280895b029a052c80389f4940b0e6c2c185ac93eb31b40a6800f183a052c07c82b50022004c62a896518ed27ce2b9856907ee272a4efc1c702b9272e0a8814d00a5180e3708602933731dc4ccc00d1775265e2db8bf4932305440a5834d06763f2c03f496b8c4216c24b2c48b04d228824b1c38d031616ba4b0c2510c7d256e63e803517d907ee0fd8151029a014c49c41fb83f6256663e803718712556313858083f707ec49ccbd9122f00c463e41fb829a054448b80508007000400185c103f5) (ReplayFast.packedGroup 6 0x32c40387b10f1a20dc58781e5084e23542c780b119ed022601380dd016e158419d8088809702dc01380dd0ac20cec02580898de6190404485a30196009c19684c9054205440a680dd125a10d410986fd016e14cc0a083430ad20d340fc87b50b1e26f4365838513820b8430989d6811305440a680dd125a10d410986fd0a660cb40a58141068615a40a7856704ba276c06289e301620a4c61584bd0d9630bc5d78384809705440a680dd125a10d437e8533065a050430089e100be032c04485a30ace09744ed89e3016212f4025408989920222065c14d068615a428586cb13d502260a8814d125a10d410986fd0282155c15d8088816f05440a6802701ba24b4196814b06560c3c092812106160c2404d89cf13b614442b389e70b4610d425940278296053405b8a3b01962cec013830f0616026c2888ad0804f053405b89e5029628ec2b9834d01962cec3108513004e0b9c28b85df029e264c0678b3d09920a8408d815112ce02140a08109013614f436e887510ee201c5368429040a2cd42fd8ad0821315cc1a6862102a2259c0a58a3b028214442fb8ad1166a081429d84290f69041e42786768197053c05b8993019e2cf426482a1023605344f2815112ce052c51d8141042610d408480cb020e042c8434109829e264c0a88967029628ec09281210965032e093843504261ed41998109021a1ccc5b98727023e032a093c2130252049c09183330e662dcc15e40cf823602dc0a78993029a27940a88967029628ec042856f069205041a18569019e0a741498a8516121a3c2b38b3b013610d4365867f0ada009c3208b2f0a2e131c116411b816e052c51d814d068615a437c8328819f02dc1b58331019e053c4c9814d13ca05444b3814b147602142b7834902820d0c2b4834d0666416c08d8733041a42443be8b2f06062a143658683004e162c2d0851706a2066459d8159086a17440458ab100720762181c0b706d60cc4067830286d7052c51d814d061e0c2404d856716110cc60a680b713ca052c51d83430ad20b9c194c6cb004d0c0e0a78993029a27940a889670ade0504199820d0ada2cba106cb730e66131c24a40cf82a2259c1078213150a1a3c59d40b7810a05440a58141029a0cc405b80db05b6251406785510aaa12f426384c914ba291c530820d04ba026c181832914da083c1098a1109c2297a194c56f02960a742b68a10860715bc1a488770db6190433f425d8ade0d24328867e841b052c0a682ff060a28ac2b3809a819f052c05b80db02a2251416d8331010a0d240a0814d06860974508820f053a0ca404d836b14be1bf421a820d05fe28ac2b38a610b1e033c843808b01421cd4512877d0922107a067c29d041e052c0a68343069a00e401d8105017a033c0ec874f02b21c8c20f420d853a083c199820d0e660c0a1b5c151029625140a08573069a18842fb851114aa01fc50f84290e720c045d3876086530cc414e81510296036c4a2820f05b605042b9834d0dee0c141068a6d0666041443b87330116154c21a86dd14be177c310425d829602dc06d8151128a0cc40428141029a0d0c2b4825d09ce0ca414982a1145629843478a5f086a159c04d85a50c82195452e85350db621d440386cb06d516962b78b868acf15bc3298b8689cf02dc06d814b010a0534273830105fe0c1450f8a2b0136060428985670bfe16942b0834906761bbc146862d0d5916963708c9e8acf0d3419d81f48a270d0c2b486ca8a2315cc1a685f90c41139e05b80db04ba05440a58945010a05040a683430ae615a41a684e7040a084c50f8a5f0c4213842ef85fb0bf2291c52a809b0f4e10cc29c86c90dba0dac4c244e7816e036c12e81510296251416d83310ade050408d833304221ccc24a8a4709ce15b453044e7816e036c0a5833102a225140a0825d05b6046c10883330e66125452384e114be29b443683430ad21b2c05b82db01b602140a5814d06860d341b58a6306a21afc31985d1144a184c05e44e18ae60d342d28622892b10cc1c3c0cf06070414045425d82961bf437d8a5f0d1e298205bc14d068615a405b86cb14050836107890d019d06d601c808a816f052c0a689b30606054449a83310ae61ac416e80b714020a84264825d0d5206d42c5820d0416081410989c713aa27fc2fc8bbe841b1ac435484c905421be40a68561069205041a1833b14da216433a86770c8218cc37989d90b86083435641b58d620a84264825d0d521be40a68151126a15840a08573069a0cec31189ff042610d4536833310b21ccc5b981b50cea40ac32085df0de506d6436814d069a15cc31189ff010a052c2b4858d13de0e1c35e86c10c62144c4fd837903690e1e0a6834d0ae6188c4ff858d13de21b40a88935086a132415086f91126052c4d980850e0a05042e785c7036a0e1c35f85570c6218cc09381230f361c9c06587431ff50e1e0a685730ad214444fd837986d20fda12ec6f9029a054449a814b136602142b081410ae60d3419d8cfb04ba1bbc04d853d06f2162c31189ff0426183c5d04379829605344d9853d0df2054449a814106f227fc109843514da1ed442c86b90ced0de60a5814d136614f437c8151126a05042b9834d0c42177c36e887310ea21dc8298a6d0cee081435c89d5100e17ec21489f684bb1be40a68151126a02140a581410ae6)) (q (ReplayFast.packedGroup 6 0x109a05ec69f0a861bc205bc56f069215cc1a6904881470a8433a409b8c561602045cff902f90226402863e810f076c03f408582a2052c52a897500ba2b92025c62709461162001c0030e21009e2dc8914804b052c0a680fd187200940a680270096039c0a8814b01c2248404389b5086a084c37e814f12f602141a185730ad21b2c4dc850b05ba022404d86a9060a33ec2e789ab0116130c26389af06f226a2045c14b029e05344bd856f02821ec43da886f05260a8436d89a5136e19045c34089829a009c02580e7029603842b483430d9626e416e850b004a05444908087136a10d410986fd010a05042b980890f6620048488b2b0d82173c4d581b507f102260a6814b029e25ec25e84c9136209744db4025804e012c073814d029603842b0833b0a5a14c427284e30a5e26c404d89ad020e0534013804b01c2039c0a583430ad2009416e86cb13710096025802701ce03840a5814d0a62026c29789ad0c02268418085df029e25ec29689b104ba26dc15081511242021c4da8435042615bc0a085732056162c2c6858f135226741c18024810f009c02580e101ce052c0a68573069a188404385310a5e026c2fb89ac810f009c02580e701c20224043814b029a15cc1a686210c46144c4dc82dd0a161be42c58151029e02142b783490282201c3ff886b0f021f4435f808b13520e541ae80a3136e1a3c33f802b17a21b8435440a3829605342b785690c6211fc4d7408b829605342b9834d0c46144c4dc858b02a224841a48343019613844db899d0c66083c20f8491134502260a5814f029a25ec26384c91352032c4db40878096052c01380e701c205342b9834d0c42144c4dc82dd0df2177c0a88921029e25ec04281410aa610a421989ad1352028c2fd80cb013626844db8305040a0a845d0404b804e02140a8814b028205341a185730ad20d34196804b134e24f405b808b0b460a840438553086a10a451e8a350c42028c2fd86cb0bbe026c50c8385061a08141738ba0810f009c196808b0b46132415080b70296053402589a70a1a054449e8085028215cc1a68087013614c4403855710ea022431085df0dba0cac0674089804e0cb404585a3099205040a5814d0096269c28680b7010e026c2988807106e21ac43a80df02a224f445080850e0a0d0c2b48a3d0e2e037405e85df01121b7436b86c9064e19a435f838481bb178446d40bd82960544025893d004e0cb40a689a70116168c26480b70a1a0504043809b0a6228f44038085068615a405e87a70d9102f60a5814d01360e1435486190c1e33fa043c0b7004e0cb404585a30992052c0a6804b134e14340a080bd0aae1d4c15d880710ae0a840a8893d0ae60d340858a3501ba188c288858b0a26286433b8385040a01843188495010e28dc0848a3081bb052c02580b7004e0cb404585a3099205344d3850d028202f42ab82a102a2037449e410b816e009c196808b0b4613240a5814d0096269c2868141017a155c1508151127a028c06ec537019f1d4c15d8386817b009c04585a30296053402580850ac20d0c2b4834d067614b427284e30a5e28e451a80a3147a033c08585fd021a03743648cfb0dde33b41c285d10cae163c05e8581141e05940ea40dd8dc20372086c14b070628c42c68cd081bb15bc2b083430ad212a431580dc8217158419d81078de615842b9841709463332067c04b0296009c2978a35014614dc2968a39065a022c2d184c90542054449e814d134e15842b9833b0b16033c37986410cea215c1068a310706153206ec6cb0d59033e2c5804b0a6e052c51e8027065a022c2d184c9054205344d3850d02a224f404285df0a26236c1c28837105e0b9c3999091020e0d4431886330b9e174451b8a231466033c05e40a38ae60d342fb8620811702dc0a5804b004e053406e808b014614b42988a3904ba026a05bc14b00960d0c2b486f9016d022e0a5804b029a009c196856f0692130c25e84c7146e28e4518825d0136042434180cb0a6e052c51e80dd02a224f41a6833b0b16169c507829d01161cd4399877d106e065c21381750bbe17940fa8a188213052c0a8893d029a269c2b98569007200f40e78a32819715cc1a680ca81bb052c0a8893d0ae60d3421a8433147a28c4065c5a10c45028e013814b029a012c4d3850d02a224f419681410ae60d3440387b30aae21ac3c0902d05761d4c0518a3d0c461a3c2d08a0f1462083c14e84948147009c0a5814d0096269c2868151127a0cb4042856f06920d0c2b985690c1a084c06586cb0d060e142c583510b9e174451980bd014628dc0678a2305321cdc24a8039039e28c2067c14b02a224f40da83430ae615a41a681d907f616140b183690b59028e0a5814d134e0d0c1a680a30c6e044c511803903b205640b18a0f053a0662065c14b029a269c1a1856911ee02de3658a4080970d0c2b486cb00960214354817881130d0c2b487a6809702dc0a8814d004e03744968533010a15bc1a4814b028215cc1a6804b13ce188428885f70a26273c4f0807f01960e14102805d08522ffc60586f90dc2301433f8c030b4619ac3368252809702dc0a6802701ba0cb4042856f0692052c0a7804b0112033c2d1856704ba276c06280b1186a1b8433f40cf8bbe05440a680dd125a273c02e843504261bf444780e50a660cb438281410992) (ReplayFast.packedGroup 6 0x3c742e08f0e939b122c27484031fe91d662758758938f00c46c949c19faa112a4dfc1551cdd26f62df8e7e9373062c62c473586aa1cd24dbc5bf1e6109b6136848d1505183630685ec936b09ac0bf49b388c239324d8c503004926be01b80331c4126a678f85c11e6d269e2108f48934b26942e085bf1f3926967ca85bd1f251c560ab87149347268c2e085bd1d19268e74985bf1d3501ce039867293431524378409b8b86026a4c9c033023e264c80b486d8066047c4369016868b16dc1a2499d961a2bdc031800493271d1c05d498b806a37ca1a2c60f0689260e3169030867b0cf40be477182ae1dc44c14987806a37fa4c1c26906622ecc0be46b782aa1ada4bfc5c31e4925ee2dd8f2a92ef09a47e3497584963b4a4b3c78f128b2014554441182a60644208493d83221af2118c2b5046124d61aa815510251df61aa877c925b09a454f471584d21c5248ac24b0661037e2db80de91ab235475c490d88da3fea47bc5bf0f35238601b8f2691b72304791482f806e3c8a386c5bb105d10463868fc4881b104420683bc91ab00dc75446578cae0d9a460c5bf1e8522860a982e48207040c05648938b7e15e220dc5bd0835223e3bb817c91030d541f5802d102521d617c86a690e716ec7264635881218d2438c355102521be2758a5090db1d5c0774847908e27b2435c7ef10951fce2dd87f290af00dc27585bb1fb9213e23190108fe70f843f9484d806e10143478a16907f0aa4341483b862a04ea41cc40515da207a06fc60f01bd20de24583570af21f2c3f7866b089e0f2438c46fd8dfa1bec2cb46958d2a08c2417c5b71e491c3e1ab84050e1d1fe62c18f3c8fef117c19540a381462ddc06647f3806e13ac41d87ed88be00a23ebc357057a10143f0907e8f771f8447346d386ae1b4a3dcc45f08da393a3d8c2471c991ea62c28f3c8daf047c36b4799805e3a7a3c6c3fd171d1dbe34481910ede3fc435e404787d6071c02347898dc21aba3c0c2511ecd1a9635286648efb0fac53b4769805e00123b2c1c714e91d863298fd711951d6e11086228ea73b1c2c38f028e9f118c46547398492091c72b473788be1ea239ac02f0e2d1cce77081c71b2d1c9e0998ff90d1101ae397806a8e27397435e46dd837a05aa36cc35714c91b5e24980ba8dab1ddc7d246c98b6e1c6235fc46d04a212422a9c46d04a2154a35ec24702bd1ae672e815e8d6f00cc38c46b586ae3efa358c19102bd1a260c886888d4b1b342f7469595e61e42347c35714891a26134817c8d0f0644590449588be092424a467783223042071c7e914421d1407180ba8a5f0a64297451389160d5c289467187c22d5206fc5ed01be3faa336c2850cc1084e2bd86e110e2084a335c48b0701198e22f84611cad19664608b8c8caf2e743dd45d387220d9485386528b330e447f88fcd100605745c285d30b31194e245837e895715642b184aa8a53014402a852920dd18662a08cc28c2b00dc6f14613832234621a7c34f0c79180e110822700a918060288a9700ad17fe17881d48bfb0e4468c45fb83d206222fcc2e90251110e17982f108860d0417982f1013a01422fbc4cb08fd179e14281888bc337f42dd8e028a771acc34a4319863204a225dc39106aa3ef2259c57d0a75125625984950975173e801844a8b97347c0048dde8b93056c31d45c7960227b22d2c7cd06fd110e02b844300a10bb6176906e8b4737f42df8e048b4315642ad847e8b3b15942b5847e8adb1b8435245678f820d9209cc5450271155e6f48def0806379a2aac2a701a5154e2dc84b28aa3115422c851908fd153e28e86c48a9b03e4283453b8dc2197a29bc3550b761ee45444535850a08f2299c2b5024914c6244832a803f15e43cd87bf003e0d9c1e2885c8a5f1dac0af45278cce18f21e7c3e1079d144e28887f1104d144601b80048a1b09245e6450b8f12078a282c39109cf2edc1b244e186ca429c1bf44c789aa11521e3cdf1078e37242368e0688fb1f841ea4133849204ca23dc47d0ac611ea261c5bb07c201ea25ec249092312cc24884bb86ce1f043de876d1032172c0b044918b9a17240b084910c7d12ce0a983551fe61e6c03d88190eda18fc2ea816089531efc42d443584ba1e6a1e3c1531bfa10d470143c387860f1c38944958b9a17240b08bd5092320643b4443586aa16ec1f08b18884f0f842f3441f89d217044fa43879bf60e160068d0e87071b34332434b869618f21bcc8150f750dae081865886a300d441f433182ae1b52196c5b7140d0cae1ad8aa486530d545a9432782ae1fb2185c03515150c2610d84ba860705243cc422d828608b216ec5bb15b50af60ab8a448577054c4bc42a186aa3f4a14cc1530e2d0a4e01a8aa2821710dc085425d86ae289a129c5c3208106ee1ab8a288147132405141b983760d1c0dc42138b86180a106c3a71425081e3138a08840b16143eb41f98b0a1d920f2c625206507663128662817b0c5c05e41cf89aa29320dac3230a9d04f6191813c826f0d5c09b419989b215b20cbc4cf0b39027e223809e82f30c5c44041658a4e1412094c62f0481049e2c3836e824b18bc11f411b89ba120422c411384b208ea086c2e904c1042e2b2856b087211e41b64109881607844bb410788c627d2070c49306fd037e4ae877281bb18a4143823c819f08540f940cb840e))) (q (q (ReplayFast.packedGroup 6 0x3b8204cc09d02aa221453181531d763b9c51d858b015e00840d380c9093e126404c8589027d026604e8155110a298c0a98ebb1dce28ec6a7809d02aa054c75d888514c628d412c903d0c5e1c1404c8725077a074424b8ee11b2e1eb408783eb1dad03260aa809d110a054c721815705fa0b2c18a83131d3a178c08f8883113a226444b80c9040606543bd82708bc7055404e85919be616260038d4e834f055404e81531d7604460d88d4e813b298c0a9809d022206840d38d4c8abf0a142fc853482232a7c442855f15461c142c2816f0fc605c41a9801d0442179c0c485ad022216aa2afc27d0b1204a2088c4d9170d02765318a9f0016221404e819b022208542f3801504420ce455187af002200642c883b50b0e178c4c181890c6218242af86ef0a860952318c8850e0a0fbc31845e3910a359455281fd0bc516462c88d68822302740cd811102dd18c612a88910996151c25845919ace16443348d608b23242447288b70b2235822eac90111b219144824111910a02740cd834106722a8c3d7858712262acc318821b044e00540c4800b04c60a1400880191ac604442b5855b027e40fc6b38d690f5221fc334891111861754476487f9e26124c73d47a98f520ff447447a99ac221fc6ad447f9c123abc08f8e82822318bc2a8847f022214fc44846319566221404e8341122618c42b5903f156118c65598885013a0d040cd89130b0e2a8c3d7847f156e002c45f87a91212242c3188d668f5322e42e888c3116618c42c787a89173244445c858f1ac122fe45f88fb0ba223fa55bcf391e0a3d14729846d11fa22d42c788fa9567221404e83410336244c2c3862f0ab2158c24b85510222086c558c7c5155d044600a8189050a0442557c00b1ac5244e36386cb09e6148c448490f8962154204ec09d110a28d4092870515460c441a982eb117706140b5409d95462214382825906a609f48228129059602742b1855b1176132c2838890917702742ad85630e0a2a8c442825906a609f409482cb208a141c12a409d8e0a2a8c442825906a609f40948313062a0b2c822862f1176095422a8519013a1574283409d8e0a0ef42a0809c917722143828aa304b20d4c13e8129062a005418980190f5e22ec258855d0a8e02760058011013a23a64328d0e91772a8c442862f0e0a0a1429a865f0252096418b83528f5f18bc2638535039e1ebc361458986260622263c6810b12131a1dac00b00320ed22c6c91311d216342c9890f044a22ea456c66911592a9637986170a920952551c88504ea28d412b8a9f82a62a5e0058d4c952b0ab451a44d189a2135c22a4a8f8cd22402545c903120218cc4684a89862e090243cc6290cbe21e42678a4c950b05c42be823c94ef19a44454a658efe05ca531cd5f02aa14ae0058edc85f714ac17d86ca8e4b161439247fb84c2049c23d461185921842278c7b30ff613c2530c2190c11297e1459057051d2976188828e94b7161c0b740eb89d603aa447c37b111d295610e8ca894a3087c111816a949f0bcc08e4a478012306a522c2f3102129060038bea947f0d6c38b43ad8b060e8c2d641b38a32150c1de41a383d2068c0c44099813206cc1d6802a89db28fc52084eb09da3dc2520cf7509de3db251fceb71d6a13a475948b1823e22744568645116128f631784590bee224245ec4590942127c14748918c5e115a380c8bd0e02224251dc25704ee28d246ec2870cc9227e2ba84a5050e0374446c00914ce0312324c6490c86191c46e48798c520a14332468b9206241434588de85b704a454a8124841f227c458888d112e220c43c83050dee0b6c1074a398c6e18c44694a3781f20b5e18d8240852f0b5c14b4a358c5e08f2444c6290c5a1bb2238c52520dd0a5e14b87aa887b222446c80b1115501d6029843d00ea11c2519cee115123b6a25dc153097528c60ec825303ca0aa42c186828adb170c2b6440188020dc2515c03107c60f52200c3730802115a514c391077d289678381e11dad288e5df85ac944316142c04a1f8d66022250cc0071a5523de1ac88f6907300d441c489386b2224a36cc1550db123561ab87168a230d64288432786b60c9a184c357151d0c0e2228308841f083c181422d8dee08b2417c82f11a921a6434886690bb055442e48c18b76230229ac6270a69185601a8614942f16ec5bf4a1389020e341c54a119db2283e0068d4e941300346a64a07800e356a501c2471c9528060098df292ef055c4bb49ff806637ea3cbc0131c150e860d883a10b5d1a562228bbe81d3002c6ae40e5888a13341d940e3891609a43cb80e301d2039434a479784d2122c0ab9017064e1e5c38a49fd800e37ca4fdc8571e8924b60ab892c93f306c40b849f7801a35724dcc5b50b01183630689b893df2cdc4fc80db14b527ae3e487cd1fc61c74599433d89120cf24dccfbb1f5e0df44dc817a803f0d5400f47978e8e039c05d40e38916038c22745cf83223b0219ec5cf08961fa43f88faf0f2e0cf45e649e98f420b124f3c6670b5d0cf6121822b0679173e24485cf08992796265866093c705c40b9819d03a1278678780311b39276e22089da933b1bdc37c86928e931d2438e899c93bb16bc4edc2250c412766244844a93af0d7c1bb83d093ab00dc2758326826b2c3c09a476986aa1da229dc5b90a75159e12e8566939f) (ReplayFast.packedGroup 6 0x35a4010831704710a0e000844908f6161c08c88850e0a0a0c064823885070004224847b0b0e0464442870504b20d4c0cd816f04e300740c44119800222141318283050a09c474181191d0239ec1538489003239d2138c885050a0004138848d0916006478d427180160464442828504c6359c6b482a71ac1046654f82710342161408c85aa854f080c0008463108d09c644282850506098c101800102a6199c1388ecf1cda1234326884b0fde112c2318ecc84e3221414282750cfa19fc0d0858509b216b408cc171110a09f413a870504b2046210fc1a103120c4c120420382aa390c0058d2a832b12245474119972e0d4a04ec8f9003212ba04cc87d0d01008632485d48003055404e8e43110a298c0aa8153013a3aec0008257024a3b9451a82a914763b9c0108edf0cd202644888ee10d663ba41678a3911fa0a9c44588d30142225429282ec81330004531888502aa054c04e8ebb04ae28d415482a714763b9c0108edf1dca19a444588d305f622540508e4280030654138815502a6027475d888514c618bc4df8001146a04a412182591dca40f472180d301323b5c236811911221b0c46b88870bea162405883ae823302740aa8ee51c863b5c23680211dbe2214531862f0b4204641c684d306ca15443de858910322aa47734119813a05540108edf02a63aec6a781a9000e00ac6f9813f0432003476c8391040502660aa809d110a054c75d8a63146a0964094862f0b0e026412a845520be11cc08c8705077a101c27d82d4813305540a9809d1d76161c4428e431dca090c0108edf14c618bc38284810132100423a8473096a0e341b48d4f08de0e9476c83bd06fe127c3e189451dcd000604e827102aa054c75d888514c618bc382828f09ce000412a8891117a126422d85891dae11d417783bd04b240f408cc30f02aa0e946a7400182aa0274138828f1c86054c75d8a630e0a000422888691dae16242368ee48003055404e827109ce390c4df81531d762214531862f0e0a115428c80010b0e11cc1778259207a12d46a783a503520ef40b784fb0a82151410f81d1003a01fc08c44b582aa02740a98ebb061f03d46a742ef82aa054c04e8ebb0b0e09c453188850e0a032409240f58b0e06a4464802a80032214531862f08aa14640aa809d04e2139c72189bf02a63aec2a885a109a6000412c8233207a353c0d48007005604fc0498a4f01f20462000c09d137e09c4147864114c6221409285f5110a298c0928155013a3b5c317845508b6137413881531d7600042bb8ee50aa212d426a84d305de29fc07a903d1db6294432b83d907c6014c6cb42ef910a298c092802102aa054c04e8ebb061e0d0417582ef02d640746f9430f910a298c092862f08aa116c26e827102aa02740108edf18a6315c0008577207a0b54342869f0d323b6c2c6887b0cae0c3c29e86db07b60f7c4c2458982aa02740108edf14c612042518ed909c30e4427044e7910a298c31780d285df05540a9809d1d76221441882ef058e3ba474e811f1dc21acc45744c787c6195a138ca63110a18bc13884d101a6002406b427182aa027413884a9937e0bf60048d4e84e3055404e858904e10b5e317831505ad04660aa809d1b2e37cc53188851d3a030408c875c84e302740aa8d4f04e202740aa8df300422214531862f001a3b9476c82fd1d3a030408f83af050204a444e8317016a22ac24c86830cbd0ebe0aa809d00423b7c4428a630c5e3b9c26388ac85fb02744428a630c5e05542bb82cb04820a0418d8ee70202124c26e88391db509c60aa809d00423b7c4428a630c5e09c4165824105023b9477384c714ed09c604e81551be6298c4428e9d01821c7a0d3c2cb146d00860aa809d1a9e2214531862f00420904131815502a6027475d823f04b2095c2c2870503621c940068009000e3b644df80d31be6069c015821f06a60a04773849304e2279c4dd427182aa101476d42039146231c03484e6834f02740aa800d1db222140a98ebb14c618bc7728e430b0a0e341d783ab0aa23b5c240809909c1034e26880d28043027401089bf032b00240aa809d1a9d026604e888514c618bc382815508b611b42008ed680430ad40aa8153013a3aec2c2888514c618bc38285770042120412a845509ba116c04c8a3b0b021a8c77481950cc2197414082330d9a032434b8ed710c63b842548eda832b2214531815502a6027475d8099147618bc010848108aa09543828679032a28d43328259062e02f40d9903d0aa2069c30e83ac832b026433c888514c605540a9809d1d7628ec01084810b0a18bc382828104661544064ca65113502664428a630c5e0084240845504aa05540a9809d1d763b9c0bc80c904ae08cc0ca8648804305540a9809d1d762214531862f0132190406482570466008412a845502f217540cac4d50cfd00860aa809d110a054c75d80c90466096412b8641015e16145318705159600840ca8d4f0742080c1a982cb062a3a7445885e2840705540a98ebb0e4a06ac10f821500560ebc00384b11be6151c2a58864832b221418b8aa50a92260c37740c98c8202bc0aa8153013a3aec2c2888514c628d4188828f054a05c204cc15502a6027475d8585110a026411989f91a9d02660aa8153013a3aec2c28a63110a18bc2c08a3504b23b9404c82550d46229c77489030d66)) (q (ReplayFast.packedGroup 6 0x3b9c00084491dca02843348edf073604642c085af071616a40d5810b0be61882050c155013a083c0c98ee70002028408c813d1201028604e81551dca026422d820f03260a7c773802104c6080c0008449110a134c831839b073a035c82f85250a463b7c4458907112a244405088d3155208cc41e88e3108a1a3432586ab1dd10266107809d02aa064c77381531d76080c00081cb071a0a9c76c839b1dbe0264772846304350a9e0aa809d04060004244837f0f922ca45488ee4841f064c187820e832b055404e8edf032a3b9a14fc09d02aa3b9c0a98ebb0b0e161476f81958cfa0a9a0c9c02102aa02744428287137e064c0ca8ed7053e3b64187c00d046d0a7e101800108c205540a9809d1d76174c6a78edf03ff16144fc4195832602744428021050e0a040aa81531d761c142c380c914bd064e04e888500420a1c140815502a63aec12c903d032628440008203013a05540a98ebb1dca118c4df8761071a072c5e1830e8327065404e81550042221414081531d76096481e81ff0002080c7728463050e26fc32084491dae11ec47e8237035222d414f81930e46003442a8ed90ec2174c1c78674846f02740aa8d4e832b0004101809d02aa221477284630486008414389bf0cce18f442087ef0e9e2842010c155013a080c00080210cce065476c8ee508c608dc19188410fde1d3c2544237832a00840aa8153013a3aec44282370562226c138820e846f22141388001040602740aa8ee508c6065476c80211dce19fc565848909aa23e20cac155013a080c000819508c63b920cfc21d03790656010815502a6027475d8001089222140ca83a108f6090411c862904ae2b2c1b44195846e06540108667013a080c0008449110a0e8423d88d711f208f4121832310821d0405580b5033d0e860aa8153013a3aec000844910fa0e640e580d1024d0e6643e81990736293444d4237832a00840aa8153013a3aec0008449110a18a411b836908f613545b0889a86d302740aa8ee7000204f447c41958042199c0aa8153013a3aec00088850902112c3f38805064606542be862915960ac40b8432382aa0274121863d1dc900860aa809d0406000444280210c523b9423183230cc2120422587e71f9a0da45198ed686d302740aa8119073a353a191c09d02aa3b640008203013a05547728463110a008431481531d761984240844b0fd21f9c7dd8fcd06fe0e3408c8ed70e6e3b7c6a78585036216ba18fc65f0d3a0c5c16a402182aa027401082ed9dce083c6a78155013a054c75d82a71dbe16141d042a7840600040aa809d1dae11842248ee508f6086e33488fc841f080c0008155013a3b5c2308ee708923b642448d4f08f6002425788f8804305540a9809d1d7622142c3802104ae06b46a7413d891a067a010c15502a6027475d85871dce080c000821b04863b9423180211db2122454887e90fce3eec402837f15520e3476f81110b5d00860008203013a055410d8ee508c6090c773802109020464225839b0fce251476f40218002080c04e8155110a086c77284631dce1c14010813d07320e5c1cd8edf041e19a4316823711fa3ba41f888e3036624443468906827b00340aa8153013a3aec0e58a67002e004c4df813d054d086e0aa8153013a3aec2c38ee700021124442889b02e6087410d81950c5a087c0e58127023214840108479036a005c26b82a7137d087e1ce839b037904660aa8153013a3aec000844903960464093421b82aa027477388851db208f40b2c001091205540a9809d1d76161c0b98203089222143168ee515221fa47dd837f071a072c093852102ca11e42658a8a841f02740aa8ee70406000476f8ee508c606541218aa910821fbc2258a91091a3b640cfc017137d065611e8884813b054c04e8a968233132c068c52108f1027610782030002221408c8283043e065404e84630016359a04ec00b002a067c44281190506034444388fd11ae0004224809d0e0a221412c811905060d4c0cd88b511fa235c314865f0022179c09e801d043622a410288fb0162163c73d419f91fa0464442819f0c522a2432f419f8232235c0008449013b35a4323809c832b221408c8283043e00042248705150a06840cf82ed0afa18a411c8015003205cc06884af032a1dfa177c4631acd0bb6442811904790a0e0ce82571509087e08c8885043e2a1410f8119110a068433e82718c5208f210fc119110a1c1412c821f0342066c33e887906a618a4544421f82321c1410f867d0cfe1614102856b09b2062400e85ad03da329210fc88504b2083c08c820300021c1431485e7001609041898353003a086c10c81e9040a05bc34188790ac615ac2ad86cb0de20b3c81f82ed0a521f146b38da508c61bfc380420f8232000422488850e0a11ec141820f09aa19fc34186290342081410f827111350a0e0ce82571135083e08c88850506083c26984cb09ae07e400c9023001600540cac0011ad2008419182a71d0239d40ca8e7a854f0004246843c841f0a0c15383350002112423d858708f215642b2852120be14943fd8019001604640008449110a299c1dc81a10b56062410f801500220edc1898321063e18a408084ad041e008423f42a78002112423d889b0342067c15385630aca14846248126854f0004224847b1136067c08c888508f2132c81188850232) (ReplayFast.packedGroup 6 0x52c0a6892700d22482281c14b029a00fc02f803d133d033e217803d019d10be0a8814d129e010449843bb8c520eea20bc2530a99008638180208777189c31285a685431f7415042d183420622145c4190c0d06fe4248234816b02d465f8631199102d6202840b19b102160598194804302d40078c55010a31dc0428c7d027a17d40a5814d06860d3414584dd004203e460e83bb025e327c2e08a270fc20f541ec89cb03ad008614580210ac215a404e85030b8606fa145c021029605341a1833b004a03ec168809d0c5a0a2a0dfc62b037d0eee15a84dd0c8e32144b28c6c827b052c0a681fb01f62562067c14b029a274c02e89ac818b0df400287cc816b02142b0857308320cec067834902a2052c0a68343069a053c63e903d18ee2fb420280b51286247c09e8053191a0f642dd8431052641fc1c6848101661f6c60e8faf018a098c0be818b00562eea05bc36f071a0c2205ac14b06860d340a7880903ae10140a8814d029e014c64683d90b7610c4149907f071a1f6c5dd8faf005600240c58c1d016a05f2010c5610ae6021420b8991069a05440a6834303ae014c1ec834d067607d42b08573082e31f4010809980122eea042caab016e0d0c1a681d70132027404289f30b0e260c64940b7813202741dd862b016e0a2e2e181be816f0214649409d8ac20d0c2b4833b016d026604e8c55002e0cec04c834905160a3c84081c102a205341a1834d03ae014c1ec8c7d193e325c6468359004d0a2e02d895b0ade15840a8814b029a0d0c2b9834d0c52075c029842f037e0f6426e85b51fde31f204cc08519260a2c2d385c3037e026409e45a78ac20d0c2b4833b05a6140401243bb8ac20d0c2b4833b0bf10a2e0a5814d06860cec09786d0816f0b542838024810b021404ec01317d902161a6833b0bbe07d42b0857300b61074319809d016e0a2c1dd8025010a0b3c32443bb8ac2052c0a685690c8e03e4281428b8c522aac2b7857309460e2c12a800d0c9a06fc1dd869b0732197205bc633013a18a42b085730bbe016c20e8aab029605342b4833b0de20a2c251838b0cca197412a800d0a0e06fc07c857b046605c42d380b685170cec2b085df0ae6016c20e834d03ea15a4280808518fa32142748c9e813b15342b085730bbe016c20e86330c4a005c1a4833b0516195c251809c837f2aac1a1834d037d02765558343069a02740dfc58103ae161c4f9409d8ac2052c0a683430ad20d340eb809d037e140a32bc6250ade0d241c586610d0619361a1834d073627cc0eb46338ae6177c00b8bbf0c6515362b0814b029a0d0c2b4833b05a61534012464998fa32142758c388c8f15842b48503059e1402319c33b0ac2177c37986330ae6016c20e834d03ea0d240a5814f051e191c4c78a1d11ea2b22319c34906860d3419d86328c8f0d2419d828f02a2052c204876319be23bc567463383c240f2042c15102961cec0424631880610245fb45f985a226c22fac35706b232fa23fc35508da11fa000c001111d0dee000837a8be7000451f45e380022922298c0010a61176e00087f6803f000400f45d580021d222e9c0010ed1163e0008734886b000421a42e580020b9220fc001083d1636000886e8b13000447b457980021ca22bbc001132515b600086c88a7b00043be453780022202291c0011125144e000884c8a23000441b44e780021b4a25ac0011f8512be000870e895b000435a44a980021a3a23fc001102511be00088d488930004288443d8002144a20dc0010a6d0fc60008a68820f000408340278002009a1e1c00107850f9600087188617000418543b7800227d21d7c00114150cb6000832c874300042ed439d800225e21c7c00107c90cae000832a86d3000420d432980021c42191c001132d0c3e000875085bb000416e42a180020a82176c0010e110b9e000870a8587000438342a780023f4a14fc001202d08de000879a846b00047f9421f8002203210dc0011f6d083e0008578840700044074005800200120cac00110a1064e0008a4282cb102c1c04157800221b20aac6250ad9054e0008328827b0d0c1a681d682330d744f9410b80021c5a06bc00110e102864ab8069127d026604c8561029605341a1856906760274050862b05a61532050c561029605342b485030a021a8407c409d8ade15840a583430ae60cec012842f05a102662b7856102960d0c2b98569067618b43178501004a10bc16a402198ee0d240a58343069a0cec0a78c93207a2fb460e85bf08120784149898f01662872001c0010b82000a000c15502a6221404e8ebb0042000412b82a504ee0aa444d82ec800300840aa8153013a3aec44280990afa18a411a8001032a27e411b4001813a055444280990c523b9c01082350afa054c75d889b02e60874000821f0332059476c40018042221411a815502a6027475d86291dce000422481cb024e148423c887d02ca284204cc02104c605540a9809d1d7600040c98ee7053e083c04c845b01423b64244844b15421fa47dd884506fe1934327838d098a109429c812707b2148408c809d02aa3b94366800108961f9c402873d0fd620540108c5318ae080c44281571dc2035c1218233171202b431f88df0d160b9c28b82c281af05540a9809d1d7615dc0b988d1038218cc2ee40a1841e0e840aa8153013a3aec1078193053e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36847978f3309b63c7a1a9c66313de12241a942f99e2a3c3c7888ea11e321fcc77e421586420a0c10a808505f2048c53c801d111208ec14281810c2e1bb43f1857b0d5907d6164808503ea0a0e13a82828ce3095c00e46598af6196232dc56b2099195601a846e80d701ac17346518c4e128c2a844d989b219fa058c39b0b06128c313838b08a202c422c4311862205cc0b882a50241186626a89e48bbf13540ec441789d6404401b835b082d155612589671799135e06984d70aaa2a5229dc359082d07ce2dc823510c214ea0e5c45b039506f610b81f3066e06f22b9cd490722352a18ac0fb062a03fa1a7c34f06cd15be2408c1706c915a62e08f5289cf16ec1f084e688630f842184561880619c22a5c4031fb6148a2a0c40305b914e60488052871f10141c745198c7a1456402821e8a033f343ef8a1681830b7c060889e89b70d641f3802688d71b842e18604817f02fc546441d8a821072234c037005e367a232c26b0e2510be22f844b14260d92214c539084a201a211c22714c10a3611f828c862b0c5409f42b389b60acc33f44218ca22b2a209cf131e2a183c78b440d8c4e127c22c440783c2382a200c2e9062602121fdc4e906510fbe239809887bb15ec56643d386ae169c5d143bd848e09ac69d4355832234a21a9c48b1d050d361ac83e486931ee4780834388c6392219dc6631e110b8e17182470f010b8e72f82491cd104ae79183e31e0902c62a0851908e604ac04c80b116150afe08282be85bf227c252806101ee0952169c5450a96095214ecfa5203e02ea12dc5bd0e6107ee31285c30f1107466a88d831b0a361c5168d6e83670e8c1b7415188aa186422c41198b060dbc1f98118829f13a41d0414d884225ec4d3414b87220d82010c02108a905060bd8793070100860108400827b00840d940c980420322096c02113c504ae010840c824700840e8412180421dfa00ec02100390466010846a816b008420940b38042101a058c02107dd029601083dc813300841de408580420d4a038c035000901861438aac80bf0d5402ec36700833f3410f403f8b7e00f62758328807716fc1d04021829a054434b8569004215cc1fc4025880a41fa010c03f17da2f644cc803f0d1e02642b7856102a205040a68573069a0cec0108419014a00f402e812d025602d402f81f30bbe00ec0588061096219040128041129a24944a584230a2a195432d895300e21bec26489850dbd01063208061014a1a3c01d80b102a205040a68041125e257c17181810caa196c4a3897112e60a7410486fb20d50106320834902a205040a68343008224ac0c086550cb60a14491893700e2096c14e82090df61b7c494887705be29b2030c68f014a00ec0598151029a018201dc151029e00ec0908118807f05440a5803f07fa01fc0ed8bd9004205440a780a502461a3c4cd8357027a042c3bb801101623e9462a403f804205440a78bd9014a048c4cd868f027a021201ec14d03f610bc01f803d13890a862518bfa84631c3446d420b8b4e19aa04ec40911820f4a012c0250b0e0272012c02507f631c20e4c39102a506662db820e825f16e410741238076046401e81218082246a08cc151029a053c01d897d007e2462012c02518e101162458194804b066448b802507c60fac66a4025808a009434780210076029405980b118720d540a5814d025e401c642823118d9029605282d2807705340a7898102a2053c4c6803b123902960a8814b029a02944d5803b128102960a8814b029a010401f8920808b0664010868f06aa00bc161872b0ba61f840a58141029a053c5d58c7d181a32341f181050a7a16ec4e189ab008a2604232846907a6082c0e48123024210a40524025804a31c408c8bd8833305440a6850117b100960128039033231f463883e312721a8426e8c7d18e20f8c64f85c1007224e415083d48d470d5400246a19122116c06b419998fa24e464f8c8509d2066223ec48d019d0b4e0a8814b029a28544cf803d127507ee0a8814d12da2ad401d89f0833306646388c9f03f62f6215fc11f14e60a9a012c34306760b4c0a5814d01f200920fdcc7d07c6170423e402586860cec1698c6d004a07ec26e868f06920d0c1a6833b18e2327c61c8355057e055c38a8bed002240f2184c39106111a7e3b682368d33120436141cb871a072a34bc02100a11a3e04c8c1c8d1b1894330468b9f5e080a340c0310b7620d2043c3fd010d195e2dd89a48c9b3fc4608464988b61b0a323c4090c6716fc3ac463182d616140de43fb8ae615a408c83fa8bf31f2442489ec8b4b042c3bb40cf86b61692030c93312a201044b7405d82a2052c0a680cf0e9a0174553803b13a1017602e8061149517c608586d48b4f3eec10145a5882e113a076c0ed0eaa0a9a28dc10b153914060108058864f0d5c1dd4231864e042c26e879504620092228c39b208d105e00287f0877700142d2419986aa0d64656409d804205bc20b8253029615842b4814d013a03ec28080f90ae600840a880510a3607ec26e83bb0b0216d42b781730466066422883730b4e31f4251813706920d0c1a6833b0be22f4c5f28bdd0beb0f8423f45f187ce11f6002847c8b4f33546098cf517c232cc2a6c3e308fd140e2f885a883331544330819906dd033e0a8814b019e140c2a68041127601a44a4454d82a2) (ReplayFast.packedGroup 6 0xd5c1ac8f0e88cb064423245c78b8e2a6a1e9c32b15860f4a3a0c3a506dd1cee31580990166128422c434d8b760d3205dc7e101751cde368840b1fb51cd60068d588e63004c6fc42e984820ba411e470788da017a360c19b033a02122eec3e10bb9145e1f98054828b051428b882281a30dc4068836e8ca7194c56188ca8ceb15ec31682cd0252049418e8bde8cdf122440f464b844218120abc57d0aee046c0ab4649806615222fcc4d50d8517c613784930bf22ae2281cfe102bd0f6e38e815f02fa090c1318a3486c30d942408648865f262443589ec86070d6438340c5806a101406242f58af6140a155c62d04821ab435485c311990a9648982f50c210a764488125148a03fa11cc23907b6233c3d9905321220a7433a832f05361b0431f429d8c7a18e417086c084731be437d8638834b00d42be830b1832035a078c5bb07c2083c3df836081771f0450b4069854a0aac51a4065834a15ec33d85ab0afe08e418181f880a701fc007883b01e2014a031c35700c60a7405d866f0e8e019c14f406386ae018c3e6838100d201942f840638e3a09740318fa48427160c109856b146106fe33481bf0c9506ee20581ba8b13100c0dd42f9823e0be2038c0710b111c361fa836c896700bc386435b86b60f9214cc19105310d2e23181e509661204333834b16251ca62dd875885330a6435e472389d6041a34fc69f0d7917b63ea85ec8e4316ec1f3803c8e3f118c195429985321daa38cc5bb0e2f00dc1a647158b760d6435b452386b2042c291471189d6213a352c2630d49022e135819101162b12387c3590b7608da386c1c709691c2e08b83f68e130d6401b810a8e0f00d408547058b5e276c2d4470393ba16a2380ca251bf11bfe0068d5e8c6b00d40f086348de718742d5413d89a604f2378c5470e41147e28f87848ddb08fc188827082970e440a58c1906fd03161ab80c4807f00dc01f45a786ae169a1a9c35706a51986313866083eb00d40fa4181854a060226bc62f09ad1b7e231855487f717041fd44298dee10a236dc28510f1038e1ab80e28dab0d644ea40eb806e03aa369c62911b90f3e2dd83ce8da30d5c0cc46c985061eba064c587019102e605c8c828d7301ac63a43c386b20f0a21ac35708691ad604281230356296a21dc43b0c151aae37087b68d2f118429840a384d209ac05140238d2e3d740118ed08d433a842448ea48d3b27a43d54697940625d4720468f806a3bba341c0b316b115ce2b98d4686271ab42a186a6803b0c4c00e457986b615e22d3c40b0b7a169c1c0466d89460e2a335cb2308ed113e22784fb0131197e1438061094a02f42b1c62f0cc914fe29f84b10ac6141a156c62708b101360878b1107561c940ff81b1009a00ac1568bc2807b00dc01e4659810a048c0d4816a8c2f161c3b845a38736160c2d484d508a115be249826f0211155e2058fc503c21dcc4ae85ec8a930d5c1f2450f81c21f2c23b43559a660d5469340838a1e12fc40087e5010514560c88d6082db2fe40b6433b86920cec79941b78dee0c140db82968a0b3414276c0310699136e1c88778893b064435c448d86b6087a196c1e10659082e1ad820a88ef0d5c1074457848628d21eec6610cbe0c5c4d04225868e2b2c2bd83dd044a16ba227c45908ae10c624e840188ea02621e4c515155103b601780ec87770a1484043538332102c5a043218afa0bde1c8856f1571052631386610d86073c11e4143977201ac0068c7480d72ee40358c7b006a2902035c06b05ee31ea035c3570292050c190806b17d50c860038bb885ef2ee42028a40828f13ec20640b9828e0eec60d835302860c8463a80b90e8e1f2433582f70e8a1fa422783c918f50eee0048bb881d705140a180ea871f062c44d435397720c8463a848b148d0c860068bb885f312344e08b0c829f1704202814e85ef0d6c0a3814309160b9c3a280b8857f1f8c0eb42939aba09ee2dd8d628473067413d8188842b16ec21841f587c20e3a0f7ca3b0245079e0428183824606ac0b74181851e066c042412d830204b4190828303d202141758401030605aa0c0c2150642222414181810de22684376855b0cda081434141818302074600c81b58016356a0c0c12d064207d410a869d0462085c52d88891442079c167821905921a1405e81db0d9a05d40c08aa504aa115c320848108b6002c29481b503a2102c2f787c70701074611881d11ede36dc7bc83e70525074611481ef006607441ab8391077506d668984e11a3106061ba8357030206d40f78ded1bd637bc2ab832c83df08c4755840b0bde20a43e588eb1d4d06d611881b503de3cc411c8f9b1f2e3e4c22f84050a0908e679287f31e9507be20585ef10521f2c4758f391e5a3cf43f98f20836b168c6fe81b51c6238943f98e34836b100c2f788290fbe1d646ff418186ae296c0c08e1f1c3a386470d84030659060652d83571e0e3c0c0c08f04825b0c84141812d1112085411f8259010a085c12082850dda19640b741819dfe102419641378b6a083a096c321050607a4042883106420a0c0f4808504b208fc190828303d2021412c857d0c5206d437785590ab615242a1812d030208e2096c28303d202143fa801500320964096812503de05b444d81c105ee11dc07e813705f2136c6a283531b3639242768df91ce600b415f44db9e6e)) (q (ReplayFast.packedGroup 6 0x160c27284b30c8e14f438a8dba8a7b14f439082531eb63e2c2868f88896736e47bf8f5909663e0a29ecf810e423e1a272cf0f1306191c7c387211b7913262648416897f22040be435b9ada35f42868d7e85c3104479041b79dda3c642868f1a808f223c02381b71b663db47b982c30e563f0473041b7911e06dc6d88db50b760d6a0dbceff0e423c120a9c19110a104ae13589b5186211345e6864f031a06da023c12b1b4204ac29e888f000a1f840238a2b028b16ec7974047911e0f8c06b8153097e00143f082c30e56042c410868509ca3cbc2dd8681038e17740239029084a12d41708637028914f644782c30e5636fc7318105008e3e32095c88f025600143f0829f16521fb44fd412b911e04ac14f8b2913664042095c4eb1b3e13ac44782c31f9a26cc1b3853d02551f46245806384d2018a3afc3950fa21d7a45acd0f116700246ea48b18b064102457c00d1a0918160bc8604915b001c6a648ab9bfe1b6479848a9801e39ca453c0071ab1220e135851a818f001c6af40a9801e3a0a040c105005e0a7c39f82a70e5a220c230818b06ca3fec054838d02b6010e0638043010200aa44cc7cb0fde2262451c2991ca9227e205832c913b06444ef489993b22b0c5d1400183220004440c8810a5d225e13786d6912b3bc479a850d1e65224e0c8878c9103090c440487f90fe3582447c02f0066362a445c53d1e71221e4438eed1e260a647254889821e356a443c9ff1e2622160c888838be614bc3bb824302fa220613185b290ff00cc208487b8066169243cc26310ef1f940be44b3849212ca060c0c11e3521c60e083d906451fee2df87fa90df206c608469d85b21a7232ac5bf0ca921b612182630939171e2e38c190aa921ae2df8869891220fa32ac4031089066632a819890cb124c18548638cfe2e1c157823c86a31f2c3ef835090c312241854855968e11da428c2490a5d213600287cd05863f341c883bf0ce1201e40385e6909300d420283a0908f13741564845832a2de41d0483f90262c1a3a6c0350e9920f62dd883b806a19c241bca81040520d632a84769047094425a478d9f5e3eec37085c302fa05ec13181db03ca1e34305480d9016080a2a1c4a3101a150a40dc76d046d204e7dd82028a87128c313804b08aa11cc2a18cc2901f098c03c45438a861332406c6290ef21b0a404c3f306dd201e0c5852e8ff7100c10547f78cf203421eec62907ba09020a7c035029d1fd61238fa28f7709743dd47eb9f9a087a3f4c00501751f9e030828707b91f96085877687931834101435786ae0f220abc35702ad0a661ab82988a5f0d5c29741bf86ae06fa196c35706591a7e1ab869e89670d5c259468b86ae1a2a038c35700e103c61ab80f081db0d5c076461786ae185a0ccc357033107ce1ab81f284b70d5c12d451b86ae146a097c357025d00061ab800086f70d5c1bd47db86ae25da3eac357125917561ab85d48ee30d5c3b8441186ae10422bbc3570aed1ade1ab86b68adb0d5c2b647c786ae245225ac35709690af61ab82bc804f0d5c01343af86ae0eba2cfc3570b3d0aee1ab82ba873b0d5c1ce436986ae0da23e2c3571f650c8e1ab83228f870d5c51342e786ae0b9a161c35705850a9e1ab82a6853f0d5c14f423786ae08da11ac3570469087e1ab821e84370d5c10d420f86ae083a101c357040500161ab80048f7b0d5c4ca47b986ae206a3c4c3571fc901061ab85bb08be010442d4331894a0cc21f2cea91d4616ec1ab878907c91ece15582548c1b1f5430644c988b61142051c4c901450fee1fd8ae7083d1eb63d68b108f5f062c4f347558d6625822d1c45b004101de50280770b462d82067c489019d02d63aa80b486c70d5c2e0820f0fbe08d4594848d1f9a13a41f083cf06c60ddc7da47ad88b6107a3d4c461003d1e6e1f0802482170d5c085466b871a19aa299c2430a651e4e22f801e8deb116c26e8890803f007c1e180d7079a1bd23c4cd45000e18523c2c5bb1d511e0613780788eff064403c449188be12421e9c48907a5072e2c389eb0b0e0cf40e58ba28283102c0f081408ab7199c3bf407986ae01e202ec35707d60172032c6270b0e16040d0806511361f8c12f40bd84aa1b0c09485630a8602f43708cc286630954361865f050e227c0f2855a81cb06842d580e503f10b461ab8330803b0b4400e82048eff3eec7d7837f12c605f228cc3570a311df6174831f025116961ab85a502fd1dee2d08cc2826f0d5c09b4311946a0c44092474d88120b721d4c3a90e991d063a084008d37409434d84cc8ef31b840ec84d509991dce23185308ed3150c332476384de018a3a5c3570e951b16478810080e71bec124824500e519c61ab83e48ab70b4c661454f8d8a153c23a8890899b197441f866486330c64338447989f6040209ec6270cba04f4156444f8382296a218cedd03c237fa1c5c4d3099a1b0a1acc5590ab611e21abc35906ad054623a84310d06113c0a8838a86b300341ac8d5c8207040c07f47619d223a243348e8e87df14841f744cf84aa1b0c27d83ee88a7026426784d508a5132e03f800f05ae04ea21fcbf905e30bc40eb43b1887e0ec2200c4cb0801087610e8a2e8e1b02643ae870d0b060ee2386c4750e1902361a0821d01191d7623a8a928eab0e5c1b84751855e2b2a3a6c3a501311d26402863886af) (ReplayFast.packedGroup 6 0x5c691427b816a01ac000827b00660b740238d6084f700cc05a806b10fe09ec6ab803305ce3ebc05a806b000203640238d77002e350c17c8d850a2a308a17cc54306bd09ee6b980471b0502d605a806b00020544202803304f621120a8c06b1ab902d603580011aba0be41ad80b18c56160c058839b016a11cc03b815108822d721afc62b094619442ef84548097128c025865108aa15ac20e8c8686b700040358d59006618ac3f48d6285f301ac6ad422d8b861b8421d846a82ef0034725406b85f201ac116800081b700cc085876b05ce1cbc14f8fe30e7e091c35e80ad0a3608bc06d817700dd0d4679f82991cb108b6019829f1fc60d4420288450b76002411681331e890d460048033053e3f8c1a88133001a3c621a8c033045a19c217cc06b001200cc14f8fe3013b39dc0998f2680d70274000806b05bb00cc7778405108a08e62dd8ef2845b16ec73e41a581661032035c09d00660004035822d05f20692116c5830136002416e822c80d7000404e803300d608e417cc405108a011c170c5bb1e7108e603581a58066011c790406b813a00cc000800900d63bfc2028f050b762112035c58b006618ac34280bb00d60b7404d86a30fd20c2c06281a5108639f47a284850926123c1ef835f04710b7620280330462211205dc0bb1c9908b673b86d91e4902ee79186bf1e4d0276006809d00663bb40238f12813b000405d85830136043c1ec800d00663c3c00287e1013a3c5a05dc001045600343158033000a3c5405d8efc845700347874213890206da0fdc2f91e6106de1298a310cb6084a041c6e10c4a170c0fd80818d4e14743654001810237fc11580830002020478f89af0616120414f8fe30c821a1477881b703ca098c5628f32836f031418584b905ce1cbc12e882b080a26dc79885130fae07840db422b810600040408f1f135e011c796830b090226bc1738faf04ba20ac1ba822b0b861b840f2826304ee0a047d281db08d6182c30d861d083202142ac8611171223ca115c30b090210144db88ab1e6239e40f085ef0d9a1b4a0a9c351041d020e0418081135e054a0dbc06f0bde10ac26f822c82a70a7c7f18894826b3c0416e8f2e810702044d78083008e3cb2041c00101023c7c4d780828257170c563408384ba1f84415862d0616101479a80830b862b1c7978f0101d716ec3cd4083936e3cc40f0838910f5020600080811bfa00dc173808301d610d42df85bb1c62224c71340ef9c52384c0a98e3481d700dc14f875701d617cc3bb876b04ba1fc427580cf1c5a301c0c88885104a3fac297815d1c2a09941338201048a08ac21e88270f5603bc2438134810737f401b825d0fe2020c09586250b6a16ec5638e1d0fda38ca095c0370869020e6fe803709d6033c7044081800200cc254829f05ce1f343f0875701020d6c095830b080a19bc06284eb0c8e03ac0db84870e520e341e883d90786116c1af8f4701061e340c8836d1eed020e215803310a233c4041412b825600cc17382e11e4a1cac3c6412b8d0a02e4794812b1ddd0d6e000803309521f843e6835b080a19bc06284eb036e1ca41e885b507860d7c7a38625158e3c121adc081095a1a1405c8eef1e461b444bf812b1e5218945638f27092a3bfa095c4ad10961e543bb80330912033c271812a836f13ac28940818066011c25487cd010213947908f3b061619bc240848b1e7e06dc73d42fb812614a2040c081007212a43f0803301720bec1858405018a13ac24387290eb20f4464783c30856020a17dc62d095a3c8c79386d112fe2b1c77f86bf1c990be60f0860c85c73574143c0091ced020625487c10fc21f34040830b080a19bc323848109161ca47a38f43036e39f2040c62d00663c8c6cf81c71aba12d412185b304c621ec4bf8ac71dfe020472641b7850e0792023c10b008d000600089af1e3e01d61a68f2e808f1ddc1714001800237f42f087168003000403a81b70066011c17c80330be61ddc171800d1ac10be61a680331e723bcc33882992075011e0198f231e42011c7778671053221ca0dbc033110d01d60db8075099200cc00287e105f2215c39a42f980660a7c5948f050fda3d1203ac075002e114422d800d0b0600cc29e8e7712fe0be48208f2882ab005c73b407580660a7c59482c31f9a3bfc7918f2708be10bc2b680d72022003400b8f2507b2137403a8e7705f60be40aa8f28836f00cc00287e106b63c3c3238583006617cc3ca8f171306094c0db435b9e1e00cc00287e11e2a215c77e42e3832212fa023c033110a3c82000c001111e1bfc7c2834d1ef500060008d8b1c061c846fe4001808e223c2f9877709660d6c00082e310421c546e18daf02a63712410cdc11b5a1a2400b8d9085c717cc3ca87770ed62084390888103220b8c29748819ec63e6409980171d29214639080050fc2191c2f9876b1eca3e5c0c886bd1ccd208641081c713be12d40c88f9104923d7a410cf611f1e005c3448e8a80030d6c45785f30ed6208439080011e71208679189df0e570644790435b8be61e54006872b0a7a00342c184c91af6094c1ad453d800a1f8429e472b801a160c00287e1130614f46d38f430e423c9229ec6471ab912ce02384b3111e17cc3b58d9d0a7a1c8478a463797be08fa29ecf7f113a3df2272c0050fc2191c17044b3911e00143f085f30f2a))) (q (q (ReplayFast.packedGroup 6 0x1b40628063026a08a46ff8e071c022fec3938dd5094a079209acdfd0bc206e2031c0c500da018c022800107ca04d42c18dfd03be04dc2c18dff17f6026c240883f1c09077e2f0826b0d0a1e2411b807905a21c740c682451f4a0c04162814317de0a5a09ac0010b0637f409a81370373144445a41b78012343a09bc5b52082382209ac5830d0a0274098848904d6080c2ad883682630f341e5900c818b01b41c3409d84d6042c44187770f2a09146188fa5089a06343388301058a16fc0f1878b0f4901b609b8063008a00041f2809d00da031401a837504f60c2c2408bfb1e6a06dc79684111e6103167908e4d0ede0b8a036c09d026e0dd4031835d008a00043e88131026a00d420280c506060c2c17384b90eee1204243872f06a206dc03681e111463cea036cfeb00d904d60008045026e02740988f290fa23c8409a8f2703221e34124876702bd04d61ba81fd02ea3c847928e7703ee06440f0840b14e200240dc413184f60b7204ec00107ca011403181370262160c09a809d006a101418582e709022fec79a904104a616d40fd409d8b06011400083e51e5241042da897f1e3e0784205860d17f61e44252809c826b08a4320813506060c2c3ca848117f6225209ac583053226d409a8f1e8263160c2c5835d03be1f441768035080a0314181830b04ba0b9c3bb8483090e1c3c397806d03c23d1c1298f4280db3e94037806d04ce04c4219875e85db160c79490410b6a25fc0f0840b0791077e244889904d61a143bb8795109630c47d28bcd089a193c0c681df048a1bdc1628143052d09ee01a83030eee1e541764137826e022c0228001006a0c0c3ca80050d0a050c1b68249158a12d42978265031a0644644827a86db1c3c7a242ed8d0a09ac4418c31089a3e94122818d0322077c162814319120a5e3d08296826f018c0458045006a000418187770f2a0bb41b6800d0b0635a409b904086db00d41afc00506b71c3c78a42ed8d0a09ac4418c310a1a11347d28245031a077c16281430f42326414b42dd84d63c840c887131c990a663ba8fe30f622f32031c063008a37241238d0f0012375413485e105a104263f48e0280c7018c77f803506a9018e00083e502120114031803500721a1418180050f2a0a64123870f1ca5018e0318e4c8533001425a852f0a3608bc387818d04ce0b640e687d30589018e3428c7b18fe0a6478f8bfb0902357400680091e1e018c73b4299848e118414c876b0f2a1af40b0818f031a09ea14cc7bf0fde0d9c1b2844b05ba404213dcfa3045e099c34e410984f600041f28109008a091c14c803506061dac1768355800a1c3c78242ed87c6058406b81c708b611846328f2e85330114084829904f50b762968509097210ac278429986f61dac1238161038e3c8a13dcd9f006a19c40a8c5bb1b4904d604d8f24821336347268d2b005a00143f0800d1c9610143408e52808b011409a8df7008a04d40848eee826b00041f28853048605442f0813482a300041f2885304864204131849d1e4220f479c41359c02064440d815e8267170c31286e110ea020a05acef911623baa022c0451bee011405a8109806a0d347794045816a00041f2862d01b6011408485c3158e37fc7018df908363722084c00107ca01142f080db02660b3c0848dfe826701141c341099c0a100c10582031baa3eec0308b0709123822022c00107ca036c167862d006a04cc20280ef0b862b1c09a8405006a011401a810900c239f471c82ed1ce5042601a81090b76054472c82ed1e150546409866e826700041f2908110a6036c167862d01de04cc2e182a302ea3c445ef86e50dc2005c147413381de18b42e1800107ca0b3c429813317be1b94370885321020a8c0ba828f0c5a170c56380171c963c6435f8efc826718b42e18ac702133c143d48e5281df08c441d40b580020f9405a8eef01b72fec27f82cf054a0aaa05acdfd1dde022c78f800107ca42044298243059e18b405a85c3158e3c8c77f84911e4d02d61318f250212122c2448e7700c23ca2045c9f71e1d00ee201803a80d7100c319400180d602d406d800102a203bc16e80370caa042c17387770f2a0d54045827b0f1a0644099427b9bba384c3b78e288267376c0998e0e82a301ac0a880ef800201ac06d8dfd006e19540778df90b06026c70240ef80d60f1a05ac06b06b6000406d80b51bfa00dc1ba865504f60a64252835f036e03ba1afc0091a250a660858777001234846888613186109ee01b806b000218ac3f4835d1c4e09ec0c8829886b701ac0a880b581b601ac00080b5006e18ac0858655078e0d6c2e18ac71c3a16ec23b435b801234721aacdc71b961a246e842dd9b9e3764711876f1c1905460a88dfc8533042c3b587e90d7a384213dcdcd0fd2374a06dc06b0002036c68a8d17006e342c14c8d1104f634643b780171a1909ee68b862b04f50a6668b862b008e346413dc0b11a261fa468d408b811609ec085859f0f2a0644099c1331c55022e6eb8ddb1bc2022c6ef427b9c2a383c6eb81910fca308a0f2cdf71c0237242328e0882a300dc0238e0081b701ac0068dfa816b37f4035c151016a01ac01980010c5605d400282e702161f347d7876b04f60a64202881f108a12042df845508b6036c1aa817d02be098c1de81e51a6d0a6601982e71f5e358434482991a5e) (ReplayFast.packedGroup 6 0x12f6025820d0e1912ce04785288953100c34044a39ac616dc6b241df89d2077a24ece770af23ca224ac5ed040506f60de85ac892315ac33c83a7874e1c0a1f6c3911af103ee08083ed01f5123e2388890855b189c0108473061e0ab427d870d03670fcc0d9430f893e0c3c08c4485806a0c2c08d83a08907117c02e43cf88061b443ef83ce800713a40018ae7076d06660cc8eca88fb0e44232419983323afc76188ad1be200d42a08ec888cb080c7dd837f18320d9222cc8910ffa09520cac40b03290c3e1d1840083333b2c0cc8ec51d860c3c6a6444d8b8a2b1a21ec49f099d0eae31383a102360652194c48b0e3d0c3e1878035000e37c2187c5bf0806080c01d854b061e3eec26e838d07b22c1c1b784810afa11620cccec30ff639b47648ec3001e06646f8410d84e210f41ee40dd8b060eac08787f70e09018619480dd00c219ec086444b881630a2224c4730d051106017829e887b090c333863a8297083c3e587bf02950d86230836485870b0c1938fcd06c110ee31784a50cbe1162219c3031c0510be0188d04883b18944dc441b9d9200047a444118c1e18d2204c5bb1dc1012e009804a844b08942d7806901090f461c683d087fb0bb433843df8062366a1eac03106990f4611b871d04de308c3d78836879b15a479343c9835205ba1dec3871de50ee63e18236873300b46c943859c9a092c793434390e63992198c00d1a79012e02589f685f307842de874a837b13642d54157806637f209ed067037a296a09cc2550ef61b0a077c6bb02722d62058c5bb1e09012e1c283b905f203bc00b8157009604f44de883a8097128c31582550d86012c058858708e61a6a025c343009504f61dc82f901de055c11880ef09460be4315833107920ee40778035027a0be407783b902ae18ac01a839906620ee417c80ef02ae18ac01a81750fb61c043f48f4282af18ac2e18a21077903be0ab80ee871f167c1c787d4833f05c40cf817282af0be419881750136005c1e680db0cea0b6c15a883b0b761e147a381571cf90f3600b8035066220ec2dd83cd1d323da47cf87d5049639aa1e6c5bb002e00d41e68e871d2e220c1258e3a879b16ec181800d04de1e546b88d89153634d21e5cf05025e3c321e4c1e1081200d418185a510521a921b2c7eb06c90f0e4418c31071f090c1c743bf82e229540b943b987720cc40008a08877b128c18c415784de055a1dcc2f907090e7e0068d6a87333d943f48f56872f1acc2ee4351806200d46c542f986060d42150c0351bf1012e150862f00950a8615082f8871316ec1c3c3e100bd0db6121831086b718bc0354355802e3a121a8c14d041d0c66313831908a904f62518847000a1f8425183a107aa0ff41ec866d10ce0e641cb813c8687189c51084a30ca2012c33c839f05ea1972198c01913160d34770431f8afe0c7a072c00b01c90a662ac8298865b00c42a643298c521f9a18cc6250ef10236111808c862b18a437642a5854a153a180c31902490bb601b89c685bb0b7c198429588721bc2000c1590001028e14a80a2853313d44488525062906e62ac811709ea0c52023c62d0c6d00fe204832c8003011c01f81770001011e0dc80470ede2864000429787160ee213dc68b1f49099627581df876e2b9c19441b9800204de00780b4808f00040238134807b00f45738416808f00fc00081df02ee011c01b813682ef001c6b0413787ca214c436908081c700dc2a440d789d600dc1d040758e720b4201fc03f00ea2fec240862b0002035c071835d000e35740dc81318b7e20fa071c03f00ea319422d80db000204d409b8d591ac612f46b3406b806201aa06bc0750002035c0588a0681af04dc01f807502ee319422d8d590986358a03ac07501c502760078e7880eb09ec000803f01ae09940a180070b06036402d8d5d0d0a34ac5de80750b6a41046b48131013909ee00080071abe035c000800f04ca001c6ae85831aae34f44c188c10a21099600080070026356a0fdcb570109035e06b80e3826e357a06bc1371ab204dc067cd5d0f5234aa062c24310a501d6123821f046a0b447f88fe304ce099435e8161045e063434e403f87ca033c01f800100ea031401b8583013619540038d64819f01d401f80b107ca3c3c01b85830136148c78b407580ea0f9477f803706a901d61f281df006e00fc31587e9026e358a01fc3e5007e3c7c01b807480d700143f083e3145630cc06b403f87ca00fc07184eb006e160c0fd825d019e105c3f0870f08b601ac5888f4304a635a20fdc001006e0014009835a807f00fc1f281df03f6105c36a827b06863c2213dc03704ba1f043f087cd09d610d44eb83be83f7077c1f2800100263bf42c68f1481c70f94000803f02ee038c0f2c00f1ced05de0f28000826f001c0004135800e355a05ac0071a7900fe0bb83e50002077c01f84eb006e391c7388137089211f43f080b50026170c776806b1de900fe1f284eb006e07ec01f80cf04ba1fc43f0806b026a09ec2c182531e96213c72a427b9c92213c784403f80020f940fd8013007d07ee331841683cb004c78741df818a00020dccd650256356209acf0b1e9a160c4c1403f9dfa160c4c18f17026a00fa0bbc00f000104de27580370a76283209ac3d9111103160038d5c80db00d478f4063805a367a022c1771a550006022800107ca)) (q (ReplayFast.packedGroup 6 0x15b46e444c38f32366a1f5c25309910d362618dfe8397159c01681cb029a08c4129820905ce3ca41a68f468397159c26d806309d602c412e81cb0f9a1f041708a2907d50e3e12e858d1c9a3c841c78f1e8b1b1f043e68a291e0639443d48f2c8acf00b4004820f0ee2363c1bd80071ba9136e003802c8947389c70e84db1c650e3e1c885668397072c0164209800e018a0e5c725087e07fa016cd57005a072c2c38d58839700b41048d591a56072c0258d5b1ace3574125842f016e220c6b28d690b8625520e5cd5d1a0a072c217838e8397357c6ad81cb1ad2094c6b2858d1ab90e3e1c784a28b1b00c405bc403016e1eea2bfc3df1dfd02de1ec80b6880b13a442743d5802637da178cd991de60f5477740f193921bcc17840cf880a003c73e402d805a16140678d5b1a56359c6b1856908da03c46ae40cf8096033a251c0171a7900b668280cf0412355c016809b09450826104857f0a0a341a2bfc20909da3572016cd2b0ce200b4687800f1a7a09a43e38d668af3003c74040cf819e357a2b3c4610acd15be39f8ffa8adb003c71c4569872235820a5c2c50295021e11b82030e3a3eec7d280870701157e1a082eb0db9156e77f854f858a37e22a6ce77058a3752190c04b1ab6083c3df82031f760c846b0454b888a16aa2a4ce071e963d442b78e808a87097417b406b9e4e01ac6d4453d914e37e229dce770be23ca218cc4810631020637280808297380c70083e1029514e677787711ced148e6b28d5d1a8a147601b811a89073c8c79384831b3d0fae79083eb1b3d146e00980628a27048c0b7446b8c4a1aaa116c46b045a1d6a1f5c84d03920fac791450f9b3a3c6478a8f1109063bf2170c2e11e41020604086ae8a1b143478741338dc218942e18bdf026605ca19ecf291e4e3c7c77f845f067914366fd8f171e2a1d3477e43c38b561a542d742e785ce3ebc1e1415182a2367a275cf150b763c3a01fcf151e2e37ec01f8f1289b30fcc29c44c9899216ec0a281cb1e8d132678f81cb1e510c966fe8f230e6e3c920bdc68b02fa05ec13181db06490ace2d782b30055131e0bb8e0085ff0bfc6fb4485847a297411f446982a6382a22cc14f1c01101678a8f491e5e3c8c0a78e0286a311a41768ea280c70d440318dfc87af080c11a8b291f76194a1e8cf211e1e227c79243978b720e5a06cc04b01b10eae01884c681cb161407242d980961c32019c03305b10d0e81d83428733012c22c403380660e620abc03702ad00ee0ac803a80e30564038429b8022047a039c29b00e50e862e982f686bf118c20f43099be23b0c257883a808f0b3c02342af8c522b1a0e7c26b0b8d068e2028308832b101401a83aa82cb124c1e8850e823f01c454b40ef892620e206bc4e9020d01c601d84e280df012c6fd403b80de01c406b82850252157c29a803b01de0b2c08f84810d86198415781a3039d047e275835e81df01bc038803b01ae0a140948535048628b42af82d507ca07b4019880681af01bc038801506be18bc07780db023e035c1628e76823f01bc077807101b60d7c08f81650902124c36182551e523d5426e8035080a0f5c3ec880508b63d1c7a887551cb1059608f835f10aa03a208fc06f01de01c406d814c81df01bc038801506be0f940778e77002a18bc2428e7c81df00cc27584810926095479484dd080a0e842dd8f46817b002c149403b802a02f473f80bd06be01c403780ef01b6268c08f848104aa137473b8035007503be038835f017a0f9407780151346192208fc81302c903be26c8033002a195473b40bd81de02f403780710a6a0a1406d811e817b01c403780ef00160a141af83e5017a00cc2408194823f0f74157855f04c103be077800b1ad103be1af8071092603a4202881f0f921d1c07784930cae2152077c04b03fa124c057806f01b6411407783e5154a047c36b8a5914a6098c3228a350ea2295a1afc07106be01ba221c44314fd0d7e1af804b139e012c264435f81b60f94019850d00960d7a060c04b018239d2286c04b1e1d13be4c3810a89d70c2c07444e5802a002c69e44e38016343a0d1c1a30109112e0058d5880e3002c03842ad82a63c7a0c9c4ef032501c60388d5e83a3041c6e44071801601c40e88d0f00de28b40a6883b1ab9074668781d10526138c6b440d79d0a16e473e407183a201c411882ad00de00547028dfd1baa100c06b89cd07ca0eec70542ad84620ab20cac1951ac901c60e8844b1c123d340388f288897112c1188e0510d237f2225c2310912215410787cb0895138e24488551ab9137e2a2813e85ef1f043e682f6896b12bc761406f801601ba257c5bb1d9101be0378d4c895b054c2be82c4890b16ec162444b9e4a3ca42258f1e828b051478f40b181623bfa17fc1531ddd08e611c8eee85b3223c6f1406f801601bc6ab42c5880a121208dc131023600ea156cd650816082c00a8d3c852319c4104cd6b0b72358a037c06f1a1d03662c182ac80df074403780d906ea357401a83030f2a359c124883b14fa2b1425a852f0b821ae417f820905b20a4416287a1177a1eaa073ce030d66382a037cd571a1e07441f28d6700660924297818b095a1e54562826314fa0b9c3978d5d080a062400a81db095e01bc73e80e70325136600a8e7e899320ec7874103856a137408144c3805a368225fcb071ac9) (ReplayFast.packedGroup 6 0x1666a2804b1ab601646b34087805e1104043832680b3012402c8d590ad203061a882c2810f1cfc24080ae80b301640248585012603046828d2b005e0db404340c189863c1c32a8efe815f0414361825508b61374056853301d9024e2c28982811b003c0194087853e1cfc4868d0480b301241488d45005e3412028c1eb084601fa027c1d7173205ba024c62f02ea0164024858700421d74188847304b2095c02783c905ae0b2c08084fb0752202404c404f8b0e0c4412b82590c5e0084239875d009e07c4042812314b6088c10b404f81b6161c188825704b2013c35a81b3080212f2024c05901b618bc02880070012024c29484dd09f6125c1c584d10092012c077814d041e1efc0438f0f1c96023478c408782960dda028c0590c5e05d4028800f088607c40f3804b029a0b7417d405180b218bc02580510a5213ec0a68497041e1efc0438f0f1c963c6477e808d972a3c52043c1750096006c317808d0b0a021c12c8310811b0b1c6ac408780b218bc0f382d7034e0b2c0948263010d01460ba80590096006c51d8547024607bc29284f503f60f641fb82630122014408a8471010a076c0f58d591f4a1ddc3e587bf01c6356a02cc0c30b0e0c4412b82590c5e0084239805907920a94004808d08f20b343d9408d8186012c02c814d0b0e0c4412c82570792001c121862f0042116c0268149011a3c641d88f1a811b0534155808d0a9a080c3a28fbb04de124c03c883701c2225c2c98e00811b3ca47aa8f470326382202cc0c30b0e0c4412c848f04ae090c317802108e61d7404680af001e046406081b90e76021409183f3012e0162060c62f0042116c025814d055e3c6406083b186ae3c4a08cc5870622095c12c862f0042046435a42af829a0c2c155cde3058a3a8a046c08d0186161c18882430c5e008422d8109055606966b38d691ac20a4c1ab4109829a359c6b58d63143e087a046c0c3011a05d4084408d8b0e0c4412b82590c5e0084239875d040e02140918a5b011a0fcc0d283ee8213012c00d85870622095c12c862f0042013c15784a08187030c004810885f7012c77e8eff0162153a084c0c3000e012c17d85370a52150c26e80ef02123c3c78a86150bc50426025852909ba03bc29b862f06ee185426d810886ef3c8429d8f26821318bc30a884502120ddc16140ef9dfa3c2c77f80b11ce603bc6fc42fb8186001c317804b05f604e424083b106ce3c3c7258f191e2a18542fa4367829a0424751830b82ae19c2084c615061604220b3c2c51b91038e1b3845b0d3212fc6ae40c38096030c418862f01c6003c0b381b903ce126a0dcc62f04fe0b3412041679dfa3bfc05888351bf1038e0258167018618bc29484f309f2125c2b5838b08a60fdc0718831091e012c317817500ae06e424dcd5b05260b1a0dcc58513060c445df89c90b61038e77e8eff0162038c74f40c38096059c29b800f0c5e053406181b905bb356c163c56908c906e60a6804b0ab63bf2061c04b02ce18bc09c85370936218c00781750b0a0c4406182590672123c30089c90372148c28641b98b5616bc30d83b282cf059c0ba82dd009620c451d82070371059e16e8a3b009605d40b38129024a0a0416341678a3e28ec317817502ce143c02585231ab5147e317858514420c44121825903ce081c140877d0cce16d41d88d450ce2238401b851908da39321d8ceff1d3e1c241e542c784b206e6250801a82cf0b5412c855e809307fc0d8872504ae00ac0918049034d024e0048007037228f4317804b1476034c2a381230e4a0b1c0928259079202140b3809300aa0ec401542c7858e147c042809300a1151e31782bf85020afa2a1c8310c5e16140d887251306079c166812904fe14a427c84970ad60e2c51142fb947620c4103812305f602121d8c38b076114fe3f28fa483cf1614188825703cd123e543848e8a6f14a4025853f027114a644885a10731021e1c5858500f2062c0b78049010e120436184d50b5d149602b8055022a023c04241fb8c5e0904174851f03f5125e025890e83df003c3178891147a168424b8525073207bc02b4471822e015423883f7112210dc259c0f300fd128609184b30109030e188825704b2012c042812302de088c23888910d86014400d851f018604a2238c59d08e20144385805488e318bc09c84710bee125c02c44798eba13e405983a910110aae2c3831104ae0964317802108e61ad40d982cd122602cc1558682882b38dc1ab8e2e8603203c09442178096145c00d82d90942133a0f8c04b059614dc00d404f8b0e0c4412b82590c5e0084239875d009e0214091808f14b614a428b821705b2133c169854700fd013e2c3831104b218bc010847306722e6452d804f08e2136416c862320b207c420a86eb0c11013e16b862f0b0e008423981a705961004024804f06020b6403f843906dd100616b82cb08f1046616b847304fe223425082d9074604621d6c61b075905261408149093e1d041f984008793021409183c88a1f0a0437487b6855f0abc28785c48a6f09fc094450f861e0a043748562857f0b2c12041cb83620afc392402d805a00340e5438f9c96367477e8f191e2a37ec23685368397072c2c385850afa00b41c782090ce2136e05884eb0a860b821c7c00700c6136c058838f09d5136e21a850e8397072c006802c8993)))) (q (q (q (ReplayFast.packedGroup 6 0x1d82014c06b0c5a096412b80d702120f241668081046200fc07880f70486006c05b803700510456166827f208502062e18080807f01ac12b80d704b204241e480f1067203dc840827f06360c7400680fb008e13742da85c3000e127401f854910920742014c20f0fde099419d8028816f02dc71e4109820208c406b8105841219c207bc0d704ae0964121806b0036051408080f7079203c479a8f331e5e3cb4798860f0cd20d5c101845b0676202c537837081e318b414080f081ef040406b801b1e3e3cbc7968da11e620f9c20880f68203260c03540f7800e37fa05bcead08c602da06bc0c30526035c07b8d311a6a34e469287f3007a34b207bc0d701863574149820f0fde359c3888d4481e31b8c3db40d79a5601ac84082630526030c12180f10ce235746b38d611ac6035c6b284630436087c03c83c50a3220544018593068903d6041823308d50106338803107be36a40208da481e30a4c035908104c60b3c06182590486170c04180470d9a03c417781a481e334e469981bf1a7503be7278f331e5e3a941f0803708fd03b62b583a301a1039e3f788cb1a79038e0048e8481ab34ac0048e38811b023433840c38036357a035c06b018608ac06180d500d6393400d8f1f029a1184195848b050d030e6ae806b81aa030c00d806b0676007a061c01b01aa26a479b8f33018636847278f3301c6357c383820f07b20c0c5358dfe81c707047978b9506f20e5a061c01b0186393a06ac06b1e1a006c780833b083e3bfa057c2570359029e2c28257035e05c2035c0a700d6022a053c0d5001a03540538587029a34ac0578671006a1e5a057c01309d20fec01a80ae81af041c6b340d5814e01ac4e78e4b1e3a035c78c40a7803601ac7888f371e5e006c097801309dd01ae035814d0b0e029c7958e4d1e4e3c8c23180890a62090c18a8f28814f01ac0a68587014e054c1eb84c8814f01ac0a68587014e003c23484e9029e02be0838e06814f01ac0a685111d020d7c74240a59ace0ca469e406b803605342c382ad018e37fa028c587077e0bcc019404986b203541b940339022205c1b9401b809200cc00d82cf09fe0a7200dc04b00a2006c4e78efd1e1e01241ad8d9c80a318bc2c380210622090c22d801b009602bc78c401b80d6161c317801b20b1013e0278f268037053403585870622090c317802108b6006c00380511e4e054c7034051829a08d440c863f01ce0b14027cf2b01123c8a00dc06b0c5e161c0108473014e218c0a6831104ae00cc060804902ea006c0788a5b031606ac04282cb0601006e3178587004211cc23a83110182012c028804f01320ce400d861f0dde003c09e8609086e02941b740a780d6161c18882430c5e008422d803305be135c05381088037012c258801a80a3157406a8af480370ce416d804b04aa133c0bc80f700a2006a053c62f0182161c18882570a8e0214010847501ea0e9421e83a880bb00c402e86f50bc501ae02480a70c5e0f340358f0880a3103c02840c387c61c1a053c0a7009218bc0a680e30186082421a40e3879615fc23740c3841e1efc232839107da34cc5ca8d80814f18bc05385c51441030612c8a7e814f161418880330092029c12c814d0c5e012c071859d0b4203042a8849710c6030c00483b281831614317858104ae0964019838b09aa0bd42d485af0c3a062c060808481c709640a686c309021d4433580c38b0a18bc2c0814d00660bd42d782250316030616b82cb02f5029e2c2831104ae0964317804b0a8e02140d5861d02de1bcc2d690670cf215442108609052a10e400383b28067029c0258ea1014e00cc2c38311048618bc010845b0092012c6ce80871c9502be78e80891e29029e0538ead018201240578351014e3a8c32a8eaa818302bc019858704a618bc09580a71d460c44121802108b61e1405b40af814e00cc2c38311048618bc010845b015e3ab205bcea706ae3aba057ceb101123aa2053c033014e395c024862f0b0e008422d8311048602ba053c0490066029c1a880c1016e36340618e4d1ca6395472883e70822038650c8dc88187161c06083430622090c317802108b6094c72883571cb102de02480330b0e029c1a880c10c5e04ac72680b71ca9030631785870042116c1888243010e01240a88670814f029c72b80a70c5e00cc2c380210622090c22d8049015d029e01980a70c5e00cc2c3802108b60c4412180891ca618bc2c3802108b60c4412180890092021c6d240898d6616e404440af810e36a2053c5870622090c317802108b6029c0248daa814f021c72d40898112087a043c56f088101662e08434806700cc74f80491d463ab471e832d1b2500ce0248059009600cc003838e8087001c6fd4033809201640198f091cae36a4043802f00860e4479e4033815e012402c862f014e00cc070862f08da0e8444540339b46001c1c880330585029e053804900b2367c01780431c9902be77f80a78092016417680a7015e395c6d483e30086072479e40af814e012417680590c5e02bc06180c107c611fc070c3a11ca103066d183910181030e31780930186010c08d8e54818719546d340af814e016409c84810c5e001c1b340a780920bb402c8d9b1c92110412e873f0f9a02bc240881f000e37e2021c1ff03621c9412181c1020a110404382a70e7e0e343968043014d) (ReplayFast.packedGroup 6 0x155427083191e5100f600d801f1dde0e147938e4d005a3bfc0258f0f004a08c4236809b009d0096236821f0f8e14641b2873d0722028c055401f805a009419d801f007a00b4012833b043e083c7e6803f10b610ca01fc02d041e00f41818df8807b00b4012833b003e083c00780070026356c0738d5e803f051400f80b08053001c6b14025805a012c01e8e491c960d0c729821b07c21f746958025005100f6025803d005a00fc026858500d6014405884eb0bc20b8401a81a280a3092c02582d1043e083c1358fcd00a22e5418184a31e29013601f803d005a01ac026805e80d73d1441e8e0680bf1f1c107826b0f7e01445ca843280a3012c7858efd032a37e201fc02d007e161400382930642356201fc03f009b053404d8230807f00f43b88579005a083c3df800711522e546b1403d80363bdc723802d1dd611b411c83bc805b161c00d803d1dde0e147938e4d005a3c7c231804f008200fc20e8f29009309b40aa40419e4e118c02787c70e3e1464131826b0902199c3468f28805b00f47268f2700363bbc2c3802d029a08c4315812b04a63c840e78f28805b00b42c3875d0096006c01e8eef1e4e39341c280411bfa3c8c3e387b90a7209ac15a8f290aea116c239804f0e7604cc0d983d08083006c2c3800f0a7100f602480410b0e00f40a682310b761784129803505ce3d1a01ec041007a161c3b88237002e01246ea80350f850126009803c8083006c01e8239041e0c0c1ea403d8b0e01040268051009200fc01e8f111bf608dc01a885c807b161c020804d00a2012401f823502a61cfc6ff8e07007a041c231824b0f72040c6f140518686392c0a98dc88093010402484eb1bf600d41dc4049808201340168587009218ac028803300be08c42dd82e104a63d140e78f4680bf161c3b8815311650146149805080930104026814d00a2002402440518082161c0a98d0e809b161c00d8eed04720bfa020c041001e001c14986171a7901260a68587046a08dc3b88fe30e3a3a047428e7d1666092c74180890c4e168a020c01b026900fe2c3814d04620fac275403380120132016c01b005a0bc2014c0071b91006e014858500d6024c019801b015e020200dcd5d005201ac0498033007e010400d833b009208c41078303003e1cc2024c231041e1fbc3df80491e5239347938a911e1d0126024885b1ac501267858f0710d63bf2020c03f02ea01ac0148093006608c42c2801b014e0144020804900be3ca47268f270ee63c3a02fc231007901267578ead1c7a1a8438f4041814e18b40608049022a011c042403f80d600a404980330462161400d8e4f1e3e3ccc7978f311e6a0ebc1078fcd0f962e5478080a700a23c440a98589013a37fa019c06b0052024c1188585003600cc0ff80af01ba017c12c833b008202dc77f8ea305ca055c241803f0941010678f80ef1e0100ce01980c300d600a400d8d5d0676024c11880b70b0a18b40609081007e09dc0428183008100ce061806b0052024c11885850036124401980d1071a0e6c03b8e4d1e4e3c3c38f848b03ca0c9203bc0a7012608c403b811510621ad40464077814e024c2c28491046202541fe405f83fe09642c280af21020b3c01f83c9000e1b1405f85590a8a293c07f405196ba01dc0238b2c8093029c049858521020b3c147831b00be0144024808301f9017e19c90810636029c31681a701f6045c27e805e812b025414086b50246096454c40958c5a02541648112812b18b435a82cd0dc619942558a7b0f4d00ce8408277007e161431680c1010a06ac0b78123059e00cc02480ff010713dc02f40818e4a06c42c28047037a072c5df8695012a0aca02fc58501da026443e83a6808f16140d5816f044206f201fc2cd0502410a014c01b0052161c23d806b0c5a00fc19d80471e3e3ca47918f271e423bfc3348d5d00be020411e8263065e122400684ea8103090c12b8169069e19f42e68ac080bf14c411540478052161c00d833b007e01ac0ac8047003e05141c38f2e808f0cec780875301623c2c7848083018a0d5a01fc0290b0e01ac342801b01720cec01f8231008e3c7c7268f231e4e31fc77f871f020e14b41b2805f097210ac1f48d5d000e0c2c2784047807e08c4014858700360cec02380b71e5e3a9478083e1006e24d2023c047007e08c4014858700360cec0359081000e098c06b801f0101035e0ba8f31130e10c429f4047808e00a205bc01f01073c2472487231d3d011e2c3801b0676357c00f8d58807f00a400d806b106215ec31686e1010600fc02382cd047a09dc06b80b71ab9035e0428659035205ac53c822c816f161c19d8d5f003e105c74f40818b0e05d4380827a807f095c07a402980d618b40ba8029007e03c4057808102e605c4118818b01ae048c16680b681e300fc035802910a6006c08080f11aba08c4101880b046e2174417803702e23ab47538eab0f063aba078cf1f1e5e1c6475240818c5a02bc0b981710102035e5f3821d066a0a3411d40818246074c1668080816f203c11d403f80d600a405b88530c5a00fc057817302e2048c0c5812106a221e411d40b78c5a0b34140823a807f01ac429862d02ea067c0b8833f04ee0ac411d831f0b0100a6035862d0486096412b80d701ee04241e482cd01e202041188115005239347938f29041e1fbc2318519187e)) (q (ReplayFast.packedGroup 6 0x37ca0b8c2050342226c3f1843f17f2097c0d9862102df22942d5416b80963bb204ec6290a1d01de3178edb02a2027201fc077007d059e03b84ec82cb01dc34b416180ee212202ec07700b9056e03b883482af01dc0b2415580ee12b20a9c07702a5054603b82c4829b01dc24a414b80ee1dfa0a4c0770755051603b8780827b01dc1ab413980ee0f4a099c0770d3d04c603b848c825f01dc105412d80ee155a090c07708ed046e03b84ba823301dc2ed411580ee2672089c0770d6d043e03b8510820f01dc083407b80ee01ea084c07705a1041603b83b6820701dc195410180ee1f1207fc077046903f603b821a81f701dc2ec40f980ee1a4a07bc0770bdd03d603b85ea81e301dc1b040ef80ee0f5a076c077046d039e31482be803f18bc188801f0041038e07f84df01f1037603b843480eb01dc03a407980ee01e2068c0770e95033e03b883a809301dc02440c584b218a406286db019e0902065c56b0cfe07e2062c283050a18a4138801d0481030e03b880d18b502f603b8202816f01dc298406f9fe2010603b821e805b01dc10740279c0e380c02080d1016e37cc00d830900de382c6878027162200b46e440278082034401380b7823e068405e402780ee01042c58df3018a006c0928a3506120ad413180c30d6602dc10f821b040601e440e885f1f5e06340ad86931f4a009c2ec830d085a179441680ca81af00dc3f440d180ee0104687800b1be6006c0258dfb1c12002406881651ba903462c183c71bf1013e56585f90cfd010603b80411be6006c1848e011b92013c7034041808201bc08f86c90b0e0c4412c80d1017a1b6c14283dd0dd21b02068c00b00ee047c0208587062218bc010845b0486381c03784150112087c713880515523482020c0411be6381c068800b01ae17f403b836508da342a06bc0411be6002c68940d1808237cc025800b1a290106317804b1bf6006c1848df900823802032c1a1017a0192067c12d062e1b042f340c5848602dc061c06f1c1502fe03b87bc816f01dc0258df300360c24359812f0112087c11b821b0f96116c402871d10be2244361863b09ba120426081f30d220ad4182812904c602dc70b837f02fa3e944128381084a0e540c685e90a161f3a05bc0770112116c361889109ba07cc359821b10be1a44182821f100a18ec26086fb09023fc409787cb0096006c184846702c2057c0e281c3031e1ae46fd833306fe10a41c0402d88b600b2037c0b700dd02ee03b8716816f02ec70280b7023e02fc6fe80770806161c10781310f961f7c240837d17f60e341b783d90c2a239a05fcdfd017602dc315800b1a3a04c42408bfb017e18542a08d1a817f14746f240bd85060a1429a85e7025204b400e86da817702ec05b811f0c56170c5108e00817702ec31580b0817702dc08f809b0b0e37e205cc07707e102de03b8671014a262c6fa40b180ee11f2052c01b00020c22051c0770ce101ae0358ed8813b003c6f9409982b20a6a04ac0151cf9024e249876280ef01dc00d814d000212d2046c62f008101de05e8076810718ac224845481030944722407788123b6a001c0810006041404085048007000c0288081043e3fc403b8671006e0f9439c807502be09ac28a80d91ad101de0018081095a014400380091baa09a403a40038102000c33880c7130d000e0418081000635ac28880e28007020411a8b29029e3ed424584c909d20144040869f020e06443fc8081010608d47f180510fea099c338869f031a063c0c8841f08ba2ca47da8487091612dc03b821b102a0dd435c800308060ffc1e087b52056033c37c85d68107000402840818036053400084ae80ef0adc122822e80d7006c76080011e39016601a8eda809f064443740498092014402780bb1dfd013e31480011c9a3c9c1288237009e1db46ae845b007e2c44790404980a2012402c806b00021e4c7a28f1906c63d4a035c0011e1a3bf40a7853c80b301240288059000201ac7978f0107c23ccc1a4807a80d718a4003806b114200d47018dfb1c16381c2a9816680d73bf4162853c80b3083c3df8d631ab2359c5ca8d2a809301ac028804900b2001c00087ad1076382a02cc58300b200d46ad8d2b1a1e003c05240598002077c6b54049809201ac0288059000e043c58883f50ce2160c0d989870c2a0c3c267405980b200dc1f280d91abd01660008d6b00b2356a024c06b00a218a403b810f162214841fc83ad0412062c0244077885e042c3b58d631a5634143b28d6680d7014403580810c52001c338803500ee3802040c6291ac201de2468ff1007d01ae02880770c5201ac7968191000e261c024406b800e02047898e4b032201aa040c16700d606441628e0080d7012401a8e0300d6381a03bc5151a56358c6b3806b98221db4387405f800e0c22028c01b009b22b4184404990ee3f84297404183220bdc3b683da807f0644281877e807b07542ff82eb047d00b61288088803f090c00f40259e821164796401f88b6022200dc01f1e4e39340168eff08da006c7778385009e009478f8041046200f42c28f210dbe3ca41a582631f462a0c3c78481100a149c0ec403d8036007c77783851c9a009478f8041046200b47938eff08da013c129833d1e52012427540258036007c77783851e4e39340168eff08da013c0258f0f004a08c401e85851e42) (ReplayFast.packedGroup 6 0x2940fc80e50132134c22a40a58c4e065c33c85508133002c0fc809907650176062827500ba0a6a04cc1a10b0a152c0fc408d853606842c280cb02da129c15181bd011a0674310408d837a05bc2d7405d8076012c2c2800b034206f402780cb03f2296c222808c8087010c01d809900ba077c0948a3501370a6c12b801c8133012c06281e680bb012c78b80430076017404c804b1e1e036c05d8ea08133012c787862b1e2a0a6c776809b0b0a06840288efd051209e428983af005a0794280405d8096010c0f3804b1e3a3c54021803b0c5e005413a805d0b0a002c78c804f003e07e40d3808d87160eca02ec29b0087012c78b806b1db2356c02e826304b6010a02ec05d00963b640358f1b012a05ac78b810110be3c543678129056a03e43598f1880bb01740b5804b1db201ac3428f171e2a3c641ce86b3017a20647d78d5b021a098c0bf804280bb012c76c801b1d8201ac78b8f1500a215d415d845b1e3220640df403b811a012c01d805d08263c5478b8f131e32026476c801b075e3b047258ff10ced02660258f191e2a031478d8669075e030c401818b0b2a0e3404c829a811b012c01d8eed1e2601440208ff1011a005476c409994b621c4093408d8096006c760893d1c950176046803b00963bb4789862f0132017476c801b007e0c2202ec0990076012c789808d1dda047c052805d1b39029602580c51e363bf478b8f1501623c7478c8e4b075e1acc334846d0e91026601d800700e90176025803b011a3bb478a8efd00ba3c3a046c051001e023204ac01b00963c6c0f78ec0811b00ec0258f170076012c076871d1e2637ec0e58ed90036173c7e240738c5e161c010847503b60fe4093403b811a066400d809500e600ec77080c5041101ce3208ee303f600540288ef4807701cc04681990b0e0254313802108e603f44ae803b0c1e0264205835301ea120436684cc813302340cc80730b0e025401687df003602647728df3039e3b5400f831104ae09647748edb01b6081c25484a11b2d0266062801500a200446fb409580e602340cc801b0076025404c8e0900223b9a04cc03b011a066403980950036026477080111c05026601d808d033201cc04a801b01323b8c0088e0481330104401860f013202942ca86690022381a052c60f0b0e0e3409383d90646070452d8fe90316316c6b340998036164204ac01b012a3b8477180991dcd02560aa8f29005a1f2c0528f4303760252052c1551e4a026607e895d0082200c205873706a6183c07a838d0c86049c2cb83d90316113c1914073811a066400d807308963b5a046c03b0132023477281911e963d14307812d1c0e073c77b862f007d0236074808d014a37cc770860f01be052c77486b300821cdc40e88050b26172407d414b9db6016432a40df832a390a052c1910296029470581a50406102c06f414b85f20752074cee30322065472a408d801e001c02880411fe2353c0c8814b02be098c22b8d56807705dc0398f031e76380401d875302a63c8201dce0108163cf479c803b1dbe02940f08e511e820da41288f3f011205c41a9407380e6023479081f5098d02c614180c50c5e036c8228831002a048c3608513091e069c29484f3207e015a046c073011a0664273829b1db606442cc804080e301c46f9408d80e602c400a8073011a0e4402880e9042a15840138e1281d301cc07480b1811a006c1c88df3042a067a046c01b0022003c02880b11da901ce1028073011a08260e58ef2811b006c770407386ba0664046829b1e723b840398ef2811b3ce40cc8aaf011a3b82102c0b11e71080e00d841a83ff231476a40b18c5e02c20fdcee3018a3d320f8c04b009106ae16581aa818b0a1429a80c5053507be02581b91c95079e0e58eec817300246ab4073839e050c0c8814b01a203b402082670e021db44018391023602e4358815d0b3612dc100807283cb012c4f041df839605aa0edc04b052d0766130848483af006c76a41498292357204bc219012e0a2a0dbc1b700a1074e0e781d103a6343a0eac1951b91074e0e8815b1ab907460048050839f003c02841cb802a0146028801109c6028c028803501d1072601a8f2882e3120422d857080eb012c6ad405180a2012c76c804b00363b040b882690212392a028c05102e2353c0038edb1be601d431388651dcd01d60038df302a23b6a028c17104d201d4028417182e239da04dc587013505c606781c48137026c0b841c5816a375209acef300963bb40fa81351bed035e76d80d71dc104ee169813a8047008c04441c3844e111c31041bf849220ca0dcc26b021100fe076876d007d06be00380268243163c09041ad87121bd41e7407384d601ca0d5c27d048106a6206849f0ed1069e2ae856b092d05be2228620819705bc2c281a1037a1a540658bbe833b15ac33f416f8b0a05bc452869503f101be0378a7482df06740b7409d866e02720d2c0a5080d068e45d829a833f006c76d403b80b600ea0cdc15b1db503de240838301ed0016076834d00090656326804080fb01f402041938c1e06443438597098a19ca0c6c2690211060e00d80010331042612381088143286c0508968827f0af4076402f9d3a00bc6cb411d80363af2071c01500221b14071813f0ab204720bec51b014505b60cd816c82f7354409e8d5482eb122c081417382b6))) (q (q (ReplayFast.packedGroup 6 0xae00d81b51db100a600e80c7004f001c6ad8d5d001e043c69e402382323b92010c01d018d007e010801b003e38fc0008e5b1a5613a4003804502c23722010ce49003e00847218e570cc6008c72d84e9084e394a011ce5705360a0c82283bb10a620c40428e590486011c09e8e5080430f9405d8e4c803f393c00ec01f003a008c317802102a2009c726806f1e4d008e0138021005a008c77b806f1c8d008e00f837b0045009e0178021038e028c011801f006a009c0048d5c804f007c347801f006a0074014802b0096012473b80930391008e0e88d050046007c09f8d448047008402880291a56091c0dc810900fa35a413185150c4e12942ba80d90c32154200fc01f004e06dc6fb401d8042012c00e8efd005e3c6435f8e4a803b0074011816b0c5e012c0358029005e008478c8e4b04a2022403a803f08b62c447894023803a012c035802f004205641148051006215d422d80231e3100c604a8028805f007c70180cf1e4500a600e804b1db23b6c00e801f02e5008600f8309003a007c00d8df300963b647708e431db63b9401081551dad00860758fcf1729007e01b801b003e00846ca81671d85008600f80071a0a00840188d5c8043001c6b38029038e001c4118d2a803f00cc007862f005e001c00e803b007a006c2c38ee500420c4422d82430082161c00d862f003a00ac00f8ee9025605ea020c01d1dc100f601b800700ea3534017803b0c5e001c01f8d6902ee02d42c181568077001c6ac8d5d005a1efc6958d63172a359a01bc007003a353a019c007039e355a017c007003a00ac019801b001e014401785871daa010c51d803705b202440d98517013a048a01bc01d0066003c028801b005e3b542c3831504b228ec313814703520a04250402f8066003c028801d00363b54017802b0066001c00e8a3b024600dc04284a103d6023c5ab8525022e0fdc21b84b3147900de1a082590c620c52017c033001e014400e801b1daa189c073801d005e3a72019c03b0056189c003801d001e00cc76d8ee5008200f42ae8147093e1b9c1f286c30106197401b845b1dd2199c75d801d0216210431c863d0d66020201ec043000e00f416c4043893211cc361403d8c4e00ac207809109b20fcc02a803d03d6088403f84cb00a6182407982b8806701440198d568077003c003801d0076353a020c051003a3b5201dc05100663bbc09a8eea806707c4015402f803a035c76b401d8016005400e80511aad0076015804b0c5e031400a801d04fa09d4017829b018200440c28085053200cc11980e30246144c52d857b034e28f41fb84fb00aa180c04b40338056031400a802f05360074317818704ea004414c827d018202140c281250622068c44d857b0442181451e402f853600bc00a801d04fa09d409280c9018a14a40bc8033010a0bac0d14033805e049400e827d00560d040f482d50346170c325402f8056007413e827504b202140f480c5002a06040088027008e012c005848f122608cc121813b04c618bc01789830b86161c0b483130d5a069c1da841909ba13cc81f860700ae027c050803308b6115424085731a0a15dc6a081211a7d00ce0258033007615cc0438d04807734cc09e8d38806735d40a48d08805f18bc29b85870042144c23a803300e500760158015018a18bc0088129146a0ba408f800b04ae00740178339208a06ac0f6848f0312058c300853700e61594019c55d0a0e0e62017c011023e1b042fd8084805700ec015802f025228d404d802f0c5e00ac02180332102060c76d80410a3a3a72020c0430066060c77140338082359c6b580331ac501062e2802f0c5e00ec56380411db6013c0214041809600bc317802b05d21b1c021801b03320104003802703ee07f40f0840b15d2010c205802b005e28d4121862f02a202fc0a685d11e45010601780430c5e3c940a881ae806700ac0178a35048604a415a862f011230cc0f9402f805e010c0e981fe805f010c0e9802f1dd6047477980011df6391c2a98ef6805f00ec02181d3023a3bcc0008040805700ec02181d3005e0664015803300ba00047798eeb00833bec77b8d571c8e1acc0208b1104a2201460a405d8056010c02e808c8067010c017819903a600ac7798ef70d7e391a015c02b006635746ac80431ac606b46b2402b80ba00ac76d80430066013e7708ed703ea27f2015c04304c600cc03c818b005a1f2c317803b00ca013c13b843b014a034c2d881c30055013e02e802f0c5e013c019803b0012069c1478347055225aa032c62f071a0e2c1bf84810aa100ce3178043005e066402e803b009e00cc000844c809f0cd419b827f05020762019c04300ba01dc02e803b0b0600cc7748edb01b60f94772862f009e06cc0108083061e065c147834700d22f5a027c037008600bc0cc805d0e66208c02e8e4280671a14317844d007500be02e803300761614032801b009e3b94770801f1dd2036c01780a2806700ec2c2806500360174027831104b208cc121862f0042116c0538ee5041a0a9435a81b300660c7404c8ee90112354a04cc0b30d51013e032803b018606c40588585015e013c04c40c380ba006c6a740b18076019400d805d014a044404cc03b0b0a012c2d785ab07860e2c2228725076502360e98ed480cb017402181d303ad017601d804b00ba0a6c046862700ca) (ReplayFast.packedGroup 5 0x3401580ef02a60b8a000c00702b20a6c017800d0056004c2c1813901de005c0248000802f02a4704400182b20a6c017800100c20712009c00d0056056414d802f0002050c0098017003e04cc0128efb00523a140a2848b1eaa05040248f4e8053056414d802f0002050c006802b0026005c00f8025001235aa012c13302b20a6c01780fd017a034403c80a300fa044c42f8fbb060e0774033824f049a04bc61482730f3e1e743d187ab0582045200fc01700b600340158159053600bc0c88024802f056414d802f002e06442634017802604c40ca807d1fe2200c127824d02ba131c0ac829b005e0034068820100f20c1c01c81430dfa29b438d88590f0e1e2c0e681e30326051401485ca802700340158159053600bc0008e5b01c2053c726400d802600346e4802d06063932006c0170026056414d802f001a38040c881951c0d00360518159053600bc00b8035001a14540ca8f26802f001c0ac829b005e00041cf800d08a2116c20f8d5c800f00c4003801f01da1d0c019801708c201ec1ec80370172091c05f836b015900de0ac829b005e03fc5948a0d08c201ec28480f10856040c29684b901da1d0c0a18c1f1ce21ffc09982470422063c06680aa803f001c00f80308067035400bc0171c9a005c003810f0089005e00b803181463bfc45382a0802f005c003846102ea00ac0ac829b005e050c03d803101e20414081842b0a1212e4296800d177a355c4008629007e0e4a003c017003a056414d802f00023cdc07e895d1abe001c00680091bfe00ac73c8e4f00623bc431480491e62096c21885a70816098c07b403182b20a6c0c6802e802f00740ac829b005e005c79a8d5f003a001c00680091bfe00ac0498e78802f056414d802f0002005c7868f5502b20a6c01780ff1652000472d846102ca30fc1aa802a802f00c400b8e5908c235a40068009005605d4741401781fe2ca4019846102ca30fc0158017066100ce0ac829b005e03b46958007001237242ea8e388063356429e8eff029e00340154025803a056414d802f00020094790401f86ba00c4230801f006639dc0ba808a8067005c2308159053600bc000801f005602dc08d8f291e420124030401f86ba1ea400f4031803e3932017c01d1dba283c015802f1dc63b6c2018031025e39ba018cedb141e00ac0ad800f00e100be507802b005e3b5c01687cb1db600c477480331cde003c00e8edb00563b746f98861103e084c7734033803a3b7401687ef1dca1d3c7214031803a3b7401687ef1dca1014721402f805e0bf4737402f803a3b747218461141e05d4015c01d1e223c3c015829b00d613a472581071e31)) (q (ReplayFast.packedGroup 3 0x34001800b001239bc2458022801b00746af801d00023b1400d852a8007007400180011d8a006c76e8f01002237fc2c3800d0056054c78f400d803a1bfc001c0310002000c2c3804c8007001401580070036000c006819b1be50036002802b01de1392001c0070036001401580110005001e000804c800b000450480050032006c50040058032006c02c80a28007003c0778e6e8003000c000817c8007000c000802b02b20a6c01780dd004e018a001c01d000200840024001803a00040018dff00da028a001c01d018e00060038159053600bc006802b0026160c0778017000204dc6fb80031bf9005e00380130b06) (ReplayFast.packedGroup 1 0xe006c000800500560034001800908be05d469e80151a9d00266b380018002017c00d80050056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29539 : (runProg 6 (evenMask 217) (s29539,get4 s29539 0) p29539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h101 h115 h118 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29539 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1203 32),Z5184,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1980,Z6156,Z1980,Z1980⟩,⟨Z2833,(R (R Z7112 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,⟨Z1399,Z5360,Z1399,Z1399⟩,⟨Z2189,(R (R (R Z6464 u21 21) u85 85) u101 101),Z2189,Z2189⟩,⟨Z3103,(R (R (R Z7340 u21 21) u85 85) u122 122),Z3103,Z3103⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4681,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5624,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u101 101),(R Z6704 u122 122),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7645 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z967,Z4912,Z967,Z967⟩,⟨(R (R Z1791 u3 3) u51 51),Z5832,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z6869 u4 4) u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3514,(R Z7772 u101 101),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3816,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1242 96),Z5231,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2029 u101 101),(R (R Z6248 u21 21) u85 85),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2890 u118 118),(R Z7145 u101 101),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z471,Z4211,Z471,Z471⟩,⟨(R u32 Z1432 32),Z5414,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,(R (R Z6492 u21 21) u85 85),Z2228,Z2228⟩,⟨Z3150,(R (R Z7425 u21 21) u85 85),Z3150,Z3150⟩⟩,⟨⟨Z736,Z4751,Z736,Z736⟩,⟨(R u96 Z1607 96),Z5697,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R Z6746 u4 4),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R (R (R Z7661 u21 21) u85 85) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z1019,Z5059,Z1019,Z1019⟩,⟨Z1854,Z5870,Z1854,Z1854⟩,⟨Z2671,(R (R Z6975 u21 21) u85 85),Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨Z267,Z3848,Z267,Z267⟩,⟨(R (R Z1306 u73 73) u81 81),Z5266,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z6324,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R Z7206 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z557,Z4353,Z557,Z557⟩,⟨(R Z1487 u21 21),Z5491,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2254 48),(R Z6572 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R (R Z7503 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z777,Z4775,Z777,Z777⟩,⟨(R u96 Z1649 96),Z5746,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R Z6770 u4 4),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3418,(R (R Z7677 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z1875,(R Z5992 u4 4),Z1875,Z1875⟩,⟨(R u49 Z2698 49),(R Z7010 u101 101),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3641⟩⟩,⟨⟨⟨Z310,Z3870,Z310,Z310⟩,⟨(R (R Z1359 u74 74) u122 122),Z5304,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2145,(R Z6418 u101 101),Z2145,Z2145⟩,⟨(R Z3049 u115 115),(R Z7250 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z628,Z4535,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5557,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,(R Z6624 u101 101),Z2305,Z2305⟩,⟨Z3248,(R (R (R Z7573 u21 21) u85 85) u118 118),Z3248,Z3248⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4843,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1734 u2 2),Z5788,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2476 112),(R (R (R Z6823 u4 4) u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,(R (R Z7707 u101 101) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1167,Z5140,Z1167,Z1167⟩,⟨Z1930,(R Z6082 u118 118),Z1930,Z1930⟩,⟨Z2789,Z7066,Z2789,Z2789⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3763,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1212 32),Z5188,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1993,Z6164,Z1993,Z1993⟩,⟨(R Z2838 u115 115),(R (R Z7116 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z378 u4 4),Z4097,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1403,Z5374,Z1403,Z1403⟩,⟨Z2203,(R (R Z6471 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3108,(R Z7371 u101 101),Z3108,Z3108⟩⟩,⟨⟨Z678,Z4709,Z678,Z678⟩,⟨(R u32 Z1578 32),Z5658,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R Z6729 u4 4),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,(R (R (R Z7649 u21 21) u85 85) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4929,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u67 Z1809 67),Z5837,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R Z2574 u118 118) u122 122),(R (R (R Z6875 u4 4) u118 118) u122 122),(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,⟨Z3536,(R (R Z7788 u118 118) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z6272,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2934 113),Z7159,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4225,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5423,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,Z6528,Z2236,Z2236⟩,⟨Z3154,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3154,Z3154⟩⟩,⟨⟨Z740,Z4755,Z740,Z740⟩,⟨(R u32 Z1628 32),Z5705,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R (R Z6751 u4 4) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,(R (R (R Z7665 u21 21) u85 85) u101 101),Z3341,Z3341⟩⟩,⟨⟨Z1027,Z5063,Z1027,Z1027⟩,⟨Z1859,(R (R Z5906 u21 21) u85 85),Z1859,Z1859⟩,⟨(R Z2675 u115 115),(R (R (R Z6979 u21 21) u85 85) u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3613⟩⟩,⟨⟨⟨Z287,Z3855,Z287,Z287⟩,⟨Z1316,Z5274,Z1316,Z1316⟩,⟨Z2083,Z6364,Z2083,Z2083⟩,⟨Z3018,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z568,Z4389,Z568,Z568⟩,⟨Z1499,Z5524,Z1499,Z1499⟩,⟨(R u48 Z2261 48),Z6586,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3207 u122 122),(R (R (R Z7507 u21 21) u85 85) u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4799,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5757,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R Z6784 u4 4),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3430,(R (R (R Z7681 u21 21) u85 85) u118 118),Z3430,Z3430⟩⟩,⟨⟨Z1115,Z5100,Z1115,Z1115⟩,⟨Z1886,(R (R Z6012 u4 4) u118 118),Z1886,Z1886⟩,⟨Z2742,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2742,Z2742⟩,Z3647⟩⟩,⟨⟨⟨Z320,Z3876,Z320,Z320⟩,⟨Z1374,Z5308,Z1374,Z1374⟩,⟨Z2154,(R Z6440 u122 122),Z2154,Z2154⟩,⟨Z3054,(R (R (R Z7284 u74 74) u118 118) u122 122),Z3054,Z3054⟩⟩,⟨⟨Z638,Z4585,Z638,Z638⟩,⟨(R u96 Z1546 96),Z5564,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,(R Z6664 u122 122),Z2312,Z2312⟩,⟨Z3255,(R (R Z7577 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨Z927,Z4860,Z927,Z927⟩,⟨Z1749,Z5803,Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R (R (R Z6827 u4 4) u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3493,(R Z7725 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1181,Z5145,Z1181,Z1181⟩,⟨Z1941,Z6108,Z1941,Z1941⟩,⟨Z2807,(R Z7074 u101 101),Z2807,Z2807⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3769,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1219 32),Z5203,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R Z6212 u74 74),Z2021,Z2021⟩,⟨Z2844,(R Z7123 u118 118),Z2844,Z2844⟩⟩,⟨⟨Z383,Z4153,Z383,Z383⟩,⟨(R u32 Z1418 32),Z5388,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2208,Z2208⟩,⟨(R Z3126 u57 57),(R Z7375 u101 101),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z695,Z4721,Z695,Z695⟩,⟨(R u96 Z1599 96),Z5679,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R Z6737 u4 4),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,(R (R Z7653 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z993,Z5001,Z993,Z993⟩,⟨Z1821,Z5857,Z1821,Z1821⟩,⟨Z2647,(R Z6924 u101 101),Z2647,Z2647⟩,⟨Z3555,(R (R Z7805 u101 101) u122 122),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3828,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5258,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),(R Z6284 u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,(R Z7163 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z518,Z4249,Z518,Z518⟩,⟨(R u96 Z1457 96),Z5459,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2240,Z6548,Z2240,Z2240⟩,⟨Z3158,(R (R Z7433 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z747,Z4760,Z747,Z747⟩,⟨(R u32 Z1636 32),Z5720,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6756 u4 4) u74 74) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3385,(R (R Z7669 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z1031,Z5067,Z1031,Z1031⟩,⟨Z1865,(R Z5960 u4 4),Z1865,Z1865⟩,⟨(R Z2679 u115 115),(R Z6993 u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3860,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨Z2110,Z6400,Z2110,Z2110⟩,⟨Z3031,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R Z612 u74 74),Z4445,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1513 u85 85),Z5537,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2275 112),(R Z6606 u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3224,Z7513,Z3224,Z3224⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4807,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5764,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R Z6812 u4 4),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3437,(R (R (R Z7685 u21 21) u85 85) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z1133,Z5106,Z1133,Z1133⟩,⟨Z1893,(R Z6026 u4 4),Z1893,Z1893⟩,⟨Z2749,(R Z7047 u74 74),Z2749,Z2749⟩,Z3654⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3881,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1382,Z5332,Z1382,Z1382⟩,⟨Z2162,(R (R Z6454 u21 21) u85 85),Z2162,Z2162⟩,⟨Z3067,(R (R Z7332 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z647,Z4615,Z647,Z647⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2319,(R Z6675 u118 118),Z2319,Z2319⟩,⟨Z3261,(R (R Z7636 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4873,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5812,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R (R Z6834 u4 4) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R Z7747 u101 101),Z3500,Z3500⟩⟩,⟨⟨Z1194,Z5157,Z1194,Z1194⟩,⟨Z1950,(R (R Z6124 u21 21) u85 85),Z1950,Z1950⟩,⟨Z2815,(R (R Z7083 u21 21) u85 85),Z2815,Z2815⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3793,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1235 96),Z5224,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2025 u101 101),Z6244,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2866,(R Z7129 u101 101),Z2866,Z2866⟩⟩,⟨⟨Z398,Z4197,Z398,Z398⟩,⟨(R u32 Z1425 32),Z5404,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R (R (R Z6483 u21 21) u85 85) u122 122),Z2218,Z2218⟩,⟨Z3141,(R Z7390 u118 118),Z3141,Z3141⟩⟩,⟨⟨(R Z718 u74 74),Z4733,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1603 96),Z5686,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z6742 u4 4),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R (R (R Z7657 u21 21) u85 85) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R Z1015 u4 4),Z5053,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1846,Z5862,Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6971 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3564,(R (R Z7834 u118 118) u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R (R Z1301 u73 73) u81 81),Z5262,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4305,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1476,Z5480,Z1476,Z1476⟩,⟨(R u48 Z2247 48),(R Z6560 u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,(R (R Z7463 u101 101) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z772,Z4767,Z772,Z772⟩,⟨(R u96 Z1645 96),Z5738,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6761 u4 4) u74 74) u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R (R (R Z7673 u21 21) u85 85) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z1038,Z5071,Z1038,Z1038⟩,⟨Z1869,(R (R (R Z5981 u4 4) u21 21) u85 85),Z1869,Z1869⟩,⟨(R u49 Z2686 49),(R Z7001 u101 101),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3632⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3864,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1338,Z5291,Z1338,Z1338⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6404 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3041,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z618,Z4489,Z618,Z618⟩,⟨(R u32 Z1521 32),Z5547,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R Z6614 u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3233,(R (R Z7569 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z883,Z4817,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5778,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2472 112),(R (R (R Z6819 u4 4) u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,(R Z7697 u101 101),Z3452,Z3452⟩⟩,⟨⟨(R Z1147 u118 118),Z5122,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1924,(R (R Z6054 u21 21) u85 85),Z1924,Z1924⟩,⟨(R Z2756 u50 50),(R Z7060 u101 101),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3661⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3981,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z6460 u21 21) u85 85),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3086,(R (R Z7336 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4649,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z5597,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,(R Z6684 u118 118),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7641 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z958 u51 51),Z4903,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1786 u51 51),Z5816,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6857 u4 4) u101 101),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3506,(R Z7759 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R Z1198 u85 85),Z5172,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z1974 u101 101) u118 118),Z6136,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2822,(R (R Z7108 u21 21) u85 85),Z2822,Z2822⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1206 32),Z5185,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1989,(R Z6158 u122 122),Z1989,Z1989⟩,⟨(R Z2834 u115 115),(R (R (R Z7113 u21 21) u85 85) u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z374 u4 4),Z4053,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1400,Z5362,Z1400,Z1400⟩,⟨Z2191,(R (R Z6465 u21 21) u85 85),Z2191,Z2191⟩,⟨(R Z3104 u122 122),(R (R Z7341 u21 21) u85 85),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z671,Z4685,Z671,Z671⟩,⟨(R u32 Z1575 32),Z5628,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u101 101),(R Z6708 u122 122),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7646 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u67 Z968 67),Z4916,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1796,Z5833,Z1796,Z1796⟩,⟨(R u113 Z2551 113),(R Z6870 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3515,(R (R Z7773 u101 101) u122 122),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3820,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1244 96),Z5236,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6252,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),(R Z7146 u101 101),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z472,Z4213,Z472,Z472⟩,⟨(R u96 Z1440 96),Z5416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,(R Z6504 u101 101),Z2229,Z2229⟩,⟨Z3151,(R (R (R Z7426 u21 21) u85 85) u101 101),Z3151,Z3151⟩⟩,⟨⟨Z737,Z4752,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5702,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R (R Z6748 u4 4) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R (R (R (R Z7662 u21 21) u85 85) u101 101) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z1022,Z5060,Z1022,Z1022⟩,⟨Z1856,Z5871,Z1856,Z1856⟩,⟨Z2672,(R (R Z6976 u21 21) u85 85),Z2672,Z2672⟩,Z3591⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3849,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1307,Z5267,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u67 Z558 67),Z4357,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R Z1488 u21 21),Z5501,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2255 48),Z6580,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R (R (R Z7504 u21 21) u85 85) u101 101),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4776,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5747,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R Z6773 u4 4),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3420,(R (R (R Z7678 u21 21) u85 85) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z1108,Z5093,Z1108,Z1108⟩,⟨Z1879,(R Z5996 u4 4),Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z7022 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3642⟩⟩,⟨⟨⟨Z314,Z3871,Z314,Z314⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨Z2146,Z6424,Z2146,Z2146⟩,⟨(R Z3050 u115 115),(R (R Z7265 u74 74) u101 101),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z632,Z4541,Z632,Z632⟩,⟨(R u32 Z1533 32),Z5558,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,(R Z6628 u101 101),Z2308,Z2308⟩,⟨Z3250,(R (R Z7574 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨Z920,Z4846,Z920,Z920⟩,⟨(R (R Z1735 u2 2) u50 50),Z5792,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),(R (R (R (R Z6824 u4 4) u21 21) u85 85) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3467,(R Z7718 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z1172 u21 21),Z5142,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1931,(R Z6084 u118 118),Z1931,Z1931⟩,⟨Z2795,(R (R Z7070 u21 21) u85 85),Z2795,Z2795⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3764,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1215 32),Z5189,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1996,Z6166,Z1996,Z1996⟩,⟨(R Z2839 u115 115),(R (R Z7117 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z379 u4 4),Z4109,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1407,Z5376,Z1407,Z1407⟩,⟨Z2204,(R (R Z6472 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3109,(R (R Z7372 u101 101) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z679,Z4713,Z679,Z679⟩,⟨(R u32 Z1580 32),Z5668,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R (R Z6731 u4 4) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,(R (R Z7650 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z989,Z4932,Z989,Z989⟩,⟨(R (R Z1812 u97 97) u115 115),Z5848,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2628,(R (R Z6889 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3540,(R Z7789 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3825,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1255,Z5253,Z1255,Z1255⟩,⟨(R u48 Z2041 48),(R Z6274 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),(R Z7160 u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4229,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5427,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,Z6536,Z2237,Z2237⟩,⟨Z3155,(R (R Z7430 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z741,Z4756,Z741,Z741⟩,⟨(R u32 Z1629 32),Z5706,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R (R (R Z7666 u21 21) u85 85) u101 101),Z3372,Z3372⟩⟩,⟨⟨Z1028,Z5064,Z1028,Z1028⟩,⟨Z1860,(R (R Z5907 u21 21) u85 85),Z1860,Z1860⟩,⟨(R Z2676 u115 115),(R (R Z6981 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3614⟩⟩,⟨⟨⟨Z288,Z3856,Z288,Z288⟩,⟨Z1317,Z5277,Z1317,Z1317⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6372 u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z4405,Z588,Z588⟩,⟨Z1504,Z5526,Z1504,Z1504⟩,⟨(R u112 Z2269 112),Z6588,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7508 u21 21) u85 85),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4801,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5758,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R Z6787 u4 4),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3433,(R (R (R Z7682 u21 21) u85 85) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R Z1116 u21 21),Z5101,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1887,(R Z6016 u4 4),Z1887,Z1887⟩,⟨Z2743,(R Z7042 u74 74),Z2743,Z2743⟩,Z3649⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3878,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1375,Z5309,Z1375,Z1375⟩,⟨Z2155,Z6444,Z2155,Z2155⟩,⟨Z3055,(R (R Z7285 u74 74) u118 118),Z3055,Z3055⟩⟩,⟨⟨(R Z640 u9 9),Z4605,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1547 96),Z5574,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z6668,Z2313,Z2313⟩,⟨Z3257,(R (R Z7633 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4865,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1750,Z5805,Z1750,Z1750⟩,⟨(R u112 Z2481 112),(R (R (R Z6828 u4 4) u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3495,(R Z7733 u101 101),Z3495,Z3495⟩⟩,⟨⟨Z1184,Z5146,Z1184,Z1184⟩,⟨Z1943,(R (R Z6121 u21 21) u85 85),Z1943,Z1943⟩,⟨(R Z2808 u51 51),Z7076,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3771,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1221 32),Z5211,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2022,(R (R Z6214 u74 74) u118 118),Z2022,Z2022⟩,⟨Z2862,Z7124,Z2862,Z2862⟩⟩,⟨⟨Z391,Z4171,Z391,Z391⟩,⟨(R u32 Z1419 32),Z5389,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,(R (R Z6478 u21 21) u85 85),Z2209,Z2209⟩,⟨(R Z3127 u57 57),(R Z7376 u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z697,Z4725,Z697,Z697⟩,⟨(R u96 Z1600 96),Z5681,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R Z6738 u4 4),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,(R (R Z7654 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z1010 u4 4),Z5007,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1843 u4 4),Z5858,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2648,(R (R Z6934 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3559,(R (R Z7808 u101 101) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3829,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1281,Z5259,Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z6288,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,(R (R Z7164 u118 118) u122 122),Z2959,Z2959⟩⟩,⟨⟨Z519,Z4253,Z519,Z519⟩,⟨(R u96 Z1458 96),Z5464,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2241,(R Z6550 u118 118),Z2241,Z2241⟩,⟨Z3163,(R Z7445 u101 101),Z3163,Z3163⟩⟩,⟨⟨Z748,Z4762,Z748,Z748⟩,⟨(R u32 Z1642 32),Z5724,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R (R Z6758 u4 4) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,(R (R (R Z7670 u21 21) u85 85) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z1034,Z5068,Z1034,Z1034⟩,⟨Z1866,(R (R Z5964 u4 4) u74 74),Z1866,Z1866⟩,⟨Z2680,Z6994,Z2680,Z2680⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3861,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1329,Z5286,Z1329,Z1329⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6401 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3032,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R Z614 u74 74),Z4457,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1514 u85 85),Z5540,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2279 112),(R Z6608 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3226,(R Z7536 u122 122),Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4810,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1658 96),Z5765,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R (R Z6813 u4 4) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3439,(R (R (R Z7686 u21 21) u85 85) u122 122),Z3439,Z3439⟩⟩,⟨⟨Z1138,Z5107,Z1138,Z1138⟩,⟨Z1894,(R Z6034 u74 74),Z1894,Z1894⟩,⟨Z2750,(R (R Z7048 u74 74) u118 118),Z2750,Z2750⟩,Z3656⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3883,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1383,Z5336,Z1383,Z1383⟩,⟨Z2164,(R (R Z6456 u21 21) u85 85),Z2164,Z2164⟩,⟨Z3075,(R (R Z7333 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z648,Z4633,Z648,Z648⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,(R Z6676 u118 118),Z2327,Z2327⟩,⟨Z3262,(R (R (R Z7638 u21 21) u85 85) u118 118),Z3262,Z3262⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4875,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5813,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6835 u4 4),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,(R Z7749 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R Z1195 u85 85),Z5160,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨Z2816,(R (R Z7095 u21 21) u85 85),Z2816,Z2816⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3794,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u96 Z1236 96),Z5225,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u101 101),(R (R Z6245 u21 21) u85 85),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2872,Z7131,Z2872,Z2872⟩⟩,⟨⟨Z403,Z4201,Z403,Z403⟩,⟨(R u32 Z1426 32),Z5405,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,(R (R (R Z6484 u21 21) u85 85) u122 122),Z2219,Z2219⟩,⟨Z3145,Z7394,Z3145,Z3145⟩⟩,⟨⟨(R Z720 u74 74),Z4736,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1604 96),Z5692,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R (R Z6743 u4 4) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,(R (R Z7658 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z1016,Z5056,Z1016,Z1016⟩,⟨Z1847,Z5864,Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6972 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3566,(R (R Z7843 u118 118) u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z261,Z3842,Z261,Z261⟩,⟨(R Z1302 u81 81),Z5263,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7183 u74 74) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4309,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1479,Z5484,Z1479,Z1479⟩,⟨(R u48 Z2248 48),Z6564,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,(R (R Z7489 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z773,Z4769,Z773,Z773⟩,⟨(R u96 Z1646 96),Z5743,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R (R Z6762 u4 4) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R (R Z7674 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z1039,Z5072,Z1039,Z1039⟩,⟨Z1870,(R (R (R Z5982 u4 4) u21 21) u85 85),Z1870,Z1870⟩,⟨(R u49 Z2687 49),(R Z7004 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3635⟩⟩,⟨⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R Z1354 u74 74),Z5292,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,⟨Z3044,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z621,Z4501,Z621,Z621⟩,⟨(R u32 Z1522 32),Z5548,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6616 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,(R (R (R Z7570 u21 21) u85 85) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z894,Z4821,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5784,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2473 112),(R (R (R Z6820 u4 4) u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,(R Z7700 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z1925,(R (R Z6056 u21 21) u85 85),Z1925,Z1925⟩,⟨(R Z2757 u50 50),Z7062,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3663⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3993,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1395,Z5355,Z1395,Z1395⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R (R Z6461 u21 21) u85 85) u101 101),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3087,(R (R Z7337 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4657,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,(R Z6686 u118 118),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7642 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4904,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1787 u3 3),Z5819,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2507 113),(R (R Z6859 u4 4) u101 101),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3508,(R Z7769 u101 101),Z3508,Z3508⟩⟩,⟨⟨Z1199,Z5173,Z1199,Z1199⟩,⟨(R Z1976 u118 118),(R Z6140 u101 101),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2823,(R (R Z7109 u21 21) u85 85),Z2823,Z2823⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3761,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1209 32),Z5186,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6162,Z1990,Z1990⟩,⟨(R Z2835 u115 115),(R (R Z7114 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z375 u4 4),Z4085,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨Z2198,(R (R Z6466 u21 21) u85 85),Z2198,Z2198⟩,⟨Z3105,(R (R Z7342 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z676,Z4689,Z676,Z676⟩,⟨(R u32 Z1576 32),Z5649,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2344,(R (R (R Z6719 u4 4) u21 21) u85 85),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7647 u21 21) u85 85) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u67 Z970 67),Z4923,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u67 Z1798 67),Z5834,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2552 113),(R Z6872 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,(R Z7777 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3821,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1245 96),Z5242,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),(R Z6262 u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2930 113),Z7154,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z4217,Z475,Z475⟩,⟨(R u96 Z1444 96),Z5417,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,(R Z6516 u118 118),Z2231,Z2231⟩,⟨Z3152,(R (R Z7427 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨Z738,Z4753,Z738,Z738⟩,⟨Z1624,Z5703,Z1624,Z1624⟩,⟨(R u112 Z2387 112),(R (R Z6749 u4 4) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R (R (R Z7663 u21 21) u85 85) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z1024,Z5061,Z1024,Z1024⟩,⟨Z1857,Z5872,Z1857,Z1857⟩,⟨Z2673,(R (R (R Z6977 u21 21) u85 85) u118 118),Z2673,Z2673⟩,Z3594⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3852,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1312,Z5269,Z1312,Z1312⟩,⟨(R u112 Z2073 112),Z6360,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R (R Z7222 u74 74) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z561 u73 73),Z4361,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1490 u21 21),Z5505,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),(R Z6582 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3205 u118 118) u122 122),(R (R Z7505 u21 21) u85 85),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4779,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5748,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6781 u4 4) u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),Z3424,Z3424⟩⟩,⟨⟨Z1113,Z5094,Z1113,Z1113⟩,⟨Z1880,(R (R Z6000 u4 4) u101 101),Z1880,Z1880⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R Z7028 u118 118) u122 122),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,Z3644⟩⟩,⟨⟨⟨Z315,Z3874,Z315,Z315⟩,⟨Z1362,Z5306,Z1362,Z1362⟩,⟨Z2151,(R Z6432 u118 118),Z2151,Z2151⟩,⟨(R Z3051 u115 115),(R (R (R Z7267 u74 74) u101 101) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z633,Z4577,Z633,Z633⟩,⟨(R u32 Z1534 32),Z5561,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,(R Z6636 u118 118),Z2310,Z2310⟩,⟨Z3252,(R (R (R Z7575 u21 21) u85 85) u122 122),Z3252,Z3252⟩⟩,⟨⟨Z922,Z4848,Z922,Z922⟩,⟨(R (R Z1736 u2 2) u50 50),Z5794,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),(R (R (R Z6825 u4 4) u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R Z7723 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z1173,Z5143,Z1173,Z1173⟩,⟨Z1932,(R Z6090 u122 122),Z1932,Z1932⟩,⟨Z2796,Z7072,Z2796,Z2796⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3765,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1216 32),Z5192,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2010,Z2010⟩,⟨Z2840,(R Z7120 u101 101),Z2840,Z2840⟩⟩,⟨⟨Z380,Z4121,Z380,Z380⟩,⟨Z1408,Z5381,Z1408,Z1408⟩,⟨Z2205,(R (R (R Z6474 u21 21) u85 85) u118 118),Z2205,Z2205⟩,⟨Z3115,(R Z7373 u101 101),Z3115,Z3115⟩⟩,⟨⟨Z680,Z4715,Z680,Z680⟩,⟨(R u32 Z1581 32),Z5669,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R Z6732 u4 4),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R (R Z7651 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z990,Z4957,Z990,Z990⟩,⟨Z1818,Z5849,Z1818,Z1818⟩,⟨Z2645,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2645,Z2645⟩,⟨Z3542,(R (R Z7798 u101 101) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5255,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2044 48),Z6280,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2937 113),Z7161,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4241,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5430,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,(R Z6538 u101 101),Z2238,Z2238⟩,⟨Z3156,(R (R (R Z7431 u21 21) u85 85) u122 122),Z3156,Z3156⟩⟩,⟨⟨Z742,Z4757,Z742,Z742⟩,⟨(R u32 Z1631 32),Z5707,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2402 48),(R (R Z6754 u4 4) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,(R (R Z7667 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z1029,Z5065,Z1029,Z1029⟩,⟨Z1863,(R Z5942 u122 122),Z1863,Z1863⟩,⟨(R Z2677 u115 115),(R Z6984 u101 101),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3615⟩⟩,⟨⟨⟨Z289,Z3858,Z289,Z289⟩,⟨Z1321,Z5280,Z1321,Z1321⟩,⟨(R (R Z2108 u9 9) u57 57),Z6380,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z590 u4 4),Z4417,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1505,Z5529,Z1505,Z1505⟩,⟨(R u112 Z2273 112),(R Z6602 u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R (R Z7509 u21 21) u85 85) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4804,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5759,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z6794 u4 4) u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3434,(R (R Z7683 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R Z1119 u21 21),Z5103,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1891,(R (R Z6020 u4 4) u122 122),Z1891,Z1891⟩,⟨Z2744,(R Z7043 u74 74),Z2744,Z2744⟩,Z3651⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3879,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨Z2156,(R (R Z6450 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3056,(R (R Z7308 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨(R Z643 u9 9),Z4609,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1548 96),Z5576,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z6670,Z2314,Z2314⟩,⟨Z3259,(R (R Z7634 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R Z931 u81 81),Z4868,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5810,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z6831 u4 4) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3496,(R Z7741 u101 101),Z3496,Z3496⟩⟩,⟨⟨Z1192,Z5147,Z1192,Z1192⟩,⟨Z1946,(R (R Z6122 u21 21) u85 85),Z1946,Z1946⟩,⟨(R Z2810 u51 51),(R Z7077 u118 118),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3773,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1229 96),Z5213,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2023,(R (R Z6216 u74 74) u118 118),Z2023,Z2023⟩,⟨Z2864,Z7126,Z2864,Z2864⟩⟩,⟨⟨Z392,Z4177,Z392,Z392⟩,⟨(R u32 Z1420 32),Z5393,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,(R (R Z6480 u21 21) u85 85),Z2212,Z2212⟩,⟨(R Z3130 u57 57),(R Z7383 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z705,Z4729,Z705,Z705⟩,⟨(R u96 Z1601 96),Z5683,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R Z6739 u4 4),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,(R (R (R Z7655 u21 21) u85 85) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z1012 u4 4),Z5028,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R Z1844 u4 4),Z5859,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6947 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3560,(R (R Z7811 u101 101) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1284,Z5260,Z1284,Z1284⟩,⟨(R u48 Z2050 48),Z6290,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,(R Z7167 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z522,Z4285,Z522,Z522⟩,⟨Z1466,Z5473,Z1466,Z1466⟩,⟨Z2242,(R Z6552 u118 118),Z2242,Z2242⟩,⟨Z3165,Z7446,Z3165,Z3165⟩⟩,⟨⟨Z749,Z4763,Z749,Z749⟩,⟨(R u96 Z1643 96),Z5727,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z6759 u4 4) u74 74) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R (R Z7671 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1036,Z5069,Z1036,Z1036⟩,⟨Z1867,(R Z5968 u4 4),Z1867,Z1867⟩,⟨Z2681,(R Z6996 u118 118),Z2681,Z2681⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3862,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1333,Z5287,Z1333,Z1333⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6402 u21 21) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3035,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z616,Z4477,Z616,Z616⟩,⟨(R Z1516 u85 85),Z5541,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2280 112),(R (R Z6610 u101 101) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3229,(R (R Z7567 u21 21) u85 85),Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4812,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5775,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2466 48),(R Z6816 u4 4),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,(R (R Z7687 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5110,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1896,Z6040,Z1896,Z1896⟩,⟨Z2754,(R (R Z7056 u21 21) u85 85),Z2754,Z2754⟩,Z3658⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3885,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1388,Z5337,Z1388,Z1388⟩,⟨Z2167,(R (R Z6457 u21 21) u85 85),Z2167,Z2167⟩,⟨Z3077,(R (R Z7334 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z654,Z4641,Z654,Z654⟩,⟨(R u96 Z1558 96),Z5585,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,(R (R Z6678 u118 118) u122 122),Z2328,Z2328⟩,⟨Z3264,(R (R Z7639 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z936,Z4878,Z936,Z936⟩,⟨Z1765,Z5814,Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R Z6846 u4 4),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3503,Z7753,Z3503,Z3503⟩⟩,⟨⟨(R Z1196 u85 85),Z5164,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1968,Z6132,Z1968,Z1968⟩,⟨Z2817,(R Z7099 u101 101),Z2817,Z2817⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3810,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1238 96),Z5227,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u101 101),(R (R Z6246 u21 21) u85 85),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2873,(R Z7132 u118 118),Z2873,Z2873⟩⟩,⟨⟨Z404,Z4205,Z404,Z404⟩,⟨(R u32 Z1430 32),Z5412,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R (R Z6488 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3146,(R (R Z7411 u21 21) u85 85),Z3146,Z3146⟩⟩,⟨⟨(R Z723 u74 74),Z4742,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1605 96),Z5694,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R Z6744 u4 4),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,(R (R Z7659 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1017,Z5057,Z1017,Z1017⟩,⟨Z1848,Z5865,Z1848,Z1848⟩,⟨Z2666,(R (R Z6973 u21 21) u85 85),Z2666,Z2666⟩,⟨Z3572,(R Z7845 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z262,Z3843,Z262,Z262⟩,⟨(R (R Z1304 u73 73) u81 81),Z5264,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6316,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z4333,Z548,Z548⟩,⟨Z1482,Z5486,Z1482,Z1482⟩,⟨(R u48 Z2249 48),Z6568,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R (R Z7501 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z774,Z4773,Z774,Z774⟩,⟨(R u96 Z1647 96),Z5744,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6767 u4 4) u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,(R (R (R Z7675 u21 21) u85 85) u122 122),Z3412,Z3412⟩⟩,⟨⟨Z1040,Z5077,Z1040,Z1040⟩,⟨Z1873,(R (R (R Z5983 u4 4) u21 21) u85 85),Z1873,Z1873⟩,⟨(R u49 Z2692 49),Z7005,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3637⟩⟩,⟨⟨⟨Z308,Z3868,Z308,Z308⟩,⟨(R Z1355 u122 122),Z5298,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2143,Z6412,Z2143,Z2143⟩,⟨(R Z3046 u115 115),(R Z7239 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z622,Z4509,Z622,Z622⟩,⟨(R u32 Z1523 32),Z5551,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R (R Z6620 u101 101) u122 122),Z2295,Z2295⟩,⟨Z3235,(R (R Z7571 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4822,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1712,Z5785,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R (R (R (R Z6821 u4 4) u21 21) u85 85) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R Z7702 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z1154,Z5133,Z1154,Z1154⟩,⟨Z1927,Z6062,Z1927,Z1927⟩,⟨(R Z2759 u50 50),Z7064,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3665⟩⟩,⟨⟨⟨Z346,Z4013,Z346,Z346⟩,⟨Z1397,Z5357,Z1397,Z1397⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R (R Z6462 u21 21) u85 85) u101 101),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z3100 u122 122),(R (R (R Z7338 u21 21) u85 85) u118 118),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4661,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1572,Z5608,Z1572,Z1572⟩,⟨Z2337,Z6696,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7643 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4906,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5825,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),(R (R (R Z6860 u4 4) u101 101) u122 122),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3510,(R Z7770 u101 101),Z3510,Z3510⟩⟩,⟨⟨(R Z1200 u85 85),Z5178,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨Z2827,(R (R (R Z7110 u21 21) u85 85) u101 101),Z2827,Z2827⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3762,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1210 32),Z5187,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1991,Z6163,Z1991,Z1991⟩,⟨(R Z2836 u115 115),(R (R (R Z7115 u21 21) u85 85) u122 122),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z377,Z4093,Z377,Z377⟩,⟨Z1402,Z5373,Z1402,Z1402⟩,⟨Z2200,(R (R Z6468 u21 21) u85 85),Z2200,Z2200⟩,⟨Z3107,(R Z7348 u118 118),Z3107,Z3107⟩⟩,⟨⟨Z677,Z4697,Z677,Z677⟩,⟨(R u32 Z1577 32),Z5652,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2345 u101 101),(R (R Z6723 u4 4) u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3317,(R (R Z7648 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u67 Z979 67),Z4926,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u67 Z1800 67),Z5836,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2558 113),(R Z6873 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,(R Z7787 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,⟨(R u96 Z1247 96),Z5247,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z6270,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2933 113),(R Z7158 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4221,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5422,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,(R Z6524 u122 122),Z2235,Z2235⟩,⟨Z3153,(R (R Z7428 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨Z739,Z4754,Z739,Z739⟩,⟨(R u32 Z1627 32),Z5704,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),(R (R Z6750 u4 4) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R (R (R (R Z7664 u21 21) u85 85) u101 101) u122 122),Z3339,Z3339⟩⟩,⟨⟨Z1025,Z5062,Z1025,Z1025⟩,⟨Z1858,Z5883,Z1858,Z1858⟩,⟨Z2674,(R (R Z6978 u21 21) u85 85),Z2674,Z2674⟩,Z3596⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3854,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1315,Z5272,Z1315,Z1315⟩,⟨(R u112 Z2076 112),Z6362,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z565,Z4381,Z565,Z565⟩,⟨Z1498,Z5508,Z1498,Z1498⟩,⟨(R u48 Z2260 48),(R Z6584 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3206 u118 118) u122 122),(R (R Z7506 u21 21) u85 85),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4790,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5749,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),(R Z6783 u4 4),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,(R (R (R Z7680 u21 21) u85 85) u118 118),Z3427,Z3427⟩⟩,⟨⟨Z1114,Z5097,Z1114,Z1114⟩,⟨Z1881,(R Z6008 u4 4),Z1881,Z1881⟩,⟨Z2736,(R Z7037 u74 74),Z2736,Z2736⟩,Z3645⟩⟩,⟨⟨⟨Z316,Z3875,Z316,Z316⟩,⟨Z1371,Z5307,Z1371,Z1371⟩,⟨Z2153,Z6436,Z2153,Z2153⟩,⟨Z3052,(R (R Z7283 u74 74) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z634,Z4581,Z634,Z634⟩,⟨(R u32 Z1535 32),Z5563,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,(R Z6656 u118 118),Z2311,Z2311⟩,⟨Z3254,(R (R Z7576 u21 21) u85 85),Z3254,Z3254⟩⟩,⟨⟨Z924,Z4854,Z924,Z924⟩,⟨(R (R Z1737 u2 2) u50 50),Z5798,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),(R (R (R (R Z6826 u4 4) u21 21) u85 85) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,(R (R Z7724 u118 118) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z1180,Z5144,Z1180,Z1180⟩,⟨Z1934,Z6100,Z1934,Z1934⟩,⟨Z2797,Z7073,Z2797,Z2797⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3767,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1218 32),Z5197,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2013,Z2013⟩,⟨Z2841,Z7122,Z2841,Z2841⟩⟩,⟨⟨Z382,Z4147,Z382,Z382⟩,⟨Z1411,Z5386,Z1411,Z1411⟩,⟨Z2207,(R (R (R Z6475 u21 21) u85 85) u118 118),Z2207,Z2207⟩,⟨Z3121,(R (R Z7374 u101 101) u122 122),Z3121,Z3121⟩⟩,⟨⟨Z694,Z4717,Z694,Z694⟩,⟨(R u32 Z1582 32),Z5671,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6736 u4 4) u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3321,(R (R (R Z7652 u21 21) u85 85) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z991,Z4971,Z991,Z991⟩,⟨Z1820,Z5852,Z1820,Z1820⟩,⟨Z2646,(R (R Z6920 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3553,(R (R Z7803 u101 101) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3827,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5257,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),(R Z6282 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2939 113),Z7162,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4245,Z512,Z512⟩,⟨(R u96 Z1452 96),Z5453,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,(R Z6540 u101 101),Z2239,Z2239⟩,⟨Z3157,(R (R Z7432 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z743,Z4759,Z743,Z743⟩,⟨(R u32 Z1632 32),Z5712,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R (R Z6755 u4 4) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3384,(R (R (R Z7668 u21 21) u85 85) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z1030,Z5066,Z1030,Z1030⟩,⟨Z1864,(R Z5956 u4 4),Z1864,Z1864⟩,⟨(R Z2678 u115 115),(R Z6987 u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3616⟩⟩,⟨⟨⟨Z293,Z3859,Z293,Z293⟩,⟨Z1324,Z5283,Z1324,Z1324⟩,⟨(R (R Z2109 u9 9) u57 57),Z6396,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7231 u21 21) u74 74) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z591 u4 4),Z4429,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1511,Z5531,Z1511,Z1511⟩,⟨(R u112 Z2274 112),(R Z6604 u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R (R Z7510 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4805,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5760,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z6806 u4 4) u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,(R (R Z7684 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨Z1121,Z5104,Z1121,Z1121⟩,⟨Z1892,(R Z6024 u4 4),Z1892,Z1892⟩,⟨Z2748,(R (R Z7045 u74 74) u101 101),Z2748,Z2748⟩,Z3652⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3880,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1380,Z5330,Z1380,Z1380⟩,⟨Z2159,(R (R Z6452 u21 21) u85 85),Z2159,Z2159⟩,⟨Z3066,(R (R Z7320 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨(R Z644 u9 9),Z4613,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1549 96),Z5581,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z6672,Z2315,Z2315⟩,⟨Z3260,(R (R (R Z7635 u21 21) u85 85) u101 101),Z3260,Z3260⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4870,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5811,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6833 u4 4),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3498,(R Z7744 u101 101),Z3498,Z3498⟩⟩,⟨⟨Z1193,Z5152,Z1193,Z1193⟩,⟨Z1948,(R (R Z6123 u21 21) u85 85),Z1948,Z1948⟩,⟨(R Z2813 u51 51),Z7078,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3774,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1232 96),Z5217,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u101 101),(R (R Z6224 u74 74) u122 122),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2865,Z7128,Z2865,Z2865⟩⟩,⟨⟨Z395,Z4189,Z395,Z395⟩,⟨(R u32 Z1424 32),Z5394,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R (R (R Z6482 u21 21) u85 85) u122 122),Z2217,Z2217⟩,⟨(R Z3131 u57 57),(R (R Z7389 u118 118) u122 122),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z706,Z4731,Z706,Z706⟩,⟨(R u96 Z1602 96),Z5684,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R (R Z6740 u4 4) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R (R Z7656 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R Z1014 u4 4),Z5052,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1845,Z5861,Z1845,Z1845⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6959 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3561,(R Z7833 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3831,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1287,Z5261,Z1287,Z1287⟩,⟨(R u112 Z2058 112),Z6300,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z7172,Z2965,Z2965⟩⟩,⟨⟨Z531,Z4301,Z531,Z531⟩,⟨Z1473,Z5478,Z1473,Z1473⟩,⟨(R u48 Z2243 48),Z6556,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3166,Z7452,Z3166,Z3166⟩⟩,⟨⟨Z771,Z4765,Z771,Z771⟩,⟨(R u96 Z1644 96),Z5732,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R (R Z6760 u4 4) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R (R Z7672 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z1037,Z5070,Z1037,Z1037⟩,⟨Z1868,(R Z5980 u4 4),Z1868,Z1868⟩,⟨(R u49 Z2682 49),Z6997,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3863,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1335,Z5289,Z1335,Z1335⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6403 u21 21) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3037,(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),Z3037,Z3037⟩⟩,⟨⟨(R Z617 u74 74),Z4485,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1520 32),Z5543,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R (R Z6612 u101 101) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,(R (R Z7568 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5776,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2471 48),(R (R (R Z6818 u4 4) u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3446,Z7693,Z3446,Z3446⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5116,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1897,Z6052,Z1897,Z1897⟩,⟨(R Z2755 u50 50),Z7057,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3660⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3886,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1390,Z5348,Z1390,Z1390⟩,⟨(R Z2183 u122 122),(R (R Z6458 u21 21) u85 85),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3078,(R (R (R Z7335 u21 21) u85 85) u101 101),Z3078,Z3078⟩⟩,⟨⟨Z660,Z4645,Z660,Z660⟩,⟨(R u96 Z1559 96),Z5586,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2331,(R (R Z6680 u118 118) u122 122),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7640 u21 21) u85 85) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z4900,Z941,Z941⟩,⟨Z1770,Z5815,Z1770,Z1770⟩,⟨(R u49 Z2501 49),(R Z6850 u4 4),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3505,(R Z7754 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z1197 u85 85),Z5167,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6134,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2821,(R (R Z7107 u21 21) u85 85),Z2821,Z2821⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3813,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1241 96),Z5230,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2028,(R (R Z6247 u21 21) u85 85),Z2028,Z2028⟩,⟨Z2876,Z7133,Z2876,Z2876⟩⟩,⟨⟨Z405,Z4209,Z405,Z405⟩,⟨(R u32 Z1431 32),Z5413,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,(R (R Z6490 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3147,(R (R Z7424 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z735,Z4743,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5695,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R (R Z6745 u4 4) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,(R (R (R Z7660 u21 21) u85 85) u101 101),Z3331,Z3331⟩⟩,⟨⟨Z1018,Z5058,Z1018,Z1018⟩,⟨Z1852,Z5869,Z1852,Z1852⟩,⟨Z2670,(R (R (R Z6974 u21 21) u85 85) u101 101),Z2670,Z2670⟩,⟨Z3574,(R (R Z7846 u118 118) u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z263,Z3847,Z263,Z263⟩,⟨(R (R Z1305 u73 73) u81 81),Z5265,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R Z6320 u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7203 u21 21) u74 74) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u67 Z555 67),Z4341,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1485,Z5487,Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R Z6570 u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R (R Z7502 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z775,Z4774,Z775,Z775⟩,⟨(R u96 Z1648 96),Z5745,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R Z6769 u4 4),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3417,(R (R Z7676 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z1041,Z5083,Z1041,Z1041⟩,⟨Z1874,(R Z5988 u4 4),Z1874,Z1874⟩,⟨(R u49 Z2693 49),(R Z7009 u101 101),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3639⟩⟩,⟨⟨⟨Z309,Z3869,Z309,Z309⟩,⟨(R (R Z1356 u74 74) u122 122),Z5303,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2144,Z6416,Z2144,Z2144⟩,⟨(R Z3047 u115 115),(R (R Z7243 u74 74) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z627,Z4529,Z627,Z627⟩,⟨(R u32 Z1530 32),Z5555,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,(R Z6622 u101 101),Z2304,Z2304⟩,⟨Z3236,(R (R Z7572 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4840,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1723,Z5787,Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R (R (R Z6822 u4 4) u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3463,(R Z7706 u101 101),Z3463,Z3463⟩⟩,⟨⟨Z1165,Z5137,Z1165,Z1165⟩,⟨Z1929,Z6064,Z1929,Z1929⟩,⟨Z2787,(R Z7065 u122 122),Z2787,Z2787⟩,Z3668⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4017,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1398,Z5359,Z1398,Z1398⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R (R Z6463 u21 21) u85 85) u101 101),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3101 u122 122),(R (R Z7339 u21 21) u85 85),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4665,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5621,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,Z6698,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7644 u21 21) u85 85) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4910,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5827,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2515 113),(R (R Z6861 u4 4) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R (R Z7771 u101 101) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z1201,Z5183,Z1201,Z1201⟩,⟨Z1978,(R Z6150 u118 118),Z1978,Z1978⟩,⟨Z2828,(R (R Z7111 u21 21) u85 85),Z2828,Z2828⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29539 ok29539)

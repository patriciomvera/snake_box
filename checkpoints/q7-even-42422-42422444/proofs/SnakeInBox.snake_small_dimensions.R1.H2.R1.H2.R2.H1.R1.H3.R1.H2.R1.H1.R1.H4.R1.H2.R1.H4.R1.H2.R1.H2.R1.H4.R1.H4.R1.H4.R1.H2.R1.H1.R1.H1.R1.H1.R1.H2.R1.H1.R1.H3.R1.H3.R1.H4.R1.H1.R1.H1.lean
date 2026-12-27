import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s26826 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 7379382255796850196496) (lf 2113546) (lf 2113546)) (node (lf 11879702671) (lf 9298276000423524368428) (lf 11879702671) (lf 11879702671)) (node (lf 16174948557) (lf 747687708901818404) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 6051225692985136201750) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113810124972175) (lf 7379508360984463310872) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 8043699252721969889338) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 6124949611188743929864) (lf 5973401685) (lf 5973401685)) (node (lf 2105473) (lf 8560036937906308562980) (lf 2105473) (lf 2105473))) (node (node (lf 50029859659787) (lf 9371846795140289593372) (lf 50029859659787) (lf 50029859659787)) (node (lf 1056831) (lf 1319041) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 7231799293808627335180) (lf 17114587355) (lf 17114587355)) (lf 3326245)) (node (node (lf 99517413531813) (lf 9298140884738121613342) (lf 99517413531813) (lf 99517413531813)) (node (lf 110514274869385) (lf 1157560353694859278) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 8560235084195285319694) (lf 136904835670185) (lf 136904835670185)) (lf 3490145))) (node (node (node (lf 1188989886728896521) (lf 6715371526736136437776) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703057) (lf 7896026217641687826484) (lf 7583703057) (lf 7583703057)) (node (lf 133605092909203) (lf 891803996489564198) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775456441) (lf 8560036930209727168534) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 97316511015049) (lf 6198817663272125448220) (lf 97316511015049) (lf 97316511015049)) (node (lf 8254873627) (lf 9372062984415078187066) (lf 8254873627) (lf 8254873627)) (node (lf 14564270233) (lf 127552476479496) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 9076743930354720194596) (lf 3285391) (lf 3285391))) (node (node (lf 981886983952629915) (lf 7895963155152276619294) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450145) (lf 891801246032773128) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 8560036924712169029644) (lf 1827025) (lf 1827025)) (lf 3277107)) (node (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181279243) (lf 15570575464) (lf 7181279243) (lf 7181279243)) (node (lf 62129722466349) (lf 10067214358) (lf 62129722466349) (lf 62129722466349)) (lf 3457393))) (node (node (node (lf 1812062219) (lf 9371846788543219826704) (lf 1812062219) (lf 1812062219)) (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 118761551708356) (lf 1157552660737228868) (lf 118761551708356) (lf 118761551708356)) (node (lf 67627146502203) (lf 7305649328194964455450) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1252047979033116695) (lf 6641584557038233780252) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107757) (lf 7896161338824648720460) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 9224110701968642834440) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326223) (lf 9076743931454231822374) (lf 3326223) (lf 3326223))) (node (node (lf 52228882915351) (lf 6863008537417445982238) (lf 52228882915351) (lf 52228882915351)) (node (lf 125907571875973) (lf 1157515273583230988) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 6051207674188580175886) (lf 1876163) (lf 1876163)) (lf 3260741)) (node (node (lf 92919941079177) (lf 9150503887250951602216) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315628109) (lf 1157533965952270358) (lf 7315628109) (lf 7315628109)) (node (lf 139653413453998) (lf 127554355527716) (lf 139653413453998) (lf 139653413453998)) (lf 3187075))) (node (node (node (lf 774704907479523460) (lf 6641539518842936737816) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633159703) (lf 9371900852629469298742) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 115455969345569) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389501021) (lf 9076680874462378754074) (lf 8389501021) (lf 8389501021))) (node (node (lf 10330573028833030774792) (lf 6863008536317934354460) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341879) (lf 9298140915524447191126) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 7231763265011608305676) (lf 16980353243) (lf 16980353243)) (node (lf 3244315) (lf 9076743949046417866822) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140627843104910) (lf 9150422816960100646942) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489772093634) (lf 725162012908371982) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 7748371179367729233934) (lf 16577781959) (lf 16577781959)) (lf 3490125)) (node (node (lf 1425580) (lf 7822230229749414133804) (lf 1425580) (lf 1425580)) (node (lf 13893165199) (lf 747686059164614682) (lf 13893165199) (lf 13893165199)) (node (lf 8389599285) (lf 137452107808836) (lf 8389599285) (lf 8389599285)) (lf 878300893987373086)))) (node (node (node (node (lf 9463472261) (lf 6862891436130552741904) (lf 9463472261) (lf 9463472261)) (node (lf 12819226767) (lf 8043618181331607306286) (lf 12819226767) (lf 12819226767)) (node (lf 16174948497) (lf 945846087204503585) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 8559982887014198624278) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113260302041231) (lf 7600878297068635340824) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622761) (lf 9298086856935755857978) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 7231763262812585050120) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 7305793448880598712356) (lf 1056881) (lf 1056881))) (node (node (lf 10404368998033204142090) (lf 9371900838335818137628) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564861) (lf 725157614459142152) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 7305604284502109274124) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 125905424130181) (lf 8855211866882985787432) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147913) (lf 17248206870) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 1044913186124136462) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195235))) (node (node (node (lf 110511187370117) (lf 7379481334988652527632) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686383) (lf 9371765743541136310324) (lf 16174686383) (lf 16174686383)) (node (lf 8929206032956583854226) (lf 1044926383820439590) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445854497302006923448) (lf 882787997585014806) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7674638256168252850312) (lf 6715326497336932417564) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001394393243) (lf 9150512912042392404040) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087635) (lf 5682272789415183171592) (lf 6376087635) (lf 6376087635)) (node (lf 3350935) (lf 1125990074984267812) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958042) (lf 7527046288075924013086) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1614019) (lf 1157552656710696968) (lf 1614019) (lf 1614019)) (node (lf 1810641) (lf 945832894810177548) (lf 1810641) (lf 1810641)) (lf 3473723)) (node (node (lf 126455515512999) (lf 7600896320263237877800) (lf 126455515512999) (lf 126455515512999)) (node (lf 7181393931) (lf 16509747233) (lf 7181393931) (lf 7181393931)) (node (lf 13429734148749316948012) (lf 91269800181786) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3178869))) (node (node (node (lf 42332338626571) (lf 8043708236831480463376) (lf 42332338626571) (lf 42332338626571)) (node (lf 434213) (lf 9371846809433940754486) (lf 434213) (lf 434213)) (node (lf 48934106587159) (lf 1126007669787672644) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578857147) (lf 9076536759274302636058) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 118209782161559) (lf 7527046286976412385308) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 8855419052257054507084) (lf 12685107357) (lf 12685107357)) (node (lf 1126020867820241050) (lf 747672312182259720) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490065) (lf 1107976775717978150) (lf 3490065) (lf 3490065))) (node (node (lf 52228882882575) (lf 8043600158137004769310) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412634141899923931268) (lf 891801246301208588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 133056343867586) (lf 7748308128972945932302) (lf 133056343867586) (lf 133056343867586)) (lf 3211591)) (node (node (lf 128104447402121) (lf 9298086847040151207976) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 1044923634303172630) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132188794928) (lf 107763280150566) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3391869))) (node (node (node (lf 918828892453707908) (lf 7526983234382605828120) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1107989974287311014) (lf 9298122883533751631926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804116164807) (lf 1157562557281550418) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468700348) (lf 9076689881661633511450) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 828750302635278472) (lf 8043600157037493141532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325111) (lf 9298276023513268551766) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 82472767504396) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 9224416987425234813010) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 9371846796239801221150) (lf 270365) (lf 270365)) (node (lf 1035945575865442498) (lf 738668412871671822) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642313) (lf 7305658328797149446158) (lf 66528037642313) (lf 66528037642313)) (lf 3227987)) (node (node (lf 59926403915789) (lf 9150404810258172526636) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 1157532866709061658) (lf 7583965263) (lf 7583965263)) (node (lf 204517485248564) (lf 135253218738246) (lf 204517485248564) (lf 204517485248564)) (lf 1116999922052169780)))) (node (node (node (node (lf 13221601413) (lf 6198817656675055681552) (lf 13221601413) (lf 13221601413)) (node (lf 12819226767) (lf 9150485876150976970798) (lf 12819226767) (lf 12819226767)) (node (lf 185823505580115) (lf 1157552658589745188) (lf 185823505580115) (lf 185823505580115)) (node (lf 9150697582724241866934) (lf 7231862349700968775702) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 8043618169236979400728) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 9371909862027747311674) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9224011622776840503304) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 9076680879959936892964) (lf 2105585) (lf 2105585))) (node (node (lf 120407194837147) (lf 9371927859933582409756) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105535) (lf 693629111620550664) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 9076491715581447454732) (lf 778329) (lf 778329)) (lf 3506473)) (node (node (lf 1026915284316102788) (lf 9371729708147047514152) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8560262142083443769540) (lf 11141390374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893035) (lf 9224480000436622770190) (lf 893035) (lf 893035)) (lf 3342691))) (node (node (node (lf 756688309946753156) (lf 7822239221555506102288) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879653521) (lf 9298077846437966217268) (lf 11879653521) (lf 11879653521)) (node (lf 6241820755) (lf 1107976778603741222) (lf 6241820755) (lf 6241820755)) (node (lf 69827377979483) (lf 9076689879462610255894) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14161240211) (lf 7600770212876601507868) (lf 14161240211) (lf 14161240211)) (node (lf 16845856923) (lf 8855419050058031251528) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 7748326140072920563720) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 882796793678037030) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 7527055295275178770462) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 1157562552315494408) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 91268994875406) (lf 2105561) (lf 2105561)) (lf 3440961)) (node (node (lf 26940786663461) (lf 9297996775047603634216) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188956170) (lf 16778535034) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16174932143) (lf 127553684439066) (lf 16174932143) (lf 16174932143)) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 9372080975723843518480) (lf 42334217805837) (lf 42334217805837)) (node (lf 12617949348) (lf 9150503894947532996662) (lf 12617949348) (lf 12617949348)) (node (lf 65426781003847) (lf 1157552660871446598) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663513274) (lf 7748380193164053757978) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 963857191877664914) (lf 6862972507520915324956) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 9298276018015710412876) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 9224317867551502254088) (lf 8389369947) (lf 8389369947)) (node (lf 3293463) (lf 945863681135755332) (lf 3293463) (lf 3293463))) (node (node (lf 86441664369572614550765582) (lf 9371765731446508404766) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 1157552656979132428) (lf 47834058006599) (lf 47834058006599)) (node (lf 127558718357668) (lf 9224047654872394416142) (lf 127558718357668) (lf 127558718357668)) (lf 3424585)) (node (node (lf 128105521160329) (lf 9298140890235679752232) (lf 128105521160329) (lf 128105521160329)) (node (lf 990906280989720716) (lf 1107974029086474262) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175145137) (lf 11140956198) (lf 16175145137) (lf 16175145137)) (lf 3359103))) (node (node (node (lf 25840603766799) (lf 6715371531134182948888) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220062870) (lf 9298239977124063477814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068439) (lf 1157562558757945448) (lf 135804653068439) (lf 135804653068439)) (node (lf 115457138711704186634616894) (lf 1044919783193903130) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878685320454280) (lf 7600896313666168111132) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 9298276025712291807322) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 107761535320076) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 1126027458379612264) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 9298077834343338311710) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 1157532865903755278) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551554600) (lf 9076545759876487626766) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359063)) (node (node (lf 12684992677) (lf 9371846803936382615596) (lf 12684992677) (lf 12684992677)) (node (lf 7583965257) (lf 1157540563290570778) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 135254024044626) (lf 69827109511255) (lf 69827109511255)) (lf 1144021519950659638)))) (node (node (node (node (lf 40133852274697) (lf 7526983229984559317008) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 9371909855430677545006) (lf 7583703087) (lf 7583703087)) (node (lf 133605361361107) (lf 1125990077601628196) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147481) (lf 9076536757075279380502) (lf 8121147481) (lf 8121147481))) (node (node (lf 82209907429036952849072136) (lf 9150503878454858579992) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254890043) (lf 9371927876426256826426) (lf 8254890043) (lf 8254890043)) (node (lf 14564368585) (lf 91268592222216) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 9076689887159191650340) (lf 3219847) (lf 3219847))) (node (node (lf 120409073901723) (lf 6641584558137745408030) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105533) (lf 738678858701897736) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 738667311950757900) (lf 1056857) (lf 1056857)) (lf 3506479)) (node (node (lf 1324087980348211239) (lf 9150395800859894513704) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7181295693) (lf 13288874054) (lf 7181295693) (lf 7181295693)) (node (lf 68726792478765) (lf 107762206408726) (lf 68726792478765) (lf 68726792478765)) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 8043618164838932889616) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3959873589) (lf 9298140896832749518900) (lf 3959873589) (lf 3959873589)) (node (lf 121510330785989) (lf 891820489163980868) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731871803) (lf 1125982378402873366) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 8855148809891132719132) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 9372026963314640552008) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139035) (lf 9224065665972369047560) (lf 138003542139035) (lf 138003542139035)) (node (lf 3244301) (lf 8560181054193896308774) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853224588) (lf 7822230222052832739358) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521466949) (lf 725162012774154252) (lf 178126521466949) (lf 178126521466949)) (node (lf 9445732885817342951584) (lf 127552879132686) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 57727112241161) (lf 8043681228427855724584) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529805) (lf 738678859641421846) (lf 7315529805) (lf 7315529805)) (node (lf 139654084739278) (lf 91270471270436) (lf 139654084739278) (lf 139654084739278)) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 7526974227183351070744) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309031) (lf 9150512902146787754038) (lf 4228309031) (lf 4228309031)) (node (lf 65427317907479) (lf 1157560357452955718) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 7305793443383040573466) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 7822230220953321111580) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 9372062995410194464846) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 78074720927756) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 9224416979728653418564) (lf 3473689) (lf 3473689))) (node (node (lf 105014031999119) (lf 7822257243650597011486) (lf 105014031999119) (lf 105014031999119)) (node (lf 179226167279687) (lf 1125988426924900364) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638257831) (lf 693632415188598798) (lf 15638257831) (lf 15638257831)) (lf 3244363)) (node (node (lf 8560118009301034107016) (lf 9298275998224501112872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12322848423588720590862) (lf 738675003700289562) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16577880275) (lf 115461874925636) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 43433863667727) (lf 7527046284777389129752) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 9372080996614564446262) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 141304022384748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114816703) (lf 9224480007033692536858) (lf 17114816703) (lf 17114816703))) (node (node (lf 50029859676187) (lf 9150422815860589019164) (lf 50029859676187) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 9372063014101892137072) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6375989279) (lf 9396125708) (lf 6375989279) (lf 6375989279)) (lf 3178789)) (node (node (lf 1315079681447624741) (lf 9150548917749667250206) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485861384) (lf 1157552657113350158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899593) (lf 9076680867865308987406) (lf 136904835899593) (lf 136904835899593)) (lf 3375457)) (node (node (lf 1433647) (lf 9371900847131911159852) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 141297579819034) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923153974) (lf 137454523727976) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 1117009268907638868))))) (node (node (node (node (node (lf 1204357) (lf 7526956208386795044880) (lf 1204357) (lf 1204357)) (node (lf 1450159) (lf 9372080991117006307372) (lf 1450159) (lf 1450159)) (node (lf 14027432081) (lf 882795691481792545) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 6125012669280108625942) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198713999) (lf 7896017195049270280216) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 9298077849736501100602) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 78074452492296) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 747687705345048612) (lf 1056895) (lf 1056895))) (node (node (lf 50031738740763) (lf 7822338307344378200092) (lf 50031738740763) (lf 50031738740763)) (node (lf 499769) (lf 141301337702433) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 6051225687487578062860) (lf 14967070879) (lf 14967070879)) (lf 3162407)) (node (node (lf 95119098552453) (lf 9371927861033094037534) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 1125988427059118094) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 945833994321805326) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795))) (node (node (node (lf 1188989886728962057) (lf 7379454313390888255504) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702701) (lf 8855256909476329340980) (lf 11879702701) (lf 11879702701)) (node (lf 8929206034056162730178) (lf 1157533967026012198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775325369) (lf 747680008763654166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 97316510998665) (lf 6346391615862070296604) (lf 97316510998665) (lf 97316510998665)) (node (lf 11585104751533025091610) (lf 9372080998813587701818) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 9127690248) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 9224317882944665042980) (lf 3293443) (lf 3293443))) (node (node (lf 981886983818403986) (lf 8043537107742221467678) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105521) (lf 945844441561317384) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 747674511205515276) (lf 2105567) (lf 2105567)) (lf 3309875)) (node (node (lf 127005875314855) (lf 9150404808059149271080) (lf 127005875314855) (lf 127005875314855)) (node (lf 7181393999) (lf 17248878696) (lf 7181393999) (lf 7181393999)) (node (lf 68726792233005) (lf 135249997512726) (lf 68726792233005) (lf 68726792233005)) (lf 3482023))) (node (node (node (lf 122891) (lf 8043699229632225706000) (lf 122891) (lf 122891)) (node (lf 466997) (lf 9297996782744185028662) (lf 466997) (lf 466997)) (node (lf 120960574963908) (lf 141300398391364) (lf 120960574963908) (lf 120960574963908)) (node (lf 13946306041455445884986) (lf 7748371185964799000602) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 118207768879251) (lf 6862945485923151052828) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 9150539935839179931724) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253867162) (lf 7305658325498614562824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408145) (lf 1044926380263669798) (lf 3408145) (lf 3408145))) (node (node (lf 34636696870927) (lf 7527091324072197799966) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840311429) (lf 747686058225090572) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 6124994650483552600078) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 128104447402149) (lf 9298077839840896450600) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315496973) (lf 945844442500841494) (lf 7315496973) (lf 7315496973)) (node (lf 1974385) (lf 11006738468) (lf 1974385) (lf 1974385)) (lf 3219847))) (node (node (node (lf 918820095555379332) (lf 6715326495137909162008) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669463) (lf 8043744286519220420662) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 115459526328402) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389500989) (lf 9224254827052323602458) (lf 8389500989) (lf 8389500989))) (node (node (lf 101715094462601) (lf 7379517370382741323804) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228243487) (lf 9371927891819419615318) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 7748272099076415275020) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 9224480031222948347974) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843072142) (lf 9297996769550045495326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 963883583378350274) (lf 725164211931660302) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16577781927) (lf 738668411462385678) (lf 16577781927) (lf 16577781927)) (lf 3359055)) (node (node (lf 1523884) (lf 8855247897879028072492) (lf 1523884) (lf 1523884)) (node (lf 14966972559) (lf 1157516374034399258) (lf 14966972559) (lf 14966972559)) (node (lf 8120868917) (lf 115462009143366) (lf 8120868917) (lf 8120868917)) (lf 878301994975412276)))) (node (node (node (node (lf 11074084997) (lf 7379400270195359711248) (lf 11074084997) (lf 11074084997)) (node (lf 1564847) (lf 9297996778346138517550) (lf 1564847) (lf 1564847)) (node (lf 1728595) (lf 945846092506480676) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 693636813235109910) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 113261375783055) (lf 9150404799263056248856) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416622745) (lf 9371873833230728282170) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 7748272096877392019464) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 7748515306650433257508) (lf 2105599) (lf 2105599))) (node (node (lf 10404369013426501148682) (lf 8855419025868775440412) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564857) (lf 10805641224) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 7748326142271943819276) (lf 17114587343) (lf 17114587343)) (lf 3326247)) (node (node (lf 99517413499013) (lf 8043564134837543878696) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 10805788698) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 9076842997451894620174) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3228003))) (node (node (node (lf 110511187435657) (lf 8043564121643404345360) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 8043618184630142189620) (lf 11879686313) (lf 11879686313)) (node (lf 8929206034056095482002) (lf 1157552658723962918) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058409375531192) (lf 9076680872263355498518) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7674638256168252833928) (lf 6862900449926877265948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325083) (lf 9298086864632337252424) (lf 12819325083) (lf 12819325083)) (node (lf 67626341195803) (lf 6051225685288554807304) (lf 67626341195803) (lf 67626341195803)) (node (lf 3416479) (lf 9224480012531250675748) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280076) (lf 8043555122140730982430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 88519813726216) (lf 1630403) (lf 1630403)) (node (lf 2105565) (lf 82472901722126) (lf 2105565) (lf 2105565)) (lf 3350935)) (node (node (lf 126456052383911) (lf 8043618178033072422952) (lf 126456052383911) (lf 126456052383911)) (node (lf 1486246157188972620) (lf 16510099574) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 13429788191944845393964) (lf 107762474844186) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3277173))) (node (node (node (lf 24740957921293) (lf 9371900831738748370960) (lf 24740957921293) (lf 24740957921293)) (node (lf 103366442524836) (lf 7822338321638029361206) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426915254295) (lf 1157562556342026308) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204578660539) (lf 9224110711864247484442) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 118208171532435) (lf 8043555121041219354652) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091067) (lf 9298140910026889052236) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868826) (lf 9076545756577952743432) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522833) (lf 1125991174495895590) (lf 3522833) (lf 3522833))) (node (node (lf 52231030431767) (lf 8855256897381701435422) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412670170696942895236) (lf 945844441829752844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 8559964868217642598414) (lf 15638241477) (lf 15638241477)) (lf 3260743)) (node (node (lf 97318121808009) (lf 8855401018067335692328) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 1157552657650221078) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161131920359472) (lf 108862791794726) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3416479))) (node (node (node (lf 7527046286980976582788) (lf 8043492068447412797464) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1107989974287310998) (lf 8855419040162426601526) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211661586583) (lf 127554154233960) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 8560235090792355086362) (lf 2089087) (lf 2089087))) (node (node (lf 972865490711134344) (lf 9150404801462079504412) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325103) (lf 9372081014206750490710) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 84671790792716) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 1108000964973789266) (lf 3473693) (lf 3473693))) (node (node (lf 270361) (lf 7600977379558972555294) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 747686058359308302) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 7748380186566983991310) (lf 66528037642281) (lf 66528037642281)) (lf 3277139)) (node (node (lf 90673421238059478307602444) (lf 9371765739143089799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465169) (lf 891801247240732698) (lf 5436465169) (lf 5436465169)) (node (lf 204517216518196) (lf 137452242026566) (lf 204517216518196) (lf 204517216518196)) (lf 1135014320561684532)))) (node (node (node (node (lf 13221798021) (lf 6715326490739862650896) (lf 13221798021) (lf 13221798021)) (node (lf 3288719405) (lf 8043708253324154880046) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 90170758889508) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372058511608756486326) (lf 7305649325995941199894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9346855575561) (lf 7822320290746845429784) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 8855419042361449857082) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 82472499068936) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 9224254832549881741348) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 9298239962830412316700) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548473) (lf 725164211529007112) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 6125057699778824273932) (lf 778321) (lf 778321)) (lf 3522857)) (node (node (lf 1026919682362613892) (lf 6715425583125804515368) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7969930299079227113608) (lf 17248337958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1007723) (lf 84672461881366) (lf 1007723) (lf 1007723)) (lf 3211625))) (node (node (node (lf 900803498022609028) (lf 7896026197850478526480) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686377) (lf 9371864822732938641460) (lf 16174686377) (lf 16174686377)) (node (lf 5704933445) (lf 1157560355305472038) (lf 5704933445) (lf 5704933445)) (node (lf 69827377979451) (lf 945838392368316438) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 115459056910483) (lf 7822131141761518780444) (lf 115459056910483) (lf 115459056910483)) (node (lf 1126004373065261210) (lf 9150566955237920948296) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8255135771) (lf 8559982879317617229832) (lf 8255135771) (lf 8255135771)) (node (lf 3547567) (lf 9076680881059448520742) (lf 3547567) (lf 3547567))) (node (node (lf 121508719730843) (lf 8043564129339985739806) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459212463857270853) (lf 725157614727577612) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 107761669537806) (lf 1777825) (lf 1777825)) (lf 3473729)) (node (node (lf 22542605918217) (lf 9371783751342576058408) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246157188972554) (lf 17249026170) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 17114652847) (lf 10335649818) (lf 17114652847) (lf 17114652847)) (lf 3277175))) (node (node (node (lf 9887797121270329483274) (lf 5829873772398985314328) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103366442524836) (lf 9298077847537477845046) (lf 103366442524836) (lf 103366442524836)) (node (lf 47834326425623) (lf 108862456561734) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663316666) (lf 8560036932408750424090) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 963870386017198226) (lf 7379481341585722294300) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 9372062994310682837068) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 9224416946743304585224) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 9076743947946906239044) (lf 3326231) (lf 3326231))) (node (node (lf 87421577519247) (lf 7379535385880762466334) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468220762757857351) (lf 88520082161676) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908967) (lf 6125012664882062114830) (lf 1908967) (lf 1908967)) (lf 3539273)) (node (node (lf 6789194545579406164104) (lf 9371927866530652176424) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 1157560354231730198) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 135251071254566) (lf 16174948529) (lf 16174948529)) (lf 3383707))) (node (node (node (lf 43432789811215) (lf 7379454317788934766616) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 9372026953419035902006) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 135250735710316) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889002893577273406) (lf 9076843004048964386842) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1269787) (lf 7896044218846057807900) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9372063002007264231514) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 108861046964236) (lf 6376054863) (lf 6376054863)) (node (lf 3440927) (lf 1126035154961088620) (lf 3440927) (lf 3440927))) (node (node (lf 1319065) (lf 8043708244528061857822) (lf 1319065) (lf 1319065)) (node (lf 57729796874309) (lf 945844441963970574) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361843598065704) (lf 9224119712466432475150) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424599)) (node (node (lf 11611185293) (lf 8043699245025388494892) (lf 11611185293) (lf 11611185293)) (node (lf 5436416017) (lf 1044923634571608090) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 137453047332946) (lf 69827109511223) (lf 69827109511223)) (lf 954876383787122766)))) (node (node (node (node (lf 40134926016521) (lf 8043492064049366286352) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703085) (lf 9150666020136072118318) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 1157562554194542628) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147449) (lf 7231871356900223533078) (lf 8121147449) (lf 8121147449))) (node (node (lf 82209907429036952849055752) (lf 9150548914451132366872) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624059232283) (lf 9150666026733141884986) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 107761266884616) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 9224263839749136498724) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 6715371534432717832222) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515697) (lf 747686057956655112) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 7231871351402665394188) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162419)) (node (node (lf 161631296618535) (lf 7379517376979811090472) (lf 161631296618535) (lf 161631296618535)) (node (lf 5302231051) (lf 17248600134) (lf 5302231051) (lf 5302231051)) (node (lf 59930564993069) (lf 108861718052886) (lf 59930564993069) (lf 59930564993069)) (lf 3285391))) (node (node (node (lf 1006739467) (lf 7822320286348798918672) (lf 1006739467) (lf 1006739467)) (node (lf 20535754804) (lf 9372026952319524274228) (lf 20535754804) (lf 20535754804)) (node (lf 990910679573217476) (lf 945863684692525124) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243630683) (lf 9224480004834669281302) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 47832447000599) (lf 9150296715071022415900) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 9298276015816687157320) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 6125057697579801018376) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211535) (lf 891803992932794406) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 7896017198347805163550) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 725164211797442572) (lf 117111747322053) (lf 117111747322053)) (node (lf 2900074) (lf 9530343438) (lf 2900074) (lf 2900074)) (lf 3178821)) (node (node (lf 26940786647049) (lf 9298059825442386935848) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241755205) (lf 747686058896179222) (lf 6241755205) (lf 6241755205)) (node (lf 139654084739246) (lf 107763145932836) (lf 139654084739246) (lf 139654084739246)) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 8043483061248158040088) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691307031) (lf 8855392018564662329398) (lf 3691307031) (lf 3691307031)) (node (lf 65426780905495) (lf 1126008769299300422) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615725) (lf 7748515301152875118618) (lf 8389615725) (lf 8389615725))) (node (node (lf 31337759301641) (lf 8043591149838238384156) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228341791) (lf 9298140914424935563348) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 5534662810227242549260) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 1107993268392394820) (lf 3490073) (lf 3490073))) (node (node (lf 122606218043535) (lf 7896044219945569435678) (lf 122606218043535) (lf 122606218043535)) (node (lf 179226167328839) (lf 1157562552583929868) (lf 179226167328839) (lf 179226167328839)) (node (lf 2023655) (lf 9224065669270903930894) (lf 2023655) (lf 2023655)) (lf 3260747)) (node (node (lf 12550791341) (lf 9372062974519473537064) (lf 12550791341) (lf 12550791341)) (node (lf 14027448519) (lf 738678859909857306) (lf 14027448519) (lf 14027448519)) (node (lf 16846315731) (lf 127556503011396) (lf 16846315731) (lf 16846315731)) (lf 878300893584719896))) (node (node (node (lf 9961593097067841052682) (lf 9371720692151699734552) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825541145) (lf 8043681238323460374586) (lf 3825541145) (lf 3825541145)) (node (lf 9076770979996205891734) (lf 1157562559697469558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783935) (lf 7231871364596804927524) (lf 17114783935) (lf 17114783935))) (node (node (lf 32437539397643) (lf 9297996768450533867548) (lf 32437539397643) (lf 32437539397643)) (node (lf 516157) (lf 9372081028500401651824) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (lf 3195173)) (node (node (lf 160531650773029) (lf 9298122870339612098590) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912455614661) (lf 88520216379406) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 9224254820455253835790) (lf 136905372803273) (lf 136905372803273)) (lf 3408225)) (node (node (lf 26941189316623) (lf 9371909854331165917228) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948559) (lf 1107974029354909722) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 16509747308) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1144052856904466556))))) (node (node (node (node (node (lf 1597587) (lf 9371630615761105649680) (lf 1597587) (lf 1597587)) (node (lf 11745419407) (lf 7896026214343152943150) (lf 11745419407) (lf 11745419407)) (node (lf 16174948553) (lf 891802890870751265) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 7231817313704694988822) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198828687) (lf 7379517368183718068248) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 5534662808028219293704) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 9076545771971115532324) (lf 1056893) (lf 1056893))) (node (node (lf 50031738707979) (lf 8043699236229295472668) (lf 50031738707979) (lf 50031738707979)) (node (lf 466993) (lf 141303753916449) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 6125012663782550487052) (lf 14967038159) (lf 14967038159)) (lf 3211559)) (node (node (lf 125905692598437) (lf 9298239963929923944478) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906183) (lf 1157562552718147598) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063144) (lf 9076743918260092289038) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539297))) (node (node (node (lf 84122371432581) (lf 8855193839290336739344) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702697) (lf 9150404814656219037748) (lf 11879702697) (lf 11879702697)) (node (lf 8043744303020015894674) (lf 945847192018108454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315186392) (lf 9076545764274534137878) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 114908697043081) (lf 6420178592157042720796) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107355) (lf 9150503904843137646664) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 135249057988616) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1044925280752042020) (lf 3318163) (lf 3318163))) (node (node (lf 981886983952621714) (lf 8855193846986918133790) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105505) (lf 1157540562082611208) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 9076545758776975998988) (lf 1826977) (lf 1826977)) (lf 3326259)) (node (node (lf 100067236446375) (lf 9371765736944066543656) (lf 100067236446375) (lf 100067236446375)) (node (lf 6107553803) (lf 1319020) (lf 6107553803) (lf 6107553803)) (node (lf 13429788193594314408012) (lf 137449020801046) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3506545))) (node (node (node (lf 221195) (lf 9150503874056812068880) (lf 221195) (lf 221195)) (node (lf 4094074917) (lf 8855337975369133785142) (lf 4094074917) (lf 4094074917)) (node (lf 120960776315076) (lf 1107993271278157892) (lf 120960776315076) (lf 120960776315076)) (node (lf 13946297033705294348346) (lf 8560027925209495666714) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 100615985504407) (lf 7379454319987958022172) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 9298113888429124780108) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 7748380183268449107976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440913) (lf 9076843010646034153510) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431771) (lf 7600878300367170224158) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412670172896167502018) (lf 882794047046451212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 7231799294908138962958) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 97318121824393) (lf 8855364989270316662824) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 945838393777602582) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 135250937036836) (lf 62129722695729) (lf 62129722695729)) (lf 3244411))) (node (node (node (lf 918828891648401540) (lf 6862900447727854010392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135801968320663) (lf 8855401025763917086774) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 141301337915474) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672121417788) (lf 8560181047596826542106) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119307280507017) (lf 7822239228152575868956) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341871) (lf 9150666042126304673878) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 9076437672385918910476) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 1044950569519480914) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 9371783745845017919518) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278210) (lf 738668406630522894) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15503777959) (lf 9076536752677232869390) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 1523886) (lf 7822239236948668891180) (lf 1523886) (lf 1523886)) (node (lf 999913480378695822) (lf 882790193923629082) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8389304373) (lf 127556637229126) (lf 8389304373) (lf 8389304373)) (lf 954870335466537012)))) (node (node (node (node (lf 13221568645) (lf 8043483056850111528976) (lf 13221568645) (lf 13221568645)) (node (lf 1433743) (lf 9371783754641110941742) (lf 1433743) (lf 1433743)) (node (lf 50033618231379) (lf 1157540563961659428) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363734) (lf 9076491721079005593622) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 927837191354318991) (lf 9371765728147973521432) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 8559928836122088685576) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 8560172045895129923620) (lf 2105597) (lf 2105597))) (node (node (lf 87421711769747) (lf 9150566931048665137180) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564849) (lf 17248092168) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 8559982881516640485388) (lf 14966972575) (lf 14966972575)) (lf 3424553)) (node (node (lf 125906229502117) (lf 8855220874082240544808) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 11007172644) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 1107963581578444814) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260771))) (node (node (node (lf 110512261177481) (lf 7822230214356251344912) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 7822338320538517733428) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 91270270517286) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 9224254824853300346902) (lf 2056315) (lf 2056315))) (node (node (lf 10403111059) (lf 7379409283991684235292) (lf 10403111059) (lf 10403111059)) (node (lf 16845889723) (lf 8855401035659521736776) (lf 16845889723) (lf 16845889723)) (node (lf 8255135827) (lf 6125012661583527231496) (lf 8255135827) (lf 8255135827)) (node (lf 3449251) (lf 7748515307749944885286) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958028) (lf 9371720695450234617886) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1728707) (lf 1157560353292206088) (lf 1728707) (lf 1728707)) (node (lf 1810593) (lf 84671925010446) (lf 1810593) (lf 1810593)) (lf 3375425)) (node (node (lf 126456052433063) (lf 8855274917277769089064) (lf 126456052433063) (lf 126456052433063)) (node (lf 1486237360290627594) (lf 16509837430) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 17114734799) (lf 108861986488346) (lf 17114734799) (lf 17114734799)) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 9150548910053085855760) (lf 42333143965709) (lf 42333143965709)) (node (lf 12617973941) (lf 7896125297933001785398) (lf 12617973941) (lf 12617973941)) (node (lf 52232641470535) (lf 1157540566243360838) (lf 52232641470535) (lf 52232641470535)) (node (lf 138005018534075) (lf 7231871359099246788634) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 118209782210711) (lf 9297933718055750565916) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 9150666036628746534988) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 9224119709167897591816) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 7748524331441874059332) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798358) (lf 9150404802561591132190) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412670172895966150788) (lf 1157540562351046668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 675618016679084046) (lf 15638241445) (lf 15638241445)) (lf 3293511)) (node (node (lf 101716168319113) (lf 9150548923247225389096) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960239378628) (lf 88520753250326) (lf 120960239378628) (lf 120960239378628)) (node (lf 111225898279994892218925104) (lf 115459861659686) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3506557))) (node (node (node (lf 1171471) (lf 9297870665461944008728) (lf 1171471) (lf 1171471)) (node (lf 1107986675685179542) (lf 9298140897932261146678) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164759) (lf 141302814310504) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243728959) (lf 945840591391571994) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 972878685320454294) (lf 9371765730346996776988) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325087) (lf 9150666044325327929434) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 90169349013516) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 1126015363751706706) (lf 3490077) (lf 3490077))) (node (node (lf 270353) (lf 7822338308443889827870) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 1157516373229092878) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 8560036925811680657422) (lf 62129453998121) (lf 62129453998121)) (lf 3293523)) (node (node (lf 11879686309) (lf 8043618180232095678508) (lf 11879686309) (lf 11879686309)) (node (lf 5436448841) (lf 1157533966220705818) (lf 5436448841) (lf 5436448841)) (node (lf 204517484953652) (lf 127557442535506) (lf 204517484953652) (lf 204517484953652)) (lf 963877534855512118)))) (node (node (node (node (lf 1122313) (lf 6862900443329807499280) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 8855401021365870575662) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 141298250907684) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 7748371183765775745046) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398537) (lf 9298059816646293913624) (lf 44533509398537) (lf 44533509398537)) (node (lf 9150418326558640242840) (lf 9150566947541339553850) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885015) (lf 84671522357256) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 7748524313849688014884) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 9372080982320913285148) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548465) (lf 693629118063001608) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 7231862344203410636812) (lf 761937) (lf 761937)) (lf 3391789)) (node (node (lf 1026919682631049348) (lf 7600869298665473605672) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8560262142083443769480) (lf 13154656324) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930667) (lf 90170020102166) (lf 68727060930667) (lf 68727060930667)) (lf 3342697))) (node (node (node (lf 900812294115631236) (lf 9150404794865009737744) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686353) (lf 7822347327737772490804) (lf 16174686353) (lf 16174686353)) (node (lf 6241820741) (lf 1125991177113255974) (lf 6241820741) (lf 6241820741)) (node (lf 68727732002907) (lf 9076743922658138800150) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1237015) (lf 7895918118056491204636) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 9150666034429723279432) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 693629116653715464) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178761) (lf 9224254833649393369126) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853224602) (lf 6715425577628246376478) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 178125984563269) (lf 10805673996) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105553) (lf 108861181181966) (lf 2105553) (lf 2105553)) (lf 3506497)) (node (node (lf 57727112241189) (lf 7600959370658021179432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 725164212468531222) (lf 1679437) (lf 1679437)) (node (lf 15503843503) (lf 135250265948186) (lf 15503843503) (lf 15503843503)) (lf 3309943))) (node (node (node (lf 95117487743109) (lf 6862891440528599253016) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 141300532609094) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135045111048782010) (lf 747682207786909722) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 963870386419859607) (lf 6862999529118679597084) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564735) (lf 9372081008709192351820) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1125974681821478920) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 9224317900536851087428) (lf 3408153) (lf 3408153))) (node (node (lf 105014032031887) (lf 7527109338470707314718) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468220762757857351) (lf 141296640294924) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577798375) (lf 7748326143371455447054) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 8560118009301034123428) (lf 9298239969427482083368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465223) (lf 1125988427595989014) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011328954544) (lf 137450094542886) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3473791))) (node (node (node (lf 43433863553039) (lf 7895963151853741735960) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 9298276005921082507318) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 141303753916524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093889002893308837950) (lf 1107970178648211482) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 17044376608779) (lf 8043618171436002656284) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819226783) (lf 9372081016405773746266) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 115458116829196) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 1319057) (lf 9371900839435329765406) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 1157540562485264398) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 7748515294555805351950) (lf 128108608430249) (lf 128108608430249)) (lf 3539287)) (node (node (lf 12684992653) (lf 9150503889449974857772) (lf 12684992653) (lf 12684992653)) (node (lf 7583965201) (lf 1157552657918656538) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 15570141288) (lf 66528440148023) (lf 66528440148023)) (lf 963886881576763476)))) (node (node (node (node (lf 40134926082057) (lf 9371657637358869921808) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670225) (lf 9372062977818008420398) (lf 3288670225) (lf 3288670225)) (node (lf 133604958691475) (lf 882796797234806822) (lf 133604958691475) (lf 133604958691475)) (node (lf 8120901689) (lf 7305658333195195957270) (lf 8120901689) (lf 8120901689))) (node (node (lf 79724190736521) (lf 9298239960631389061144) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254906427) (lf 9298239979323086733370) (lf 8254906427) (lf 8254906427)) (node (lf 14564368537) (lf 108860778528776) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 8560235096289913225252) (lf 3252619) (lf 3252619))) (node (node (lf 837756402579759250) (lf 6862945487022662680606) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515681) (lf 1157516372826439688) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 7305658327697637818380) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 161631833489447) (lf 7600878305864728363048) (lf 161631833489447) (lf 161631833489447)) (node (lf 7181393997) (lf 14094180434) (lf 7181393997) (lf 7181393997)) (node (lf 68727060930637) (lf 115458787917846) (lf 68727060930637) (lf 68727060930637)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 7896107262643771342864) (lf 1812045835) (lf 1812045835)) (node (lf 20535787572) (lf 9372080995515052818484) (lf 20535787572) (lf 20535787572)) (node (lf 990910679573217476) (lf 1157540566109143108) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243630651) (lf 6125057707475405668378) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 47832447049751) (lf 9297870667660967264284) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 9372062992111659581512) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 7748371176069194350600) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 9076689888258703278118) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 8043591150937750011934) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840344261) (lf 1157509776025010188) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 135249460641806) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 57727112224777) (lf 9371846801737359360040) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315497029) (lf 1157516373765963798) (lf 7315497029) (lf 7315497029)) (node (lf 131956832059566) (lf 108862657576996) (lf 131956832059566) (lf 131956832059566)) (lf 3473785))) (node (node (node (lf 95118293049477) (lf 9371648634557661675544) (lf 95118293049477) (lf 95118293049477)) (node (lf 7986405415) (lf 9150539923744552026166) (lf 7986405415) (lf 7986405415)) (node (lf 103367511432038939215151126) (lf 1157562556476244038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615677) (lf 8560172040397571784730) (lf 8389615677) (lf 8389615677))) (node (node (lf 10330573028833030774806) (lf 8855247889082935050268) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341883) (lf 9371927890719907987540) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 5682236762817187397644) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 1126007667170312260) (lf 3522841) (lf 3522841))) (node (node (lf 8191075032088930599054) (lf 8043618172535514284062) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118211393167559) (lf 10805690382) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 7231862345302922264590) (lf 1892551) (lf 1892551)) (lf 3293515)) (node (node (lf 12483674284) (lf 9372080988917983051816) (lf 12483674284) (lf 12483674284)) (node (lf 14027448463) (lf 738675009941438490) (lf 14027448463) (lf 14027448463)) (node (lf 137455464243410) (lf 13154222148) (lf 137455464243410) (lf 137455464243410)) (lf 954870333587488792))) (node (node (node (lf 9961593105863934074890) (lf 7379481339386699038744) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639529) (lf 8855337977568157040698) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 5239505895649074839560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310257855) (lf 7305658340891777351716) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50029725442059) (lf 9371783744745506291740) (lf 50029725442059) (lf 50029725442059)) (node (lf 516153) (lf 9372081032898448162936) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 137448349712396) (lf 14967070935) (lf 14967070935)) (lf 3260709)) (node (node (lf 160532187643941) (lf 8855419026968287068190) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502125765) (lf 141296774512654) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803241) (lf 7748524301755060109326) (lf 136905372803241) (lf 136905372803241)) (lf 3440993)) (node (node (lf 1360121175547961358) (lf 8855419034664868462636) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448465) (lf 1157560354500165658) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 16778215532) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 13020315780) (lf 5829873768000938803216) (lf 13020315780) (lf 13020315780)) (node (lf 1433767) (lf 9150404811357684154414) (lf 1433767) (lf 1433767)) (node (lf 14027399313) (lf 891802896977936420) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421687) (lf 7305604289999667413014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95668115996815) (lf 7527091320773662916632) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622839) (lf 9150512904345811009594) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 6124958618387998687240) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 9224119724561060380708) (lf 1056889) (lf 1056889))) (node (node (lf 10404224882845128286218) (lf 9298077833243826683932) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 96718788214909369626001440) (lf 141304022384673) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 7231817308207136849932) (lf 17114587351) (lf 17114587351)) (lf 3260711)) (node (node (lf 99517145063557) (lf 9372080983420424912926) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125705) (lf 10805755926) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855486620552901755048) (lf 9224317870850037137422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 9371720687753653223440) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702673) (lf 9297978767246163886132) (lf 11879702673) (lf 11879702673)) (node (lf 8929188018558074372242) (lf 1157540564095877158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315055288) (lf 7748515298953851863062) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7674638256168252850316) (lf 6641539521041959993372) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845873339) (lf 8855365006862502707272) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 137448081276936) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326211) (lf 1107975676206350372) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 6862963501421172195358) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 1044923633363648520) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 882782500026875916) (lf 1810649) (lf 1810649)) (lf 3359035)) (node (node (lf 1035927981531660455) (lf 7379535391378320605224) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7181295627) (lf 2105452) (lf 7181295627) (lf 7181295627)) (node (lf 13429788193594314407980) (lf 90170288537626) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539313))) (node (node (node (lf 1155085) (lf 9298077826646756917264) (lf 1155085) (lf 1155085)) (node (lf 499765) (lf 9150485880549023481910) (lf 499765) (lf 499765)) (node (lf 1761367) (lf 1157560357318737988) (lf 1761367) (lf 1761367)) (node (lf 13946306040904549089338) (lf 738675008532152346) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 118208171548823) (lf 8043537106642709839900) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 9298122895628379537484) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051418) (lf 8560036922513145774088) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3457297) (lf 9224416963235979001894) (lf 3457297) (lf 3457297))) (node (node (lf 34636696838159) (lf 7896026205547059920926) (lf 34636696838159) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 1157532865769537548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 7305586271203111387150) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 101716168335497) (lf 9150512894450206359592) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114897932) (lf 1157540563022135318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722499121) (lf 137449960325156) (lf 62129722499121) (lf 62129722499121)) (lf 3277179))) (node (node (node (lf 918828892453732493) (lf 7379409281792660979736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 855785096552431766) (lf 9150548930943806783542) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631495) (lf 1157560358258262098) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606779068) (lf 891797395863027738) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 119309428007049) (lf 7896026204447548293148) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341855) (lf 9298239994716249522262) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 9224011624975863758860) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 9076843034835289964626) (lf 3375389) (lf 3375389))) (node (node (lf 270367) (lf 8043681222930297585694) (lf 270367) (lf 270367)) (node (lf 1035945575462789314) (lf 738678859104550926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 7231871352502177021966) (lf 1908841) (lf 1908841)) (lf 3195219)) (node (node (lf 1417261) (lf 7896026213243641315372) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 882794047985975322) (lf 5436465229) (lf 5436465229)) (node (lf 204517485248596) (lf 13288439878) (lf 204517485248596) (lf 204517485248596)) (lf 963877534721294388)))) (node (node (node (node (lf 11074117765) (lf 9371648630159615164432) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 8855337970971087274030) (lf 11745419407) (lf 11745419407)) (node (lf 185823237144659) (lf 1044925284308811812) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372063017957968363702) (lf 9224065673668950442006) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 113261375897743) (lf 7379535382582227583000) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416524441) (lf 9298122885732774887482) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 9076437670186895654920) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 882795694166409252) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 9298140883638609985564) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564833) (lf 725162012505718792) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 693631315676971020) (lf 17114587295) (lf 17114587295)) (lf 3457321)) (node (node (lf 810742502202318980) (lf 9297942731852075089960) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107668906121) (lf 17248321572) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255283307) (lf 1125977980356362254) (lf 8255283307) (lf 8255283307)) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 7379517363785671557136) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686381) (lf 8855355988668131672116) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369477) (lf 141298385125414) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979499) (lf 7748524306153106620438) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14161207443) (lf 7526983236581629083676) (lf 14161207443) (lf 14161207443)) (node (lf 138001528610971) (lf 9150548940839411433544) (lf 138001528610971) (lf 138001528610971)) (node (lf 6107586587) (lf 7305604282303086018568) (lf 6107586587) (lf 6107586587)) (node (lf 3482023) (lf 8560172046994641551398) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 6862972508620426952734) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 1125988426656464904) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 90169483231246) (lf 1777873) (lf 1777873)) (lf 3408193)) (node (node (lf 1384489) (lf 9150422822457658785832) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649802) (lf 17248993398) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 17114734767) (lf 115459056353306) (lf 17114734767) (lf 17114734767)) (lf 3211639))) (node (node (node (lf 42334217707533) (lf 9371909838938003128336) (lf 42334217707533) (lf 42334217707533)) (node (lf 12349513892) (lf 8043699250522946633782) (lf 12349513892) (lf 12349513892)) (node (lf 65427317907539) (lf 1044943976006484038) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144052860663513306) (lf 7305658335394219212826) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 819742003801809042) (lf 9371720694350722990108) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058205) (lf 9298239989218691383372) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 9224254817156718952456) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 8560235113882099269700) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572614550798350) (lf 9297978755151535980574) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 1044923633632083980) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9076473702282449567758) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 128104447385737) (lf 9150566937645734903848) (lf 128104447385737) (lf 128104447385737)) (node (lf 120960239378572) (lf 141297311383574) (lf 120960239378572) (lf 120960239378572)) (node (lf 16175145169) (lf 127554489745446) (lf 16175145169) (lf 16175145169)) (lf 3539325))) (node (node (node (lf 17043571204107) (lf 9371657641756916432920) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076653869361651826838) (lf 9150666024534118629430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 1157560359734657128) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093889002893577470046) (lf 9076743924857162055706) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 7969822190145161576584) (lf 7379535384781250838556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292335) (lf 9298239996915272777818) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 91268860657676) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 9224480037820018114642) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 8043699237328807100446) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 882794047180668942) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 747675610717143054) (lf 66527500509225) (lf 66527500509225)) (lf 3342675)) (node (node (lf 11879686285) (lf 9150485875051465343020) (lf 11879686285) (lf 11879686285)) (node (lf 7583965261) (lf 945844442769276954) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 14093746258) (lf 2023543) (lf 2023543)) (lf 981891933365026870)))) (node (node (node (node (lf 22541666230281) (lf 7379409277394614468624) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 9150548926545760272430) (lf 3288719377) (lf 3288719377)) (node (lf 118211795902611) (lf 1157560355171254308) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147497) (lf 738672809508896790) (lf 8121147497) (lf 8121147497))) (node (node (lf 82209907429036952849072140) (lf 7896125281440327368728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 90169080578056) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 891802893421166628) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 6420223629252828135454) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548449) (lf 1157509775756574728) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 7748371178268217606156) (lf 729169) (lf 729169)) (lf 3457327)) (node (node (lf 1368103) (lf 8855247895680004816936) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 17248583748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478797) (lf 91269531746326) (lf 68726792478797) (lf 68726792478797)) (lf 3178861))) (node (node (node (lf 900812294652502148) (lf 9371765723749927010320) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8855234388183685070992) (lf 8855392017465150701620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307530437) (lf 1157562554328760358) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732002875) (lf 9224317875248083648534) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 30238650343447) (lf 8043492070646436053020) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 9298239987019668127816) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 9076491713382424199176) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 7748524314949199642662) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 6862999530218191224862) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521434181) (lf 17248124940) (lf 178126521434181) (lf 178126521434181)) (node (lf 1712289) (lf 115458251046926) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 57727649128487) (lf 7896107275837910876200) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436448837) (lf 1157509776696098838) (lf 5436448837) (lf 5436448837)) (node (lf 17114456239) (lf 137449289236506) (lf 17114456239) (lf 17114456239)) (lf 3342711))) (node (node (node (lf 95118293082253) (lf 7379400274593406222360) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655847) (lf 7896134305132256542774) (lf 3825655847) (lf 3825655847)) (node (lf 65427317907527) (lf 1107994370789785670) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144052310303523002) (lf 9076545766473557393434) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 963870386419851410) (lf 7527082315773431414812) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341815) (lf 9150666037728258162766) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 9224479997138087886856) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 1044942872938086468) (lf 3424537) (lf 3424537))) (node (node (lf 122606218076303) (lf 7600896314765679738910) (lf 122606218076303) (lf 122606218076303)) (node (lf 179225630408775) (lf 1107974028415385612) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638257863) (lf 8559982882616152113166) (lf 15638257863) (lf 15638257863)) (lf 3195211)) (node (node (lf 8560118009301034123400) (lf 9372026945722454507560) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302181903) (lf 1157562553255018518) (lf 5302181903) (lf 5302181903)) (node (lf 16846348531) (lf 108864805060676) (lf 16846348531) (lf 16846348531)) (lf 3506559))) (node (node (node (lf 25840603750411) (lf 8855193843688383250456) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825639449) (lf 9372062982216054931510) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 137449758998636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114816759) (lf 1125984577426128922) (lf 17114816759) (lf 17114816759))) (node (node (lf 32437673631771) (lf 8855274910680699322396) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 9298276037806919712880) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 127552744914956) (lf 8523604047) (lf 8523604047)) (lf 3522847)) (node (node (lf 1351717) (lf 8043744273325080887326) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1044923633766301710) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 882783599538503694) (lf 132506789388489) (lf 132506789388489)) (lf 3318163)) (node (node (lf 846773498580074636) (lf 9298077842039919706156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 88521021685786) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 135255500439656) (lf 69826975031351) (lf 69826975031351)) (lf 981901280086278228)))) (node (node (node (node (lf 1188972293469110281) (lf 6641584550441164013584) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7583703081) (lf 7527091336166825705524) (lf 7583703081) (lf 7583703081)) (node (lf 120410953375891) (lf 1157532867514368038) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445145505848) (lf 7748380190965030502422) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 114908697059469) (lf 9372080980121890029592) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624193450011) (lf 9298276008120105762874) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 115457848393736) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 945846088949710884) (lf 3260675) (lf 3260675))) (node (node (lf 981871590655615122) (lf 7379454321087469649950) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2105529) (lf 882794046778015752) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 7748380185467472363532) (lf 1827033) (lf 1827033)) (lf 3227955)) (node (node (lf 161631833538599) (lf 7896026211044618059816) (lf 161631833538599) (lf 161631833538599)) (node (lf 6107537419) (lf 17248698450) (lf 6107537419) (lf 6107537419)) (node (lf 68727060930605) (lf 127553416003606) (lf 68727060930605) (lf 68727060930605)) (lf 3441009))) (node (node (node (lf 106507) (lf 8043681215233716191248) (lf 106507) (lf 106507)) (node (lf 20535787574) (lf 7896044233139708969014) (lf 20535787574) (lf 20535787574)) (node (lf 120960776315090) (lf 1044942876494856260) (lf 120960776315090) (lf 120960776315090)) (node (lf 69827243499579) (lf 7231862351899992031258) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252047979033067543) (lf 9371657643955939688476) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094009373) (lf 9372081006510169096264) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 738665112927502344) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293455) (lf 945847188461338662) (lf 3293455) (lf 3293455))) (node (node (lf 34636696870935) (lf 9150395795362336374814) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111478853765) (lf 738678858970333196) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 5682272792713718054926) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 89464347826477860678565896) (lf 8855355982071061905448) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5167947789) (lf 882794047717539862) (lf 5167947789) (lf 5167947789)) (node (lf 139654084542638) (lf 115459727441956) (lf 139654084542638) (lf 139654084542638)) (lf 3506553))) (node (node (node (lf 112711552966797) (lf 6198817661073102192664) (lf 112711552966797) (lf 112711552966797)) (node (lf 7986405399) (lf 9298113876334496874550) (lf 7986405399) (lf 7986405399)) (node (lf 103367511432038939215052822) (lf 1157552661676752978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732019261) (lf 882790196608270362) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054252200188107210760) (lf 9297969746852769595420) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 9372081013107238862932) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 6124958620587021942796) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 9224480030123436720196) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843104918) (lf 8855274911780210950174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007486189767) (lf 17248141326) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892519) (lf 7305649321597894688782) (lf 1892519) (lf 1892519)) (lf 3342667)) (node (node (lf 12483674284) (lf 7527082324569524437036) (lf 12483674284) (lf 12483674284)) (node (lf 14966972615) (lf 1157515274522755098) (lf 14966972615) (lf 14966972615)) (node (lf 8389599317) (lf 135253084520516) (lf 8389599317) (lf 8389599317)) (lf 954870333855924252))) (node (node (node (lf 9961593105864873598986) (lf 6715425574329711493144) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 9150485882748046737466) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 76974940848136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 7748380198661611896868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 88520216551438) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 5682272791614206427148) (lf 14967070927) (lf 14967070927)) (lf 3309861)) (node (node (lf 160532187676709) (lf 9150566932148176764958) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595147973) (lf 1107974028549603342) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 9076689875064563744782) (lf 132506789159081) (lf 132506789159081)) (lf 3473761)) (node (node (lf 11142112670088899641358) (lf 9298140892434703007788) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432137) (lf 1157562553523453978) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 137455463252086) (lf 140204444672243) (lf 140204444672243)) (lf 6198790635077291409424))))))
set_option maxRecDepth 524288 in
private def p26826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x148c192831109b60b0c28d812b060e052c079815f12a13fa6023805b106e05b47f44fef9e221d1a7f6c531064a0c7c0784feb8a6214ac2224fe987ea026a530c44514c11f263e587c89fcf14d4192832300b602aa7f2c7450e0205fa7f1c6ff0e871ddc3a14fe186763f7e346868b14f21a3c53b85df14c11b7635986dc975f2ebc30b8ba29fbb0cd439dc53b0e763f6e3e087869fb314ac192831902713f5e18c83110d3a0aca79fc5db1e7d3f5602183ae8ed7104c34fc0010ed61e6c34f4fd38ab616e27e8c6910d1a1a2c2dc85430ca13f3e2ae83689f9b054c08f4fcb8a6a14c40088009072d1ad63e086b49f933d3c0cf4f3f8d1a1a2c32784bf0d391c2e3858f3f06b13f1e12d8a269f8b11ac1b44fc38162001a7e0c6910d1616e42df855d041a31541eb8b7c9f7f1a2c28585389f7b08ac0c081d29f771a1c24184eb0a350da619583689f730c4429181608227044c0034fb782e204d27d9c51b1f6619c27dac51b15463ece7c887789f630cb423b4fa184f21a1c15a863f1f413ebe0b882c905d20c9a7d3cfa70985175634884050ba93eb65a28b47064d3eae34885d49f532e3c5c683268e5f1cbc1834f9f87f23e7c29c4fa7884a109c2ed84c69f4b074c0ec855903593e8e194834a9f4319c47c9cf93060d3e7e1be83e49f3b0cac0034f9b84b6374a7ccc5d70c193e5e35987848f731ab43dc47818a361ba43e5877a8d631ac43c0851a9f2b147c1f247618f061d827c9c72d1f231f4c3e846cd8f861b327c7c4af1d453e362a5834a9f17102c0594f699ed21b325a0c5810c552cfe5a08b3f064d306660c8c1b064d3e262eb85489f0f06047c2c2cd04953e0e2a783cc81d305cc0744f8197222e4c193485f82de05cc42f40ef82e603ba7b4c7c30ead1c167b487049eff3d943b44f7d8aba15227bdc55b0a913de633b855b0c251c9e3e9872686c30cac1b04aa38d0619d24d7c7cb0dd126b634485cb060e1e843d187328f8b1ec43e2477183e601823b6c7d30ee11d8e3e987628d4b1db42f686a50f591e5e3e08796934f3d3c0cd47898f1214ea367c79b0d9d190600483d08c7b0c8c18c8013002207da31bc535064a0c8c02d80a68c6b1a3434586350c6e18f43208af48c771a4434789af134e15a44d646358d1a1a2c31d8a990c6a2a8a31dc63b0c5e2a5a3a6c7770e993dd679587029ee70f4c78d4f678276042a7a6c6910d1e3dd2354c6a90e153d16385835b1e7f1aa43a7469d832e1a34345852b0a461a742eb855b0c9e3cfc26146998d321a863a4835a8d3b1a44346868b0d3a14f429f85bb0ca207e414b8b170d411b7e09e810b00fe1b7c35dc7c30d751a86188868b0d221a7429e85bb041a065c18f826917fa2e04020852306220c940b0868d0d1614fc32882970c9e1294348853d0b7607e42dc8a271e8a3ce463386a11e993ce629a8523015e0f945dbc46b01ad1a76348868d0d161a742dc85bf0a8615740fc864f0ca2129414b820d176e289c12e8bfd170231d40208be897db06bc0dc81b5165a305c005819097d30f5c7b34a27944e067a5dbcc5918aa09742c88f208d3b1a44346868b07a61a74329864f052e150c2ed85bb03f2083458b8c6717fa2e0463a8041095e3d9a58bc25d1e723cc2511c6910d1e160c2c2836b035e0d5c3acc19b0e9a1ddc38447219e621c7e39086a18d421b8634f80008d3b12941e9819706220c7c134868d0d1614ac29184c3065a176c32882970a9215742a986e118b22fb40228f310e3e1a743ac83b30b223152370c52b0a46130c19686e117fa2fd412e8a2306b60d5c22d836d06e22edc5f48f73162d3cf600680069447288c3a446e1894a1b8463780451e7a0d5c3a486990eae0ecc2c88c749e7b0cb41b5836d06e2311c596800d1e7a0d2a370cf3104ba1c7438f86990d3a1c143a486e1033a0d6c1ab844708b63ddc5e58045015e042c09d80d69eef1a44347856d0ade29ba7bac56d0ade2b927b9c00d1ee302bc0034f6f88a23db61ad84131ed71d247b4c7c30ecd3d9e2c88f1a9ecb1ec43ac4f6386721a5639d86950d271a4c00047018d521c027b0cf110ec93d7e18f831904993d7612e8f5b88a23d2a7acc23d1e9210427abc7770ed91e363c6853a9eab14ec208878d8f1a3d4e3cd876a9ea30dfc2c14f4f8a761c143e187889e9b1c843b584111e4a10cc60b854f188d3d2e209823f1e931db43bb87229e8f10cc6234f4584ba3cca7a1c25d1e4314ec790823e9e8300440034f3f8d1e1a2c18f83110c1a183c23682669e7b106c0034a278e0a288e34c871d047d287e348868d143e288c2ce8a269e7714c4295801308893ce60cf8f379dee1c7279ac23b0e3a1a64382819c9e67096c5e94f3184ba08fa797c78d0a753cb638d8f2b8f821be2794cf251e4f3c8429d4f25849208f2791c5911e313be677c87589e431e3478fc79b0e411a6e3d8869a9e3b02740454a1d8bee287256cc5f515b13c6e77e83b28ebb1ddc3ae4f1987621d6434e8f178d36000277ecefd0eb13c5677f87569e271d54788c7c10e753c3e347868b08d21832786c19f1e073c0c3824f0b8a761e3c351c6a50d460002784c0010df21f043494f0786b63c163a48f038d321a5e34b80009e031e2477fc7c30e913bf634e878b8f1614ea77dc5a10b462bba77cc7b10f153bde3e187049deb1a4434582070b75) (q (ReplayFast.packedGroup 6 0x245656f87138bc61c4a36dc68d0d161a3c57e85310a560c7c18c8baf0ac2093451e85e315be10fc364c5d91e1d15d6345868d064a0c7c29880f10db6227a28ac68d0d160c9429a83230a2a02a442885750d911c4e1268a3c8d932cdc586809316bd15d6346868b0ff60c9429183110aea261c0b181610d923f822bac68d0d16011c29a8323064a145405488510d1e2bf451d8531063e03c444f8713065e1d4c55f83950a96245400b89dd0aea2d7c5cd807100e6288c77a8b92922b14545864753891e0fd4110816d0ad2006404d83790d961ce43a947138d161a34192831f0a6203c444f853507262afc36dc01916191b26008800f20391456346868b0d1e2bf451d80150a2a15a42b58abf13ba408c017802d113e214413f848f07ea3f9c345868d14761a3c57e85150ad22afc2b589dd005a214401785350a62159c1c89023002a145c0238a3b07ea1a34345868f15fa227c247827f02d61a0407086db0f061e942e48fd9122a2a640268a0315aa060419d901a8a2f1a34345831f0632094c5c7824914791456346868b0d1e2bf48108a792042408c5d1838d0a2a1a2c346851710a205b400a8afb0f061b2404d90190f4e1ce43898feb203e277280cca3b0d02172a7f5c0470d1a1a2c29a852b06460c640df817707a207dc56a804f14052bee8108515204628ec34087a50b95145e8108ba3071a408c00a868d0d161a3c57e83250a6a0c8c053802d0056011c4ee889f04fa05ac2478afb1fd62b7c80c8a0300ae245428b80e1057a1b6c51e87830e2a1c440bb81bea0331a2c3468ad5147616845d34afb8d1a1a2c3478afd091e011c298852b00b601645018915057e406428bc4d915f5145600a868d0d161a3c57e8a3b064a14d419185170a2a0fd41f7885115aa029c016802b00b6016402389dd113e280c48a827d057e2bea811ca3b0d1a1a2c10f822113ba00b4428502197461a3c348858b039e154c2c1854b2039407e0e7901d8d1a1a2c3478afd0a6214ac18f831904a6111480dca3d0bc62b7a80cc44515bd405e3c186c8a02b08841fa8096a0271a3c34585550c192596346868b063e0c444b250118012001a53cc27d04fe2774017889e92cb09ac4b28a78a01f15542a44a9994761a34345859f00962452539c32b001a0e041a449658d1a1a2c539896515d51bb63c186ec93070e0401b496581762f4a47ec965122223f408188be92cb260c4b280f9153140362ce8c788def0cec1e846b38d661bda550c381006926ce51d868f0d162a842b589b2930703fc07b8982a01730ac12e8c6ea0130f0c59e5007882a10f2802c54f0695400e2988325063e030c076500182d6136c4eb4ef997ea185c5fe470f8f461c3a57dc16b1df11b5e3dd86d695f314d41928323010602a2398c731060d04d629583250632043409a4a3b863e0c6412686910d1628ec346868b0d222bec34785e115f13ffe2a585829ffb09340ca4ffb8d221a2c2ae85ba9fd31a2c2dc4fe782d6038404d86c58dae1eec3624fdf8a620c9418f800901e13dc6192831f0a6203b23c0c78102552ae63c186da93af0b0c09649bd8d221a2c4de856913ad26f6348868b137a2ae2799c51b012e1abc3bf4f018dde1de2363c6d70f761df2357c6af0d8d1bbe3e986ee9df3038436a812c8f5f1f0c3d74c558d1e1a2c239860c95a73154632845118e9275e2b789d694ef0ef462349bd8ad626f2539c68f0d1a1a2c57e85f515d529867998c3294ab0e341a44a499fc605f2519c6b30d950d4e1a98a299e0214ea4f5c68b0d1e2b4c3468ad5063e0c642f0824d14652696346868b04ba31ec328895185621a72476c54d0d221a3c2ac81c30b09223639d8338906f1e1c29d47f1807e1f2e29d8ef9075d1ba67f1817a8dab1ba43e586d48f431abc3d04715863e0c64129458d801207da035c12703ce167c025806b16a9162e2c6853d0b151ab600780068d57004c2e6c00d03b10b06191831f03aa075c0f5c00b000d0636348868f0d1a1a2c34085310a5629e45398a7714c229241f8848b0ad23f7c0c689eb0436167c2e6879f0d5a1d440f588ed06f107ae0f580470d161fc44468a61149214d41928323002a0064055883683d71a2c3488a7314c229241f8868f14ee15a43468a79031a27ac2cf8681043617343ce86ab0e2a178451482c1063e0c640f586c382ee094a0c6c68b0d2229cc3478a7714c229242b4868d14f20c7c18c85e114521b0c52a859d18da094c348868f031a06042c648ed865e1112361c68b0d1e29dc3f8888d04fe05ac5308a4909161a4453983f11ee22694023805f00b623b441b82211fd21b0c36286c70d561ab435786e90dae1ccc3bf895101bd26967b8868b0d1e29dc3468a790bc228a43f8888d04fe1a445398a61149215a424583f10a6a14ac191831907a207dc197817703020de44d28753043e06fc35987129ee31a2c3f8888d14c2292400a80191fce20da3f8c68b1ff63f7c3f885310a560c9418f8445087e03b431e8f709ff73f7c345869114e61a3c53b8a61149215a43468a790a6214ac192831f063227ac2cf8c6d0bc228a4222825301e2152c0068ff9839e0642530c68b0d2229cc3468a7914c229547fbc59d174d3f86056800694c31a2c298852b1fc22984346868b14f21a3c2ef8a769feb075c7f9c5651fe3081c0d64951816a1a343458a790d02) (ReplayFast.packedGroup 6 0x2d450d8311063e09a429e868106320acc07980ad14f20b0450889a10bee13d41708b05186631ec33a87d70f061bd40a6875903b62fb448a8ad28eb31a3c507898b131e046448b45f5937a286c2a98311063e09a4298852308ea14ac2fa85b50eb23f444198c2b186e298c26280ad14f20b044c848338a62148c23a8311063e09a450d85f50b6a154c4de87591fa21a3441980ad14f20b045088991139e31c480589c490670c4418f8269023601b42a183250a56148c2628fb914c6269441947598eb20ac47eb8b928eb30a5c18c8311056602b453c89cf0583151416045f58aa61a4434585f50b7e31646198c6f07a61d624deca1b06220c7c13485310a4611d408d806d064a29840b189bd1067063408d806d0d221a345028a6514d2251c2da8a5700e620cc4f381e31fa228fc31b8633201a29324f3ca050d1a29a43488a65052e076c4f3859f144e30ba50dc11b00da1a4434585350a4607e450bc3e50b7d28566288c6f08a2317a4e7c311063e09a4298852308ea1a34508899118e2402c50d863114d11d66348868f142a285c1ad856b0eb126e64e78569137126de6118451184d26463478991136d27362288c6893231a3c4c88f4d1399046e2af811a8e931f0c3a48356955f01540fb49b793222abc2b589b68df305fc29d8fdb0df1046e2ae811a955712b42598bf093a71a3c3458a3b15e615ac4e94a998a56148c2638a9181621302521ca43147a1a340c68a430c6629b2547ca3d148609742598bfc94fb1a443468a3b15de18cc549411b8a861a34345811b0ca20ac434e8b6d0ab61a2c2a1868d0ca20ac434e8be3151e154c6198311063e09a461185450d221a2c61582c114f208342df8a1113420f4c2fb8a7c951f1a2c2a1868d0ca20ac434e864f0aa630cc188831f04d2308c347852b0a4630ac26180af083e29845de845b0c2e299a4e4c9c90ada2aaa4c5c68f1316263c5074a839e8a067a531c68d0d16298c51e8a910c622a3a53fc7c10df205ea53ec0451e0d298e346868b15062a3208dc55b0235283e348868f141d276e2b58a7e8d43096c5eb421998f630cc5fe82a1144d046e188831f04d22adc348868b0a62148c18c8553041a16fc0f283d3052e0acc07986a1015a046c08a80b108fa29840c68219137b26f454c8c58937b29f44de4219940a29944a38a6305ca08640b384f1029e07f437a87830e311a86188831f04d215141608a7913b629844d08c2b18de2f2c798871d0f86314422d86a0956f156c5c28b6d17020974348868b0a6a148c1f285bf0b2607e47e44aad83f2289a54ccc4d08aa2f0253ec45108b62f1a4c8c6911321298654c8bbd04be298250dcc5118de402c7ad8c5e94231fec54449d58ff61a4434789cb0c6618ec54d856f14f9272e348868f0d1a27524decc6708a62f4a4c8c9cb1e9a2ab23fdc68f0d1628ec4de87fb0ada2af24c7c56b0ada28424c5c68d0d1626444c786311315283e50d898d0ade283a4edc15313b6021a523c0ad02a6035a522c0ad02a604923c6c78d08252686348868f13423ddc522856b148d2a6612e8a6093431a4434789a1134615a44cd4a199e9e06724edc545000e0c94298831f019e009407849c794ca267c2b58a66938b18cc53449b5938a271c2b489b48ff71a3c34589bd13b517d6347868b0ff617d42f985f1140917d6345868f0ff606342fa8a189517054c0474a89863e0c44134900b031927362b489cc95072b843198ae28f231e4429d49d595ee27542b78ab694f3151429a853107223cf41ca4a55985e097463a4a438d1a06345208631148528f631f86390059288e346868b150a2a2c3188a88943b1a344f58a830c622a02503c9dd096625924eed00917f125965ad83c318f124562c789a69057227c40d80791055227e039807512651af65658ac90b3e27ca34dc13d00fe000434d86bc90a30b4409c47fb940e287450b471387fe137c29c45cb8d12172a063c173018e058a09cc17102711b6e16186648d97175c80746c7801a152c52a45158a3a14841e7441d892614141fc8538878f0cc41f683c68837146c780815087df09fc247851b0d8e03721a5c49701d90cfe2eb8650805b1a343458531005a14ac22283ee805b00b4346868b0d1e2bf419285350a620c8c18f8319001a004400980ab04a603c44288a3d113e2c342f1801915be0cfc55f402d8d1a1a2c3fd8007005a1a34345868f15fa0c94298831f06320d2c1c680f1113e2454298852b087e107420b80af202625921a5c02d0a961a3434587fb0d221a3c19285310a560c7c1a58583087e155420b80af12ca03b444f402d8d161a3401683ef95be1a3c3898afc805b2e8c36d851500da1a34345868f15fa1fec51d85350a6214ac2b4856b157e27741ca833b067e00b400a902315aa001c42883ef02da026436587390f0a10fc20b841b15d62bd42678fba94070f3c1a34987840a0792364c6910d1e155c1bf8ffe8a2f158436445158a2a145a2bacb790c2e2e0213ec27d037d145628a868d0d161fec192853506460c7c18c857510a202a4053800b1406261c2a7834900b63ff22bac5150aea280c346868b0aea002c51d80910d1e2bf455f80350ad2073c5d14a038702261e346868b0d1e2bf4298852b088a2b7c389c31f06321c4a2bac5150d1a1a2c3478afd0a6214ac18f83190aea2afc36d837f088a))) (q (q (ReplayFast.packedGroup 6 0x279c29d4ad387ae0ebc78a835a95930d241a6836b085a0d6455fcf6b081d2af605f86cf0dc12ade351872304750abe0a9808685530aa415749db8a9e276a157c2af064d2aa62f285aa87970f2c1a6418f8482063a553c3d71e0d2a861b78358950f0fec5434a8f87a617f433585c09407280c1b24a89886636ea543c2331f552a0e0de817a94ff06bc0bd4a79876629be22383d306d12996257836506ce0f4c2238a6387663dfc3dd4a5786d60f4c1b246b983f2170c2de405381263c5c35c8052947f0924513c23b14473cb40bf4a1b875e285e7898334942b1e243d785fa94231ac43eb4a0f8e2e1a9a502c54f00260d323e1c32b0f85280e1e983ae93cf3d5c20749db802606524ebc3af06d60ed41a449d58d2e3bfc1ac49cf9efe0ec24e6c40f1ec20ce24e4c32b1fc1271e1c08032938b0f0c1d74983875e3c4c19947c3801e3f823e0c3bd06691eee25784128f630f5c1ad47ab8b921e843bd47a98bfa104c33584a50cad01ae048806a8f470b747d0479b8652280a1f7c16b07dd1e6600689828f27003455043c789aa0f1a36dc6850db51dde0b489d68e571a3c5a0461f8d0e187a095c169025504a60b48128825b05a409646718d0619c2339c6830ce519be341866e813705b404d409782da025a070c16b01c103760b580dc81bf05ac06f46658d0a19922e4c6890b91000639580008e4b1cac39246d38e561b4a372c7770dc91b463bb86d08e2f1e8c38b47738f761dca3a8c7bb0ea11e3e3cd87aa8dc71e6c37147858f621e6235cc7b10d711dfe3e187928d6f1f0c35b477d8f821ea229dc78f0a75146e3c2851a8ef71dfc28d47798efa146a39ac77b0a351cce3bc851a860f1cd418346a78e660c1a000c6a7000126f6348811b1fd121461948f40829b059c0a6414f82ce053a04cc16d013105460b38150818f1424063405d80ba21421a5c173069526ee0099004936f05b480a49b5823631524d4c2891f791dc60078770934b0ca47c6499185123e1a055c175015502a60ba80a886930ca41a440a782ea029a09bc171026d058e0b7816282bf05bc0af434786520d1a1a6c3290699109e1968426884b0cb42124423865a108a1a2c32906890d9e195836686c70cac1b1436586560d92214c32d085110ae196842a81e305cc07840eb82e603aa076c17301d919a634686688c571a3c31546298d1e18a2313c68f0c4d1896347862482bb05bc0ae416182de058233fc68b0cfd199e34686668d8f0ca4363498f9ff61a824c5c55f1de91c363dd870c8e6f0c1c28d8f970e6d254627483cc8f0f14ec53f87868e5b1cb41834739860e1ce439b49458aba0f841b44917813a019248ac3bd1e4522260218be8864b0c94298831f01e20352426c1f703c120ce12a823e8fa70a5c0f381e28fa3010c78d47b3840a06b23c1c2b103c91b0677b819e8d7f1a7419fc2b10d1a1a2c19f46a182361a4434585350a4616e434dc5bb041a0f9231aceff0e3917d6782835686a3129414b8f4a82f309240bc42c18e561b0210fc7770d7d046e2ae855f023508663508c368237086410f854506460c7c2a981d503ae002c7e1855304320b04291855b0a62087c057847d14c2154c31a869b06a21a4434585bf06220c7c13483230432075408d852b0f063cfc7eb84c703c6290c2fa8c7a8f070f5c61145f5831a046c03685430d1a1a2c19285350a56148c19181db03e6194405384c70bea290c638469b8432046c036863b05810d461918219063e07540eb800b0a8a001c188831f04d2087c19285310a4602bc530847d01da25144448a5701720d445e94635823601b429a852307c917d634785f50c2e18da2fac5f30bee25e4039884c8b6b010434d43518d1e1a2c1a88ad903190d462f885f714b108662af811b0f0616d42a9855d0432308c61585f50236156c10c8c330aa630ac2ae8c230a861a3434583510ca2193c15884a517c601045f48c2e8433046c3c1855d0ab6154c2da81f90c6a31bc62c82190beb0f5c2fa4219843e3cfc53c821f015e02c453082188c6b046c18887830aba156c2a985b503f21a3c18f82690c6a3144544900b07ae1ecc54146358622156c18f8269043e3cfc31a83518aba154c2a285350a620e441ca800d06a2001a31bc94d00e620d21a8c531023601b418887830aba154c29a8391072a00342ad831f04d216d410f86910d1e1a341928523063202bc058847d14c203b41598351031a00c40f185f10c6e29645378a751f82167452847c78c2e17ea2fac6910bea1f1c2b7856b154d1f1e348868f15ae15b455447b38be229623c1c55d023601b4348868b0a6a148c50b475986b617ec3a586f58f361eca33ac79b0f8d18ee1928523062205840568162843f157410f463584ba268210fc55f0ab6087a2fac6910d1e26d21a8c6910d1e271a10fc55306220c7c13485430d1a1a2c3408a1b137a17d450a87590dea079432885b5106618d40568a79058228444d089d50bee13d41708b0518b219d412b87d10fa61cb43c183510c760a643198307043e26ea31dc68f13b618ea3c1c9d50d1e1a344e48633135215ac54346358d16150c34686511066046c3ac8a1506220c7c134852b0a46131452186350f0606bc4d3483398ba273463d4783951e274c2fb8c5917fa0a841eb8a228deb17d43ac89510de91d664db8c328deb154c2fa8a15137a) (ReplayFast.packedGroup 6 0xf341f889be95cf15a451d848b0ade1a443408535064602a4412816d07e61ac43eb8a9d8c2e19ba54dc2e70ce529c62d28c789403027442649cb8be619c24c4c5d708f126162f98f20913b002c82541698192046c0b48c790b4a1a843c0c32b0a9116962eb861718e905a62b4836b0ace16440b489cb106e1e5c2d283b520aa0fc21e3c11b06c905a62c8856f0ad20dac2b383c7076a168c0b483f18192169c350832b07e1169e1de8c4a87e3046c2a485d707e1133e4c58c36878f0dac08d853b0eba0eac1e983c687db046c08cc5db0a91032608c865b01910f1e1b286a0857f14d42958fa3068a00441e741698d220d2431e90551311032608c858f078e28ec316836b0ace1a44347868d0d0214ac29189cb15ee122c50084c115de28f42778aab106e2a7407987970b4a169c1da83ed099e415406485ef02d2244c087889d130905a60b482bf00a21e0244ec68102ce0b9c7da40c98d221a34295862d0a46130457784cf155603cc51d84ef0d1e2bdc340853114ee19b42f985f114e22b9c23c80b50192033444e898502d60534359851a94031a343478691078e2bdc1b589cb0232163c2b39057106e1e5c2d283b520aa0fc630b8a7682330f1c1b585930232272c0d783f08233164c1e38a3b0c6618c408c856f07e11d86223841282331a842c9862d0d221a3c2958523063e0c445768a9b0f22130454c84c702321c9428b8c7520262f3c4c5846b04d2035a1e3c56d078e17342ce8593131e262c10681f9137a0f4c4d38b6d0bcf010c3e545cd8b260fc64c7898b03f2269c61743c78ad20dac2b3868f0d1a14d429589d914020f1c2d08ad1079a17342168593106e1df42f343c78ace0dac2b489d9168e011c500821b0d1e1a342c983f10a6a14ac79785c90f1e1e941e38ad1205e0f321e3c761078e179a5a3c68f0d1a14d429583cf16aa2b441df905518852806347868d0ace0c8c18c8a01168e3bd4568905303ee2d5481883bf1885415e28b86a09deb1a343478a010a6a14ac82983ce968f164c2b38b470b573bd42d54b47876a0ef41e18b4720ab1aac1a44b478d1a1a3c5008b4720a70c8c18f81f314f940be2e6842d0bcd1aae191831f0d551736194902f0b9941461a58366a09f06d40cd49d986d61a3c34689cb0ada15a44ec504d81da00ca825c1c1032141262569047807e3c62822cb9f172d0cfe35085170a56148c260833f0985305e51f8c16a08706d40bd90419eea066a3cac6a90f293f6e0ed898e936706bc7ed49b1936226ca4e9c75d076526ce4d98a3d13a540fe0d58a60953f000c350832b022714ac18c81131f6d29f64c581d493631a44347868d14fa28f43188a9d153e15ac4d84a7d8d1a29f481e856b13a218cc4d5503d8d1e1a345788633152940ee1da8344957f2afc1ad50398e4608fa81bc6750c8d40d602086a286970c7c003803701860d2a594c73b066d1e6e25684128c13182459445cd8a6a14ac191831f137617343cd4b9f88662e7a62ac25b1e41014e01d805296530c7c188826a963b3c0c0ce47498e921d5a529c1c103511d1e1b6835718aa1d1a4b8c36d1fb90b861708b29036a2c72170c1b3037a30aa16ac2d505ce0b844b88a53010a03340b1430582da1dec3bc86af0dae026418280e09f4f149c28f849d092e3e9a819c4dd098d40c6009834885eb0bd40b0402f805e0a3c078502f80223e8a5b8cb6f16e214e2816c5db097e02c421446358c6a08ea815c0d9006d2f2e0e18fbd0356064c14082ef04d52f265e58bc9064d3c4e1de8f12a05310b42528428a04f09540d5502584ba0672811c26103394086223901f885a109a80ec5530a91406e25f80b118b1406618a831b0499405678f901384be08fa7e1c32d1f85042637086e3021140361668223064d40262ae8364969b2d345a58326a00b185c2b94fff84ba06627fec4330bd93fee12e823a880310047d54feb87860ef468d4fe9893a03b27edc2410325313612e819d035e31327ecc6f50e0d313662681929f7b15647de4fd188a20d627e0c3fb06c93ef60e181a89f273e4c3394fbb86ea1f027dcc28903ad3e8622383689f2f103c7c6c36b088e0d9a7c3c3b506993dae223835a8bfb111c2fe4f5b8aae0d920d2cfa503492f4e1c68bd29e9b11ac7e2836707f23d3233cc2830cf209aa7a6c36718b20e1425a4f459e2e1a547b28a029e830f6c1bd42cb8cae193c16586689e7f16c42c549d7850e189a374c6e9066909c61eb89d684db09c4185826c93af275c1ab4f2d86da0cd2791c1f9033d3c4e1d884a5085210b419c4f0f83720672501c36b14053c06252844718b112ee62e8428896b12d425d85389deb1e5c41b4c6f9e562f5a62ec003069931662ed842a98ab3c4419a4c51881e1da43b28f651e220ebc52b83328d2b1a5419a4c4d848208ea611c11f02e204c429c4a63895e298a5f8c25f15e5286e1b4836707a60dac50d4bed801a0e047d1437b86f60d925f4c55706fe0d925ebc1b302f52f4e00689a4975f155c5d74bc184c2067a3d4c6f50f512a3e547835a93cf279c3da4baf86fe0d9a5cdca2906b12e3e1da842d06992d7e1de87ca96831cec3e04b0d892a189a57ec29702392bee124817e95eb0ca42a5854895e7092411d4aeb86d610b47d14ae38bf615bc0ce4ae186da0d6256fc37106b12b6612a81af03552b5e30b85ea95ab)) (q (ReplayFast.packedGroup 6 0x83429583190a2e2aac10d8fb700c6024403e82e18a6a14c4295852316fa0ef45b8407d8d221a2c08d85bb03f216e41e9804307661d5c35d807c85830d0c03580110226262c191831f0a9607542c986910d16046c2dd820d0d4207e42dc83d3069630ac5bc8c1100861e444d382c105c201f40488792869718b424189b0822701ac348868b023616ec2a081db022601a21a1c98b06460c7c29a852b079a152c0ea8aed068618b403586a10d221a2c08d85bb0a8214fc3468483000e0d9c77a834b03b6016c4d8879317ea31b460882e10966196c4e8434b8a8201ac003811b0d420d9c348868b0b7616e40f18a9f06962be403046bd86460c7c0048fcb03b21fea2d3c5a718f119b65a38acc8907150454c8006867f167c4f0421b8d1a27ac5658633143904de21f834680d71a2c29f868d00d61944053c2b10a561a2c346853f0c9e148c261869d0ca20a5c2528691023616ec0fc85b907a60c7c188898b041a0cfc5f18b6d02c209a436f8f39177901ae035821b014e2d545fc8c79007e164c2598f18814f086c295852300d6131c29a83cf0b22029c09b848305a904de10d806b026d120e10d806b0d16046c34885b907a612cc3f88b3c814f029c2a6854f043614ac291806b098e14d41e786910d16046c2dd818503b604dc4d88efc826f1a2c08d86910b720f4c5ff80450f95029e10d852b0a4601ac2638319026e14d41e786910d16046c2dd8323063e0c440fb80a705aa120c60c8bff16b607a410688c902c203e4494448386320c8c0fb89eb0d1a12cc3188bdf13ee07a459e42d58d221a3435e40a786320c8c0fb821b0a56148c03584c7026e14d41e786910d16046c2dd8b5517f231e425989f3120a012c10680a71085086e035868b02361a442dc83d313ba259450380450b263c6a035c06b04362594041854b0b2609e460a8c6d0d221a2c08d85bb03f2262c61782bb836a269a13cc3c3166d086e18c832300d607dc29a852b079e1a2c08d86910b720f4c347868d063e0c4410d8c7918322d6c2c8803f03d20ebc4fb89f5137a1d5210dc6910d16046c2dc83d30b2620c42b388e50a6a14ac1e789eb06320c8c0fb86910d16046c2dd85b90d1e1a343408523063e2b3c4fb8ad104360834053884702da0fd412585cb14621e9c3cf827905761ce43dc82d50cda187c2418ac690630c6419181f714b620c44a08c6c906314d429583cf13ca20c252dc5350a560f3c34689e513ed20c62b38323063e29f44e141898d16046c34885b907a61f2a035c83100d614d429583cf0a9e020c4e1868b02361a442dc83d313ca31e40c48b5a93cb1a2c08d86910b720f4c2c988e58cb61fc45aa48318a9e020c2a6868b02361a442dc83d318da2d440c4c5910fe101ae4c5806a81070c8c18f83190622310c1e18fad077a310a035c1890a9a153c348868b023616ec2dc85410a6a14c4191831f03ae01ac1f08fe101060e44826406b86460c7c0c481850a9e14d429583cf0d221a2c08d85410a7e1a3c34685310622029c0f18007153e3bd405880ad088a099c306904514c2279452f8a5b106201ac4724efd8d1a31b46208bf50cb60ef42598aca9887310c1df8b549deb046c347868b0a62148c18f8311016202b423c8c7584ce183a48bc009122d2f3e795817c968f1a3c3468ad10b3e27d257bc4af08212bb629a852b067a0f32573cefd075529c62a0800694031ee43bc49d9894a12b42598c6517f202c421549d39e5e272e78f823a93871a44347868d159e270c2b58ad0937f0e043cc900306cd15b62b6817a937b1784412498d83f207824a0cc1103d22d42492c7850b5121de51d859d00592096795817e8dbf010436f474992b6250405d88648d7f16443e546b38cc61cda2d2c3d70e923f5209ac13510a10d4e2f88352829f1a84064c0c9029e2eca245c53b07e3010c351414f937a0f841e982bf029e0dac08d868d0d16262c1b38447078e0ac432984a50b223cbc29d8f5313a6010c2098b74878f046c34e8be3184e01142c88a6486ef07cc0078190857f0cac1f6421982361e020a7c98b029d05a612f8a14829f0cac0a7836b02361a3c346868b063e0c44617869d0a921afc15885db0f0631d452a82690ca6078c63281f91eee29d44d084a51ffe26443848a251eae1794208414f81921a8419585a50b22262c350832b02d212942b48a3b14e203242c8814f13161a8419581690ace15bc1b58323063e30dc3c8853b0d521d7415f83c703ae0f4c0058377075e01140ce8bff1fc208621bbc3b514e6169a15fcb07065615a451d84ef06d6046c34089d909a20afc598800b20a10afe3c886a9091615bc1bb86b1134e06743eb82e51395053e4c586a1065615a451d816909de12942b3856f091603241b5811b0d221a0429a8323063e07544ec84d1137e01b41b38365140216942c883f1057e3fb443b816b14e22cc41bb80190a36209435980ab01060204428898d124a105c172814f095e31a2538c11b0d1a1a2c2a486530bae0a5c15889850d3a30ca2d2c11b18f216942a44a018d42262c2b38323063e0754500879307e22e9a500c6a106d6046c4df836506460c640418a00937f05a44c5856706460c7c0ea89d909a21a841958569147613bc064836b02362b9c1b3854914e20fc400687992006001a1f8c98b0ace0c8c18f81d50ade15a434885350a56) (ReplayFast.packedGroup 6 0x4ac37586af136e177c0a4805b01023e8431d41498d1614c4295884b1f8610fa02cc5350a562e9c16a83cf008e28ec016859f0d161a0415f8059029621bc42e887b02ce0b0c26d812b00b61bac37689af100a1abc11083f5136e051c0a483070c3a1cd20a5c059057e14d42958ba705aa0f3c02383cd147600b42cf868b0d0205ac13f848f029606340a381490c12198416184db02561bb44d783070b8e1cd2330c8cf00b6203a304c043174e21dc2c880730f95135e26d84d712020cec484418d865e011c496805b103a1d4c4b4833b0bbe25d20a5c059057e14d42958ba705aa0f3c0238a3b005a167c345814b125a22fc02d82c309b6207409589b70d5e1baa0a5c48f04fe05ac29a852b174e0b541e78047147600b405a8681016e02e40c6863b00b6182411083f5136e1abc33186610d4e052c3bd46098d16213c30482188c7714d42958ba705aa0f341e78011147600b42cf86a106561a2c29889fb0bbe27e40038417087d016629a852b174e0b541e6832f079e011c51d802d0b3e1a2c02f805910f6209c3a989f10676177c4fc42bf8a560c640798fb70c760afc30b86a10a6a14ac5d382d5079a1b240c4832b0056046c08c8c70857f1a8428b818900560afc63d463b81e600b40c4868b0a56148c26188fd052e1b042ef863b008a14d42958ba705aa0f342c886a102361a2c53284af06762b72360c045174e21dc05a85910d42046c29885230bde11e41b483d3075e40543ad46bd88aa298a31dcc670432175c63442198d4200ac10c45cd80263e72241c77f0f5e15cc56c85fa85c3044c35042d590ee27aa10dc6910d1a086c4f989ff0b3a27f210dc1e70d221a3477d82d483131a840c4868f0d22046c01585850646160c1c4831f0436262c0e9421b84360624476848305c20624015869102361a3c2c1836b0b262d02170c68f0d22046c01581890b0a06bc2c186a10d92164c346868b183e196c0168789134e3bdc0fc819d0b7e17dc2f982e089070624476821b0a6a14ac35086c9079a00ac348811b0d1e160c1c485850c5a1a3429885230906311c28b865b098210ec61e84ad15962bbc5788adb0b42178c4ff89a91471120e0c485670d421b24015869102361a3c2c18585035e0dac29a852b079a086c1de84830a6a14ac35081890d920f34015869102361a3c2c183890c5a1a342918b2d0a2e196c2608b25095a2b2a241c3bd0f821cf435b80230042196c348868f0d1a2b3c568827f091e0fd4110861f0b961e843de421b831200ac348811b0d1e16140d785cc8313164c35081890a2e086c4c5898f185e07e43c48a550d810c960dc819a8437196c0c4821b0b2600ac0a786a10a2e046c348868b063e0c444c5898f03f208342dc83d304d20c946198b8100861f2c4d383b514ee06e45398b2c864b00b4347868d0c2e29d455d85f705c30d74574421b8d42062428b85931316263c61581f90f12402c36041898312317c256859302361a44345898f041a16e42418b788313086c015814f031214ac3168523098214d4191831f0022002400783250d7a0f340ec84ad0c620d2c4e1421b8b26086c31d859302361a44345898f041a16e41e9802b0f163d547b2842d07660eac02183b5069a0b8231dc11b0d221a2c4c7820d0b722dd4241c3d30fa1086e35084ad147a2aac4e4898b131e2f1c61381f91f8d0626295862d0a4613042c9818904362d5401f811b0d221a2c7b985b8843714d429583cf04f20b547ed821a8313164c191831f06320c442568c65169a00fc1e18188869731941de8c3c86870ecc1e9876106d10c96348868f06460c7c7e58009001e2acc55881d90ad626e2160c91b133e02e443842bb84b608ea137c36b06ad044e01585d70431029e239826880fb2a5c07b890e80d711ac215402b8d221a2c08d85bb00d61a84106802b00fa029c0898c79170a00442c880430b4e3d14625407d80fa00ac348868b023616ec10685b907a614fc3468323063e0c64188865103c631e45c28c1903ce16441378c710a96169c6258fd50eaa3cac788879702fe2aa419c426f805631e42c886910d16046c2dd898b186e01f4191831f06320c4460c81f90575044e03e802b0d221a2c08d85bb131607e429a852b06460c7c18c831102260f342a580a7186e31e46388c19036a16444d3407d80d614d4295807c805701ac29a852b005601f67c1800f03e6044c0f1402b8582262c350806b0d16046c34885b90a7e1a3c191831f062200ac00180091fbe074c03e89b504d2034c1ae858b0aa101f6191898b063e01ac015800903a61a2c08d853f0d1e0c4403e8c750d16046c34885b90d420d744c5831f062209bc348868f0b1629844d08ba280fb00ac00182c1068618b44c5853f02361a3c34585310a56148c18f831906221834137844504a6109c2608a6100fa27642568a1f0492303203ec6910d1a293c5368ff714d500ae1a1862d131614fc08d868f0d160c7c1888113090601f4306802b04de2984521402b82361a841b3853f0d161a3c30686910b7608342a0806b000e18ec4c5852b063e0c6418880ad1f6e09a403180d500560c9203ec541000e18b4241834302260b044c5853f063e0c4477a807d04d2290c52a8a61015e2aac10d8a7710ee17cc81e407d8a7e262c2a0806b000e3bd4345811b0d221a8431684830686044c16085930b76)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c188811308f209ac1b3897914ce0e0405b80ef1135053e350832b030d04ae015811b0a62148c0c389890a910326291831102be04ac428408382ce017a036c6a10056046c348868f0b062a940648c4080bf017c0168ba70b22062408d86910d1e1a2c29a852b00da0f346258acd168e020c1b581f316b600fc19a873f1eca0ebc1e985b881070624350802b02361a443478583154a0324638406d80be00b45d381890d4200ac348868f0d1a14d429586c918e2053c0368aa515762ad41e7859f03e627ba036c1890d4200b405a868f0a6a14c42958323063e0e040778b3100da0f3c0558899108a005c0c5406d8056017c1bb81af0315017e016805f010614d429583cd002200b405a86a1065600ac08d868f0d1a14c4291831f06320c44003806d030e15242eb826b08f2092c1b3898b0676298452e8a750bca2892036c6a10d92062408d818b035e26fc036418b974e16440c4898f131607e44d38c36810700b45d381890d4200ac08d86910d1e1a345668ad10b3e059c60d80830b0a160c36481af06d61ba4625408383122e9c01686910d1e2b340b38c1b0d1a2b442cf86a10056020c5398c4b18e2053c37481b5099d059e01680b50d420cac015811b0d1e0c7c18885490bae09ac528898b14c1020e191802d0d1e02d40c486a1065600ac08d831f062207644e0806d0a92175c135903f14a101b66388b31037a306a02fcba70d221a3c29a852b06460c641e781f70cd9016621989cc805b1a84195802b02360164016854880b3020c0c682e103121a3429a85310a560c7c18c8c6900b20f3421d8c4b0b4e10cc56285e1049a28b202ccba703121a8429a852b0d9218f40088013031631c41e7896500da270a016c18d0106000c02c80b50d42046c18f831104d61774016805f031606ac0b3811d0c9a047a016c311063e02d4135818d00b200b45d385910a6a14ac1e6821914ee0d2c2f8904515a908662958531087602d429184790432319c7a3896d158202f452542198be217cc526418d974e16440c486a10056046c348868f0a2e08642ed8c7b0c2e14ec63887430b061b241b58c4b0b4e0cd20c5c6c90d55020e0c486a10656020c5d9818780560fb2041c6a1065600ac08d80831f12049a0b5cf910ce5020e05a831f062209ac0c48bb3016a148c29884791316020c016868d063e0c645308167056209340f181e703e6305c2f88a690bc22882041c059016a1a84195802b023614d4298852b0a460c7c18883cf024e15242ed85d708f209ac4c58a6101da10fc1a68083110e250c05c8a4c82cf1a8408d80b50a4614c423c836907a62e9c2c8869d17c6309c61980450d79052e482896f01ee2a02088c0b1097e047a087c8a3125603fc4934059816a1a3434585230622057c02c810f0222194c093405f8a560c64008813880b302d4291831102be1a841958059024e04ac003863d022d016e04e803280b3017c05a85230622057c0c4805900b6052208bc2b103c5016629a852b079a0164015811b0d221a3c3468323022e052c007800b0156211c0b38a310316061c4fb85851386012c5a841678d1a14c429584450bc62b120a5c68d06460c7c18c83111f521c541248a30822f04345d3405f80b22e9c34685350a56017c1e68907021b0ef45cb405f80b21a443468913016a148c188815f005a2e9c0c486a1063e0c64364805f022e0454058812b121e23ec0a58b0718e213bc2f785c50f46093446f405f8d221a344898ba70d420cac003805f0c7a241c2d088cc80b30164161810c80b30164086c0b50a460c440af868d0d16049c086810f0222194a086c10d0292017c2ef85e102cd017e29a852b00be0f3a0b3cba70d220c7c18c816704a623742ce88d682cf003c0098f3b0106240a093c1891765043605a85230622057c18f8319021a02c41268126829731a405a85310a460c7c188826b08f231ec12f845511cd049e298852b087e177c2f088d880b3177c05a85230622057c02c85350a560f3c29881271ebe052c0098083088a04d20a5c5350a560f3c0c486a10656001c7e1812b12ca14c4295843f026b1784516412b8d1a1a2c08b81150ca5049e02c85350a560f3c5d38323063207dc03640818b223c2a036c691063e0c642f0825300da278c2d18a2e80db16742cf89de80b3136c09380b50a460c440af80f3005a011c09586e70dd61d8c35785df0bc202d4291831102c62e9c350834f02361a4429a852b063e0c6402c806d079a0044030808106ca0cec126833f146d01b603686910a6214ac18f831900d2019c008800f010211141298a35146e13dc1f483d880b302d4291831102be058c5d381890d2214c4295831f0632016409a81490022003c2228253145a167451b41499f3a1a8209ac0b50a460c440af805b8d1a1a2c08b81150ca62eca02cc04700da1a44298852b063e0c6402d813501620164126843f136e28da09ac5350a56017e42883cc80b314c4295831f063202c4126843f105900b605a8523062200b47b8805902c6057c02f82c30291017e29a852b174e0b541e7806d079a0cbc0088047147600b42cf81890d420cac346868b0d0204d402f885d000e19840b5848f022e045405883f50ea626dc488865309ae28cc63484a90a3504d63458135119d052629a852b174e0b541e780f300da0f340088047005a28ec350811b09b6) (ReplayFast.packedGroup 6 0x201403780f516ba2e2c043811d105a1ba40f383cd00cd20b60ba8171076a076c033480582ea05c434986951e560ed4402817a903b2cd43cb8b9502e605c442b816f10ce207407a80f7111e20b40ba81db00ce0ed434a482d82e605bc4338175010e21f4413c07116b9207618b8b35063a003c190830f1f5200245858797103a05cc0b78867172a0c7418b8321061e0cdc39e8f110d6e1a4c011806f03662d7426b8f80903b05bc0b88003166a2e2c08f881d097e003c18e83170a5a05cc12986671102179444a481d82e61e5c5ca85330a5a2e7421e84331125203e3498f2b02ea05c434a817f076a20160f380668ff714cc29285630aca11f23f8c71f047d1f460b78173123e02dc43947b98a6614b480347a388da09a23cfc17502e6266c4428017105d1e5e0088b348f2b0dd41b68b208f270a2414081aa8ef70e241b24761806e00c4249840702cd08c6118822501151b1611083f50b9511fe13f848f01be1b1404c447b88fe147c23d4757865a0cac249847482a301c4171815082c7143c0b14753893212441b3472b881e3d8419b418986560d740c4903109ca26ea38ac5d51f823eaa389c453081d00ae0e0800b0a9a15647de8193113a06ac177828100551c0e2a781928dd707cc0f146e787fa02aa20ec55f08391a3e0f9868e8dbf0fec2d881e103da3eaa364c287029d1b062a686ca8d1f1a3c0f046bd886612d2355c1f307a11a86280864b0cfd1a7624f849b1375148e17785228a1719a432942c58026153c16242f38a160bcc33f45b98b7208a62e082291f551a4627e8167092612444dd4189831214144dd849102cd062e27e818a8d1f082c0f1800f03e60ddc345868f03291a362568410858b078c0f08191032a1a3416286908d1f0b14347469185d61a3e112814e8d1b06541448190810710440418ad6839b002c0e681928d1707cc007837705120652330c00b03821982340c49f0c5519be2af87b28cdb13940b3466183220b340c9464d840e182231ec36f066918ee2b281ac8b8f12b42e3402f894200ba30ec36d066d15d62ba89868c13079416381e08bef081c0f045f38abe17022f3c64b0645062e249818a8b8f0ecc2e2cf7f0825169e10381a88b430f7c1b44585850e18aa2bbc2a703c514d62b285348aeb06a40f082e9050614c229ac1a905060794174853503c9033617880cd0a12058a2b9c1f900fd14e60fa81e28a6b0784298c22b058e053a295c55f0351148e17481e48a2f05d40b9800b038200c226bc17502de133a25ac4b50671133e102808685ab158416a44b59ec21042254c4531ed9128e6378702889715941b24449840e079221dc55b0cee183220ec5bb0b822a1c0d443ed8b2612cc1d943e9845a2aba1e3c25b16390f0604e8009122e018c1688fb6844f02ac11381e0877318144eb434b815e11b42ec8426867f0a443954327890a0372191c50705e6182c33f431f846a02aa18cc1b90ae61e540ce4311894603b2170c5771f550b562398368857f1b5406e42a9894618aa13cc5d71ef5094626f84e5085100ae015900c849f00ac7a6421b8056308a10cc02b0969063601582a8831700ac3894189805610720c3c02b1f5d060e0158f9e82cf00ac29c414f80560c9a0a4c2510626093a09ac1af033104ae14b81e4824f01f44c0411b83d21be2089c0f911f5043601d86a281df282c50686311411020e7ab87ac80db292419b405f87a60d5a016c1af032500ae09386a10656017c0168187005500b629a852b079e00441e6402b80be00ac00885310a5610f40078ba70e2a4114086868f0d1a2b1409a8ac28057017c00186a1065600ac08d86910d1e1a3434585350a6214ac2918323063203bc04181f70c7a060c2a4800b0b0a175c09c802d087a0e5c1b283d30226194c0f284a5098607e408e813b02a604ac5618b9f00d904ae5d3859107561d5c35d8575008601fa089c53100be0c6419181f7001618f429a868f0d22046c01581830b0a0e5c3508ba70562076c0d483c6810703bc5d382d50d420cac015811b0106044c0f4854903c60ac4326821b029204ac5ef84af18190526348868f0cd904ae08d802b0d420cac2a481e305623f5c2eb812b095e2f8c4768ef882272e9c16a868f13ea044c095cba70b221a84195802b023615240f185d7052e26146334113974e1a3c4fa82d50b221a84195802b023615240f185d7052e0ac4326821b095e26145fe408386460c7c18c8311169a2e9c350832b0056046c2a481e3056219340418b3c81df09e45d34083895e086a02fc149005a02b434e898b172500b65c486a106561a3c34680b5005a020c093805f02562ba202fc12701062e9c02f802d016a1a8419586910d1e16740958ae4819313ec1738fb2810706245d98ba700be21dc04185f7089611542f784f507820f0c1dc802d016a0624347868106460c7c18c8311029e2d341a58b030d621f5c064826b15362532041c44703121a84041844901de145c0a78c7a81df31a40778c66810706242238083174e017c43b84f507820ee434086b10fae19ba041cb0701de2c1202fcba70b221a8408d805f029e020c223836907a603bc1f081130bce2e02089c05f0d42053c041844702360da41f083d3174e164422a85e716e903be08d868f0d163e62041c0b500be14d42958083079e0f34064802d0d42046c34785310a46)) (q (ReplayFast.packedGroup 6 0x14b40b9829b0b020e343208030853705d418b832102e600e401981cf0b19049e0b88175101a05cc31f857b118e03be01c8017165d037e299831d0c4e19640b78171116e0d4c04a81730bfe180c30088e901aa02dc32a8bd4812b1494187862d01de19fc09386030c020254150816f02e6035429683170c5a199c4ae8a97151a290405e865b179902563168525061e19fc2f7852d062e199c0b7816502e6129c25884ab05360a7c0898685012a03e4180874912b612143bc877308b90256342816f02e603540ba816502e222ac40488e111e602dc13982df090a11745e687750eda197c36e872d0e66025406f429b82de05c4182412781de14b418b862d0cce05bc0b8812705360c1608180ff0c7222f214dc62d0a4a0c3c33f85ef02ea05c430f829b060a0c0407c880907ea0fac47b85ad11e10c1614f848f04fe14b418b862d0cce044c34284ab094e05d40b281710a6e0c8418285671f56197439b85f101f2202411088f68be305d40b788150442257a14dc52d062e18b43338113053e1494187867f0bde17c414d461f82de05c44b080f911f1044e0b78171022517c60ba8171060203e4171880911a20fd42d788f6860305d40b7881507ea0fac4af85ad12ad0a7e0b7817102e6215407c886485370bfc18084ab094e05bc0b281710a6e0c8424783050d62159c3d28fab0cb617244af80f911ed049e316852d062e199c0ba816f02ca14dc1908173024e3eac317829b12ba20e454b8891152a2a4c34282c304fe123c11083f50be21b7439c813f01b90a6e0ba816f02ca0a6c14f835301ee25fc4c0881b0c3e25f2317c17502ca05c40b988f5121e2434406885b12160a6c14f861f8d0a09fc11083f50e7217c63d3865b0b91049e3168525061e03bc33f85ef0a5a0c5c33385670542049a2bec0f709b626021a9c16f02e205cc43580f710b50c16343827f091e280430f412782ea05bc0b2817102e6257441c8a9711ea224454a868509b609fc247861f0f7a1efc3d086c5152616b454284f907d61ac2077c52d062e18b4333817502de05c429b832102e623f434181270c62257441c8a9711ea224427d84db06a6088410e8217152626ac0778fab0afa15fc2d88a9514f62a14247801907e601cc182435382e223d429683170c5a199c54b84db058605bc4ae84fb05ce05cc448817510721a0c0b2853706421a9c18387390fb22a8c2f786af15263eac1a98a950af629ec1f9848d0e6d0d4e0b888f50a5a0c5c3168667152e136c317816f12ba13ec0b9889102ea20e434181650be2123c54686b107e60fac32d8a7b06a62a141ae8c528d5f059439c87a702e622440ba88390a660c741fa86c50e6e159c247862915291a9e0b7895d09f605cc448817510721a0c299816504f609fc13b89ab152a28ac31f8a9307ea21bc2b385810b9629ec3d2848d0d6118fe29b83210afa3eaa319c0990d5e1a9a093c16f02e218fc31981268c6305bc0b886310227044c4b1488182ea05c418b832103ee0044031487d96760f0c5fb487b8b6e195a395c36506d20dac223872a90ef1a7c20848738a12057a437c28d0c55219e11680aa90bb01040004857808a298a427c36707f20da22ccc5990bd9212e2eb8656908f137c1e748458efe1bea421c38106cd21063af83b2907f000c7e6483d8a1e19fa348c43315ad082626f883b07fe1a42100c2090402053a1e5c01107951f4e0bf87d304790e6619a839906ad20ee19489ba9063155457a482f841a1e0a416c55706fe152c2c348298006018a137c26f06911a6634c8766904f07a40bd481d8b020e42053c31d02de0c3c0b980cf014e034240bc8170076010459d4817966600f45b1480f8cee3f4a405c19f047e20160fc812a9003163c29d47b9863a0c3c1354797863a0c3c13446f388a6096c7a546f186d61bb60d785888d430dac01945ab86d63f7226ccbeb06de2c4a181ca230479074e0dd804316b906ee0ba816f041a021a0a6c20d03c9051e2ad85d90a9104b629b852d079d036e2c98ae680ef196c2d5406f82ea05bc037881702e620040b8880b166a0024007879700060c7418b8321061e2c2c5808b951f52207406d87b900ee20ec5c384d90912033c0a3812d037605345c584fb023a074c42041bb82ea05bc40b8173100205c4405816501ea2014407827b03760af417dc0dd057f1b5c398412d8de21bcc4d786d7025a0c0c06e41d38c161a820a3c2fb05fa0afc09640db82ea05bc40b81711016047c41f80f9171501de18e8b35062e0c3c190800f1f520024585806f0f2e2e5403b81b31f0206ec0ba816f102e05cc40080db000620745808171101605943dc883b09b2074c40782bd025a1bb418381470dd1074e0378797166a0c7418b830f0642003c7d4800916162e5403b81b31f0206bc0de8ba10ab206a4021820f16b901de0ba816f102e05cc40080b7105e0c5c18e8321061e3ea4411880503a60684043882900ee2d7240ec17502de205c0b9880101a220f405c8b8680df000c59a800f001220740378b0b002e0c740b78171064205cc45688c503a6209c0d080cf11c602dc5c3482782e205bc4568175010e209c469406f966a0024585881d002e0c5c18e800f06420c3c7d48797172a000c0b7806f123e074c402817502de010c374c4cf16b901be5ca8317063a0c841878fa902ea05bc0b885370a5a) (ReplayFast.packedGroup 6 0x12344ac8953028218ac08085f102de257c09f8175102a159c2c0891d002e026c80b87a50b9505060b78175102a05c445585370a5a011c02686f712a9040629b8321020104fe0b78175102a14dc19083f507e6257c4a981018af63eaa06fc07d02de05c404c88ab09a605d440a829f02ca14dc19086b10e6a146c3e68711135e28cc36e80df12be3eac31f857b123a254c13d830081bf01f40b78171013222ac2698175102a0a7c04a8533063a0c5c29b852d0b860884334862b0c4e044c2b385550db616742cf8955021e037c4ac80fb126e09dc8008301008e1bdc4a940fb82de05d440a831d062e03ec023809b002e094c0c0891c81f70c5c29b852d064207dc1e8854d03020cec2c340df82de05d440a817111560c5c19085e50eee24dc02381f702ee060448e801704f606fa064c66912c502660ba817100fa03e440480df11ee0fd4110816f013223f434180c909e20a7c04a8533063a059418b852d0ce61f543eb87a10b96159c077866702261344358848f0c56187a077c3170a5a142a06fc16f02e2026447e8683019205d403e80f9101213c414f80950a6e0c840b98fab094e19cc08986530fae1f642688c7701be187c31f857b01de230a06fc17502e220240b2827f091e1ac433183eb0e7223c410b85b111a10266064817502e201f407c880909e20254299831d02de059404c88f70b5e16b425388d111e2023406f8113042e01c41f58b7b17061a1433b8b7f0c4e187c30c861b0d650266064817100fa03e414f80950a660c740b78173013203ec30f845d057e238406a80b717aa19dc31340fb82ea05c407c880911a201c41fa82210d120404278829f02ca123c06f86b10e661c643d286ef03fe172c0a8856b016e2c7204cc0c900fa05d40b880f910120fd434484f1053e05942db88f100e6037c04c861f08ba0afc47088f3016e121420d4099891e026206fc171062e14b4268866911f502660ba817110120fd411086890a66059429b86b10e66146c3d287631466172c1ec80990ace15a41a78015072a23ba064c17502e201f407c880902020a7c04a816f05fe0b9c0a1813f05c60b7c47e88d111c216bc22e88f70c3e0fd423f80170d46230c38481a1033230d433b879680fb05bc0b880df12ba03ec549807d05ce0b8c47e85af141101f60b880df11ea05bc4ae80fb1526129c03e82c309b605cc44880c9152a123c13f814b02ea20e404a8165028223f427d86730fae1f64358873907d6085c54285b1141105060ba883902de25740b285af0b5a2824542821709f20fac39b40fb82e6037c44880c9152a052c0b888f502ea20e40b7895d02ca0c5c29682d70442123c13f82c301f605140a082fa81f70b0c26d83f50442123c13f8737027e0fba064c14b01be05cc448817111ea05d441c816f12ba0254299831d02ca0c5c29680fb04f609cc4d58a410c7e117454988fd07ea19a4313833f00fa17bc53d84db091a03220a5c0df02de25740b883170a5a1a1416b40fb81be0d4c17e80fb02e622440b888f502ea20e40b7895d012a14cc18e8165062e14b419083070e5e1cc480b814b0f921c3453d82b71356005c334862b00fa159c2bd84db0db606fc549817707ea167c04d89ed008e07da15bc0df06a60bf407d82b686a705bc4ae817105ce0b7c47e845d14810bf60b880df11ea05bc4ae83170a5a0b0c16bc66900f90ade0b9889102ea20e42998165060e052c19f8a7a82972ae4246830081f705d441c821d044226ac31f8a9281bf02540ba816f02ca05c41a980df01ee0adc40d80fb0a221464242848d091e25dc4b3897f02960afc47e82d705fa1ce410e822112460c144be42fd8a6605bc13d833f12450b5e299831d0fb219c42f78626857f14cc18e86010c4d052e0b7817105ae0b744a4845d11f903ee0b780df01ee05d440d82b706a605940b880fb1246005c10e827b057e23f417e897d0d120fd40a582d7129211744bf856b1fce09ec10e801702de05c418b8321008e012c08780e103ee1b640bb870f04f9052e13d814a85fb05d40b7881b02ca16b42d78973011a24cc1f5889f05b22bfc31942bf86a609ec0ba816f01ee206c15b81650d060b740a540fb82de037c07b817510360d4c04a816502e20c5c29682bf01f60bf4139827f129225fc31f897d07ea117447e84ab0bde18144bb84f50ce21f5c35886690af912ae29989d688bb14cc30189d681f7037c07b816f01f602540b8845d05b20b5c16e8933129223f40d085af12fa129c4c087970cee31dc2ca859d1e31129e18b852d0cd1117606f80f7057e05d40b7881b012a05940b883170a5a117410b8221126625f418285b10b5e259c4b988fd0a160fcc27b86670ce615f4508445d81be03dc15f817502de206c15b83530a66059439886d70602259c22e833f12fd117606f80f702de0d4c0ba881b02ca0afc15b87310dae0c044b3830512fa1ce43e783170a5a19a406f80f7012a05bc0b8857d13021b6c2f0859f127a264408743058a6e0c842bf8faa8603006407042bf82de1a24343897d0c7e25fa06fc171062e14b406f8669121d052e00b821d057e038206fc17101be24340b8831d062e178412688da824f175c32a40df8cb20d4c299831d01be194c315809518ee05c40ba880d02de049c485859d0b3e052c4658301165e006400b88ff0b02231a180c1750a6e))) (q (q (ReplayFast.packedGroup 6 0x158e33b864e8aab288449a80b910fd14d630985850c19146e28c893b016e220a28cc0bd01762182222c427088a10aa289c2551fe114461ae8f3e888b1374222450b82fa272c37e44fb840e0afa276c7010e4a13b21fac45307e913e67958f110efa05f419b856f0bd513de33b860e89e312bc1d844ed89da05f2277c7010e4a1f4a089c249081e044c3b28f2b1e2205fc2d1833889db06bc813823a89d7011478544d98f221c040d98bd708ba269a269c45115a9134637f817c89970ef41d544c989561dbc3dd44b1852e2ab2255c04500010fd61fa8ad4894f09840ce8fd90f8d123e207876f0e4a12361248ffa89130db419b8fef1fa1120e2a0901087eb0fd4207447f83662f5c0cd845d83ce2632221c29703f22c5a220c4dd02cd10ee382840e88370adc17d86c905510fd63b28f1106f20ce21f9c38906cd0fbe25780451e310e7e19c839f08210aee12482ba87db08ec0d98bcf0e350fae239836687b3110c293844087a306d40a543b98b2234ea1d0c3390e8a1d04380878f0b3205fa1cecf2f0f2222343c787010bda168c0bf439387521af21bcc39d074221da1aac59b0b2e05fc7fe878f0df90d4e2c8833f877a2232036c24900d90c9e2c985911b1d0c7e25685931ea901b60da836d00d90c463c8825b060f1aa47908305900a067a180c24905ff1e44380817f03ce078c14b8f2885fb08fc32382550cd6184a17dc1f50aed0bde262801685cf07bc10181e084e3010c13842e3808a2992064c16d01910b860218aa685bf16445af424f8aae093a104c329041106262a7818885af010c569413787ee04da161c0091fc109de13b8326844f219c11342bf8a6a18ea02dc00900b501ae057806a857301141f642b78bae3de2154c5d708750a7e20282e0851f081c2f9427f8aca0da213ec5570ef509ee17b883c82c70bdc0b142738aca0d9a015c5170055088624f833e843b0a4c15441ff86521a720dfc49507710686204831e83030a4c18841658a9e40c202ec4e700b9054614780ec829709240be41378a5214bc1fc8136828b132c28e84c88287116c1ac41418ac609940d6413f85160932093c0f711b5044e12486a5081d043e0b7817300060342082c617090503f62288ac881f719dc42540ef8aa62bd2070c17502de25cc42480711425037e2ec84690855032611083f50f55026e5f385330a6e13641c9806e802f05c40b78121002e2e2a04cc5c50761025e12e89d280ef163c03b409597ee05d40b883b510fa0ef4033877111022f9a03ec16f02e621b44a780bb12f5005e299831d02ea05bc0b28171062e14b40b9809500fa025c08180ff10a6201c00b88b90d1208841fa8099013623f407782dd0cce19cc45e87d51f2213443d087330b96123c2b3862b1175026e03e8097020603fc04c817102de005c45c8105012a026c0b8817502de201c1fa868902ca0c5c29686a30cd222f426882b90a761cd42ca87c90cc9026e0b8816f02e6214c242848f116a0afc45d409982e201f404b80ff020605bc18b852d01320ae433488bc8133025c03e810301fe05bc0b884ef11fa13b445885b7114a0b640b9885309d622d415f88bb04fe05d4403801711720fd41108105012a05944d68569115a0d7407d8c5b1e0a0d5200bc07d012e03fc081816f02e2005c27784ed11fa16b4458401780fa025c08180ff013602640b781710a6e0c847d584a7117a1344342856702ea201c0b98853012a14cc18e81650d621de43888751002e22b400c8379065e032445d863f0c4e00e40938b2e819305bc0b885330a5a177c22288b2802f05bc0b8853706423eac25388bd0ace05d4403817310a60c7418b8101060a22ec45085e1002e087413e86c3114d026e0b7817302e2214c246848f115a040445d4099812e05bc03e810301fe05c425388bd05721a140ba880702e6214c04a81650a260fac1f988b1115a16b42d8810111fa229445d82dd042e09fc7c9409780fa02540ba816f02ca05c418b852d053e026445588150192026c30f827f012e144c1fa83eb12be255c2d685b10cd223f4497811305ca085c1618f92812f01f414f809b0c3e123c13f80c902de05c404c88ab09a605d440a8165012e23f4277851b0dba037c18080e112a6005c182891c81bf01f414f809b0c3e123c0b2816f02e2026445584d30192025c47e84ef0d621e943eb8175102a02544af8a9d0d89025e064807d053e026c30f848f02de05c404c88ab09a60594087851b0dba28cc13f8175102a037c4ab80fd0b5e129c4978113042e01d42ef8301012e25640a0895281fb05bc04c80c900fa0a7c04d861f091e05c445584d302ca043c35887a501fa257c2f880810b91037e064807d053e026c30f848f02de05c404c88ab09a60594087851b0dba1ac43d2827f01fa05d440a8533063a14dc19085ad0b6e257c2f880df0b960c042b58953123a038400a839503ae1a8c31d87231065038636e80e0821f01f40b7809909da255c2db81e481f719dc2998525062e14b423a85db0cd2195206fc567013217c40b7895f00fa0a7c04d861f02e222ac2698175102a02542a984a70d8a044c3d2879d202e1f2436d85df0bc216742cf8959126e255407d810e813703240b7809900fa05c409f809b01be13ac277895b057e23f2064c16f01320c5c29686850191026e0b7809900fa0a7c299831d0912) (ReplayFast.packedGroup 6 0x1f3605e823e82171b8c08547c9862201ec0c28dca8f4f3144223836706d20dac1e989828ef7053410683e1022a023a397c53d0e1b010c7a244b189620782231c45504be279c3e3438788c60e1c1b341698c2e11540b446e584aa09044e946538ede1d1432946b38e863d5c329cf97066d0bb61f0814d128a083404782ed10e518c62c886308783149c29783cd078113c602284f08c630ef43d3461b808a0f5c42e88408b7303cc329458188a61b922b5c3a5082501ee2b5854f00f616043598ed1015e38a43e6861b0c62164c76e81850b723ac476d825b0c2e116c3bd87b70bf518c62b5854f00f6160435984eb0f9d15ae03d86b30f9a18c42c087cd00f61acc74f80b10e6a0114609856b1d061c1612d869b8d461c3a03dc7cd0d6601ec2a787b30af61a6c05887cd0b021cba34dc07b0a9e1acc3e68c0b0b220c442b58e7e80f71604359807b100a15ec3e9407b80f61acc3e68581030a164418887911d5a02c4255872e8b730d3c0c286770b720b2c20f82a9056e0a1c133820b0bab0ab40f242cb8a7e0b2a2dcc54d0a7a147429485b90dbe1a6a03dc5910f9a16043598e8b016238fc188853b1cf61c1410f875d00f5174e40782290ba61752372c53b0e9a3d5c2e48413074a3c2a359c7cd0b021acc39846db8a9e370a30dc61b0a9a1b6a359c5910d661f34386854f0faa12bc022853b1e36222437283d31a5e08343e447d58a9e1f34323470d8d6615ec2c087d48d671acc2a784530f9a1644188853b0e9a1ec438646b388a6164418885810a761d343d886b2900b02c40568e268f9b1f343c7873d0c651f666cc80af1bb11f5e6cb80af1b991b6636c8d968fab36ac0568d988fa7396c0578e048f9f3b440588e5e8f9b1e3c2c087cd0f9e1abc6e847cf8f1e05dc5d2856a8f9b37742a58df48f93079404782971ecd1efe391823f08930a5c22440919b9a02c46d4407b808a14f400183d7027a0ebc03d807f076a02440fc81e103ca18240d681a9045607dc141818700c51ac61eb85b48ad715ac35847bd88662b523d9cd95015e36fa3d5cdef015e36823bbc0b11b7d1dce6f780b11b651d063bb80b1015e382a318ce9f015e385a2d2c5a50ee602bc6c945a581e602c43b945818b4a18c43a0836d1bde02c42c08db28e8337bc6fa80b10a9a36cc6e1873d808a19c230ec36d0866187439e87410e863bfc7a9853b08220e8c1ab439980020e62318c5a508661eac31885ef1b651eae21983f48f4f011425789cf0f4b10cc57b45a58af616923cbc85d07ae1d7c7ea465d80be3c722d2c7970a9a16942c883bd0a761d0c7968db08b4b02c42d285910f3a1e8467a45a58f2e16441de879d0a9a02c46f6836d03e61bac2d281e1052e15d40fc865c8ce700fc33947a1807e3c2a3cbc78f0f2e369a3cec43306a51e5e3c780b1065e36fc54483528f1f092427785fe8f0b16441de89708e6b1cd4723477b8d521c944054779852e05323bbce33015a39b23b9cd9d015a36ba3b1ccf5015e33a237dc6fb0dfa3bdc78f904f100a3c923a8c50d02bd19c635186708e930f4c7b545759a6e15d46e6473f9a5a15d46d447358a9e397a398cdc30a9e3772397cda70a9e36aa38cc03d0001061629e81848d6314f4358471184b61c3e384872310151c366dc85751a5d1c1673d85751ab91bde1e2803d0d291bbe1178faa8db7186c2a78ed6830b081c0f0818503511b660568da88daf33a40568cea8d9319dc103841c8d8b0f14796461d88661872361c03d0d451ace69985751b911ac6103864d03c206a411581f68d5f0aec79b86408d4f042c3728722860f0c1c3c84671849219c21d0c24907411a9612484f68d3b096c1f6469980823c2a339c36d0d2919c637f87230fa519960da86ff0e12198e0bd845d209d197e0cf81f90f051976001818f8f22269c39281af031e08f2320c1b50c8115ae29e856b040e19660d682830351195604e80608ca702d4059464f8cee16ea323cd95015a369a320c25b033918fe3c182b110f518e623282a88b7314f42dc46339b6618c60568da08c5f367c0568db08aeb135c29e82050aea1eca1aac43304920d5230fc1a9035a0a0c0ec461b9d1e152c75241138866044a30cc32f151115b629d878b106e1d0c3c28f2b0ada0cd2302c1af0a15180e0de86018d4613422ffc5910f2117ae04e80030bd517ce1b783568be310cc2f7c4af008a21da2f6c59110ad17ae02d815182a200d2074c0e90061172e492873e8b530834047456d8ada16a2114c53d0cee08a440745c988a60d6a2e2c20d03c116be22986990e25168e34f871281db114c1ac40e981d203b42508034887b124421e459f8a3a149c23b459d80c201942748fb68a2313fc81941c984fa07240d481ab037e14422cdc46b06cd16660da81b31919165e2c8873a88070ef47a242cf80060e2401b42cd82e205d403040a9859e0b342018315059e0b3405480608b1b196c32244f784b60e8611d8a270e3a079c77b8f2303c10e7629f853d09ed0d561ce8355074116167a4840e86733f9419c4581808a12ac1cccf0b0e9e1d141cc457d86de1a522bdc59109d5100e034840300c115ae29e864d040e0b9c0d681e505d2053a175c2e905d5049e29f853d0ad5040e2bd8103114e03fc49e41038206049a2bdc8d5145603e449b42eb85d618ea2bbc2c91f6d15ae2308753084d)) (q (ReplayFast.packedGroup 6 0x4d408280cb0e1e1a8c0218d82896312c40f145758e66041443b81351dd6032c12e87410d3615d239fc5930f211cce08281351d7e041409a8c6309f51b9612081af1e6913b60da83ba860b0c1479841358aba04d21ddc3bb1e620a5c0f181e503ce07e40bd8f751ffd0eee38e871b1dee3cac4058ffe85db3d0c1768790826b13b41dd813510ee1b94399845504b61c3c7ab8619081d1cce43b81351b891b966e2825d0c8e1b943d244ef88aa10cc2c28bf087770eec09a855d1b7213b6219824909de194a1ddc565059e04d439f43b990d63692167c43309da194a09ac135077221dc08282cf0e223d5c6fd845508260ea435143b9859e04d443b81050c6604146fd825d01961a6c1dc42cf820a37445d284fa84ff11541dd840e826b0b3c13f81348777096c40642cf8f7204146e84181877e348a061c18107e6073c06182ce876f09740c280030d461c243918792826b21dc3dc8105069e061444387910d5214ec7ab875d0006011425784f10f763c6c7aa83bb076e13cc2178dd1026a117c3b68bad17521cca443c7910d52000c36781350db11ee643b8565110e02d43dc488f80062f2a443c565020a21f43194885807e1a8a441c5931d4521fe020872e90fb0114257887a8b4315842d040a981520932276c24909d921de43b8593030a158400285490bae04146fe4877820a032c43b8f0a90f700043b5875f14f121de0218d3a90c313bc3b7485b8b2612b442bc4331ea90bde187852d062e0acc17b402f8ac202b401745b98ac200147c444218d521c0433143558e8a215a102c25f10b5050612d825f1d8104162ae8185000a15240a0842110c204120a0c1050b720502082c185000a15240a08355020a08142ec859110ee097c386c24913a508160a083550b221c3469b820506220242386c3bd0b221c3243bcdf1016236d20a0c55d028121ce6f880af1b4505061aa814090db11a42398e368cc3010409e86610dc11ee627d87b91fe121ae0568db686ab0d54082410b808204f408586e088772f0422a843a901b1d9c3b78ef70e4a1e4e0ce89b31ff51a6e020869a820b1574082477b881e1b967ab870e8d9f36d40568da28cc31b3c060460796d61a3c66f44638866118a2d5c03f1a09145e15980168383145c0e044d784d610743038548873f010c01f8cde820b04142198105077a16441cf444b83e60652176c6a906090afe2c88306820b15740824181839e0e240c082ce820b04140a0c5ab028216441de870d01960bb2082c5ab020a135c22586610b2202d405980f303860afa13fc18504fd19862c883bd1e8a010c0658d8089af16ac2c883bd1e8a010c0658d60830306042c441c18cc2294c0e0889d0356064c11182ef0f26053a225c1850b2209fe00184028387070c2d3402d805a0672082c5910dca041413f8565030a135c0e088371e223eec64f427f830a000c13f85a50122100e7a7880c84ff157420141058dca1ecc3bb8e43062239fc2b2853b0eba1e240c28005077a01141d883af09663e3c1e98f89089609fc750836b088e0412372c77b10d615940588185000620dc788886d0dca3eec0e08c9490db21ac2b2840290d702bc0c2800500061e4435483bd10d61694406809090d7011478c84b310d6176c7be486b8f221aa46ea880d1b491dee0c287b3077a0c446dc85650162369c02280050f960f4c432827e89af000c37242cd8d1e07cc16642ed9aaa02b46a442bf9ca21dec1de870d1ad5081626b8205057d032e06582ec901b096c4e989b303390bd612e870e82831644201402f805e050440682d50a1a0bd22d5c55d0b22061400283bd0b56219621085488b5716ac1b348618b220ef40228a1a8dcb064c37281aa90b7383412d8e56826b3d0c12e829713a6079412081f9026a064a42bc3bd008a0cd452b82de8e57096c786418580f61cac6f3807b10ae1cac0c28855015a18c46d6485780f606143958d9a90ab366c0578de290a7079c08b480d85aa00bc04281408f9311cc4a2472b830a1cac2d284330c66164429e87a7877a0e7e3d3839f0a751dce29f853d08e61842395c53d0ee610cc3d286310ede1cac42e880c8ee701140c287cf0f5515d66c180af1a9915b61e281e90ad900be1328473005e0faa27bc297047d032e1f0820d128a032c047402f835600bc06a4185830a01ec6f384f7030a16443e444f7830a13dc03d8dbc830b15d40c284f71b721cfe5c684fa8aeb06142ba80b109ee214c6d341858e7e1dcc0c28dd08ee71cfc40d877310a70114382484b84b62ada39fc81b10961cfc0c280908aeb206c6f7857510971644188473f808a1f3a397c25b0fe115d639f881b0aea02d43978d6b05db1dec176472f90363afc2c883bd0e5e15d239fc575030a13dc40d8c0b09f515d640d807b1d6e206c03d84f7030a3a5227bc73d049213dc424873f103615d239fc0b10e7d2126021867088070114201484188d20ada41ec46906d120e61de85911e8920ce3a1875d14060cd240dc43307270de41cf83930a750de621983791ec5205627084c28d4f1a9c11f439f8e863d5c1cf437980020de43c8439386f20e4a406c3e11a75168623785a08cc706d4331480b88ba05ea27cc24909f120260f381f920852016384819c85a70b4c32843c186d60f042f547d5813a018a0e4c1c907e51f4e02086948f9f0ef42c8853d1e89) (ReplayFast.packedGroup 6 0x14b40b28771079d00be0178b9c8257092407ac1b30c01029e38f8f24805f03d401780a7000a02b403d8194814f05bc0b980a701a2111c2648b8a814f05bc0b980a681f31dac35184a50e4613dc00b40f5805e0d3c299852502de05cc23a812b01aa099412a80f5015a01ec0bc80f88347129400b4179973a14b417b852502f208fc14b84c3002d05e6391871b1eae3cac1a884a5002e157c10385490352078432481af03ce16ec0bc8fbd0dbd03e6017834f0a4a03d409580f90ab214b405682f700f609942618549051e005a07cc02f069e04ac0ba817302de14cc292847501aa03d4044852d087e02b417b807b04aa099408785370dda005c14b823f0e3a1c8c77f80f91f460e5401881a30a920a3e324828e82f305e45c640f9869e14cc0ba853702e60e44019879501f200ac5f7903516e51bb6017834f0a4a03d405685cd8a5a130a1a8c41308a22eaa167c1b30335029e06780d1088e0954053419584f20bda095c5330a4a0c740b7830f02e611d413480d481f330ec7e88c4481ef04ac11e40f58a6614940b7817308ea0342053c16f02e204741a8811e805f2e74299831d02ea05bc18b852d087e09345cc802f171603d407b80a70aca17345ca84330ca6217437440f7863a05d40b78171064205cc001802b172a1b94502854f0e0606fc58583b5032a075c0f38771099e2cd40298b5c81eb0c5c18e824d02ea05bc0b8832102e62e3412480f708662e543728b0b01f2000c0df8ba103b206f448c88c102fa03d478441bf86fe269207cc17302ea1b94585824902de029c06780d10aca09540df850b035e06f45d0837f113900be0b78173015a029c06780d10aca00bc12a8447037e2eac07c8b8d04920b3c11d8b950e3a1ebc3e38ba10a160dfc2a586ec81f30cac07c840f08662e54009800681f305bc0b8876f0e4a2bf411f40f782de05c446c893901f203dc7ac42f78a4a0bda45ac0030a4a05bc0b8852d002e0474261402f82de05cc017847301a11e5645a8795187122de30b8318916b1e5461f8371163d20ae3e388298dea3cba3fec17502e220a2070c17502de20ac07047d38a4a05bc0b8852d023e047415884c0834b0c7419081a484cb14cc292816f02e60cac002832d019e0344132847482f70c7418b8321061e2d340298b72803705d40b78173008204f43e986a30dfe05ec585801d00361ff2459c17502e61a54349836b1e5629fc01c48b182ea05bc0b986950d263cac5eb817b16d62eec00d801d027a1ff2456c32f115714dc29683cc914f09245b345638bae158a452c1bd03723002451c6490b75228633f85ba90df0cbc29981750a6e05cc01580330062318c0e7810507211e563ca8b2706de313a1a1c4a5052e005a110cf570eba0d0a09ac54d026907fe0ff822106fe21bc381489f89ca10fa44ec54b0b1115de2738576900b15347fc415d85e2034c0ae41ed822a05320eec1f303b9072e0f681cb032104360868804838315940e047cd8f9a1daa2aac7af1dee3bfc228825d15c63f42065c0cb000d146e28d8554913713742808166913306cc820817c912b35542598d868407082c1014893895e12cc76a4891911e392c2568e42911f12cc7c7470380261c0a443cdc910ef10cc6e6486b845a015c0fb48158aa63eaa406c52708f91d46043875101151ef615a82750e59127e24f8624850f0aa413c82b7050e152c315418b83163e8a3d2c03f077e0ec20c5c34d031610a23c9c4ff02cd19b67d18349092219b22cbc5970f81140e08e850302451a2669a803b19e5032634480c88187155c06142098412281208cc32d02310e1e2b083868e2b157c7f846e5801a271a1f9c55707e50fae2b083ea8947002404e803484ff16447894199836609fc11f829703ca078c0fc81e709460662364c1950dca0642295c2070a5518ce36486328407080c0a7469b902a194233cc2330e2918ce1038ff1035219e420e44ef8646107222ec1f90e550fd60f98ce4859b003c16641c98ab2072213fc1b30e3a1c6c77b8f2b033211745eb4135839e002c0c9402b87ea04d4015827f0d9e11443de85910c6504d609a802b04fe1e4a1dcc0050d950ede0d0808a80571a6c1db83b908a213bc31887bb0ece3bfc550802b086612246fa402b994600ac6e844ef8c6213bc6e1469b87720edc219869a87730ee40c280050c621db613c8dfa80db10cc036468f8e961d3c78f86a9189900b6228802c88c709e46e243b7830a04d42778dbd077200141db8dcb040e157c7de841d03ca19242a443b7826a0fd46f484ef030a118c01e83b71b7913be12488610f49118e6de8b990d1e33ca13fc27f08c612a622984ef074e0ea425444ef9e0e0e8c3b544638b0209fe09a83f509de36f409a8de9016a0614001843308c609fc3b644ef826a13bc6f4472783a20a522c2c14d1a690fd61dc8185000a09e2016c585081e1d9c3b78ef70e4a00b47fd43b98be2216c1fa83b88b5f1c9c15145a38b461c4c7a985af074e3cba1fac43307e9202e30a858887eb0fd409a885b1bd500b612082390059161622885851e611a1624886108c871a0c34286428f730dac076476d9b961db46f247939b5a02b46cd477b88a2103a34dc45104ba1dea2c6c58f0b19193632682070abe079434d81ac8edb1564447469b85d20aca289c55f0a25198e77b8f2b0cc515d62ba873304b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac306447984fe2d4a19ecb6717ae2c22165c4550ed506b61b785f4834b20943aa4109827a0422038c33d00e20a5c1cb407183a601c2070c02b169901c619e807101c206941de87f1067a0e5c070807d04aa2d4c039825b185906961cb84750fe2095459a807382ea05c403380730596076c0d2407180e209543f8407182ea05bc19e80e1077e11d4267839700fa14940b885370fe206b405b8819115e012c49481db0c7624c41f2807116b906b60ba816f00fa00bc0b8817310b221a4401804b017a21e444b81db0ff606b223ac07d0e5e30d42c98f1902de05c425284ad023e02c461240e1867a01f40708c1d03a60e5c22cc2970e5d0e5e292816f02e214b400b8a910239038610380e08443164c2e340e182ea05bc2678b6f008631242c9833d005e149418e852d061e03842b2863b04aa09ac1cb84c11876005c2568297044240e21cbc043016211a43008369094a3dca070c17502de133c5b780431892164c19e85250a6e0f9461c83d701c230ec0588601094a3c6a070c5250a5a102c25684c101c10cf629283170a5a0c3c18cc2b3098e005a064c17502e20322165c8ad0dbd05961df8f62819322b4031407d805e2e1a039c17102ea1dc2026c36b107500ee299831d0c5600641b5802f02ea05c418b85370a5a0c84187817304ce01cc3b8816500fa00ec5e48b3917a21e5430b88eb106a0c64025804d161e27a452886e50d5501f6017831d061e099c2ae832b073a3e2201dc16500e6157400c832b0a6605d429b81730076111c037854f072e002c0188007035e061461f84a7188900ee0b2825b02ea05c4039802f063a0c3c133816f062e14dc296832102e60b2c4a3881310c622a4242803b08b23eac334894b00fa136c0648595060d00ee0b881750ee22d5c01d8704859705cc299831d0c5600bc187826702ca096c125813d00e60cf430b817502e21dc45f982cb169d0cf60ba81710ee22d5c5fd82cb80760a6e22e87828497222c05c8a6682cb01cc017831d061e099c299862b003205d40b78173177630a40b28c3104be185c31b888b129a296405c835d14cd0596017831d061e099c2ae832b1f120594234854f0e6501ce017831d061e099c299862b0aba0cac0b7831702e6092c0398bbb18523004124851b00de0b2c5f0813d127e185c1ce8c3080e70c7419081d5062e092c017830f04ce14cc315855d003205d40b7829b17922ee40da82491232207c4c980730f2a26541ae8164859700bc299852502de05c4088839d08f10a6e12d829b03f2067c23a8708853707940f0855d00320cac14d85490aa20cf4440429b864214dc32487be82cb175c3084113805e2dac5b08b770d5e2d9a00cc0190aae0d9c00c832b0aae00bc18e83170a5a0c3c223806f0a7e19a4089825504d611a4305865105960a5c252809282270cac00c85570a5a0c5c037853f0cd2111c0dd8ff3053621042d682970562152c2a68569022605922d6c6770ca1044e2a58113183a21fc5f341138b5a044c5d245ad8a9a302c2f88bda82273c940898723206a2fba2b4c02f17862efc5dc811317990a6e0dd80190656155c7f9852d062e01bc29f86690a9a152c01785330a4a0c740b781710c4e11e40888569094a074c7ad829b0ca20a5c2d68b910e5e2d845da8bcd06ab21741aa45ad805e2f9c5b7810b177d15a6299831d00320cac2ab862700de153429682cb06ca0a6e18e83210b6e16b40f0858b05363e920b2cb6316e617c45b7401980321594017863281273d2c5ce406f805e14cc2928f89114900660ba8173117200e4585802f063a0c3c03788b9062e0c84049801917762f245dc84750cc9006645c810f005e0c74187826700321f44017831d061e099c0878533062e14dc190816518523004315824b1f5609244cb8569133100660ba8173003105960ba816f04b6227448d882100e62672049c10f037600bc18e8175061e05cc5b58b6104ce096c00cc79f10420064438406f82ea05c43b8832b037614dc296806f000e024c1e78164812705d40b8877102e622e401c88230ffe204445d88bd012630740828c2c917b2c7c0828b2a812706e404948bb96de04145bd4811987e041463540939172024a3ffc17502e21dc45a2810516a5024e0ba816f02e6024c40887ff016e0432411c17502e600e4017831d062e0c841878b0f17762f2459c8b61117606e4411406f917206ec0098b9517222d740ba817300722c2c5d0817506ea06e403788238126208a45dc02f063a0c5c190830f161e2f241ba8bbe91730c740ba832102e6075c0ea800b00651cce60e8c250e6617c43e98be0914f155c195802f0a6614942a58baf0d96229608c8478913b00bc18e817502de0c3c0b9825b04ce21c448d8821017200644cf835d0f3d222601f859113891efe7d585ba8f47096c12f8c308f2b00bc5e8825d17751c7e1e980888e371494296832d09851c2e0d9817c8ddb1c2c0cf46df82ea05c40048062851f2d642568b4a821f043c4528c2884cb30841328b1a821f06cc0dc8c0e80e301c403a896a805f00bc057828f021e05bc0b980cf04aa074c35187be8c0305bc0b8811e8ab3111c17044f7850e131a087c02f015e0c740b7830f02e6043c3d180ce88eb074c351443f8f62229a1a8c3d711123c6c17bc59318ed0a3e01780af065a001a132c371185105e60ba81710a6e) (q (ReplayFast.packedGroup 6 0x2e7403e80170076096c0178b908077074c3518723173a01f407c823f08a60a5c0d1804a805f006400d817102ea019c008806102de095411c802f00962e64252863b03b6048200bc01b02e205d4033801100c2074c3518723173a0c740f98f8500fa05bc0b98ab7047a146414b8017094a1daa017c34f0a4a0064205802f0a6611dc03e845303a61a8c39180930562038401d409383a601f40b7801712b612943e64067825a006403381d300fa05d40b7817101261f4c08e809b052e2ccc267872f1685024e03380930096006405881bb017a2cca049c067003205bc0b884a50242047c15880b1051d019e0dd806703a601f40648b73012600640b78171094a048415884ad1705032600c806702de05c405e804b094a048415880c901c312b45d840c980ce2e7205ec01903a600043a787d30006006c03d83d704dd024e3b584530095019e0498067013700640588601094a012c0e9816f02e204441a8409383a600640588601094a3c5c7b2816f02e204440ba84cf023a0a5c23a83c301260bdc1d9409382de05d438f4067803202c430084a502de05c408881d31706164c000875f07620f0c5bd404b80962e64223809302e6006c0ba86e5005e0c7418b830f04ce2ebc12680668127006c5d7856502e605d43728329005e0c74190830f040e18ec30f854f09ad01c629e835f0691019e00d831d0642075c05e87030201012e00c816f009605c408881d30ed62e72027c4692035012e0e98019072e0a5c03e86a30e5e1c8c5c88513047d00ee292852d0982005c14b807d02ea05bc5ce80930ed6096c02186e91721006600d803b0022012c1da81bb00e200642bd8b7a803301c400c806710ba1d7c0278c5718e60f5c2c88fd4809f01f400c807100821a8c391804f10ba1d7c04d8c530b220ec407f9012813701f422d82e080e30064033807d17f62fac5fb8b6308b6164416b403b8036026c033807d00761a5c77f8bab02860dac0bc803b00fa116c0dd809b003200bc34b8eff00ce14cc292847d063a05bc18b830f02e6094c135843f0a3501be2ed842280772e6400cc03b061e00bc033831d04d6149418b852d0632006c009817302ea1b94194831d0642157400c88a70682076403781ab020202f201dc01b062e0c3c03880170566229c18b830f00e2005c1598173003605d4372802f00ce0c74135832100763fd400d854f065214dc190819103b63eac2ae88a30a9100ee2ae8173003605d4372831d0642076418b830f002e0acc0dd802f00ce09ac0d5803b022501c6187802f00ce0c741358173003605d437283290a6614942968321098e130c2ed80c90c5215742a4854f03b206ac08080e100e2268a070c7a300f902f605e80e08193032400d40bd817a01f2080c10f164e2c640da8b1a81c301f40b78173058102f607080bd0176217a070c07d02de05cc43a80b7124103262ab8af4814f07a4541409b8376205a04ac4ad0761019e00d83290a66025404d80a700ce107c143864c80cf026c00d83291e7a019a053c09b0a4a173204dc3170a5a19a418780170ac60aca033c01b0a660ca4292852d09ee025400d80670a960c742a7832103b214dc7d5853d040e16ec0d385e703c90256017831d061e099c00d80670a9614cc3158317073a145c0e980670a7a006c2a58533063a18ac29f802f061e099c30884470a9e0c840ea85371f5601f4292852d073a13142348095180e30843578c4e812b01f40ba817313aa3c1c1b583d3007216f422e826480cf006c19481950036176403340739ed20302038cba10c2e2eaa033c3291ef501460058804803722ac00d404f80fa1b8437180508037006c5ca404b82ea05c4031404788a63c1a00dc01b008e012c59d81bb16c6032436f8bf7012a010c04d85910aba3d12025c04700e20c740b78171062e0c84187804b02221ff4070404b82de05c408887d2808f00fc1df81bb003601c40258b8b008e05bc0b88117056204440f3811d116a014c0158b2310de019a025c16f02e22d8c1588111023a00ac5b9401b803606ec1df804f16ba0efc03e817502e604f40258053174a2c2c37b800b0d41014609e810706860422027cb5d007a01f409e804b00a62c2c4598b8c809705d40b78171009e22bc0258818809f05d40b7817100a2013c4034067981605ec4598b228037040403e80f300e205d40b881bb00361dc459988170956042c351875f0e8a12bc3918b4b065a176c8098b570ab615240c28478803706ec08080f3063a0c5c190830f00362cfc40b80a6803706ec080801b16ba1ff403e8071005e0c74187810b094a005c039826b04aa175c3308447085612bc5ce401b82ea05c403386df03ce06ec18e831706420c3c19e80410d263cac0ef8fa900fa0ef400d433d805e2d9c5bd8b09008a0ef4458410180e205d40b8829703a61a4c79581bb089204045998b6b00ce1dc40f386df0679040600b81d30d263cac00087450ebe149429680f30986176c0ba8171090a04043fe806703ce1b7c13f81df9656304c5eb8c2c8203121400b81d30d2e3bdc292852d01e6130c18b8321168604040fc81f703bd04062ed807d17821ac42da8b5716920f4c234880f0ab619dc1b081010c19121603e801703a61a5c77b85250a5a03cc26185db0e3614cc18e817502e21dc45a181e503f22f043588b5716921b04234855b0cee) (ReplayFast.packedGroup 6 0x1c74366825b016a061429e850101b202fc223836710860df40754501830a152c12d8249000a000c425850b035e06cc3cc80cb008632320dec4dd03790d1e12a8604837b09240c28dd100f6372c2c8854b1b9e14f400187910a761c043ae81bd19320e04421836509ee111c1e98d311faa0ed41a3842d082e2b546e644ff9cbe02b4714430780861c1215fc59107860fba14fc5910a01087e29f84fe830b061403d8dd70a0a377c26e8dc9043e11cc6cc825b053d087e10f818500f6375c0018005019634cc021853d06d20f4c15f816f1bc10afe0c284dd1b9214146ef82b704aa0a7e15f8ddc843f061403d8dd7000600140658d33008613746e485051bbe14f43ec8dd904b602c42348307096236ac1b483670e22164c14f813d07a6087c6f0857306651416282818509ba3724176c25d05d914160c285038b223772280c53d10f913fe2d086770d3603ea262c4ad0f190dee0158740826f04dc1bd414f86da053c8108358837b06f40be431d801a0c72143c329050d081610284c484a7010c12941db8b26076a017c0ad005d081605a820482130b9c08444cb8b22132a0afc2f102bd070600581c0830702b40c1417b800a05ea27dc55d1e81072e00581ca8187153406140bd815e02f227bc3e120110d7e2ec835e84cb02bc132429f845e0a7a277c6110a0e183a26dc00302eb155c0ba449584b6394a0f6c6130c1e167c20e8509092a01c2070c76708a61dbc00086cd01c204ec06084dd008a010c12d8d3103da36a2070c4db0abe038426d44dd8abe038638a82070bee06a432c80e103c9136e3b38eff0b921dbc000845307a6010c26d85a91a61136e3b38eff06b2096c77b86cd017e00740ce44d78b1e0f0c82444cf8a0a141c2e043fb87f61702263c25d1c691316701825d1c19119e2d7872c837709246de409b813631620d5c1ab08ce06ea1b0c56108d20d8225ec4bd00e1130e2b0883c897f0924676435180060d441b344bb8bb210aa253c28b1fd1127e1df86bc890b02743a8447d807e0efc3e544798026153c201417586fe05d223ac32d028d0176196805d000d119e0d981bd1b9d11266ce84331b31035606a80d3015a0582220c0050a0506ae65081ab192d10fe3418f9285cb1a0c17284f50e6d107e12488370efa17a2204c2491b7d05ae34182dd02d61ef211ac409046a205220ec5210a5e11da20dc49f0c4a10dc7d1440788ce0f6e21c807087970db41628ae082eb152c1b3836502ea152c1a8413984022914164813882df164c0b743c5835e1c0a0c8c3df03210e762c983d702dd0e5e228875906b62afc2f1863487231f1c06086d30f6d068e1b681a284a70ef4129438b8bb60cb480e43758a5e3e521afc003057b1584234842b04ef109c1b4884f09fe13743a9807082530af413b86d502510d4628281128687152c00683f317a629cc13e849109ca14140ba807086830dfc2ab846906cd0cf624d86848667156c327404d885a0132190c3c50c7901d603a819a863b00dc7f4883a863309747874317822e20243c142d78c2a0b5a187c0370062101c1c8430d86ea0bde12e88b685af14fc29e846d0c210b16223901f066d0b061eb874680bb40b425f811705620174091428f8a7e18fa137c20d1515027e04f806284cb11ac025425387ae1afa107c20709de1c5203ac0750041012e29f804b0855024e1b4884f012501de1e18076838b17041b4866b0bf9069e0d381c51b2d02ae21c826504a614a428e835d041e0f2c1a684bb001a150c2ed85d907ca0834294835d0a3a149c23e83e504d6068405585bb061a19fa135c085010d083e21c825304ca0d7450285290a4e147429f854b085202bc03d847d07ca083c6e58d9b1b7a1abc6f2420f8cde083c305841c84cb0d1c1a280030a7e10a2129c423084a14fc62e42518a963d444168291161a2eba127c55d0f01038617480e084370cb428084c084330014286850501a1082615680668407080c3f285e10ff1080e2f285df0fd1057e062850f02bd080641f8fe083bf002448b82d100c5076e2568f1883b33c7c7a98675047a10442f2864482a728a47e8408582b2054c04281e50c120aca0e9d0371e5d071e2ae8fc4838b097c7cd41bb9b7206e46e041ab836a32620d3c25b04ba368a0d1ca2906ad06563c48eff1e160e6c1ab419187b601c20aec15d02c106365448dbe831737742198dee83130b1c091418382a603420bdc07b0a9105e60e281c700cd05d61fb838b069105ce282834907ee044a0b8c4270a2210aa0b7c4ad1e35059e16f8e9e829f0db4199414380860f5c1104017802e109a096c3f9080a203a00bc0170315048600b82028227005c3364111802e226a087c01709f5042600b841a820f005c3b04101802e080207fc017041103e600b818881c3005c29840c9802e0b1205ec017049d026e00b82188133005c0c64093802e3efa03ec017030501c600b816680cf005c0a7404b802e14f41b484ff109e109c09384408077164c2568098805f054c523801b81a20a140784019802e02bc006838108d60d8c1b3853d0a8601c47d1806b04a20fdc21b8792802f14dc0b8816f02ea1494299801b0032074c033801100c60ed400b80b10222086c25280010ebe0ec417b8019003605c40ba80670022074c29b85250a6605bc00b80b104361294000875f00c60ed42c883b0802f))) (q (q (ReplayFast.packedGroup 6 0x1e3c72f45118f12198c41b42a988e60fac06a82a904c615ca162c81b0589119e03d832d0a2200fc33284670e863eea162c2c51c861e3c736457988e60fac2bc82a8858b02f4319863702321e3c03d832d1cbe399c12482c5196a18fc01f901119f118fe4258ab71c1618ee12a846d056d0b161b782c50e1518de05e851b023118d6124884a8c67175c71f8e470b22046403d851b04ff20dc29d8f110eba09fa317c37f0b263cbc7a98300817b36a405e8db48c17114c3cd40bd817a182a313c5930989132e3138bd289370ca4003448f835e202a102c25d037228620a5c4510ed502f610280bd091e39cc0da8e750b221e44380814a891f02f42478204823739c46868591023505ce0068843070205cc1b2448f89da03d62658e70817b081405e854b091e18bc7378e750b2203d4734849b0f223d4c38084d9196e0e345e9842d0e26383409b81af104e1b3c4288d1081eb0d0c65b824901ea00fc0ba80111a21123e05e82050c6618dc31a8bd3085a132c7338451091d18de1a18635888a132c65a46338c5e132c7364205840a3922317c54b023118a61f984470d3e1e6a313c42d063d0c06180836688ff1cfc3548593106e3cac23f461f87e60c06223879a817b02f430f83011cf118961b6819512e10c062c983011c91187e6d480bd0c17181404b8da68b2f0dbc2cb46058b26164473b456b99fe4044654427f9c8e0cb42b58d03007e09fa2b6c0af04d915ae7208e47077a404431e8caa8a5b0aec70544d1877e411c814888c88cf32bc8088d0883230efc33940bd9b6a02f40c88e4d1c9e13442338e5089a30cb42ed8e550b220ef441b853b1e221d7431e8cad02f609fc80885aa874315ac1ad42c5858a1bfa0c8c1910409025e1248096840b391c2c882ec817b02f41d082051c92395c7308e73036a1342102c2051ca638f4726843304921a4435987ac840b36ac1028da687430e846da406b88d601ac0578276874336ac05e83a10322394c72a8e51020a164441b856d1e22341408c8fbb090632b2284c1b514310e8672185510231064612e83a0817b02f40c88e6108660d4c73a4191832238fc7268e5f0997126c246cf1f0919064605e8191040a119e3ce8e54840b10cc24686b30e450646723859108661e9a05ec1911c9239bc05e8e750b2208143864191832238fc7268e5b017a397c702849b04c23c7c579419188ce181408283bd032239442ed80bd040a2bcc39187250e86142419a80430a5a14120c8c59106a620dc29d842d1e563c443ae81910995181672a86050741119e3168bd917ba391c71e8e430b2202f479787891c023c7c77b8f3104c208ec5e09023048e090c16c821508cd06463ae83bd020a09f441983d3007e0eac0c884a50012342c2ed84288997132c65882490e15132e1de833506d604142ed8429094a132c1e98f5a8c0b39547368261017a382a2fbc1b31431054e1b881528b8f00342cac4510b8d134621982490d661342237c1f10201044e00685610702044a09bc00d006e03942ca411386ce04dc23781128bbf092434e40f78dfa07e478f80f6809b0dfc1f5402d8026153c34780130a9e00b40268fd0897718542ef444583660eea1c7c5d9015e12ec2fb838f088918062ec85fd8a9a403a17bc37105ed17de19680371f4e11122f4d005108a05f22f3c5d91061177e77f8ef706b21bc40ce4571865a177a1c1c42d094a179a0c8c32b020a001a0a7ce4b0b26053c721889110ad053e2c981a30a761d0c3c48eff00f614fc0a7839b0a0101c603881910706402224ec3d30ae1126e2c88f2e8933156c33b82a9093614d2019c49d093200ca2f3c46b015e10920a8c15100650336066816382c618320abc157011105760ae80d08bcb10b42f744e5876a10b41d88f7f0d19006e23580af003503ae07880eb050a1392093c439024d17861ef8fce83af08940eb404b80f6012a272c0af176d0df6001807b0691049e2b085d90126183206bc43706fa172c09383448037006c06b44bd8a9e0b32248c54f06ed0cee058849107fe0cec1be84bd0849124626f84e508490f6e24883da8887078c22181e08bbf01ec43245cd859a0f3a2e5c00300f63e8a2e3cad515d6054a2dbc3291e7916d632d841e8a131d7c28441ed82c607b22bfc57f0cf116be2e583348ae30c9435c81b90ae116b62ad827a8b530dfc27b41df813a077a2cacfa3113e0d22076c0ed15d61c4a2c7c4510f6115ce2bc86808ad301140218cdc8143019c08080a10ea1158e30480668a6f0fc438442c580f614fc3a68743058a0d62299c0450a0114c61eb80430be914b61b584f68a4b002c03d8a708a4301ec003451b80f6146a191c447148d0bce19182f306d1147622980c08a3711a402541ad80860f5c0d6451980f6120a206c40d0759145e021807b0a7e0b848108f628a271bfc384847e8a2301ec29f850b9e2e00047b285098e8a09fa283c32b1f6106a6249847682f305e40d443058a9608a42978286837b185c41485f8830b0974182407b8a12141c0de81850a9e01ec3d98647053e36f2230c37d08c20d9a284c4dd0a0e16440de81850a9e0c446dc4507837a1b6c0c24505808a354a280c5931e150f4624b805a837b06f428086fb0a020f440de40d58a7e14f423985a10ee61f24309821d0cf60352280c1bd0e7a06142a5862f030a152c03d8de50576) (ReplayFast.packedGroup 6 0x3a8412e81131ac20f5c021825d0dc211b42fa83f105c23c7c37a870908ae3cc481281b70ade052e0b585f88227044c0d8814d0b6e0ac465e83991e1e0114781411b822606c474f85910f12046c0dc85b71979044e03d81b1095236fc0158dbb0226191c14d8045095e06c403d80050296118a14dc4bb1b79044e254807b036202d405984e700560e9c24d84d90536010c6ae811317da1e0c6b2842d03f210ea26cc1b109b2357a019c0030065139e05a80b30362126c6b084d980860a6a25dc5e517d912a603d80050ace06c40cb84a91a5e06ac1f88709204a118a254c07b000a06c464b849b0c8e011435187090632118a24dc0b5105e02ca02ec0b100b90fbe1f78b8f0bdd03a6004809d01d11236228878c87ab0ac41cc43a99bc615d46ec41fd941e07f2019c0330bd5080640d8dd68273214410084e702710e9e2548580862f020476843058ba207da0d8c1b1060708340a6827783c20a5c0f38249060506c639e8399109206c418b8d388363212439e839904ee02c469b8277005621240018d3302ea06c469a42778e7a0e642dc884904ee0c142dd83a7062e0ca42c084d91a96126c64643a78b220c5c6c4430584ee21242dc873d073206c42a58329074e017418243a7874e09743c886a90cbd0e9e2c8805d1b0506c639e83990652152c0d883a90b021b2c1d384d9191d0ea62c886cb1b190e9e194849b1a9d06c62a5862d03620a8c228825d1e861e247978a15052e0f5425d42a387520e9c7b7427784ee1cf41cc82a3062e1cf41cc8117056221241698d8a85471cf4246839884ef16e4424873d07320a8c13b855706fe152c19487831f1209442d8836484ef09dc6bf42a3888a320c1a18d3483630974351846d0e121c8c1229025033e3cc40d882d9054607f438b8728891b175424687068bab097432f45bb8f06045c02e81f903ce410c6c045b9909216e43c78d768b731cf41cc881b00ba34da2d9c0811bb91036429817e86630f5c0218393000214c4170875f066210322d3c5b30cad163e194849a85a7175c33b82d309c115fe514858e8ae701ec2dc456b8aba05ca2a4cd330a1634ea1fdc6770ab60fec19943758d521c940c243058d963612143c32904f20a1c1ba83048a5b04842ea806689c319dc2eb80fb0ca2138433445118aba21f2272c59110f909c6138853a89a307bc03343458a960d120b8c29702e1132e195901086c712bc37080010d2a3d4c3af836b08260eb41e9844706c5130e12d8660872f09741cb449b815a3cf211dc1bb047500ce04e8032892b111c084448386160582236c25d156d0bd617a874d1eae119e3bd8aeb1fa101d60d985f306de01d208dc55b0235028605081010ba9113635182f4886301047b143c18ab60f0220fc55d1cb10f562a18f530f510f062af8e56873b157405e4399817a03d42af8da881eb02f42ad80f51b4e06d41dd8db481eb02f41a580f5071f157c72940f5817a0d2c6d3855b01ea39ca1a9c55f0aba393a1a5c55301790d1e01f8d0685e728a42f942718e9a1d74138427380860f5c13942d78bb601aa0bcc2a702f10b161df8f448577010c2be42998086140205ec4dd017909ce7838f011e35083e1b683988337083c2d38715040e09cc2bf82f30b75037e2c8848a81ab0d1c38a40bd809a38f43c78e54809b013405e8da70c0a14446d840bd817a035406f8da7033616446d9419b836a1e246d6811b9dee3bfc33b819d033609540fc82b70e92170206fc0d501be02f402683291c8a399473882490b22046c2eb8f8909b205ec2418cb281ab037c05e804d0652035415d827905520a64194827900f63cbc78f84d91e7a0d4a15dc32901aa391c2c887891dee3e2414e8cab1e1e0aa415d40d59c8a39c4124859113a6095424a8e0901aa3e2215dc25b1c01046e08d8e44853b003403d849a853316443578e0a84ff176428d8548832b2f4c27286c6809b0aec06f854b017a09fc6d3804d058a164c265831f1e5e10b478f8f530f3612041248f2908622bcc14c829d04ae36b422682d7076a0d141b5819485af164c41b8f2b095a036c1ea817d036606c458a8b110e6d0b163028f290a760a5c1f8814d1ab501360268343058a096c317819919710b163178e0e8577037c05e85e71b5d04de1c6813684ff152c1948f8884ef152c19486ca81bf36ac16280df10b636da0b8c24908663d620a7c0430739037e16280bd01be398c2c98e5b0bb20cb471f8e5f0f221c947bd8af304aa096c32d841f05ae381206fc2c50c0a05c406f82771c85037e0b882c50c0a02f40a7827f01be0aec0578dad077a14ec3c28f0b0e860fc401f863d066a355c68683c119650aee2ec82bb077a0cb429d84d10f0a1d0c686863d202232ca15dc5d9065a39942338f7a84ff17643028e710c4a1e247338ef700d61904705414f8bb20cb472380df029e3dea06fc10501bd05c66d782c5017a09fc0b88605071e0ef4236853b1e5e1d0c78f863d06960aec2d24353857632a21a5c353085a0d2c7978f1f0bb20cb426882bb0ad511b679783531e3e10b41a582bb1c0d0e3e2ec8605106e3cbc7958f1f0a5a11b4057824909a205f43858d0f035e32d4004838e82e305c46d9427f8bb20cb43028e4702e209fc03d8f7a82e31764234810502e2130a13bc5111cd5053e720814f1c89037e23485d904ee037a162cda7058a)) (q (ReplayFast.packedGroup 6 0x17b439e8e8e83bb3ab40d88e8a83af060c52382850a4609a20c0cfeb0301071e0228346826704cc0914019804e00620e2c03f0101070603d82cc837300fc16241938f221aa41309023091e28520c2c4210e7d05ae007844a81e300fc68a40c184b63d0c50a8a190a76274c3c486870da23bdc060819f05b6085407841479c9a20e472a411983720f1a082c3bf142e1e92075c2a10e4102c629281c081570a5c0ee4093849236e203ec591080501ae29082cc809f28644d989d280970974364401b827a0a8425986a680330064022803f0126012c00d807d00d602c469f804f015502c600c801b08d6099480d82cd038901ae00c8045007e024c025801b00fa065c08285610bb201ac66d8d3f016207cc2658119068203ac2484119820a11a42ec8019008a012c049856100d634fc0588427085a35346a88593067e3512082c019007e024c025801b00fa0cac05580af000e003c673807d0096006401f801b065602bc003800f19ca035e1ba873e8157353c66d81f3088500662ae8093009600642ec806b0102353200cc55d0126012c00d801902320b5c2a780d48033012c1938093003601f406b855d0a9e004c0558173020a157423585e1003104166a78d4b040a321206bc04b064e157404980d50a761d74025801b04ca071c16e82cd07a635dc4448ce081ab351441c8d4c8127006c04980d501ad03ae4ed90191f71035e03e804b064e0c42049c0d70036157408c854f00f6176c03e804b0126164402e8d59008a152206bc04b064e012c00d807d01271e44785803f04b60dd41fa84b08097024c025801b01ab176c19585fd01ad012e00d809300fa122c2c88dfb0b22157416b8da10b22157408c804304c20fc438487b501aa2f04811800b03f206bc025816b088e0d748158abc81ab157408c854d0e1237d418c8ca28127157400d81850bb203ac03581470086035404983f1032503562ae85d900d611a4107832f028e041412383691c720f4c06a41c38b22164c76e4185830a01f20dfc46d204a09041e241939c5a2004714418587e21c8c384848b030a070a093c3c7035e064c120884a81270d0404940eb860e01f200dc01b0aba0b5c03e81b101d6350408c81270a363592093c1b116d22d9402e80f5008a1cac23683c70e5e085416c80f1856a09d40fe40eb80fa006c0d880430aba0b5c07580811c2d03ae021805d01ea03ac2ae811900f63164252810b052e11740f240eb888e130a04bc5930a1101362c885931d51006e2ae832b04fe049c026807d00360c9c075846b0b3617841b580190a761d0c07880971ac61f046ae40f19b1a1f046bc40eb9a96353c6a68d411aa2185c2da401b824e01f424585910b26070c77884ed1d5100667e2859b015e11ac00c846100360574075848301e1051e2c885931c71049e1958147009a01f4093825d03ae06fc6b241d780fa049c12e848b038716442c98ef2824f049c193870d1a5d06fe6a78d8d08d6166c12483f3175e0dac6478d790f823f8c3854127809a01f424585910b2638e4754846b04920fcc1f68cd4809b0dec03e825b037e070c03e804d024e35943578d8a837f01f412d81be809b01f40cb832b024e0c9c3c887890d5212ac3d78bc1009a07e4058901103c205ac30481e503ee0f7c155822f1141049e0218f0b07e216442c98709024e190477841bf838601f4195827d07e60f4c2b89011037e075c6b28d8d19ca07a451f41d7865640440218ab7000212fc3af888904923a9a0dfc32b20220fcc223827d07120c1c1938a15143218540d7858b0ba206fa0e1c07d03860c1c0eb41c383861c120dfc5b10c122132055c0ab037e2ebc2e7825083af323c2ef8d648387010c19382ec824f020475440d589660ae4150875b1e3e19d417e40a984920354295407d821e01f415e838280fb075c1af8561057a35cc2c9807d0386049c6b3854f02e6024c01f8cdf03e61a2c05489da83af0af46b9807d0b26070c0938d670a9e35c439f8f0b0e4a00fc1a885052026337c05882970922077434584cb03ad049e0e18d6d0a763c2c3a1803f0a0a337c05884cb1ade3eec64340d7865611a42ec8279053601ec21340938bb211a42b080d7094a108c3a98439012614d206bc0010ebe11a478d83b107a60ed41b08a0501ae07fc09342bd80860af21c1c383000217fc6b7438380ba14121bdc32b028f083c03d8146866f092430142dd8a761d743a1855d08d60d9c7e2836b07a60cdc1c183b2838701f416e855703850d4601f804319be350c3e185048677010c28242dd80fa153416e82bd81023742061c0c305790b7601f80430c0d0af619581ea855315e4154429b8bae1262129c07b06a1094621b8406848f0dec27f420f8bb20af20e2c03f0ad106f6168886a836305dc0d8416b8aba0712055c55704a101f603e84dd1a6101f626e88491b71006e235801908c20cec00d850d00fa12dc055402986563f8423983eb030600a4250802e822709744e98f21105606f450c824704860b7427a81b7087d032e0d880cb1d42044c0138d610237010c204846c819706c4089832b04f2009c6b080430ace0aa470a872b0e5e07e414b8783043d009e2ae832b01960f8427b820d0b7a022c0f08405004e015443341138362044c7458e95023605346b082531d3d046e1588399008a083a089c1b11d2a06c4604862d0236) (ReplayFast.packedGroup 6 0xefc29d81db1066155c6fc40c199ee33f41f98447098900a6014807d99da00fc1df81db1b8d00a63c886a90a760fc47ab81970c8200a401f83bf0aba20ca014ccd919fa33a43cd8029088e075a038c32b003201642ba901100d601c42c985911dd901c600c853b004e03e4351401b80b2006c1ce832b003215d40f5406b803201642ba832b03d600ec02c8071003201aa038c0190aea0cac0f58019036236fa035c1b1031a0e4a02cc06b00b200ec060800b03860414061832b00fa00fc188807081ab12b443d407d865637847f0800700f601f4188810d1c51030e0bb801901863b5405685930622389a060c06b00b200ec060810b02de035407881131bb60fcc13e844708e6051a0b7cdbb0656404416180d5070e05bc0218ddb071217ac699416f86560b0c6ed83f304fa111c0a3c3d3044218d4716410b80d6070c085814681e33a4c07886291d19042e02c80c1003201ac01d832b058614646ec8ddb1e5e3d4c2ab83f30712187c2238edf032638b2060c06b00b200ec06081c30a7603540b8810b07e20b5401483d31af6338401f816e82e3035419582c3021700643c48ef702163a4c0c6831e818300ec02c806b01aa0cac0e187890a763bdc06081479e16044e01f8cf081830b0c0858e1118063a4422a83f10181042e3208d9881ab00646ec407394de1e6a038cfe11a0101ae02c803b0036044c195810b00161e0c035800703f202b42b9807d007e051c2c8800b065601ac03e803f1e5e100c78f8e2b00e609742ae807101a9051e395824680fb349c03e8d00822700ec195807b03d6042e0d88dba8187006419581eb1d15016601d801b069e030c02c80191cb6041468381c70216398c72f810d8786076a085c32b069e042c20f800b1f12398412e804f0b22397a085c62d1cba04140e38d0702ee2f9429e87350b220f0c35f83d306ca044c2e98e60820b0cac0e0901080b3107c05e403b803204142ba810f00b20cac0858561202204347c4803a821700640828575021e0164195810b2022051c08681711b9e0fcc13e844707a605ce677803f044237520b8c7831b9e155c1f9838904fa16c42c1858703a22c320a3c32b003215d4808810d028e157401dc027073e33bc01d8dd4828f043419580190aea045c00381e70016157400c88770126194c35987010f5a05fc3488e84821b00646e6410b821e0064082857500360cac8088d05007e042a061c0c30695042e1a78353028d04160878dc88077164c25683bf020a3e3401d4059804e042c03d853d00360cac08685930b22043c09e81711caa404467c83bf093e0164252844706d20a3c003800b1d0d05c62c8859300f614f41958177017a404467c83bf1baa10cc124811703ce0ce209ec5911d61043603d832b021e4044086839f0f9e3722086c32b00f6404429e8cf903723ac2085c027065601ec29e9011003203e4087810b1d5903e6021803f19c503ae14e856a80e304344d98ab6803701c4257801b07020cbc27b855d021e0d9c1718173088e1644209876f1ba21cc40d8885d064d01c600d855d0702402427d836701f20f4c129834300320cac808810f02e205040388179008a006478d80eb096604f20bcc14102f101c62c9859100e105e60228f1b01d612cc12e8eee82e339fc75f8d1f049207a40d288888283032c0d88e9c827b096c43640eb808a3cbc78d8f1f15e6223a00dc027003502c626f84e30fa901ce7988ffb052e09040f181e5039a11ba038cebf1dca032c776401b80e2006c039863101620cac005806b19f102c6022825080e71574281887c80e3006c058807301d60e1c2d080710a52030c02280f3003204f46b58d830b2224540a08894827b006402280f3065604f427585930b223bb413c82a9043e1164719414180320cac13c82290552087c1e9829705be3c8412d8e32827b006475f856106a903ae00d80b100e6157400c804501d60064061855d0aea011419584eb0b22042c6308ee51dd609748088d29077e1c643618617156e1c8408684310d2a1edc38485fb0bf20ad412181b7090e10d41b982e5033d042e00c88391d7d03ae41c8d8281630064022831680e702c400dc01b00e617c429980191be5020e0a084c71c3d006e00c80731126043c0e18511008a006476a8d751d5a164c0758ed30036389c7b982d48037011412d801a80e701cc041802b095e011419589152022127c67c4083821601cc041832b04f20a7c747410b821601cc257808301e60064195827902e2087a085c13d00e6020c0d88d67095e03cc00c832b04f2087c14b810b0552386a09ec08301e6158400c832b04f205e410f40738106011400c81fd07e609f4223847307a607240ee873d1ac23a7c70a8e7f0b220ef409e825b00e60eba0fec0830656154413c417985d6081c0bc4083808a0064195808307e609f422383d303fe12bc3dd85ed0ed23d941d681c903fa15d41df873d202234620ffc08304fa0f4c0228019042a02a60b38e8a810707fc054808284a30efc1b14083810612bc19586310056404424f8d18815307fc05481b1010612bc01580190656404443b8411096a1d941df84f91a41020e2ae808309ca3a3a041c4af003206c40548eaf1d660924443808283ff07fc0228019042a3a7400c80cb1cfe159441c8e9e842b06c4107c019015237320ffc01903ba02a474541fd83ba)))) (q (q (q (ReplayFast.packedGroup 6 0x37640468d32827f327c641808d8716023209ecc7f0b2e33c2064c0c900ef06340f380771bba328c67c8de7077e04f203bc1811bc633cc23a813f00ee0e2c6f54181805e06042cb8cf11bb201dc1c58de08303327c1c58180805f164429d87430f121dfc77b8eff0336165c0178ddb05ee377a0cdcc7f19361b1465041958b2211e429d888503271d8c003418d831a33e46f7803f08ea05046fd418d82fe11d42c88f2f1e3e1e2477b853b002622146268cfa830331fc03b8ca682ff071467a413f993a37946f48591040901460098051039e04d41c681f1027e00da0bdc54f02d61a2c078824c80df14fc16640178bb600647d1834d002e14541ff8847015e0f3c406806e82cb0cb405786ac821b10cc0b240ed81da04320b9c09d0422021c0aa859c82db0efc65082c119050236106808c82b3324c7f08c94805f11d42ad8ecd005e3b3a092c03f000102362a985c1024a16f413d81a101190496196860081571e444d3872503f202ac11e410b85f2049408e867d021503e604780f9010d052e0c9832482831a5c77b81be826f083409b81e082730f2404f41378bae20c408dc33307f61bba08cc5910b2900f601e8f0a821b073c1c6831c81631e240588f2e81db153c0e7813681633d4c77f80ec81330c4c04c40a9865e060203fc0ad0271007e0bb801e80b30024058404d82da3cca020cd2f008202a402680591d29013626e8db9015201fc021804d06f23a22026c0a9009a01fc1f887b50e12010c602862d021a39042f784c9088e0a1c74c872104ba11b42279025033e178c0fd814a821b0ac408b82d3021901fe08c804d0082063402180010ede104425285ef07321e0c0fc811705621a5c35d82d3023600ac092813b00fe0e8c785411b889a3a4208cc48b0b22010c026811b023211346e2411b8656152c365819a8233006c195827905523a9465f81191c2d0426256819481f7129425783990562169c3c140f1854a14e2054c04101e203ec02183d7015103ee07d84dd01e20cc473d40fb87ae03ec0788331072e3a4207dc3d7009a03ec7b68447056e09541f8870e81f7129425783d501f503c602680f100820ca426e8e7f0282152c365811b1d4103c607884dd1b7103c6026834f07ae0b842238287072e3712020c0410032010c0408e968083010400c84dd01e201342ac828681e301342ed805d073203c42c8817281e3010c0d240418032010407881591d2e00642ed804302123a220acc0190082137473e8e9906ea17fc74b4109865a3dec03d850a81e3006402082991d3501060268041021205fc0784109809a0104196827905c2145c223815902120bec15684e081e3156c2ed817b04e5010607884dd009a01741cc80410b220696741819b889a3a9a078c04d00ba03c2026c04d0915064e3548192808f160415182cb0746011a0c9c7450e9e0f2a0bfc5911d1d05e61eb88888187000406141738f2e186c1708531076a1294223836b06fa10aa061c74f018505c62c8857e82df0ea40158dd682b30efc1de8d18826701741cc409989720264099414788a614ec56a874d085a1ee42e5413d807e15f2031c4df00c504ae1b88b9a822702740048030821f00fc285410d889a3a62085c4e3098104160ac82b281f30ff411340f18d320e62075c1ef03c103767b682630645036e25680db171e3d5204dc4370135030e3b7846680d712246e2402f86e212741ab402986e2275200fc01b003e00a40d8806b018600bc2c98cd70b52144c1f88d90805f030c035801f00b200bc01f84db10a233ea017c0010ede1d7c1bf8baf17d2111c1e9802e818700a40d8801b04ba030c2c9859103323352061c02900d606c400f8059018606cc8128f0b0e1200fc7ab84db175e2144223879b19f9030e245801f00d6006c785803f09b621442d48c7c80d700a40d8806b0b2637fc2c9825d033206c400d8cd3036a009c6488537204901c634684ad085a3e1c1d8406b80d600a400f832b1e16011401f8df70a12096c3678007002233ea035c0290916097400d80270b322862014c01f00d605d40088baf17d20f4c223802900b2043c0b9406b80d600a403880c30b26009c6b940c380b214ec7ab8dd50f36111c4a28d3080e3010c000806b00521cfc6ea406b8aca066c014c10f003e0d3c3388045007e00a408b81e719de28fc00889c9034d00be20783af085a0ed41a2401f805e06c402c834f00d601c40618dff072610bc0d98593095a20dc2fb853b1e5e269c35a8f2b04b2096c12b8f570cea1c2c5eb879b048a08e410981d30c8613d422f87750dba1ce406e816d003d030e00d8ca480e309740cc81b10036035c653406b9bbe00bc222802f0036009c0d88ccf0b26122c644402f821e016400c802f10ee0e4a017c10f1d6601ac02c801b00e23ad42c9855710fa14ec1a58f5707e21e6c1808d67088e11541c2802f1c3501c602c8249027a155c43e879106961c04206406b80d6206c02c406b80d6043c75780271ace010c19b406b8036043c64c4059803200ec02c80271ac101660218001003200ec2ff8e9e8077083c01381b10036006401d8059191500ee021812b0086065c00d80190a0200ea02cc47f1b0d00ee66281b119a100a61a980bc803703ac00c80590aea0cac0f5807100b2006c035803b005203062c985911bf900a619580190aea404401480c1007e) (ReplayFast.packedGroup 6 0x21a07bc047091503d60238fdc81db011c3c440df808e14ea06bc249019500f6023803c8197011c17f40c9808e0c42060c0470df102c602384ea815f002c0d880408157011c78540a7803e01aa04dc01f0081025e04b822d055d025e54586e7055d02560d98249113203dc0be409384ee0792046c849008101c61538208808f01c426e80468103024c3f240778bb6026c213404b80e206c40058041041a1e0c0254071818201c400581b10b2201040138e9680e3002c06081b10b2201c474f805d01ea011422687050d463a9c70b863b0e1d01c606081b10016102c00680410b221714106814d0c121e0c14b82ad073212bc7ae8ea70cee0ccc08d85c10ba20f4c0fb84951ed901b6005806b804e0102014c71d0e463bfc7ab83a0801b157c2a9855b00d601b40148071001600346fb8dc5036206146ff400d801614f403b81ab001a0bd203bc25d08a2409479a87090e0e3d5c37a877b0bc617ea038c029001615742ad8de91b7a06c406b8dea805301c42af806d0aba156c2a18029011a01dc7648d6f08a2053c02180811d9501de2af85530ab615740368029011a01dc76281711ad901de2af855b0aba01ac0368029011a14f42c88077091635c203bc5910afe171c03b408d9d76037c6b44029812a157c2a9806d00d615742ad85450a7a00a475c8ebb0b2217fc380809706a6029c7f0808c814f00440068d1d014e330a04bc5910a761d741f784f100220f0c68e40298abe01b4035855b00523b2404b80ab038a3492055c3c10b22156c2af85450a7a00447f080b11c49025e2bd8ec88053157c01480478b223742014c06d08a2157c2a9806b0a763d5c3dd80291d8639540a98cc90b1e16dc0a38e22805301b4228855f0aa614ec7ab87bb0e9a00a41c7835b008e0f4c1378e20805301b4038806b0a7a054c2e385530abe150c29e85950022320401483c301f6411a04ac0710abe154c036806b0aba156c29e8e7d1d023a1474184510b2214ec3a68adf0b8e32ea040c0fb0ed500a604084510052189c666402988a200a2040c4511d8e3484256803f0ed500a60a982a3005101de0a98c8680e301b42af855b0aba01ac00985530a7a01c476280771d7101c6038855f0ab61574035806d002614f40408ebb0b220fbc1a9858f011b3af40b48e1c810301b42af855b00d6004c2a2853d012a020402381191c4502066e880130b220fbc7f08da880e301b42af855b0aba01ac00985530a7a01c40408095011a046466440958a8a14f4764859101620fbc7128fe1078102361b8801301fa3f443a58f530ef610b47d183ff072a149c2e6408180263b1403bc1191d8501c62af855d0a7a0b3468e803f01023aea036c55f1b9a002c2ad855300da3b9c75081b1030a3bba036c55300da06c403880d71dd101c60d8825d012e37ca036c00b1d3a01b444182ec80db002c065406b8aba156c2a9855f011a002c04a806b1bda37040d8807080d7002c03b800b086601b40358dbc80db06d403683bb1bd102566ec855d1bae154c2ad855f011a377c0058095151213b46ed409589a6002c04a8e8d0362164c76c40958ef615543b3408d910e37241c98dcc80ef36fc6f88de3036a0db420485e880e3216c6fc406f8a5e0fe40a84059845603a2028c1a3073625c2027c3050b79012e2758398801f051402c800f098100e61648654805f1e2450c8eff1dee06bc0cf84a303f20dac32e402d8b260252007c09d07c6055a005c02d001612f400c800f009637ba007c00f005b002c00c802d005e00e4025c18b0726377201cc02d001600646f7402f805a002c195854f19f200fc0a08f0b1bf6164c2b08f891bf900b6016802f0b221e44092879d19e100be00580130a9e00b419585910806001c1f787a10dad00b6005801902fd002e005802d1bce164401780390a9e1e746eb4039801605ac1bb8241035e02aa017c00b005a378c005802d062205946cd402d82ee00b420582cd0a9e003c0c583930e6100b603781f302ee003c6f782cd00f6153439881e11bea07e40a585191945003e0f981e103f21bac14b800f0b22063a00bc1cf026a0e34076828d0516162c2c482350071002e0178525005a00bc00580171bc633cc196803f024e21540f54017805e005c0258def08ea0cb4027859319f237746fe8191071637d2027c00b0806013c12e80708097002c2c884030f22049467a832d0325005e01780771bde01446fa84751bf60974005841b0652065c027804b0b2607c46fe80170c2e11d40e581eb0a5a02bc3d5856d082e0734253845b04960e4203bc32900160652038c87303d500be017854f00ee0804038803f1e16206c2814077805e153c03d853f00ee378c6798dd7021e379a03bc02f0a9a153c0bb8071007e3c2c2c88731032237d2038c13d19f100be017802d805a33cc01f80010ede1d7c038810d1bad01c61948013028237a413c8deb0b2601c2016c02d103633c401f85b2805b00b41948077007e0714280876d1bf901de1948cfb04f233f40a78593095a3364797877903b100be06480770b8a00bc3448de3193a375c23a8de9061a37941c585011bd500be03b80c9005e171409f816d1bba023469d416d807e326c64f8c83077e05b41eb838b0f96164c653413f98fe33c40d68cd8811b0efc15d402f81921644017878b0a763d943a1813d02f222241e9813f0642)) (q (ReplayFast.packedGroup 6 0x146cc80ab008a00ac2d24005800a3e2c03884dd0fad01c60058005007702c41cc400581e61374002800b0db1001601d85c5029a08341638115010e08b40fb809d1b2a137407980050006365c04a8158807700ec03d8003018a34aa01dc03b001613746cb403b807601ac709403b89ba365c01d81b11b4900ee0018d9b00f600ec00f856100e202f47a98072814b02946e940e381a202aa01ac25f0069036e07b8d30813f1bbc200809e81ab16fc2d685bc810310cc04040d1808a16aa023c0470f4101460238050819f011c09540cd808e0352063c0470211031602382708183011c24640bd808e036a05cc04707dd02de0238b28814b011c2ca40a3808e16ba050c04708f9026602381d28127011c62a4089808e05a2041c04712e10206023888c80e3011c797406f808e1e2a032c0470755018e02383b280b7053c698405983e6171201cc04705e500d6023870c8063011c39d4017808e3c9a007c0470f2100262a78016800340442a082cd00020cb426e8329110e05241ec8080800300040048035029a0b9c03880fd01c600e40078639006100d6106809d04d63c72018c11300b60ca42a3832b0a8a19dc096881d0c1d003e04e84dd000a044c02d80310eae034c00780fb04d100c60ad821901110026004804705da00be023853b07e234f2007c00501c60a0c069400980120104105809280130004004800f005e00c402c80350ac5016600781e103ce0162030c0471735016612080c1008100d613180e300de1c9a018c00f03c200bc0008009006200d4238846502c2016407181f500cd016626e800506520cac18780cf04c6075201ac0050a8e151401a815d01a2147c2878534806b02bc19681450a8a02f4020854701c6039410e80671f0a14d430882d1058e057c12481028063079c01780af00020cb426e80050652151c1958545001200c403381d505a20b1c08e844102461304293862b061e0314063861080630ca4000854706561514004826301c601bc3088465061e06bc0238787008100be051800f06521514004802f045608cc032806109d20f341fb85bc805f002400780a3006a07bc194823700ca01842028950801f0ca4004800f0146088c112803500ca018427483ff0799003e007804100ce14e414b80471e51003e000800900de098c00080e303f2052414a81af008e269a000c5470a8a0024007830b062600bc02c80af00de018c000825505020a1414180a100620294041860d016e02640fc810e816f086c293832d0652051410d811101e6133409884490fbe1f943fa81290fb90266057800503ca078415981bd023d020e0078009005e01640318001050a0a0c01b836b00de0a0412a832b015e0c4c1968545088e167c08380b901050006023832b00de02bc19683290a8e151430884ef083a167c26083e50a0e0cf43c8844900021fdc1d287f280c7011c004800f005e01bc02c831b065a151c195854500c61844277841d0b3e0f9428380e7020e06bc0e889a703f23eac2de40638012003c017806f00b201041408285050600dc05080630926092404c4063801e00241428283006e0dac12a8063065a0cac2a280b7088e11dc05cc6ed03f2133a05bc00f050a0024017805900de0284140809904920102050c5470a8a0332031c009001e00bc0378059015e0c4c2a3854500c60a040418163001201640318285050201bc189832b010606ec04cc7e70fc202e43ed408386560cb42cf832d06520cac21e86670376080c3f5406380de0cb42a3832b0a8a07b4031406f86520cac14882930c4618841874063865a151c19585450c2213bc2cf8477092e041c14481bb0fc61f8405b87da80b30cb42a3832b0a8a00e4086861109de11dc0d483d080730a441498112805f01a46d1832d09ba09b4195847b005e01bc6f4402f808e0cb41958ee104b63c2c01780431b09003e023832d09ba0cac031847b04da00e402c80691b46003c770825b005d003e196832b00de3b8c12d84ad001e1fba037c45304b61fb2034c04705d90166196806300721374136832b08f601643f68047065601a4037808308a23c2c0218d4681070cb4194832b1c5e389c6a4804307ae0b7c719406f808e0cb4195845b08aa122c6be4069808e0cb4034806f09163612037c0470656114c2458d7e80d30cb41958e311a9e38ec0a78e3480b30cb4195825d04b6020c7188d4f029e38ea01cc0af00b201a401c848480d30164057830901410166057809d00b20554108808680b302bc04e80590072022a02cc0af013a002403780af00b20014194831503be02641e64059815e01a402c806680d30ca400489170caa13a409780e902e6019c11883dd0799018e078812500d2010404e808702aa1e0c26e8267013a0014004806280d3049407884dd000a00240d88069013a021c0aa826700c7018c08d82e700cd01a6078811903620494078832d0a8e0cac2a2800903da040403480eb00cd018e085813100c5042e19685470a8a042a034c32d000a151c2a2812f023a047c163806909be042e260821b09fa184a080c32d0a8e0cac2a281ed0362049407880050556042a078c12501e2048201cc009020207d401c81e2824b151405880bc823704bc0c486548233079430481e105d21342087c0471f9103f607e810d850a0a0c08940fd85d200240c38067058e195207dc2ef05e2) (ReplayFast.packedGroup 5 0x3c1e9801d000a015c045400f86b63c540314005841a17142df801d045e004404f40038c96176c00f80030aee00141ee801c80133754007870101be1d3403787c51eca010c06d85c503ce053414b820d002a00240778dcf06e22a0c0678447002e12942c68099006e19ac02f801d876e16fa004cdd5041a150c2ec800907a6170413d808e801314fc3a682b906ae0d6c1b58009094a106481d80648013111c2ec801d110a00246cb845b1ba5002601680091a09010e64c802b006600040238d1a805703dc698814d0b8a0b1c106832d0086154c0288c99005600040278cef07a60282028c5971ba1010e07b8d310b8a079c007870100860dbc07a8afb0079010e0218001198e1e14664404381be014406f88851a4100f61de80a9006f07cc7414003800601da01ac00301a500ce00185b6805b000c428402b800607aa00fc003084d007600184248037000c2144017800610aa003c003000d0026194807e800b004409c40018002000e0028009000615cc2b0807b09ba00f401a8027059a0e7c0668dd4800b002426e803d004e0234698400380061374004803d000a000c26e803d1d92002401a840b00f6006c013824f059a332c6778d310bba0f0c15f805310a6395a002c01f1d09000e001803501120012001c4dd007a000c6e7400989ba01c401e8dca8007002401584dd002e00d400e807b00060292004c00900f60ee2004c003003a05d400b84dd006a102c01b802d006639f40048cc28067001401a8453005a137400b8043028634c464c8043006e007400b84dd006a102c00280b5071a2f4c00480c7006600fc689402d808600d4002802b01c200b201bc0370087005c26e8dd4806f00ac1248861005b0014305803480571374001801d02ea005c6e5401d89ba005c01a802b1b91005e00b80df003a00d4015840b02de0fc40138d32803b001412d802d033e067406f81af03f2001401a845304b600ac001874d0da20d642e4851d017e0dac1e9813b00f2036400e808f006e3222016cef701d9005e016800302ea002c02180171b79010e01a800508a6018200bc017085a2f4c002800302ea096c0cc8c9c802f000c0ba8017000a024412d800b047500b61b58035000a172c216809100f6000c1a483b502ea096c0258deb0d1a1da43b78f650e4a00b411f8043052e1612048c0050b4600d2038c035074e001201ac035007b0324002403589ba00d40488db9038200f4677403589ba01c4002807b08ea00d46e94071810e01c400280b501661a943bb408789ba3732038c4dd00163732002c0b1010e00140058070810f137436c4073859a038a038c0ad0731014602886a2800b))) (q (q (ReplayFast.packedGroup 4 0x79c00580a31d3d005e01c80ed06de000c008801700620cd426a83e703663bfc35b8ef706b201d40118021059e0674223848109e6036405d821704aa006402680490155006600380351789005e1b780b680230dbc05b8003012a000c0058618801f000c00581bb01960042004c20d0012003a00ac005192600cc6cc400781ae001a009c0690005001e001804b001601040a68297041a1824049800707a6004c5458105011d004e0058d94800f03b477f801306b6111c001800b0082053414b80930b8a08341968d95000e00ec157818300aa009404b401380320046001800b1b79003e106808f076e0352004c08501f1001604a800389ba00140018086800b003c0048011000a034402c833a802302c471e40058022003c00280130a9a02c4726861d1ca5004e00780728023003c00283290a9e004c00a80b91caa030c26b80111cad00562a782cd01623412007c047001d004613c8dd4801f00240078dc919de05ec6dc400f810200f408b885b1ba900260bb803b001221244178d3080133754002830300b500166e5802701b5000e00c8dcb000600ac6e440038086005406d80090bb6000c00d8017000a0f741f183da800b08342e2814d058e0cb4003808b00260fa2001c5db01de017410685c5029a12943258003088e105407f8133008a) (ReplayFast.packedGroup 3 0x3924019882f029a3aac14b84ad0de63864004c02d00110046001800b014d003600980071be10016002800700023762002c0050022001c001825d06ea0034013820d0e9e1edc0078451151d00460008dde800b001400180af000203dc2568d7a800b000c0578001000a003c0608d79029e3b7a002c0030016026a000c00501ae001c001800b008217140a682c7004e003c106800d002232f40008d17077e00fc0418e9d009e0f4c0b340118006002c025801110b63302008c0030016000403e4005800a0044007806d00050046003800300160dbc00880170082083400685c500720f4c2de8019077a3a7a00cc0070b86)) (q (ReplayFast.packedGroup 2 0x600380030016010400280011d1638fc035882f0b8a0534106800f1d260a5c15282ab095a1bcc70882af151608b41e980dd00cd00160028013005d001600b8011001e003400280030362053414b80090032000400a401984b602ac2298029047d00260198008802f0044007800d00260014001800b0082) (ReplayFast.packedGroup 1 0x162035c0028003001601040008007004e003a003c0070006002c0208137001236fc001800b1b8e12b4001800b0082053414b86f31b29))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26826 : (runProg 6 (evenMask 217) (s26826,get4 s26826 0) p26826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h37 h50 h51 h57 h58 h67 h69 h74 h85 h89 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s26826 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z4741,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u85 Z1177 85),Z5506,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2070 112),Z6350,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,Z7293,Z3031,Z3031⟩⟩,⟨⟨Z335,Z4981,Z335,Z335⟩,⟨(R u96 Z1440 96),Z5720,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z6718,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3264,Z7495,Z3264,Z3264⟩⟩,⟨⟨Z633,Z5156,Z633,Z633⟩,⟨(R u32 Z1631 32),(R (R Z5887 u10 10) u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),Z6922,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3496⟩,⟨⟨Z920,Z5305,Z920,Z920⟩,⟨Z1848,Z6164,Z1848,Z1848⟩,⟨Z2674,Z7152,Z2674,Z2674⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4787,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),Z5592,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2125,Z6414,Z2125,Z2125⟩,⟨Z3087,Z7326,Z3087,Z3087⟩⟩,⟨⟨Z385,Z5057,Z385,Z385⟩,⟨(R u25 Z1485 25),Z5751,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2286 112),(R (R Z6758 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3324,Z7550,Z3324,Z3324⟩⟩,⟨⟨(R Z668 u69 69),Z5202,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1655 96),Z5994,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),Z6965,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3559⟩,⟨⟨Z967,Z5359,Z967,Z967⟩,⟨(R u37 Z1881 37),(R (R Z6210 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2750,(R (R (R Z7183 u10 10) u74 74) u118 118),Z2750,Z2750⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4867,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨(R (R Z2186 u74 74) u122 122),Z6548,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3125,Z7402,Z3125,Z3125⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5075,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5796,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2342 u101 101),Z6805,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3390,Z7616,Z3390,Z3390⟩⟩,⟨⟨Z737,Z5247,Z737,Z737⟩,⟨Z1754,Z6048,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z7054,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3637⟩,⟨⟨Z1018,Z5387,Z1018,Z1018⟩,⟨(R u37 Z1932 37),Z6260,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7209 u10 10) u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3866⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4924,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1380,Z5692,Z1380,Z1380⟩,⟨Z2217,(R Z6633 u118 118),Z2217,Z2217⟩,⟨(R u58 Z3175 58),Z7451,(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨(R Z591 u10 10),Z5127,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1579 32),Z5855,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),Z6891,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3445,Z7780,Z3445,Z3445⟩⟩,⟨⟨Z774,Z5265,Z774,Z774⟩,⟨Z1812,Z6106,Z1812,Z1812⟩,⟨(R u113 Z2615 113),Z7088,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3677⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5436,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2022 119),Z6298,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u58 Z2959 58),(R (R Z7256 u10 10) u74 74),(R u58 Z2959 58),(R u58 Z2959 58)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1188 85),Z5537,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2076 112),Z6373,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,Z7301,Z3041,Z3041⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4994,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5730,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z6738,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7522,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z640 u9 9),Z5177,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1643 96),Z5958,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6937,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3505⟩,⟨⟨Z925,Z5323,Z925,Z925⟩,⟨Z1854,(R (R Z6172 u10 10) u74 74),Z1854,Z1854⟩,⟨Z2678,(R Z7158 u118 118),Z2678,Z2678⟩,Z3767⟩⟩,⟨⟨⟨Z182,Z4816,Z182,Z182⟩,⟨(R u96 Z1236 96),Z5597,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2134,Z6426,Z2134,Z2134⟩,⟨Z3103,(R Z7357 u118 118),Z3103,Z3103⟩⟩,⟨⟨Z404,Z5061,Z404,Z404⟩,⟨Z1502,Z5765,Z1502,Z1502⟩,⟨(R u37 Z2306 37),Z6764,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3328,(R Z7560 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u10 10),Z5213,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6008,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2478 112),(R Z7017 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3594⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5365,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u37 Z1891 37),(R (R Z6225 u10 10) u74 74),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R Z2757 u50 50),(R (R Z7189 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3842⟩⟩,⟨⟨⟨Z251,Z4878,Z251,Z251⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5671,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨Z2193,Z6566,Z2193,Z2193⟩,⟨Z3144,Z7409,Z3144,Z3144⟩⟩,⟨⟨Z548,Z5093,Z548,Z548⟩,⟨(R u96 Z1548 96),Z5807,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2346 u101 101),(R Z6813 u118 118),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3397,(R Z7625 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z742,Z5253,Z742,Z742⟩,⟨Z1761,Z6066,Z1761,Z1761⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7061,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3644⟩,⟨⟨Z1025,Z5395,Z1025,Z1025⟩,⟨Z1963,Z6270,Z1963,Z1963⟩,⟨(R Z2864 u55 55),(R (R Z7217 u10 10) u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3874⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4928,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1408 u89 89),Z5696,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2229,Z6652,Z2229,Z2229⟩,⟨(R (R Z3210 u118 118) u122 122),Z7459,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R Z612 u74 74),Z5133,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1599 96),Z5860,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R (R Z6901 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3452,Z7822,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5276,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1817 u67 67),Z6115,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2645,Z7098,Z2645,Z2645⟩,Z3701⟩,⟨⟨Z1114,Z5451,Z1114,Z1114⟩,⟨(R u48 Z2038 48),Z6312,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),(R (R Z7263 u10 10) u74 74),(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4768,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 Z1194 119),Z5548,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6380,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3049,Z7310,Z3049,Z3049⟩⟩,⟨⟨Z353,Z5007,Z353,Z353⟩,⟨(R u96 Z1457 96),Z5742,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6747,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7529,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z648,Z5186,Z648,Z648⟩,⟨(R u96 Z1647 96),Z5969,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z6944,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3514⟩,⟨⟨(R Z932 u81 81),Z5339,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1865,(R (R Z6182 u10 10) u74 74),Z1865,Z1865⟩,⟨(R u49 (R u37 Z2687 37) 49),Z7172,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3774⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4842,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1244 96),Z5623,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u58 Z2142 58),Z6442,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3108,Z7368,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z5065,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1512 85),Z5779,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,Z6786,Z2314,Z2314⟩,⟨Z3337,(R Z7592 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z706,Z5226,Z706,Z706⟩,⟨Z1723,Z6028,Z1723,Z1723⟩,⟨(R u112 Z2482 112),(R (R Z7040 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3616⟩,⟨⟨Z990,Z5371,Z990,Z990⟩,⟨(R u37 (R Z1896 u33 33) 37),(R (R Z6230 u10 10) u74 74),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u119 Z2823 119),(R (R Z7196 u10 10) u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3854⟩⟩,⟨⟨⟨Z267,Z4903,Z267,Z267⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5677,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2203,Z6580,Z2203,Z2203⟩,⟨(R Z3153 u117 117),Z7416,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z560 u67 67),Z5104,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z5814,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6868,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3428,(R Z7749 u118 118),Z3428,Z3428⟩⟩,⟨⟨Z749,Z5257,Z749,Z749⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R (R Z2574 u118 118) u122 122),Z7067,(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,Z3654⟩,⟨⟨Z1035,Z5410,Z1035,Z1035⟩,⟨(R Z1976 u118 118),Z6286,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2873 119),(R (R (R Z7222 u10 10) u74 74) u118 118),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3880⟩⟩,⟨⟨⟨Z308,Z4940,Z308,Z308⟩,⟨(R Z1412 u89 89),Z5703,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2234,Z6672,Z2234,Z2234⟩,⟨Z3234,(R Z7474 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z617 u74 74),Z5140,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1604 96),Z5866,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z6907 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,(R Z7836 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5283,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1828,Z6132,Z1828,Z1828⟩,⟨(R (R Z2651 u50 50) u51 51),Z7105,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3716⟩,⟨⟨(R u85 Z1126 85),Z5472,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2047 48),Z6324,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R (R Z7276 u10 10) u74 74),Z3005,Z3005⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨Z159,Z4775,Z159,Z159⟩,⟨(R u32 Z1210 32),Z5576,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2115,Z6398,Z2115,Z2115⟩,⟨(R u58 Z3055 58),Z7318,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z378,Z5026,Z378,Z378⟩,⟨(R u25 Z1473 25),Z5746,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2279 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3320,Z7537,Z3320,Z3320⟩⟩,⟨⟨Z660,Z5195,Z660,Z660⟩,⟨(R u96 Z1651 96),Z5974,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z6954 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3542⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5349,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u37 Z1874 37),(R (R Z6198 u10 10) u74 74),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2743,(R (R Z7178 u10 10) u74 74),Z2743,Z2743⟩,Z3813⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4854,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u25 Z1255 25),Z5645,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2167,Z6534,Z2167,Z2167⟩,⟨Z3115,(R Z7391 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z519,Z5069,Z519,Z519⟩,⟨(R u32 Z1523 32),Z5785,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2331,Z6792,Z2331,Z2331⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩,⟨⟨(R Z723 u74 74),Z5240,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6038,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R (R Z7047 u10 10) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨Z999,Z5377,Z999,Z999⟩,⟨(R u37 Z1927 37),Z6238,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z7202 u10 10) u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3860⟩⟩,⟨⟨⟨Z288,Z4912,Z288,Z288⟩,⟨(R u25 Z1371 25),Z5684,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2208,Z6596,Z2208,Z2208⟩,⟨Z3158,Z7444,Z3158,Z3158⟩⟩,⟨⟨Z565,Z5120,Z565,Z565⟩,⟨(R u32 Z1574 32),Z5836,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R (R Z6884 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,Z7758,Z3436,Z3436⟩⟩,⟨⟨Z767,Z5261,Z767,Z767⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6098,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2605 113),(R Z7077 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3665⟩,⟨⟨Z1041,Z5415,Z1041,Z1041⟩,⟨(R Z2002 u55 55),Z6293,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2933 113),(R (R Z7250 u10 10) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3886⟩⟩,⟨⟨⟨Z320,Z4957,Z320,Z320⟩,⟨(R u32 Z1426 32),Z5707,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,(R Z6688 u118 118),Z2238,Z2238⟩,⟨(R u119 Z3252 119),Z7488,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z622,Z5145,Z622,Z622⟩,⟨Z1624,Z5870,Z1624,Z1624⟩,⟨(R u48 Z2410 48),(R (R (R Z6912 u10 10) u74 74) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3488⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5300,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1844,Z6148,Z1844,Z1844⟩,⟨Z2668,Z7135,Z2668,Z2668⟩,Z3758⟩,⟨⟨Z1148,Z5493,Z1148,Z1148⟩,⟨(R u112 Z2061 112),(R Z6332 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7282 u10 10) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5508,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2071 112),Z6361,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,Z7294,Z3032,Z3032⟩⟩,⟨⟨Z336,Z4985,Z336,Z336⟩,⟨(R u96 Z1444 96),Z5723,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R (R Z6731 u10 10) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7496 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z634,Z5158,Z634,Z634⟩,⟨(R u32 Z1632 32),Z5926,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),Z6932,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3498⟩,⟨⟨Z921,Z5306,Z921,Z921⟩,⟨Z1851,Z6166,Z1851,Z1851⟩,⟨Z2675,(R Z7153 u118 118),Z2675,Z2675⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4789,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z5594,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2130,Z6416,Z2130,Z2130⟩,⟨Z3088,(R Z7327 u118 118),Z3088,Z3088⟩⟩,⟨⟨Z391,Z5058,Z391,Z391⟩,⟨(R Z1490 u21 21),Z5752,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2287 112),(R (R (R Z6759 u10 10) u74 74) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3325,Z7551,Z3325,Z3325⟩⟩,⟨⟨(R Z669 u69 69),Z5203,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1656 96),Z6002,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R Z6966 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3560⟩,⟨⟨Z971,Z5360,Z971,Z971⟩,⟨(R u37 Z1885 37),(R (R Z6212 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2754,(R (R Z7186 u10 10) u74 74),Z2754,Z2754⟩,Z3830⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4871,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u58 (R u25 Z1311 25) 58),Z5661,(R u58 (R u25 Z1311 25) 58),(R u58 (R u25 Z1311 25) 58)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6552 u118 118),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z3127 u57 57),Z7404,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z542,Z5077,Z542,Z542⟩,⟨(R u32 Z1535 32),Z5799,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2343 u101 101),Z6809,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3393,(R Z7618 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z738,Z5249,Z738,Z738⟩,⟨Z1757,Z6050,Z1757,Z1757⟩,⟨(R u113 Z2512 113),Z7055,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨Z1019,Z5388,Z1019,Z1019⟩,⟨(R u37 Z1934 37),Z6266,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2840,(R (R (R Z7210 u10 10) u74 74) u118 118),Z2840,Z2840⟩,Z3868⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4925,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1396,Z5693,Z1396,Z1396⟩,⟨Z2223,(R Z6634 u118 118),Z2223,Z2223⟩,⟨(R u58 Z3176 58),Z7452,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z599,Z5128,Z599,Z599⟩,⟨(R u32 Z1580 32),Z5856,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),Z6894,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3446,Z7796,Z3446,Z3446⟩⟩,⟨⟨Z775,Z5266,Z775,Z775⟩,⟨(R Z1813 u67 67),Z6110,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2616 113),(R Z7090 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3680⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5439,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2023 119),Z6300,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u58 Z2962 58),(R (R Z7258 u10 10) u74 74),(R u58 Z2962 58),(R u58 Z2962 58)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5540,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨Z3044,(R Z7302 u118 118),Z3044,Z3044⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4999,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),Z5731,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z6741,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7524,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z644 u9 9),Z5183,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),(R (R Z5962 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6939,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3506⟩,⟨⟨Z926,Z5335,Z926,Z926⟩,⟨Z1856,(R (R Z6174 u10 10) u74 74),Z1856,Z1856⟩,⟨Z2679,Z7161,Z2679,Z2679⟩,Z3769⟩⟩,⟨⟨⟨Z185,Z4821,Z185,Z185⟩,⟨(R u96 Z1238 96),Z5603,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2135,Z6428,Z2135,Z2135⟩,⟨(R Z3104 u122 122),Z7360,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z405,Z5062,Z405,Z405⟩,⟨(R u85 Z1506 85),Z5766,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2311,Z6779,Z2311,Z2311⟩,⟨Z3331,Z7566,Z3331,Z3331⟩⟩,⟨⟨Z695,Z5217,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6010 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2479 112),(R (R Z7037 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3613⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5368,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u37 (R Z1892 u33 33) 37),(R (R Z6226 u10 10) u74 74),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R Z2759 u50 50),(R (R Z7192 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3847⟩⟩,⟨⟨⟨Z261,Z4888,Z261,Z261⟩,⟨(R (R Z1355 u89 89) u122 122),Z5673,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2199,Z6568,Z2199,Z2199⟩,⟨Z3147,Z7410,Z3147,Z3147⟩⟩,⟨⟨Z551,Z5097,Z551,Z551⟩,⟨(R u96 Z1549 96),Z5809,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2347 u101 101),Z6816,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3399,(R Z7626 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z743,Z5254,Z743,Z743⟩,⟨Z1762,Z6074,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z7062,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3647⟩,⟨⟨Z1027,Z5404,Z1027,Z1027⟩,⟨Z1968,Z6272,Z1968,Z1968⟩,⟨(R Z2865 u55 55),(R (R Z7218 u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3875⟩⟩,⟨⟨⟨Z299,Z4932,Z299,Z299⟩,⟨(R Z1409 u89 89),Z5698,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2230,(R Z6654 u118 118),Z2230,Z2230⟩,⟨Z3211,Z7468,Z3211,Z3211⟩⟩,⟨⟨(R Z613 u74 74),Z5135,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1600 96),Z5862,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R (R Z6902 u10 10) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,(R Z7825 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5277,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨Z2646,Z7100,Z2646,Z2646⟩,Z3703⟩,⟨⟨Z1121,Z5453,Z1121,Z1121⟩,⟨(R u48 Z2039 48),Z6314,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R (R Z7264 u10 10) u74 74),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4772,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1203 32),Z5561,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6382 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3051,Z7311,Z3051,Z3051⟩⟩,⟨⟨Z354,Z5014,Z354,Z354⟩,⟨(R u96 Z1458 96),Z5743,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R (R Z6748 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3317,Z7530,Z3317,Z3317⟩⟩,⟨⟨Z650,Z5188,Z650,Z650⟩,⟨(R u96 Z1648 96),Z5970,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),Z6946,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3515⟩,⟨⟨(R Z933 u81 81),Z5340,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1866,(R (R Z6184 u10 10) u74 74),Z1866,Z1866⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z7173 u10 10) u74 74),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3794⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4843,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1245 96),Z5624,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u58 Z2144 58),Z6444,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3109,(R Z7378 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5066,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1515 u89 89),Z5780,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u37 Z2315 37),Z6787,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3339,Z7595,Z3339,Z3339⟩⟩,⟨⟨Z707,Z5230,Z707,Z707⟩,⟨(R (R Z1734 u2 2) u33 33),Z6030,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2483 112),(R (R Z7043 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3617⟩,⟨⟨Z992,Z5372,Z992,Z992⟩,⟨(R u37 (R Z1897 u33 33) 37),(R (R Z6232 u10 10) u74 74),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u119 Z2831 119),(R (R (R Z7197 u10 10) u74 74) u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3855⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4904,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1359 u74 74) u122 122),Z5678,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2204,(R Z6582 u118 118),Z2204,Z2204⟩,⟨(R Z3155 u117 117),Z7417,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z562 u67 67),Z5105,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z5815,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6873,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3430,Z7752,Z3430,Z3430⟩⟩,⟨⟨Z761,Z5258,Z761,Z761⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6082 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7069,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3660⟩,⟨⟨Z1036,Z5411,Z1036,Z1036⟩,⟨Z1977,Z6288,Z1977,Z1977⟩,⟨(R u119 Z2876 119),(R (R Z7225 u10 10) u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3881⟩⟩,⟨⟨⟨Z309,Z4942,Z309,Z309⟩,⟨(R u32 Z1419 32),Z5704,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,(R Z6682 u118 118),Z2235,Z2235⟩,⟨(R Z3235 u55 55),Z7477,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z618,Z5142,Z618,Z618⟩,⟨(R u96 Z1605 96),Z5867,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R (R Z6908 u10 10) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3463,(R Z7848 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5287,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1830,Z6142,Z1830,Z1830⟩,⟨(R (R Z2652 u50 50) u51 51),Z7106,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3719⟩,⟨⟨(R u85 Z1127 85),Z5476,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2048 48),Z6326,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,(R (R Z7277 u10 10) u74 74),Z3006,Z3006⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨Z160,Z4779,Z160,Z160⟩,⟨(R u32 Z1216 32),Z5581,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,Z6400,Z2116,Z2116⟩,⟨(R u58 Z3056 58),Z7322,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z379,Z5044,Z379,Z379⟩,⟨Z1476,Z5747,Z1476,Z1476⟩,⟨(R u112 Z2280 112),(R (R Z6754 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3321,Z7538,Z3321,Z3321⟩⟩,⟨⟨Z663,Z5196,Z663,Z663⟩,⟨(R u96 Z1652 96),Z5978,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),Z6961,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3553⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5353,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u37 Z1875 37),(R (R Z6200 u10 10) u74 74),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2744,(R (R Z7179 u10 10) u74 74),Z2744,Z2744⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5649,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2183 u122 122),Z6542,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3119,Z7397,Z3119,Z3119⟩⟩,⟨⟨Z522,Z5070,Z522,Z522⟩,⟨(R u32 Z1530 32),Z5786,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6793,Z2333,Z2333⟩,⟨Z3384,(R Z7600 u118 118),Z3384,Z3384⟩⟩,⟨⟨Z724,Z5241,Z724,Z724⟩,⟨Z1749,Z6042,Z1749,Z1749⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z7048 u10 10) u74 74) u118 118),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3632⟩,⟨⟨Z1001,Z5380,Z1001,Z1001⟩,⟨(R u37 Z1929 37),Z6242,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z7205 u10 10) u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3861⟩⟩,⟨⟨⟨Z289,Z4916,Z289,Z289⟩,⟨(R u25 Z1374 25),Z5689,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2209,Z6598,Z2209,Z2209⟩,⟨(R u58 Z3163 58),Z7446,(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨Z573,Z5122,Z573,Z573⟩,⟨(R u32 Z1575 32),Z5845,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z6885,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R Z7761 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z768,Z5262,Z768,Z768⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6100,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7081,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3666⟩,⟨⟨(R u85 Z1070 85),Z5416,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u119 Z2009 119),Z6294,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2936 113),(R (R Z7251 u10 10) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4072⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4965,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1430 32),Z5712,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2239,Z6712,Z2239,Z2239⟩,⟨(R u119 Z3255 119),Z7491,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z626,Z5146,Z626,Z626⟩,⟨(R u32 Z1627 32),Z5871,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),(R (R Z6915 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3489⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5301,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R Z6150 u118 118),Z1845,Z1845⟩,⟨Z2671,Z7136,Z2671,Z2671⟩,Z3759⟩,⟨⟨Z1154,Z5498,Z1154,Z1154⟩,⟨(R u112 Z2064 112),Z6342,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7285 u10 10) u74 74) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1186 85),Z5526,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2073 112),Z6365,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,Z7297,Z3035,Z3035⟩⟩,⟨⟨Z346,Z4992,Z346,Z346⟩,⟨(R u96 Z1445 96),Z5727,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z6732,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7499,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z638,Z5160,Z638,Z638⟩,⟨(R u32 Z1636 32),Z5946,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),Z6933,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3500⟩,⟨⟨Z922,Z5308,Z922,Z922⟩,⟨Z1852,Z6168,Z1852,Z1852⟩,⟨Z2676,Z7156,Z2676,Z2676⟩,Z3764⟩⟩,⟨⟨⟨Z178,Z4795,Z178,Z178⟩,⟨(R u96 Z1232 96),Z5595,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2131,Z6422,Z2131,Z2131⟩,⟨(R Z3099 u122 122),Z7330,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z392,Z5059,Z392,Z392⟩,⟨(R u85 Z1500 85),Z5758,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2295,(R (R Z6762 u10 10) u74 74),Z2295,Z2295⟩,⟨Z3326,(R Z7552 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z670 u69 69),Z5204,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1657 96),Z6004,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),Z6969,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3561⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5362,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u37 Z1886 37),(R (R (R Z6214 u10 10) u74 74) u118 118),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R Z2755 u50 50),(R (R Z7187 u10 10) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3831⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4873,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u25 Z1312 25),Z5668,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6562,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3130 u57 57),Z7405,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z544,Z5078,Z544,Z544⟩,⟨(R u96 Z1546 96),Z5800,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,Z6811,Z2344,Z2344⟩,⟨Z3394,Z7621,Z3394,Z3394⟩⟩,⟨⟨Z740,Z5250,Z740,Z740⟩,⟨Z1759,Z6062,Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z7058,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩,⟨⟨Z1021,Z5393,Z1021,Z1021⟩,⟨Z1943,Z6267,Z1943,Z1943⟩,⟨Z2853,(R (R Z7213 u10 10) u74 74),Z2853,Z2853⟩,Z3869⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4926,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1406,Z5694,Z1406,Z1406⟩,⟨Z2225,(R Z6636 u118 118),Z2225,Z2225⟩,⟨Z3182,Z7455,Z3182,Z3182⟩⟩,⟨⟨Z600,Z5131,Z600,Z600⟩,⟨(R u32 Z1581 32),Z5857,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z6899,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3447,(R Z7818 u118 118),Z3447,Z3447⟩⟩,⟨⟨Z777,Z5267,Z777,Z777⟩,⟨(R Z1814 u67 67),Z6113,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2617 113),Z7093,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3697⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5447,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2025 u101 101),Z6309,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u58 Z2965 58),(R (R Z7259 u10 10) u74 74),(R u58 Z2965 58),(R u58 Z2965 58)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5541,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2084,Z6376,Z2084,Z2084⟩,⟨Z3046,Z7305,Z3046,Z3046⟩⟩,⟨⟨(R Z350 u69 69),Z5001,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1452 96),Z5738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6742,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7525,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z645,Z5184,Z645,Z645⟩,⟨(R u96 Z1645 96),(R (R Z5964 u10 10) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6940,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3510⟩,⟨⟨Z927,Z5336,Z927,Z927⟩,⟨Z1860,(R (R Z6178 u10 10) u74 74),Z1860,Z1860⟩,⟨Z2680,(R Z7165 u118 118),Z2680,Z2680⟩,Z3771⟩⟩,⟨⟨⟨Z186,Z4831,Z186,Z186⟩,⟨(R u96 Z1241 96),Z5618,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z6430 u118 118),Z2136,Z2136⟩,⟨Z3105,Z7361,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z443 65),Z5063,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1507 85),Z5775,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u37 Z2312 37),Z6780,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3333,Z7590,Z3333,Z3333⟩⟩,⟨⟨(R Z697 u10 10),Z5221,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2480 112),(R (R Z7038 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3614⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5369,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z6227 u10 10) u74 74),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u119 Z2821 119),(R (R Z7193 u10 10) u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3848⟩⟩,⟨⟨⟨Z262,Z4891,Z262,Z262⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5674,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2200,Z6576,Z2200,Z2200⟩,⟨Z3150,Z7413,Z3150,Z3150⟩⟩,⟨⟨Z557,Z5100,Z557,Z557⟩,⟨(R u96 Z1556 96),Z5811,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,Z6817,Z2348,Z2348⟩,⟨Z3424,Z7734,Z3424,Z3424⟩⟩,⟨⟨Z747,Z5255,Z747,Z747⟩,⟨Z1763,Z6076,Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R Z7063 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩,⟨⟨Z1029,Z5405,Z1029,Z1029⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6274 u118 118),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2866,(R (R Z7220 u10 10) u74 74),Z2866,Z2866⟩,Z3878⟩⟩,⟨⟨⟨Z300,Z4935,Z300,Z300⟩,⟨(R Z1410 u89 89),Z5700,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2231,(R Z6656 u118 118),Z2231,Z2231⟩,⟨Z3224,(R Z7469 u118 118),Z3224,Z3224⟩⟩,⟨⟨(R Z614 u74 74),Z5137,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1601 96),Z5863,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R (R Z6903 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R Z7826 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5278,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,Z6120,Z1821,Z1821⟩,⟨Z2647,Z7101,Z2647,Z2647⟩,Z3704⟩,⟨⟨(R u85 Z1122 85),Z5459,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2041 48),Z6316,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R (R Z7272 u10 10) u74 74),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨(R u32 Z1206 32),Z5573,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R Z6384 u118 118),Z2110,Z2110⟩,⟨Z3052,Z7313,Z3052,Z3052⟩⟩,⟨⟨Z372,Z5019,Z372,Z372⟩,⟨Z1463,Z5744,Z1463,Z1463⟩,⟨(R u112 Z2274 112),(R (R Z6749 u10 10) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,Z7532,Z3318,Z3318⟩⟩,⟨⟨Z656,Z5192,Z656,Z656⟩,⟨(R u96 Z1649 96),Z5971,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z6949,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3528⟩,⟨⟨(R Z934 u81 81),Z5344,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1869,(R (R Z6194 u10 10) u74 74),Z1869,Z1869⟩,⟨Z2736,(R (R Z7174 u10 10) u74 74),Z2736,Z2736⟩,Z3800⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4846,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1247 96),Z5625,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u58 Z2153 58),Z6446,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3113,Z7381,Z3113,Z3113⟩⟩,⟨⟨Z512,Z5067,Z512,Z512⟩,⟨(R u32 Z1520 32),Z5783,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,(R Z6788 u118 118),Z2327,Z2327⟩,⟨Z3351,Z7596,Z3351,Z3351⟩⟩,⟨⟨(R Z720 u74 74),Z5235,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6034 u10 10) u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R (R Z7044 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3618⟩,⟨⟨Z993,Z5374,Z993,Z993⟩,⟨Z1924,Z6234,Z1924,Z1924⟩,⟨(R u119 Z2832 119),(R (R Z7200 u10 10) u74 74),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3856⟩⟩,⟨⟨⟨Z285,Z4910,Z285,Z285⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2205,(R Z6584 u118 118),Z2205,Z2205⟩,⟨(R Z3156 u117 117),(R Z7418 u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z563 u67 67),Z5116,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1572,Z5816,Z1572,Z1572⟩,⟨(R u48 Z2359 48),(R Z6877 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,Z7753,Z3433,Z3433⟩⟩,⟨⟨Z764,Z5259,Z764,Z764⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6084 u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2603 113),Z7075,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3661⟩,⟨⟨Z1037,Z5413,Z1037,Z1037⟩,⟨(R u37 Z1978 37),Z6290,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R Z2892 u118 118),(R (R Z7226 u10 10) u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3884⟩⟩,⟨⟨⟨Z310,Z4946,Z310,Z310⟩,⟨(R u32 Z1424 32),Z5705,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,(R Z6684 u118 118),Z2236,Z2236⟩,⟨(R Z3236 u55 55),(R Z7481 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z620,Z5143,Z620,Z620⟩,⟨(R u96 Z1606 96),Z5868,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R (R Z6910 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5297,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z6144,Z1834,Z1834⟩,⟨Z2664,Z7130,Z2664,Z2664⟩,Z3724⟩,⟨⟨(R u85 Z1129 85),Z5478,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2050 48),Z6328,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R (R (R Z7278 u10 10) u74 74) u118 118),Z3009,Z3009⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨Z161,Z4783,Z161,Z161⟩,⟨(R u32 Z1218 32),Z5585,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2119,Z6410,Z2119,Z2119⟩,⟨(R u58 Z3068 58),Z7323,(R u58 Z3068 58),(R u58 Z3068 58)⟩⟩,⟨⟨Z380,Z5052,Z380,Z380⟩,⟨(R u25 Z1479 25),Z5748,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2281 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3322,Z7546,Z3322,Z3322⟩⟩,⟨⟨(R Z665 u69 69),Z5197,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1653 96),Z5980,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),Z6962,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3555⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5355,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u37 Z1879 37),(R (R Z6206 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2748,(R (R Z7181 u10 10) u74 74),Z2748,Z2748⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4862,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5652,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2184 u74 74),Z6544,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3120,Z7398,Z3120,Z3120⟩⟩,⟨⟨Z531,Z5071,Z531,Z531⟩,⟨(R u32 Z1531 32),Z5787,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6799,Z2334,Z2334⟩,⟨Z3385,Z7603,Z3385,Z3385⟩⟩,⟨⟨Z735,Z5242,Z735,Z735⟩,⟨Z1750,Z6044,Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R (R Z7051 u10 10) u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨Z1005,Z5381,Z1005,Z1005⟩,⟨(R u37 Z1930 37),Z6244,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z7206 u10 10) u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3862⟩⟩,⟨⟨⟨Z290,Z4920,Z290,Z290⟩,⟨(R u25 Z1375 25),Z5690,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2212,Z6600,Z2212,Z2212⟩,⟨(R u58 Z3165 58),Z7447,(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨(R Z588 u10 10),Z5123,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1576 32),Z5846,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6886,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,(R Z7762 u118 118),Z3439,Z3439⟩⟩,⟨⟨Z772,Z5263,Z772,Z772⟩,⟨Z1796,(R (R Z6102 u10 10) u74 74),Z1796,Z1796⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7085,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3668⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5417,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u119 Z2013 119),Z6295,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2942 u89 89) u122 122),(R (R (R Z7252 u10 10) u74 74) u118 118),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩,Z4096⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4969,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1431 32),Z5713,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2240,Z6713,Z2240,Z2240⟩,⟨Z3256,Z7492,Z3256,Z3256⟩⟩,⟨⟨Z627,Z5147,Z627,Z627⟩,⟨(R u32 Z1628 32),Z5872,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),(R (R Z6916 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3493⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5303,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1846,(R Z6152 u118 118),Z1846,Z1846⟩,⟨Z2672,Z7138,Z2672,Z2672⟩,Z3760⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5499,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2065 112),Z6344,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7286 u10 10) u74 74) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4751,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5529,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2074 112),Z6366,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3038,Z7298,Z3038,Z3038⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4993,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),Z5729,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),Z6735,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7500,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z639 u9 9),Z5163,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1642 32),Z5950,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),Z6936,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3503⟩,⟨⟨Z923,Z5312,Z923,Z923⟩,⟨Z1853,(R (R Z6170 u10 10) u74 74),Z1853,Z1853⟩,⟨Z2677,Z7157,Z2677,Z2677⟩,Z3765⟩⟩,⟨⟨⟨Z180,Z4812,Z180,Z180⟩,⟨(R u96 Z1235 96),Z5596,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2133,Z6424,Z2133,Z2133⟩,⟨(R Z3101 u122 122),Z7355,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z403,Z5060,Z403,Z403⟩,⟨(R u85 Z1501 85),Z5764,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2305,(R (R Z6763 u10 10) u74 74),Z2305,Z2305⟩,⟨Z3327,(R Z7559 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z671,Z5211,Z671,Z671⟩,⟨(R u96 Z1658 96),Z6006,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R Z6996 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3589⟩,⟨⟨(R Z984 u81 81),Z5363,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u37 Z1887 37),(R (R (R Z6216 u10 10) u74 74) u118 118),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R Z2756 u50 50),(R (R Z7188 u10 10) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3832⟩⟩,⟨⟨⟨Z247,Z4874,Z247,Z247⟩,⟨(R u58 (R u25 Z1314 25) 58),Z5669,(R u58 (R u25 Z1314 25) 58),(R u58 (R u25 Z1314 25) 58)⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R Z3131 u57 57),(R Z7406 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z545,Z5083,Z545,Z545⟩,⟨(R u96 Z1547 96),Z5805,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2345 u101 101),Z6812,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3395,Z7622,Z3395,Z3395⟩⟩,⟨⟨Z741,Z5252,Z741,Z741⟩,⟨Z1760,Z6064,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z7059,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩,⟨⟨Z1023,Z5394,Z1023,Z1023⟩,⟨Z1950,Z6268,Z1950,Z1950⟩,⟨Z2856,(R (R Z7214 u10 10) u74 74),Z2856,Z2856⟩,Z3870⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4927,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1407 u89 89),Z5695,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2226,Z6648,Z2226,Z2226⟩,⟨(R Z3207 u122 122),(R Z7456 u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z611,Z5132,Z611,Z611⟩,⟨(R u32 Z1582 32),Z5858,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z6900,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,Z7821,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5272,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1815 u67 67),Z6114,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2628,Z7097,Z2628,Z2628⟩,Z3699⟩,⟨⟨Z1095,Z5448,Z1095,Z1095⟩,⟨(R u48 Z2032 48),Z6310,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R (R (R Z7260 u10 10) u74 74) u118 118),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 Z1193 119),Z5547,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6378,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3047,Z7306,Z3047,Z3047⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5002,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5741,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6746,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7526 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z647,Z5185,Z647,Z647⟩,⟨(R u96 Z1646 96),Z5966,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z6941 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3512⟩,⟨⟨(R Z930 u81 81),Z5338,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1864,(R (R Z6180 u10 10) u74 74),Z1864,Z1864⟩,⟨(R u49 Z2686 49),(R Z7166 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3773⟩⟩,⟨⟨⟨Z187,Z4839,Z187,Z187⟩,⟨(R u96 Z1242 96),Z5621,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2138,(R Z6432 u118 118),Z2138,Z2138⟩,⟨Z3107,Z7363,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z447 65),Z5064,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1508,Z5776,Z1508,Z1508⟩,⟨(R u37 Z2313 37),Z6784,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3335,Z7591,Z3335,Z3335⟩⟩,⟨⟨Z705,Z5224,Z705,Z705⟩,⟨Z1712,Z6026,Z1712,Z1712⟩,⟨(R u112 Z2481 112),(R (R Z7039 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩,⟨⟨Z989,Z5370,Z989,Z989⟩,⟨(R u37 (R Z1894 u33 33) 37),(R (R Z6228 u10 10) u74 74),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u119 Z2822 119),(R (R Z7195 u10 10) u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3852⟩⟩,⟨⟨⟨Z263,Z4893,Z263,Z263⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5675,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2201,Z6578,Z2201,Z2201⟩,⟨(R Z3152 u117 117),Z7414,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z559 u67 67),Z5101,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z5812,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z6847,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,Z7748,Z3427,Z3427⟩⟩,⟨⟨Z748,Z5256,Z748,Z748⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7066,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩,⟨⟨Z1031,Z5409,Z1031,Z1031⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6276 u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u119 Z2872 119),(R (R Z7221 u10 10) u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3879⟩⟩,⟨⟨⟨Z302,Z4936,Z302,Z302⟩,⟨Z1411,Z5702,Z1411,Z1411⟩,⟨Z2232,Z6668,Z2232,Z2232⟩,⟨(R Z3232 u55 55),Z7472,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z616,Z5138,Z616,Z616⟩,⟨(R u96 Z1603 96),Z5864,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R (R Z6904 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,Z7832,Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5280,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,Z6130,Z1822,Z1822⟩,⟨Z2648,(R Z7102 u118 118),Z2648,Z2648⟩,Z3706⟩,⟨⟨(R u85 Z1124 85),Z5470,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2044 48),Z6322,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R (R (R Z7273 u10 10) u74 74) u118 118),Z2999,Z2999⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨Z158,Z4774,Z158,Z158⟩,⟨(R u32 Z1209 32),Z5574,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2113,Z6396,Z2113,Z2113⟩,⟨(R u58 Z3054 58),(R Z7315 u118 118),(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨Z377,Z5023,Z377,Z377⟩,⟨Z1466,Z5745,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R (R Z6750 u10 10) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,(R Z7534 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z657,Z5194,Z657,Z657⟩,⟨(R u96 Z1650 96),Z5972,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),Z6952,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3540⟩,⟨⟨Z936,Z5348,Z936,Z936⟩,⟨Z1870,(R (R Z6196 u10 10) u74 74),Z1870,Z1870⟩,⟨Z2742,(R (R Z7175 u10 10) u74 74),Z2742,Z2742⟩,Z3810⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4848,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1250,Z5634,Z1250,Z1250⟩,⟨Z2164,Z6448,Z2164,Z2164⟩,⟨Z3114,Z7382,Z3114,Z3114⟩⟩,⟨⟨Z518,Z5068,Z518,Z518⟩,⟨(R u32 Z1522 32),Z5784,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,Z6791,Z2328,Z2328⟩,⟨Z3352,Z7598,Z3352,Z3352⟩⟩,⟨⟨Z721,Z5236,Z721,Z721⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6036 u10 10) u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R (R Z7046 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨Z996,Z5376,Z996,Z996⟩,⟨(R u37 Z1925 37),Z6236,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u119 Z2833 119),(R (R Z7201 u10 10) u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3857⟩⟩,⟨⟨⟨Z287,Z4911,Z287,Z287⟩,⟨(R u25 Z1362 25),Z5681,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2206,Z6594,Z2206,Z2206⟩,⟨(R Z3157 u117 117),Z7421,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z564 u67 67),Z5118,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1573 32),Z5832,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6883,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z7754 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z765,Z5260,Z765,Z765⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6094,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),Z7076,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3663⟩,⟨⟨Z1040,Z5414,Z1040,Z1040⟩,⟨(R u37 Z1990 37),Z6292,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u113 Z2930 113),(R (R Z7248 u10 10) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3885⟩⟩,⟨⟨⟨Z314,Z4948,Z314,Z314⟩,⟨(R u32 Z1425 32),Z5706,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,(R Z6686 u118 118),Z2237,Z2237⟩,⟨(R u119 Z3248 119),(R Z7482 u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z621,Z5144,Z621,Z621⟩,⟨(R u96 Z1608 96),Z5869,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R (R Z6911 u10 10) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3467⟩,⟨⟨Z883,Z5298,Z883,Z883⟩,⟨Z1837,Z6146,Z1837,Z1837⟩,⟨Z2666,(R Z7132 u118 118),Z2666,Z2666⟩,Z3756⟩,⟨⟨(R Z1147 u118 118),Z5479,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2058 112),(R Z6330 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,(R (R Z7281 u10 10) u74 74),Z3018,Z3018⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4786,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),Z5589,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2122,Z6412,Z2122,Z2122⟩,⟨Z3077,Z7325,Z3077,Z3077⟩⟩,⟨⟨Z383,Z5056,Z383,Z383⟩,⟨Z1482,Z5750,Z1482,Z1482⟩,⟨(R u112 Z2285 112),(R (R Z6757 u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3323,(R Z7547 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R Z666 u69 69),Z5198,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1654 96),Z5990,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),Z6964,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3557⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5357,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u37 Z1880 37),(R (R Z6208 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2749,(R (R Z7182 u10 10) u74 74),Z2749,Z2749⟩,Z3828⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4863,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5657,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6546,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3121,Z7401,Z3121,Z3121⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5072,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5788,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,(R Z6801 u118 118),Z2340,Z2340⟩,⟨Z3388,(R Z7613 u118 118),Z3388,Z3388⟩⟩,⟨⟨Z736,Z5244,Z736,Z736⟩,⟨Z1753,Z6046,Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z7053,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩,⟨⟨Z1015,Z5386,Z1015,Z1015⟩,⟨(R u37 Z1931 37),Z6254,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7208 u10 10) u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3863⟩⟩,⟨⟨⟨Z293,Z4921,Z293,Z293⟩,⟨(R u25 Z1376 25),Z5691,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2214,Z6632,Z2214,Z2214⟩,⟨Z3167,(R Z7448 u118 118),Z3167,Z3167⟩⟩,⟨⟨Z590,Z5125,Z590,Z590⟩,⟨(R u32 Z1578 32),Z5852,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6888,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3443,Z7768,Z3443,Z3443⟩⟩,⟨⟨Z773,Z5264,Z773,Z773⟩,⟨Z1797,(R (R Z6104 u10 10) u74 74),Z1797,Z1797⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7086,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3670⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5434,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u119 Z2020 119),Z6296,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u58 Z2958 58),(R (R Z7255 u10 10) u74 74),(R u58 Z2958 58),(R u58 Z2958 58)⟩,Z4164⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4979,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),Z5714,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2241,(R (R Z6714 u10 10) u74 74),Z2241,Z2241⟩,⟨Z3260,Z7494,Z3260,Z3260⟩⟩,⟨⟨Z628,Z5152,Z628,Z628⟩,⟨(R u32 Z1629 32),Z5883,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),Z6917,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3495⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5304,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z6162,Z1847,Z1847⟩,⟨Z2673,Z7143,Z2673,Z2673⟩,Z3761⟩,⟨⟨(R Z1173 u55 55),Z5501,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2067 112),Z6348,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,(R (R Z7292 u10 10) u74 74),Z3026,Z3026⟩,Z4735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26826 ok26826)

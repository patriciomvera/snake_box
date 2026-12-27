import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s11117 : Store4 := (node (node (node (node (node (lf 57349) (lf 1684415537855774774) (lf 9224470997635414523926) (lf 57349)) (node (lf 10478020867438799962124) (lf 3375425) (lf 945846087204618276) (lf 10478020867438799962124)) (node (lf 12416622757) (lf 102265520816186) (lf 115455969345586) (lf 12416622757)) (node (lf 16242098387) (lf 90162369609740) (lf 16242098387) (lf 16242098387))) (node (node (lf 4764852231) (lf 139654823035114) (lf 130849265991706) (lf 4764852231)) (node (lf 3557138469) (lf 3342675) (lf 1107975676206071844) (lf 3557138469)) (node (lf 16711622837) (lf 837756400431480862) (lf 1126015363751493702) (lf 16711622837)) (node (lf 67626072694811) (lf 130849265991692) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 96217938927759) (lf 3227907) (lf 135247849635866) (lf 96217938927759)) (node (lf 101166882300068) (lf 3309947) (lf 7248166950) (lf 101166882300068)) (node (lf 12685107381) (lf 4966268936) (lf 1071972167417954386) (lf 12685107381)) (node (lf 2039977) (lf 738668409180684302) (lf 2039977) (lf 2039977))) (node (node (lf 1237015) (lf 3211559) (lf 1108016358136594458) (lf 1237015)) (node (lf 4228243495) (lf 117658683621404) (lf 134148204101670) (lf 4228243495)) (node (lf 1468220762757849094) (lf 4698030088) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577880275) (lf 1107963581578444814) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 155655) (lf 9372063017957968363702) (lf 90164919828506) (lf 155655)) (node (lf 105014031999119) (lf 3260743) (lf 1125990074983792676) (lf 105014031999119)) (node (lf 1499191) (lf 102265521143866) (lf 134148204101682) (lf 1499191)) (node (lf 1531287650886656082) (lf 137447140966412) (lf 1531287650886656082) (lf 1531287650886656082))) (node (node (lf 1138699) (lf 14020102025499227619388) (lf 4698030106) (lf 1138699)) (node (lf 98967322140834) (lf 3514795) (lf 9002956954059747770404) (lf 98967322140834)) (node (lf 3959840795) (lf 837769592289312822) (lf 1126034055449444422) (lf 3959840795)) (node (lf 1990887) (lf 7248166924) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3318163) (lf 134148203823130) (lf 1204243)) (node (lf 163831125213194) (lf 3359103) (lf 115454224416806) (lf 163831125213194)) (node (lf 12819292335) (lf 90164651393032) (lf 9003083080138081812562) (lf 12819292335)) (node (lf 1957999) (lf 9076536752677232869390) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 3326247) (lf 1126035154961088538) (lf 12416393367)) (node (lf 131404458745999) (lf 139648916504604) (lf 1108019656671526950) (lf 131404458745999)) (node (lf 1695823) (lf 115454224416776) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 1098960780235325462) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335443) (lf 136905708437688) (lf 1098968476816801818) (lf 1335443)) (node (lf 270365) (lf 3244363) (lf 1071946878650204196) (lf 270365)) (node (lf 65425170161703) (lf 10939760730) (lf 1108019656671526962) (lf 65425170161703)) (node (lf 47834326425623) (lf 90164919828492) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 122891) (lf 140204578889967) (lf 130849266090010) (lf 122891)) (node (lf 1324087980348211239) (lf 3309935) (lf 1107975676206350372) (lf 1324087980348211239)) (node (lf 12752224443) (lf 90164651393057) (lf 1108000964973576266) (lf 12752224443)) (node (lf 133056612319394) (lf 7248363532) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 5570256915) (lf 3514795) (lf 1098993765584617498) (lf 5570256915)) (node (lf 3020201997) (lf 837759150552727568) (lf 115454224449574) (lf 3020201997)) (node (lf 1564861) (lf 1071946878649925640) (lf 1564861) (lf 1564861)) (node (lf 9372026984762366017742) (lf 1098956382188912654) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 50029725442059) (lf 3309867) (lf 945846087204519972) (lf 50029725442059)) (node (lf 11879653521) (lf 837761900606865448) (lf 130849266253874) (lf 11879653521)) (node (lf 43435743043599) (lf 7248363528) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355885498548) (lf 82470620250134) (lf 136355885498548) (lf 136355885498548)))) (node (node (node (lf 2483134469) (lf 68727731871803) (lf 4697931802) (lf 2483134469)) (node (lf 24741763391493) (lf 3195219) (lf 945846087204814884) (lf 24741763391493)) (node (lf 8120639541) (lf 1144001175226662940) (lf 134148203823174) (lf 8120639541)) (node (lf 52232909905995) (lf 1098968476816801804) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 614411) (lf 1056893) (lf 115454224416794) (lf 614411)) (node (lf 1384489) (lf 3408249) (lf 9224471005331995918372) (lf 1384489)) (node (lf 4094124061) (lf 3355541512) (lf 137447141638218) (lf 4094124061)) (node (lf 1958119) (lf 137447141638156) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 3375389) (lf 134148204101658) (lf 14161207443)) (node (lf 11812577444) (lf 92369915805724) (lf 115455969345574) (lf 11812577444)) (node (lf 104466222612656) (lf 4966367240) (lf 104466222612656) (lf 104466222612656)) (node (lf 16577896691) (lf 78072573935630) (lf 16577896691) (lf 16577896691))) (node (node (lf 50031738740763) (lf 3277107) (lf 1107975676205776932) (lf 50031738740763)) (node (lf 1378133375302656018) (lf 1116987276527599660) (lf 7248363570) (lf 1378133375302656018)) (node (lf 50033618231379) (lf 1098993765584617480) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 1098960780235718678) (lf 69827109511223) (lf 69827109511223))))) (node (node (node (node (lf 90117) (lf 140204444672215) (lf 90162503909402) (lf 90117)) (node (lf 1279055281669775372) (lf 3506497) (lf 90167201644580) (lf 1279055281669775372)) (node (lf 12685058213) (lf 963872585778118714) (lf 1071972167417741362) (lf 12685058213)) (node (lf 14363025554) (lf 3355656204) (lf 14363025554) (lf 14363025554))) (node (node (lf 2617434119) (lf 138004951548090) (lf 134148203528218) (lf 2617434119)) (node (lf 3020201989) (lf 3391829) (lf 1125990074983989284) (lf 3020201989)) (node (lf 16711622809) (lf 9371783745845017919518) (lf 134148204101702) (lf 16711622809)) (node (lf 67626072629275) (lf 134148203528204) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 113810124972175) (lf 3260675) (lf 137447141326874) (lf 113810124972175)) (node (lf 3959808045) (lf 3342715) (lf 130849266090022) (lf 3959808045)) (node (lf 1564735) (lf 7247970312) (lf 1098993765584830546) (lf 1564735)) (node (lf 136355549855912) (lf 7748371179367729233934) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 100615985504407) (lf 3227943) (lf 1126030756914511898) (lf 100615985504407)) (node (lf 3154436111) (lf 10939482140) (lf 135247849947174) (lf 3154436111)) (node (lf 181424653688842) (lf 115454224252936) (lf 181424653688842) (lf 181424653688842)) (node (lf 16846315731) (lf 82465922433046) (lf 16846315731) (lf 16846315731)))) (node (node (node (lf 155659) (lf 13872528070710259286072) (lf 945846087204503578) (lf 155659)) (node (lf 12751986838) (lf 3293511) (lf 90164920107044) (lf 12751986838)) (node (lf 30239992635415) (lf 1144016570873266234) (lf 135247849947186) (lf 30239992635415)) (node (lf 1761367) (lf 90162503909388) (lf 1761367) (lf 1761367))) (node (node (lf 106507) (lf 2089087) (lf 4966465562) (lf 106507)) (node (lf 98967590576290) (lf 3211631) (lf 9076743930354720194596) (lf 98967590576290)) (node (lf 8254873651) (lf 1116994970223067194) (lf 115455969345610) (lf 8254873651)) (node (lf 1892515) (lf 134148203626508) (lf 1892515) (lf 1892515))) (node (node (lf 3422740499) (lf 3326211) (lf 135247849668634) (lf 3422740499)) (node (lf 163831125229578) (lf 3383707) (lf 7248330790) (lf 163831125229578)) (node (lf 17114325175) (lf 90164919828488) (lf 9224471030620763357266) (lf 17114325175)) (node (lf 1648386740367253550) (lf 9224110705267177717774) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 32437673631771) (lf 3195179) (lf 90163309232164) (lf 32437673631771)) (node (lf 104465417232526) (lf 837759151492251678) (lf 1126034055449444390) (lf 104465417232526)) (node (lf 44535523139655) (lf 7248330760) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566517) (lf 738672804811276310) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 10872832138) (lf 2056315) (lf 1107975676205760538) (lf 10872832138)) (node (lf 1351843) (lf 3260747) (lf 1098968476817080356) (lf 1351843)) (node (lf 135252682408119) (lf 139648916504666) (lf 1126034055449444402) (lf 135252682408119)) (node (lf 135254360342678) (lf 945846087204503564) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 5033287691) (lf 140204511772862) (lf 134148203626522) (lf 5033287691)) (node (lf 1324083581899038726) (lf 3211639) (lf 1125990074984267812) (lf 1324083581899038726)) (node (lf 16778756283) (lf 90168611094564) (lf 130849266565194) (lf 16778756283)) (node (lf 958573) (lf 134148203823116) (lf 958573) (lf 958573))) (node (node (lf 5570453523) (lf 3211535) (lf 1108000964973576218) (lf 5570453523)) (node (lf 7315234853) (lf 89619862077456) (lf 7248363558) (lf 7315234853)) (node (lf 1564849) (lf 1098968476816801800) (lf 1564849) (lf 1564849)) (node (lf 8855513644349823500462) (lf 78070023602190) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50031738724379) (lf 3326251) (lf 90167201546276) (lf 50031738724379)) (node (lf 16174686353) (lf 837764099630121004) (lf 134148203790386) (lf 16174686353)) (node (lf 61028197556239) (lf 134148203823112) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443654324) (lf 1098960780235522070) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 2617319431) (lf 69827243499579) (lf 4966367258) (lf 2617319431)) (node (lf 3020234789) (lf 3227987) (lf 90167201841188) (lf 3020234789)) (node (lf 8120639529) (lf 102262903357468) (lf 115455969345606) (lf 8120639529)) (node (lf 67626341195859) (lf 1107975676205760524) (lf 67626341195859) (lf 67626341195859))) (node (node (lf 1163403) (lf 1056889) (lf 7248330778) (lf 1163403)) (node (lf 22542605918217) (lf 3424633) (lf 9224480012531250675748) (lf 22542605918217)) (node (lf 4094009373) (lf 115454223941640) (lf 1099009158747635786) (lf 4094009373)) (node (lf 2023655) (lf 945833992576516110) (lf 2023655) (lf 2023655))) (node (node (lf 1245330) (lf 3440925) (lf 135247849947162) (lf 1245330)) (node (lf 12617908397) (lf 94568939094044) (lf 1071972167417741350) (lf 12617908397)) (node (lf 179226167328839) (lf 7248068616) (lf 179226167328839) (lf 179226167328839)) (node (lf 16846332147) (lf 945833994321805326) (lf 16846332147) (lf 16846332147))) (node (node (lf 50031738707987) (lf 3309875) (lf 1125990074983694372) (lf 50031738707987)) (node (lf 1378133375436873746) (lf 94568939749420) (lf 130849266286642) (lf 1378133375436873746)) (node (lf 1522263958689046546) (lf 1126015363751493640) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 69826975031351) (lf 945838392368316438) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 155653) (lf 140204310192311) (lf 90163309215770) (lf 155653)) (node (lf 1302559) (lf 3211591) (lf 1071946878650040356) (lf 1302559)) (node (lf 16443154597) (lf 102265520865338) (lf 1098993765584617522) (lf 16443154597)) (node (lf 133055269986450) (lf 7247970316) (lf 133055269986450) (lf 133055269986450))) (node (node (lf 4764917767) (lf 1144052310303654074) (lf 135247849373722) (lf 4764917767)) (node (lf 3557072901) (lf 3318163) (lf 945846088949710884) (lf 3557072901)) (node (lf 1531963) (lf 1144001175227154462) (lf 135247849947206) (lf 1531963)) (node (lf 8523604047) (lf 135247849373708) (lf 8523604047) (lf 8523604047))) (node (node (lf 927837191354318991) (lf 3285391) (lf 115454224449562) (lf 927837191354318991)) (node (lf 163831125229612) (lf 3416479) (lf 134148203626534) (lf 163831125229612)) (node (lf 8523341883) (lf 137447140966408) (lf 1108000964973789266) (lf 8523341883)) (node (lf 16846282987) (lf 738668411462385678) (lf 16846282987) (lf 16846282987))) (node (node (lf 118208171548823) (lf 3260711) (lf 1108019656671526938) (lf 118208171548823)) (node (lf 7449468967) (lf 136350381572124) (lf 137447141638182) (lf 7449468967)) (node (lf 181425458995210) (lf 7248166920) (lf 181425458995210) (lf 181425458995210)) (node (lf 2007157) (lf 82466727739414) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1161938600137375748) (lf 13872528070710125068344) (lf 90167201529882) (lf 1161938600137375748)) (node (lf 12751986830) (lf 3342663) (lf 945846087204782116) (lf 12751986830)) (node (lf 65424633258023) (lf 10939760724) (lf 137447141638194) (lf 65424633258023)) (node (lf 65426915254343) (lf 90163309215756) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 5033271307) (lf 69827243729007) (lf 115454224252954) (lf 5033271307)) (node (lf 30239724216359) (lf 3244399) (lf 9224317882944665042980) (lf 30239724216359)) (node (lf 67623924949019) (lf 102262903619642) (lf 1071972167417741386) (lf 67623924949019)) (node (lf 1925283) (lf 137447141163020) (lf 1925283) (lf 1925283))) (node (node (lf 5570224147) (lf 3350935) (lf 115455969345562) (lf 5570224147)) (node (lf 1417261) (lf 3441023) (lf 130849266253862) (lf 1417261)) (node (lf 17114325151) (lf 945846087204503560) (lf 1108019656671527020) (lf 17114325151)) (node (lf 1648379043718479918) (lf 78070291939342) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 50029859676187) (lf 3244331) (lf 90164651409444) (lf 50029859676187)) (node (lf 11879702701) (lf 89620801601566) (lf 115454224416818) (lf 11879702701)) (node (lf 52232104534087) (lf 137447141326856) (lf 52232104534087) (lf 52232104534087)) (node (lf 7852433461) (lf 738672806958759958) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 69827377979483) (lf 1125990074983677978) (lf 872488965)) (node (lf 1351717) (lf 3293515) (lf 1107975676206039076) (lf 1351717)) (node (lf 8120639543) (lf 136350381604984) (lf 115454224449606) (lf 8120639543)) (node (lf 16510541974) (lf 90167201529868) (lf 16510541974) (lf 16510541974))) (node (node (lf 221195) (lf 140204511707326) (lf 137447141163034) (lf 221195)) (node (lf 1324087979945549830) (lf 3252619) (lf 9076870031144286797860) (lf 1324087979945549830)) (node (lf 16778772667) (lf 945846087204503585) (lf 134148204101706) (lf 16778772667)) (node (lf 892965) (lf 115455969345548) (lf 892965) (lf 892965))) (node (node (lf 1237139) (lf 3244303) (lf 1126015363751493658) (lf 1237139)) (node (lf 7315365933) (lf 89619862355984) (lf 134148203823142) (lf 7315365933)) (node (lf 1548465) (lf 1107975676205760520) (lf 1548465) (lf 1548465)) (node (lf 9372022478413690945710) (lf 78072573902862) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673615379) (lf 3195187) (lf 1071946878649942052) (lf 32437673615379)) (node (lf 32439284441139) (lf 94568939421740) (lf 137447141326898) (lf 32439284441139)) (node (lf 61028197523471) (lf 115455969345544) (lf 61028197523471) (lf 61028197523471)) (node (lf 16645005492) (lf 1098960780235685910) (lf 16645005492) (lf 16645005492)))) (node (node (node (lf 4764803079) (lf 1702428837122097210) (lf 115454224154650) (lf 4764803079)) (node (lf 3557105701) (lf 3277139) (lf 1071946878650236964) (lf 3557105701)) (node (lf 12416639157) (lf 1144016568389681180) (lf 1071972167417741382) (lf 12416639157)) (node (lf 67626072694859) (lf 1125990074983677964) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 24740957921293) (lf 3195139) (lf 130849266253850) (lf 24740957921293)) (node (lf 11879653541) (lf 3219847) (lf 4698030118) (lf 11879653541)) (node (lf 8389107757) (lf 78068681129992) (lf 1108019656671526986) (lf 8389107757)) (node (lf 16577847527) (lf 738668406764765198) (lf 16577847527) (lf 16577847527))) (node (node (lf 12080840850) (lf 3490077) (lf 137447141638170) (lf 12080840850)) (node (lf 12617883812) (lf 102265520603164) (lf 1098993765584617510) (lf 12617883812)) (node (lf 179225630400518) (lf 130849265991688) (lf 179225630400518) (lf 179225630400518)) (node (lf 16443662547) (lf 1071934784022609934) (lf 16443662547) (lf 16443662547))) (node (node (lf 85232590957989897410068490) (lf 3326259) (lf 90164651507748) (lf 85232590957989897410068490)) (node (lf 1482805) (lf 837769597188259894) (lf 134148203823154) (lf 1482805)) (node (lf 1522266157712302098) (lf 134148204101640) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1684415537923153974) (lf 9002956946363166375958) (lf 1684415537923153974) (lf 1684415537923153974))))) (node (node (node (node (lf 90119) (lf 9372063017957968363734) (lf 90164651393050) (lf 90119)) (node (lf 86441664369572614550798358) (lf 3227975) (lf 1107975676205875236) (lf 86441664369572614550798358)) (node (lf 1098981675520925860) (lf 1116994973108994106) (lf 130849266565170) (lf 1098981675520925860)) (node (lf 16242073746) (lf 134148203429900) (lf 16242073746) (lf 16242073746))) (node (node (lf 4765048839) (lf 68727732084845) (lf 137447141064730) (lf 4765048839)) (node (lf 94569275629730) (lf 3490145) (lf 8781596025174830497828) (lf 94569275629730)) (node (lf 4228341811) (lf 837764094731173932) (lf 1099009158747635782) (lf 4228341811)) (node (lf 12987084340326780502048) (lf 115454224252940) (lf 12987084340326780502048) (lf 12987084340326780502048))) (node (node (lf 1441937) (lf 3293443) (lf 7248363546) (lf 1441937)) (node (lf 163830319906826) (lf 3506557) (lf 135247849472038) (lf 163830319906826)) (node (lf 17114325179) (lf 90162503909384) (lf 1126015363751706706) (lf 17114325179)) (node (lf 7584194605) (lf 9002749776382260445198) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870386419851410) (lf 3309863) (lf 1126034055449444378) (lf 963870386419851410)) (node (lf 7449468943) (lf 10939760668) (lf 1099009158747635750) (lf 7449468943)) (node (lf 1486237360290619402) (lf 134148203626504) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68727597867093) (lf 82470620053526) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1335435) (lf 16712130805) (lf 1071946878649925658) (lf 1335435)) (node (lf 270367) (lf 3195211) (lf 90167201808420) (lf 270367)) (node (lf 65424633258007) (lf 117658683932758) (lf 1099009158747635762) (lf 65424633258007)) (node (lf 65426781003847) (lf 90164651393036) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 1812062219) (lf 115457138711704186097745982) (lf 7248166938) (lf 1812062219)) (node (lf 30239321546759) (lf 3285391) (lf 1098968476817391652) (lf 30239321546759)) (node (lf 8254873627) (lf 1144016568389943354) (lf 1098993765584617546) (lf 8254873627)) (node (lf 1990819) (lf 7248330764) (lf 1990819) (lf 1990819))) (node (node (lf 3422773267) (lf 3449251) (lf 1071972167417741338) (lf 3422773267)) (node (lf 7315267629) (lf 3506559) (lf 134148203790374) (lf 7315267629)) (node (lf 96718788214909369626001440) (lf 90167201529864) (lf 1126034055449444460) (lf 96718788214909369626001440)) (node (lf 1648386740299874350) (lf 78072573640718) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 50029725442067) (lf 3260715) (lf 90164919844900) (lf 50029725442067)) (node (lf 16174686383) (lf 89620801880094) (lf 7248330802) (lf 16174686383)) (node (lf 61028197556295) (lf 115454224449544) (lf 61028197556295) (lf 61028197556295)) (node (lf 16645005554) (lf 738672809508896790) (lf 16645005554) (lf 16645005554)))) (node (node (node (lf 2483101701) (lf 69827377979451) (lf 3355754522) (lf 2483101701)) (node (lf 29140078370853) (lf 3342667) (lf 1125990074983956516) (lf 29140078370853)) (node (lf 3825639465) (lf 139648916504700) (lf 7248363590) (lf 3825639465)) (node (lf 8120901717) (lf 1071946878649925644) (lf 8120901717) (lf 8120901717))) (node (node (lf 5033385995) (lf 1056895) (lf 4966629402) (lf 5033385995)) (node (lf 1324087980348203014) (lf 3277175) (lf 9076897052742051069988) (lf 1324087980348203014)) (node (lf 1548349) (lf 945846090358997028) (lf 135247849947210) (lf 1548349)) (node (lf 958501) (lf 1098993765584617484) (lf 958501) (lf 958501))) (node (node (lf 1728659) (lf 3277083) (lf 130849266565146) (lf 1728659)) (node (lf 7315234829) (lf 89620801110044) (lf 137447141359654) (lf 7315234829)) (node (lf 1515697) (lf 3355754504) (lf 1515697) (lf 1515697)) (node (lf 16175194289) (lf 945833992576909326) (lf 16175194289) (lf 16175194289))) (node (node (lf 50029859659795) (lf 3227955) (lf 1098968476816818212) (lf 50029859659795)) (node (lf 1378131176279400466) (lf 94568939470892) (lf 115454224449586) (lf 1378131176279400466)) (node (lf 1728595) (lf 1071972167417741320) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 82470620446742) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 1702429936633724986) (lf 7248068634) (lf 2617368583)) (node (lf 2751766533) (lf 3293523) (lf 1098968476817113124) (lf 2751766533)) (node (lf 12416622745) (lf 139646433181724) (lf 1098993765584617542) (lf 12416622745)) (node (lf 50033349713947) (lf 7248068620) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 81605370723245044522893318) (lf 3219847) (lf 134148203790362) (lf 81605370723245044522893318)) (node (lf 12416524453) (lf 3244411) (lf 115454224252966) (lf 12416524453)) (node (lf 8389107741) (lf 2550349832) (lf 1126034055449444426) (lf 8389107741)) (node (lf 2040049) (lf 738668408912248846) (lf 2040049) (lf 2040049))) (node (node (lf 1474706) (lf 3359007) (lf 1099009158747635738) (lf 1474706)) (node (lf 1433647) (lf 10939432988) (lf 1126015363751493670) (lf 1433647)) (node (lf 179226167271430) (lf 135247849373704) (lf 179226167271430) (lf 179226167271430)) (node (lf 16846348531) (lf 1098956382189486094) (lf 16846348531) (lf 16846348531))) (node (node (lf 1279055281669775386) (lf 3350935) (lf 90164919943204) (lf 1279055281669775386)) (node (lf 64324987412517) (lf 100066497888310) (lf 135247849668658) (lf 64324987412517)) (node (lf 1522266157846519826) (lf 135247849947144) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1684412239320891446) (lf 9003083047152732979222) (lf 1684412239320891446) (lf 1684412239320891446))))))
set_option maxRecDepth 524288 in
private def p11117 : Prog := (q (q (ReplayFast.packedGroup 6 0x56e0618057019e06d406180e503c600e4236816f02c60614147818b02b5043e094810f0529030e0da80cf018612340b7816101ca11c20b6c56102c505ae2ad815c829f15d412140d584f203e2067c1b5039a033c0f181b109220354144840f090a15d410540d581aa060208dc1e3030d03560c58552819f07340da80c30072084c253848d038a06e4240810d053203541438289051a09b415a85910aa2037c0b18169019e0a9206ac0c3036a073424080d504fa09ba06ac0c3036a12340e68027094e06e40e2815d0902043410980cf02f609d411540cf82da05ac0868027066a0cdc01c818d081604a410580c9019609d40d380cf01aa038413082b9059e053c05a822f023607f214cc481052609f62ba822b8816082e02781290b0d05ee01382610aa2037c0bd41cd836a11d40618471036307140f181b9036200440c341cb836612a20e4c1b3078d071e0e280ec8387067c15141998422070a0b0c0390395030e061803902c206d40cc81c9053e071c138856703f6058a0e3c29f01ca00e406381c7039a07ee0b78406839300e40c781c904e2159c2b18164839303940c78039018e071c2b1856d051e072400d83488397058c0e68297038e093406341c984c20aac05b81fb039506660da8491031e0a7c2074161818600e40da847508da05bc0c78163051e056e2ad832e824f05bc0ad4119821a0a52061c32b02c2035c2b481b50392084c08c81b3018603ec14f840481f700e4029810d052a049c08b40c3838a06e406f80c3071a009c029810d01f605ec13a411981aa033c0e48039042611f4029810d0232157c14a4119821a0cc4199803901c2158c08c4161865615a40da81b3038a06e40cc826b04e2156c13082b90b0a0894105802702c205a411580df04fa1542115c1d50456080413ec10d0809082e137857504d60ae423e849300a6043413e41998072032406380e10af606640ffc2250532156c2a94199880a0724109811682f7156c15c82af02c1045e08680530aa6095c14485750b060ad407b817b02fe08040ff8117033208bc0cb820b049e0b322c4c0e3003e02da2bdc55f08f915a60c781b508fa014c2af858704f6159c2b68563833e101a2afc129080d154e013815e865f057c00e834686570cac0da846d068e00740af82890b060894201432b831e06d4236432584da031a191c0e3018d0b062b3819f0ad90af605c80a68567092413d80f6855f05a4152c20104560752151c1670582089214fc19f044a0b042b6429d83b6088a11cc053007208e2141c129050303e4064827f81fa0334055427d83b603ec092820c84970a8c047423b819a166211cc19f0252059c07d8237847a0a5a112c19f0aa50836100822b0449062611c8188841708ec10640918476082a040c091010108be11b822e845308e4114400d84fe003211ec27f04f9053e141814e801b092c006408f847a0032043c08f010d029e04980a68157024c05541a581f609e4064411980a605fc14c829d053e0af415782a505660a4c13d820103fe059c07b81a5045e0464140429581f6032c13cc5a104f1001e0c7819d052a001c0048167063f0b040bf4295831e067414a800b0b110a560c7819d0ac509a6029857a84af009c134417b80a605ea10fc21f04ae0a52121c24300190c7605c80b2855b04240c582ac856f06842a942b5855e0ada158c57102cd091e006824704cd0ab601382b0839f08b415a82ad039d0b0e01c855e84e709cc10f827f05850a160068285057a08f2151c2bd05450aae15e82aa8563163c05b425581ae15a40644241807e00341208254839b07340b18567056104e62ac80c480ff024409c807300fd020e048813b007a020a0eec1dd0553015c0c3426984d202d212ec2a904b90c660ec81b085970b2c18f831d00f20c62165c2cb064601b419742cb80e601ac19242c9825e0322162c09101050aee0dc81c284bf0b2c12f42b9857a0aca128c2650aea03da054c093015106260f38197041a062412882b8806700cc0b142a782fe003414e82af048507460de81d083f307e4195426984d216340af40ed83b606c206dc0ed01b50a8e142815e85030a040a7424f849e0aea128c2c50545069e12882a7034d0a0614082cb05911696256819f0945168e27c81b309f912e625c81b309651686157826e8b3f127c0d9849a85830a4414d4257854a0b02122c1bd036108fe142823f051e058a03ec005000601f412b82450526059a2cec29b057f0ad415f45698ad215b22cdc56f04d5166608280aa85170a94145459782ce15a406545958062038c065424d849a09ca2c9c27104930034123c249048d157e0b385690abd15862b0815c8b230934134458f84d205842c6c24d0519094e15e82528b1305fc2c481608b1706e40d84589850a0af414c4291856a0a422c3c10d01f515ee086818f0af515e607c857902f91616152829e8b070abc14e4581804e02d22bfc0e5018d15f602a80128af705fc07d8579853e0a9413d457780ae017a07fc0ff01f115d615782788ae705942b8c00d0522090615a82408adf0984059456d807205922b5c56702cd15a61388567854a0a522b2c03702cd158e0b381610ac3156c147455f806a032a2aec2710195156e15e828484db0ad4136455984d6098615e82608aaf05bc0b04555806a0394065455380a205fa2a8c027016d) (q (ReplayFast.packedGroup 6 0x440c38151063e01cc03f825b049e0be417d8315061a065c197821b062e08cc0fb828502f20c3c0a582ff022a0242197c09308ba034c20a42f98126086422e841501a60bd40f382f8860f0c2418381e706010626008809300b6047c083814102a20c7c0c4432b80e6119c0958432831300440d681af0446061c02d809303420cac0c482db05ce0b7410c80d30a9d0626008800f00da01cc161808b00ca018c0c4432b889211440ce846683130c24183830106060bf40bc811503110c960698458864703440698384863f024c06c428588aa04ac216422b8b1e08aa102c19d04090576010828502b90c7627281b309d50c66124855c848f009c123822a828b05142ca42cf82de05b20a7c14f01f105162ac8588818f051406340f181e2011a166c12f02561012164c2c90a42068c21c42c9833e067422142c385d6004a06ac12901aa08ea15fc0510491095607280b2814304a4138827b0476028407c420b841600d40a740ab8156029c07e80b904a908be0c7822e8343068420a840b033a10220d0c5a50346068424c42a5854a137c20e81a309a10a9615281a1033a106a152c2a5084d0a562068227082103fe02780fe84df00d4137428381c60a5212bc28304ad09b6107818c82d704342c440f585120a342ba859101c203d42c34139804e05aa062c02701ca031207ac0fd01ea02a405c8580818b04e407e80f904ea09dc130826d018a02ca09cc0a9015602e4066813901650af60ec820f03dd07ce2ba81f301f10ae601a82c8828f067c2b24131828e04c2157c037005e0f5a155c03902cd0a960cf84d68547039419242458062091202ac05507d50a6e13882a283e3076410781f085070a6c14182a081f7039406380fb0165081e1078206854709ec061429983460592141c26d047a030a0f9c0fd03e509f618e80a6848b007c12242798b261652139c0d3018d09be01c8446848b0924122414982521552075c14901d5070e069823a801b00dc0b8800d0385095e0c88224847700d411d40c981ae032212ac2510169091613881fc847f00840178248801b0084017800c847704a4064422f821a095a0afc18f02bd077e0cf80370ae503fe01a8129029e03fa061c035018502c601a80b0826b071409a413f838a04fa0c6c1df031908ae01380b2843b05341194213837a0c62102c31f02c9080612e807e81630394058412782de08fc09341fd80620c8a0e8c02700190736015825483870a5c0b3417d82fa167410e413f8462074206ec13f0451036606c815501b902360a6808c834f00740138358831b06f4118820681db07140dc80ec8297052c102823281e703cc023413583be0912099c13302a204d20aec02102b9031607d80c4830b0afc10e4181834604bc161417b82e20084019c561006505ce01c859682c7014c2bc415b84e6032a0a2c56b04e1046601c8162819f00ac06340b1809e0462012c025009202c40a280cf097e03940b0816f09d9033e01c80cf009e056c072811882b700e4264816f02c5051620e84390203039407bc16f02c102c60248025036602c408080b901ee03940b0816f08520d84160801b028903de012803901ed040601c80a7019a03dc0728161018e05bc13882c1085103de25e818f02de070c20b40b18072043c08080b9016203dc20c828702de0a440b141018072014c08780a9020204142114119825204620a2c267016502c607280b08203039411540e782e6039c0b040f788320cfc0c7801d0aad038602980f680b3164c0644025804a040407080490366078c088850e804b06cc08080e103c6012401c814503ba149c01283ff00b2061a012c025039a139a0a2c1b308be078c088c105015207040f8410181c2078c0248093038a162a07dc0cd0579038602480e101f6040426d8093007206cc2a48117017204441bb4117820a02a2080c0fb020206e402481c5012600e4076815b004e07f2080c1c501f6063402440fb81c203ec0804111803602cc131826d02f504060808049007206040c280b9016202cc131826504da0ad406584f1031e045c08881450401061602481010072060405380cd018e09ac13080b70222043408b84f08303009c0c0417b8476031a080c185099903ee070810102f606e4024818f038a024c10981ff01da06cc07d843282f706e402481c5012603b40d9817a8203038408081b900920714049803901da06cc2798053021a02c405c81a681ef043407b40b180a60434058826304ca09b42ba80c704fe03da115c10d034d04060808048834f02a405380fd019a03dc13c80c68203040420c40e181c2069c02484db0a3a140c0138039039a113a0d3c15b034e009c0dc81c50092024c01c80ed03fb06cc2828451039b0434105804f025209d40d28261019a0af405a41a7809207140c6c1b9012603b40d984dc82b706e40e28049012603b40d9851e81c3056c0c0818501c2045e0c782130366045c0ff8430830b063c14f84208303012421e810f09e1056e02481b302b6063c0dc81c50126084c076817b01c2045c14f8432822f063c08b417b898a043c211415b836606e40e28049012603b4279810f087d046e0c785528203043c25e40bf817e0404054410f80a600e4160827104f60a0a067c297049a0a4c2ba80c3809e0a0a024c0c3036a033c01c815b02c205bc08d804900b2101c1f6810f08f9) (ReplayFast.packedGroup 6 0x10b2079c1b908860b2421e8039045a110c0dc843d01ca03bc0ad40a980de03d40dd80a9084a012420f40a980de03d40dd81b901521184220816f004e01bc01c816c815301bc07a81bb0372058c0798177015201bc0da8113031e1132089c0e502de00e4013811282ef01bc024843a81e703cc209416382fe03d20b0c4150826102c2038007081d044e2ab8113050e026c151412d843e0aaa07ac0f5030d0046072801081eb04b407a82bd010104b60c4806f01ea05840bb81a1080a014c0b08415059a064c208812d01f2058c13b81e90309064e20281d9038d058609a8161036a10ec21784570072009c0cb81ae82c3103c20680e503f605820c4c0f5032605e40c441cf84c2026c12a41c780a60b342b681f3052506be13580530afe028c047400f801e071a0d6c00f0b15066e007821281db003c0764199801e15f2009c00f0025065e0b7813881eb03d40c3c187080503d607a8197082503d607a8199033601bc0d68073833a06d421d818f00e6046a0d6c443068a10d40d5c0bb045d066e0cc808103ba06220ccc0f5032610540378405033a0b341348406800f05bc0034193881a064c0d984108327077420540f581ea064c0cbc1b508b5064e07a806f0326020400781c7036a0d0c22b843b017605bc072818f022502060db8080832702640c4c1b5089903d620980f300dd027604e82b2816f009c072816f01ea02da0c3c1b5083d05f60d9845081eb073c13140f380921032054c04908ad01be05480f300de04140f840f3881202a415e817c8153112c054818681c303d408d40a988360d0400d842b083603cc05480b9015e099c14581888153106c07980a901fa038413a855b0313046c21b41878682102420d80bb01e6112c215822f086d05fe0d482a881e705fc037c4490366111a02ec06f01e601720bfc1dd088905f60db844882ab055418c412d80a607ac0f6817c819700e40654121825a03e2077c0ef025204bc27a40ef885204ac22140d780ae060a068c0d7076a034425240d781ae03ba079c121042103c602380f101e6055c0cc417983c20aa20b2c053009a0f92036c321063601b41964155806200d41dd4145821a04ac0a24135801e04d20a9c03101c615bc047414d803a009c1a3414b802e006419c414383ae0aea0a0c04f041504f602881de827700dc14c408b83b2022a09bc039056104c601a80390835048e0d9849e823f00b40ce8572823b06d41e74115809e04a418c40c78072031a089c0270455021e068808681df034c1c940eb806a014c01380dd857e028206ac0310505033e02780d4810f009c04340c181c607f400f859a816b007400a8248810f09542ac8086815f043405a40ad806209ca039c2890b060a1c148807302fd02660f182a88127071409f81d501de03aa046c34f03660d4a045c1bb040d021e07280ce810704740898151020d02060da845880ff06dc279407380160592038c119007215c2037c123042101ae035848f01ae0e3a035c0d301a20eba031c05300a210ca021c16f01ca05ca020c051054d00f60da850a802302ec00b8246801f003c008805e801f06bc03181ad015a01c4007812f00d6010404c400f813204cc035807f010601cc16e803d05a2003c020c0d700dd003e1828011001e06b40d5806d058602340a68041008608d407981d280e70ba4189830b00e60864040408380fe04cc0388217042a0c12038c09900d6024c06b80708103024c040407f80d604cc04c809305ce0c24188807300fe0c5c10d808181a2105203fc30d0622004409981af030e0c241738073050a05e4187809900d600f416a806303de080c1198153008d01ae0088133013206bc0c3806303de01ac173830d06120c4409d807301020a1403f8259033605e410d825f061e0c5c1018193046608740308143010e0bba035c06b0266020c16e407f865e0262035c08b015e04cc04c806b060a0bac036807e80d70864176806b00fd02be04580630182086410b80af062503060998063060a085418580af857a0872045c099027a018c0f2808a8133018c0f2831f05f602640d78063035a02b614e8221028204c204cc09902660bca04cc2f705b6086406e8201058d0246048850d025e10ba048c12b02521172045c0dd058e0974162408381060eb40948388810704bc095838280ff024c191838080e303442594063812606bc00881ad00b6047c0838141044601c403180930022016c08f8107028204dc0aa831f06220bdc182804705a600f4041807f04ba024416382270115024604980d30739022e114812b075501fe1dc812b075101c603182e280df024c191840c80c70044049805b023e041c0a081ad035e088c0aa8151063e01fc048806305ea0c34180807304320cba031c11f042206b40498107028206bc1118011030e0c7c03182fb061201cc142832f02f2086c1878203062d018e08f8211035a024c0838141035e088c008818702aa054418f800f022a0bcc0a5807100da01bc161808b00c6030417e82f103420a9404c80ad015e0c620a5c093065e085414a830b064a080c113830302f2113208ac1e90655024600881ad035e088c0c3805b01260b6c17382df05ba0864197807905ae022c03280c105c20b640bc84df095a02ec1bd407f8022024c02d811f020e062403f82e505ce079c16f407f82820c1c0d681af0446))) (q (ReplayFast.packedGroup 6 0x144a031c063015a06cc22883b7013614ba031c071033200a40d98063011a01bc27e851907660dcc05a829a811b0674046812b021e07341c3408d88660d9c1d5808509e501c604681b30a7e043c233406b831e07fa028c05101620af4035800703420364068812f02660c9a035c06b0942122c08d818f0512160c15b806e80d701ac0138007053e04f40c7807080d706742b68297049a001c03582b8816312b424b84a3057a12ec0c781ff0829014601781230396001c02881b300ce124c1cc801d0161034e0d98518819306cc29740c1836614ea058c015023d02b60d9854a8153045c08281c103e9028e0d98504813f06cc279408d8366144a019c0790ace00ca033c0d3011900be05684b880430304051400d804200bc00681dd0785003601083bf007a019c00681c5005e066c054406780420f04017802107960efc033819d0ada0a3c2ad815f057a0f22017c177004300bc010846c80ab0144201402f804200bc0648490805f008401780ed092e11f40a2803f857a1252019c19d0ad900be0b18021813e00bc010849902e200ca017c17b08de05ec23f805501c2076c01e81c500a600bc250810d02d603541328125056a02c2017c05501c2038c0ed803d037a08c4107802f041205a401f409783b6025a02ac47f01c20af402a40e7826a00f2070c17b0b3d027e0ee8163013e05e407080e703c6025e04b803c81cf05ec02a40e182f611ba04fc03d036211ac23f80e302e2027c24440dd851a057a069c1b7036a0df2067c04f048615d404e80ac819b077428c40c98916039c24740c7869e00541ca4035806a0922060c1b702b502ee24c84ab004a129205bc3b1016a0dc2058c18f041902be01c804c815b06dc0da854e80fb05bc03e40a9879201241e24011831e004204fc181000d01f611681a300f900f601e848506a2027c0038475003a0e5c00a814102f212d2042c01d010901360c8804d0409027e01e84a7093a0d4400e840f072e021600a813c807b024c01e847f08d6009c167407d825e04b2038c16706a901860c78126807b018401e40678042009c1de4061807205341674043895e012425b403d807a010c237405589460514250404380de05e404f403d808611c41a680e5004e02b401e8006808702a401c806100aa053402180a880c30644093405587d604041f7404380c200e40b78053024e062c03880070252067c11c807d00860424042805500cd02a60d3834b0936014c037812901520e42056c015072502ae0278006815300ac05480150b2502a601580c8814b063c12540a3896206cc25b401f803600e4002801e814304ac011409f894202c424e407f836a134a011c10b004601fa04ec04f0241026e0d1812f0399004e02b8012812700e401a806e811f115c0d9845e811714f40d98536810f06cc232400d879a00341e0407f834a03340554005800a0004086809f014a0944057407b84ce09c407d407984f609c40958280807f08c401f407780a60382020c05102c9003e04a800e807f06f4049403d806a045201bc135090d006600d813c8023014c125400f8022003c04c801700320cea008c099001e001c0208011009e0e9c1b180bb010e02a2008c041004e003c0038011006e09241338271007e02a4013803c8023009c27b801101fe03b4297401186de14b401a80108083003c0038041009e13b2020c007001e145402084ed006e092413881c30a35010600d8368807f09540a480bb06c500f612480a0801f00f40078031000d00f6003803d006e003c0da80eb007e006c1b5403f80a2037201ec00f000e03ac0da8516801f052c003803500a2003c01381d1052e01dc0cf803f008201e409a803c80f306d4283407780a200d40e8828d004e026c27d81350159003e00380770372003c03f407786c2044c278400d801a001a03ac1b5036e1422017c1bb005d00fe0b78146803f023c130810d013a02ba006c099001a007c018c0a3014a033a00fc01f001a005c19e402f841e022c1568208803f0304006c00d016e00c4006801f055e00bc013817101c601e4129803f00ea01dc0b9407984d60a3c03d85948063007c006802f004e05c40718137006201e40aa4097838a06b2017c2af004e13dc02781410a6200bc063852c801b007c006805102fe00dc0e882970542025c0a3816f036e06d411283df07ba062c136409782fe00dc013819f008206d41f0400d803e003404b40c782ba092c0b4818b027e06fc0c6402f804e00bc0478175027102b608d84fe812f014411f827b04e2009c056815309f208ec094809701f10036028819f0019007e00f80c7016d007e06382af003d01ce0da80d2803f007c071811500e5034e0db854280f701ec15540c7818e0144017801f01a604a413c417f836a0f62018c031003e038c120417783920f120b3c0150735058e24981618366123a054c50301da02a20adc1b50a99030604f80a3018101060c780408227006c04dc035013502b607180ac81a713bc069824507a503ce0db81b50a45026e15f826704e2095404d857e818f06d41ea40b7836a0f6a054c1b70a0901ce0da8500800f03d40dc81bb00de058c054816100e610942108419083a001c2134073837206ec039846908c211042298039033a05bc072802702ce031c0e7828e80e706e407980b708c601cc22740b78226063c22a80b7021a) (q (ReplayFast.packedGroup 6 0x1c004800d00060004010800500160d6c042839e8017002c002841680170004002800300120084087841e8013004c0004003801600060048001000a003423881bb004e0d1c07a80850715000600680030002002400280a9002e00bc029803a80070024000800500aa11c2000c00500020534001801508f2009c004847100720042000c0090002000c00a8005006a0014016800500360d7c00283a50056003c02180ed008200a200ac009000a013425f8357098e007400d4003800600141a380150715000e0028003000a005400f4001801200f400280190076000401a400380620d6a000c0030002001401280a90045009600280dd049a08f4061842100c2008200fc031073d00660048005003212fc1ab84c70126009200cc0050152005c00c801f005b0074019833e803f00b400280a9002e0064212801b800a02a400b80a5005600da00cc009000a00ba009c0050061001e0138049007e003400381b506b5001e04a8085000d0036002800d003211b2006c0050062132a005c005006a002600280090036007c23940098026077400b81b3001606c4021800909960e7c098800d00f1008e02080168027006c260400b808a002c0028013098207740114045808a0014266404583ba001426580238366008a009c0050985003605a835a80170014005801f0079002e0028131013200140218179004e002c19f835f00fa0d72005c005004e002403c801d016a0b3c1d04009809e01bc002804b009e0f8c0558051009e002c00481dd000a02fc2bb8179059e040c210801302da05ec0ac8169001a03a4044804700890146002804f08310136002846a809306dc0da801703ba1362009c1570025008600280208087010c054831c808713940da847a808306cc271403f836a0e7a01dc0050062130201bc1b3073d007e0ee801e8037077400d403589b200c60d980a9002d00be0d984d8803706cc00bc423004e006c23b801709ba0b040184017805e005c275402f804606c42734017804e15dc00b84c480530e8c00a802b003a008c273802903621372014c02309ce04d4274802f0149008e014802309ba108c2628033821e009a011c09909d6008c26e8027099e108c03e817909d1008e01384eb00461312018c29b098900be02984c4805313840da8476804f009c014402189a602a4010402d806a0a6a014c4d50366134a013c0a900fe11ba010c1b309a90036010811d01520032010c021079d009600e80a4804700e40298032804306cc1e8401f836e006e0da84e0803306d4265401781fa0082009c0bd0422050a007c12b029e09fc02c4005800a026400b8013000a003c245848f0032012401f8492803300140078160802f005c002801b002600ba00bc0050026006c00b851f0366146a00bc017021e001400d80130045005e002801b0082004e00b8013000a003c23f803d0906012401b4017800a006c00980170a0a06cc2804017802e001400d80130b460064285806b085d006601281b30a21005e0028135000a004c00d85a3007200a428781b30a0d004e002800f0026006c04b4013800a004c0038017001e007c05d81b30031007e021849e802f001400780e68027009c00f8017005a05f4009402d809e0a6c01881b3076e00b41bc4031876a00b41ba401780ee043c00b401f803e01dc0454027800a04d404980310052009c2a081b30a91009e0878053011e009c03d80e501ee0282018c06f009e04a406280c10a65007e29781b30a55006e0ed8110802f021c009c45b00ee1132002c03b000a015c00b817900260aa40d481dd01e2060c0ca805b00ca017c08180fd003e006c02281690232008c2b38031053613d200dc0ef01be036c06580a704d6008c05c8261006202cc00d836c8077001402b801702f2004c15481a903ba03c40c1819500b6019402f81030316024c013803b0aa605b414681690b22011406f80db04f900ee002801703ba015c03781830316154c145829b0b45004e002803b00250106069851680630084017c09f09dd008e21f81b30875008609d82370139007e28b81b30199005e00280d703ba005c02b817900ba065402f805b0266001c041806900ca041c0a88233059600bc01082cd00da08540fc8328802f00140ee805700be03f4003809301e601d40188027019d00160028095009a008a002c05100820af40da80170a8a14041ba8005003605042264017803e005c1b884f9035614da00bc0270072005c1b2837f000a004200bc027002e04f4003401f89de0dac28b852500a6007a020c05100e606d40798067036e009c00b8535027a0202014c02700f605bc2b38118804700a4011852b0a8e14041fd80390119008e048826f0082018c038809b004601e41fb82c107cd026e27c850d015e0fc2014c1990052026c29585010a360dd422683b50536013c016409b80c601c404d805300f2028408780b681430d0c05a8384813713e41b283a9010a10ba038c5390a1a043c22e40638a2e10ec08784ee8033126c0638019069d014602684a5091e126c0138007018e04f2026c05101520132016c02d01690136031804d015a01c406480390146023602580a080e306cc1fe404d80c601c40208093009a01bc09781b309fa008c1fc404d811a01340d983e9021e0fca046c039036613cc1fa8053014101c603181b30a52100429f846704ae) (ReplayFast.packedGroup 0 0xa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11117 : (runProg 5 (evenMask 217) (s11117,get4 s11117 0) p11117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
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
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h83 h85 h89 h98 h110 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u106 := (R u110 (R u98 (R u74 Z2180 74) 98) 110)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106) u114 114)
  have u102 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106) u114 114)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u100 (R u98 Z1847 98) 100) 116)
  have u68 := (R u116 (R u100 (R u98 Z1860 98) 100) 116)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u102 (R u98 Z1955 98) 102) 110)
  have u70 := (R u110 (R u102 (R u98 Z1968 98) 102) 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have good : Claims4 f s11117 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3025 u51 51) u57 57),Z7396,(R u1 Z3 1)⟩,⟨(R Z695 u46 46),Z3614,(R Z7515 u89 89),(R Z695 u46 46)⟩,⟨(R u74 Z1347 74),(R Z4526 u106 106),(R (R Z7713 u89 89) u118 118),(R u74 Z1347 74)⟩,⟨(R (R (R Z2130 u97 97) u106 106) u109 109),(R (R Z6932 u70 70) u77 77),(R (R (R Z2130 u97 97) u106 106) u109 109),(R (R (R Z2130 u97 97) u106 106) u109 109)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z3152 u109 109) u126 126),(R (R Z7419 u77 77) u83 83),(R u1 Z101 1)⟩,⟨(R u50 Z901 50),Z3706,(R Z7544 u101 101),(R u50 Z901 50)⟩,⟨(R u96 Z1452 96),(R Z5266 u126 126),(R Z7781 u99 99),(R u96 Z1452 96)⟩,⟨Z2314,(R (R Z6967 u70 70) u83 83),Z2314,Z2314⟩⟩,⟨⟨Z334,Z3321,(R (R Z7459 u77 77) u99 99),Z334⟩,⟨(R (R Z1036 u68 68) u83 83),Z3871,(R (R (R Z7583 u83 83) u89 89) u118 118),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u96 Z1546 96),(R (R (R Z6785 u68 68) u77 77) u101 101),(R Z7823 u118 118),(R u96 Z1546 96)⟩,⟨(R u116 (R u100 Z2674 100) 116),(R Z7087 u101 101),(R u116 (R u100 Z2674 100) 116),(R u116 (R u100 Z2674 100) 116)⟩⟩,⟨⟨Z512,Z3500,(R Z7484 u77 77),Z512⟩,⟨(R u21 Z1159 21),(R Z4166 u78 78),(R (R Z7624 u83 83) u118 118),(R u21 Z1159 21)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R (R Z6830 u68 68) u89 89) u99 99),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2933 113),(R Z7165 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),Z3047,(R (R Z7403 u77 77) u101 101),(R u1 Z9 1)⟩,⟨Z767,Z3647,(R Z7521 u89 89),Z767⟩,⟨Z1360,(R Z4546 u126 126),(R (R Z7724 u89 89) u118 118),Z1360⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z6945 u70 70) u77 77),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩⟩,⟨⟨Z194,(R Z3181 u46 46),(R (R (R Z7435 u77 77) u89 89) u99 99),Z194⟩,⟨(R (R Z933 u66 66) u114 114),Z3763,Z7549,(R (R Z933 u66 66) u114 114)⟩,⟨(R u21 Z1483 21),(R Z5658 u109 109),(R Z7795 u99 99),(R u21 Z1483 21)⟩,⟨(R u113 Z2512 113),(R (R (R Z6987 u70 70) u89 89) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3326,(R (R Z7465 u77 77) u101 101),Z406⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z3880,(R (R Z7598 u83 83) u99 99),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u96 Z1603 96),(R (R Z6797 u68 68) u99 99),Z7827,(R u96 Z1603 96)⟩,⟨Z2787,Z7093,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z594 74),Z3506,(R Z7488 u77 77),(R u74 Z594 74)⟩,⟨Z1194,(R Z4186 u78 78),(R Z7630 u83 83),Z1194⟩,⟨Z1977,(R (R Z6849 u68 68) u99 99),Z1977,Z1977⟩,⟨(R u50 Z2963 50),(R Z7304 u77 77),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3101 u108 108) u128 128),(R Z7408 u77 77),(R u65 Z31 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z3665,(R Z7535 u99 99),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1378,(R (R Z4702 u109 109) u126 126),(R Z7730 u89 89),Z1378⟩,⟨Z2204,(R (R Z6951 u70 70) u101 101),Z2204,Z2204⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z3248,(R (R Z7440 u77 77) u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z958 u17 17) u51 51),Z3824,(R Z7559 u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6365 u99 99),(R Z7801 u101 101),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R (R Z7011 u70 70) u101 101) u118 118),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u1 Z424 1),Z3337,(R Z7471 u77 77),(R u1 Z424 1)⟩,⟨(R u21 Z1101 21),Z4006,(R (R Z7605 u83 83) u101 101),(R u21 Z1101 21)⟩,⟨(R u96 Z1643 96),(R Z6802 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2834,(R Z7104 u83 83),Z2834,Z2834⟩⟩,⟨⟨Z627,Z3524,(R Z7494 u83 83),Z627⟩,⟨(R u96 Z1244 96),Z4270,(R (R Z7701 u89 89) u99 99),(R u96 Z1244 96)⟩,⟨Z1990,(R (R (R Z6858 u68 68) u101 101) u118 118),Z1990,Z1990⟩,⟨(R (R Z2996 u106 106) u114 114),(R (R Z7348 u89 89) u118 118),(R (R Z2996 u106 106) u114 114),(R (R Z2996 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3115,(R (R (R Z7414 u77 77) u83 83) u99 99),(R u1 Z41 1)⟩,⟨Z895,Z3699,(R Z7539 u101 101),Z895⟩,⟨(R u32 Z1426 32),(R Z5072 u78 78),(R (R Z7773 u99 99) u101 101),(R u32 Z1426 32)⟩,⟨Z2306,(R Z6956 u70 70),Z2306,Z2306⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),(R u48 (R u32 Z3280 32) 48),(R (R Z7454 u77 77) u99 99),(R u21 (R u1 Z213 1) 21)⟩,⟨Z989,Z3859,Z7565,Z989⟩,⟨(R u32 Z1522 32),(R (R (R Z6720 u68 68) u70 70) u89 89),(R (R Z7811 u101 101) u118 118),(R u32 Z1522 32)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7030 u70 70) u118 118),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3451,(R (R Z7480 u77 77) u118 118),(R u65 Z447 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z4126 u78 78),(R (R Z7613 u83 83) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z6810 u68 68) u83 83) u101 101),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2921 113),(R (R Z7147 u101 101) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z634,Z3559,(R Z7499 u83 83),Z634⟩,⟨(R (R Z1279 u17 17) u57 57),Z4358,(R (R (R Z7707 u89 89) u101 101) u118 118),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2084,(R Z6866 u68 68),Z2084,Z2084⟩,⟨Z3006,(R Z7374 u101 101),Z3006,Z3006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z3031,(R (R Z7398 u77 77) u83 83),(R u1 Z4 1)⟩,⟨(R (R Z697 u10 10) u46 46),Z3618,(R (R Z7517 u89 89) u118 118),(R (R Z697 u10 10) u46 46)⟩,⟨(R u74 Z1350 74),Z4530,(R Z7714 u89 89),(R u74 Z1350 74)⟩,⟨(R (R (R Z2131 u97 97) u106 106) u109 109),(R (R (R Z6935 u70 70) u77 77) u89 89),(R (R (R Z2131 u97 97) u106 106) u109 109),(R (R (R Z2131 u97 97) u106 106) u109 109)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z3156 u109 109) u126 126),(R (R Z7420 u77 77) u83 83),(R u1 Z102 1)⟩,⟨(R u50 Z902 50),Z3708,(R Z7545 u101 101),(R u50 Z902 50)⟩,⟨(R u96 Z1458 96),Z5267,(R (R Z7788 u99 99) u118 118),(R u96 Z1458 96)⟩,⟨Z2315,(R (R Z6968 u70 70) u83 83),Z2315,Z2315⟩⟩,⟨⟨Z335,Z3323,(R (R Z7460 u77 77) u99 99),Z335⟩,⟨(R u21 Z1044 21),Z3872,(R (R Z7584 u83 83) u89 89),(R u21 Z1044 21)⟩,⟨Z1572,(R (R (R Z6788 u68 68) u77 77) u118 118),(R Z7824 u118 118),Z1572⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7088,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z544,Z3501,(R Z7485 u77 77),Z544⟩,⟨(R u21 Z1160 21),(R (R Z4170 u78 78) u109 109),(R (R Z7625 u83 83) u118 118),(R u21 Z1160 21)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u53 53),(R (R Z6832 u68 68) u89 89),(R (R (R Z1894 u33 33) u38 38) u53 53),(R (R (R Z1894 u33 33) u38 38) u53 53)⟩,⟨(R u113 Z2936 113),(R (R Z7294 u77 77) u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R Z3077 u52 52),(R Z7404 u77 77),(R u1 Z12 1)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z3649,(R (R Z7531 u99 99) u101 101),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1374,Z4550,(R (R Z7725 u89 89) u118 118),Z1374⟩,⟨Z2189,(R (R Z6946 u70 70) u83 83),Z2189,Z2189⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z3211,(R (R (R Z7436 u77 77) u89 89) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z934 u66 66) u114 114),Z3820,Z7550,(R (R Z934 u66 66) u114 114)⟩,⟨(R u21 Z1484 21),(R Z5744 u109 109),(R (R Z7798 u101 101) u118 118),(R u21 Z1484 21)⟩,⟨(R u113 Z2514 113),(R (R Z6989 u70 70) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3327,(R (R Z7466 u77 77) u101 101),(R u1 Z420 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z3881,(R (R (R Z7600 u83 83) u99 99) u118 118),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u96 Z1605 96),(R (R Z6798 u68 68) u101 101),Z7831,(R u96 Z1605 96)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7094,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z621,Z3519,(R (R Z7490 u83 83) u89 89),Z621⟩,⟨(R (R Z1195 u83 83) u85 85),Z4210,(R Z7631 u83 83),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1978,(R (R (R Z6851 u68 68) u99 99) u118 118),Z1978,Z1978⟩,⟨(R u50 Z2964 50),(R Z7307 u83 83),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3105,(R Z7409 u77 77),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3666,(R Z7536 u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z4706 u109 109),(R Z7731 u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6952 u70 70),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3260 u111 111) u128 128),(R (R Z7441 u77 77) u89 89),(R u1 Z207 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z3852,(R Z7560 u118 118),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6367 u99 99),(R (R Z7808 u101 101) u118 118),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7013 u70 70) u101 101),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R u1 Z426 1),Z3384,(R Z7472 u77 77),(R u1 Z426 1)⟩,⟨(R u21 Z1102 21),(R Z4030 u109 109),(R (R (R Z7607 u83 83) u101 101) u118 118),(R u21 Z1102 21)⟩,⟨(R u96 Z1645 96),(R Z6803 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2836,(R (R Z7119 u89 89) u99 99),Z2836,Z2836⟩⟩,⟨⟨Z628,Z3525,(R (R Z7496 u83 83) u118 118),Z628⟩,⟨(R u96 Z1247 96),Z4326,(R (R Z7702 u89 89) u99 99),(R u96 Z1247 96)⟩,⟨Z1993,(R (R Z6860 u68 68) u101 101),Z1993,Z1993⟩,⟨(R (R (R Z2997 u106 106) u114 114) u126 126),(R Z7350 u89 89),(R (R (R Z2997 u106 106) u114 114) u126 126),(R (R (R Z2997 u106 106) u114 114) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3121,(R (R (R Z7415 u77 77) u83 83) u101 101),(R u1 Z91 1)⟩,⟨(R u50 Z896 50),Z3701,(R (R Z7541 u101 101) u118 118),(R u50 Z896 50)⟩,⟨(R u32 Z1431 32),(R (R Z5146 u78 78) u126 126),(R (R Z7777 u99 99) u118 118),(R u32 Z1431 32)⟩,⟨Z2307,(R Z6957 u70 70),Z2307,Z2307⟩⟩,⟨⟨(R (R (R (R Z244 u70 70) u77 77) u85 85) u101 101),(R u48 (R u32 Z3283 32) 48),(R (R (R Z7456 u77 77) u99 99) u118 118),(R (R (R (R Z244 u70 70) u77 77) u85 85) u101 101)⟩,⟨Z992,Z3860,Z7566,Z992⟩,⟨(R u32 Z1533 32),(R (R Z6724 u68 68) u70 70),(R Z7812 u101 101),(R u32 Z1533 32)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7075 u77 77),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R (R (R u74 (R Z507 u66 66) 74) u78 78) u106 106),Z3454,(R (R Z7481 u77 77) u118 118),(R (R (R u74 (R Z507 u66 66) 74) u78 78) u106 106)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z4130 u78 78),(R Z7614 u83 83),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u51 51),(R (R (R Z6813 u68 68) u83 83) u118 118),(R (R (R Z1786 u33 33) u36 36) u51 51),(R (R (R Z1786 u33 33) u36 36) u51 51)⟩,⟨(R u113 Z2924 113),(R Z7153 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z637,Z3560,(R Z7500 u83 83),Z637⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z4362 u126 126),(R (R Z7708 u89 89) u101 101),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6868 u68 68),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3018,(R Z7378 u118 118),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z3044,(R (R Z7400 u77 77) u89 89),(R u1 Z5 1)⟩,⟨Z724,Z3644,(R Z7518 u89 89),Z724⟩,⟨(R u74 Z1353 74),(R Z4534 u109 109),(R Z7715 u89 89),(R u74 Z1353 74)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R (R Z6941 u70 70) u77 77) u118 118),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩⟩,⟨⟨(R u1 Z103 1),(R Z3157 u109 109),(R (R Z7421 u77 77) u83 83),(R u1 Z103 1)⟩,⟨(R u50 Z903 50),Z3756,(R Z7547 u118 118),(R u50 Z903 50)⟩,⟨Z1466,(R Z5306 u109 109),(R (R Z7789 u99 99) u118 118),Z1466⟩,⟨(R u48 Z2409 48),(R (R Z6969 u70 70) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3324,(R (R Z7461 u77 77) u101 101),(R Z351 u67 67)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z3875,(R (R Z7585 u83 83) u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u32 Z1576 32),(R (R Z6792 u68 68) u77 77),(R Z7825 u118 118),(R u32 Z1576 32)⟩,⟨(R u113 Z2718 113),(R Z7090 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z545,Z3503,(R Z7486 u77 77),Z545⟩,⟨(R u21 Z1161 21),(R Z4178 u78 78),(R (R Z7626 u83 83) u118 118),(R u21 Z1161 21)⟩,⟨(R (R (R Z1896 u33 33) u38 38) u53 53),(R (R (R Z6834 u68 68) u89 89) u118 118),(R (R (R Z1896 u33 33) u38 38) u53 53),(R (R (R Z1896 u33 33) u38 38) u53 53)⟩,⟨Z2946,(R (R Z7296 u77 77) u89 89),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z3078 u52 52),(R (R Z7406 u77 77) u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z3651,(R Z7532 u99 99),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1375,(R (R Z4666 u106 106) u126 126),(R (R Z7726 u89 89) u118 118),Z1375⟩,⟨Z2197,(R (R Z6948 u70 70) u89 89),Z2197,Z2197⟩⟩,⟨⟨(R u1 Z201 1),Z3222,(R (R Z7437 u77 77) u89 89),(R u1 Z201 1)⟩,⟨Z941,Z3821,Z7551,Z941⟩,⟨Z1485,(R (R Z5745 u109 109) u126 126),(R Z7799 u101 101),Z1485⟩,⟨(R u113 Z2517 113),(R (R Z6991 u70 70) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3328,(R (R Z7469 u77 77) u118 118),(R u1 Z421 1)⟩,⟨Z1095,Z3883,(R (R Z7601 u83 83) u99 99),Z1095⟩,⟨(R u96 Z1608 96),(R Z6799 u68 68),(R Z7846 u118 118),(R u96 Z1608 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7099 u83 83) u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z622,Z3521,(R (R Z7492 u83 83) u99 99),Z622⟩,⟨(R u96 Z1229 96),(R Z4234 u109 109),(R (R Z7698 u89 89) u99 99),(R u96 Z1229 96)⟩,⟨Z1988,(R (R Z6855 u68 68) u99 99),Z1988,Z1988⟩,⟨(R u50 Z2966 50),(R Z7311 u99 99),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3108,(R Z7410 u77 77),(R u1 Z36 1)⟩,⟨Z883,Z3668,(R Z7537 u99 99),Z883⟩,⟨(R u32 Z1420 32),(R Z4722 u126 126),(R (R Z7769 u99 99) u101 101),(R u32 Z1420 32)⟩,⟨(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R Z6954 u70 70) u118 118),(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R (R Z2240 u99 99) u108 108) u111 111)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z3261 u111 111) u128 128),(R (R Z7443 u77 77) u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z960 u17 17) u51 51),Z3854,Z7562,(R (R Z960 u17 17) u51 51)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6373,(R (R Z7809 u101 101) u118 118),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7017 u70 70) u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3385,(R Z7473 u77 77),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1104 21),(R Z4042 u126 126),(R (R Z7609 u83 83) u101 101),(R u21 Z1104 21)⟩,⟨(R u96 Z1649 96),(R Z6804 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2839,(R (R Z7140 u99 99) u118 118),Z2839,Z2839⟩⟩,⟨⟨Z630,Z3555,(R Z7497 u83 83),Z630⟩,⟨Z1255,(R Z4342 u106 106),(R (R Z7704 u89 89) u99 99),Z1255⟩,⟨Z1996,(R (R Z6864 u68 68) u118 118),Z1996,Z1996⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),(R Z7367 u99 99),(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3130 u53 53) u57 57),(R (R Z7416 u77 77) u83 83),(R u1 Z92 1)⟩,⟨(R u50 Z898 50),Z3703,(R Z7542 u101 101),(R u50 Z898 50)⟩,⟨(R u96 Z1440 96),(R Z5147 u78 78),(R Z7778 u99 99),(R u96 Z1440 96)⟩,⟨Z2312,(R Z6958 u70 70),Z2312,Z2312⟩⟩,⟨⟨Z261,Z3319,(R (R Z7457 u77 77) u99 99),Z261⟩,⟨(R u116 Z1028 116),Z3868,(R (R (R Z7579 u83 83) u89 89) u99 99),(R u116 Z1028 116)⟩,⟨(R u32 Z1534 32),(R (R Z6737 u68 68) u89 89),(R Z7815 u101 101),(R u32 Z1534 32)⟩,⟨(R u113 Z2612 113),(R Z7082 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),Z3456,(R (R Z7482 u77 77) u118 118),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z4146 u78 78),(R Z7615 u83 83),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R Z6814 u68 68) u83 83),(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R (R Z1788 u33 33) u36 36) u51 51)⟩,⟨(R u113 Z2927 113),(R Z7163 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z644,Z3561,(R (R Z7513 u89 89) u99 99),Z644⟩,⟨Z1307,Z4470,(R (R Z7709 u89 89) u101 101),Z1307⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z6875 u68 68) u118 118),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7380,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3046,(R (R Z7402 u77 77) u99 99),(R u1 Z8 1)⟩,⟨Z747,Z3645,(R Z7520 u89 89),Z747⟩,⟨(R Z1355 u89 89),Z4542,(R (R Z7723 u89 89) u118 118),(R Z1355 u89 89)⟩,⟨(R (R (R Z2134 u97 97) u106 106) u109 109),(R (R Z6943 u70 70) u77 77),(R (R (R Z2134 u97 97) u106 106) u109 109),(R (R (R Z2134 u97 97) u106 106) u109 109)⟩⟩,⟨⟨(R u1 Z104 1),Z3163,(R (R Z7422 u77 77) u83 83),(R u1 Z104 1)⟩,⟨(R (R Z932 u66 66) u114 114),Z3762,Z7548,(R (R Z932 u66 66) u114 114)⟩,⟨(R u21 Z1477 21),(R Z5459 u109 109),(R Z7791 u99 99),(R u21 Z1477 21)⟩,⟨(R u48 (R Z2471 u46 46) 48),(R (R Z6985 u70 70) u89 89),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u80 80) u104 104),Z3325,(R (R (R Z7463 u77 77) u101 101) u118 118),(R (R (R (R Z405 u68 68) u70 70) u80 80) u104 104)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z3878,(R (R Z7586 u83 83) u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u96 Z1602 96),(R (R Z6793 u68 68) u83 83),(R Z7826 u118 118),(R u96 Z1602 96)⟩,⟨(R u50 Z2747 50),Z7092,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R Z564 u67 67),Z3505,(R Z7487 u77 77),(R Z564 u67 67)⟩,⟨(R u21 Z1164 21),(R (R Z4182 u78 78) u126 126),(R Z7627 u83 83),(R u21 Z1164 21)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6836 u68 68) u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2958,(R (R Z7302 u77 77) u118 118),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u116 Z3080 116),(R Z7407 u77 77),(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z3663,(R (R Z7534 u99 99) u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1376,(R Z4686 u126 126),(R Z7727 u89 89),Z1376⟩,⟨Z2203,(R (R Z6950 u70 70) u99 99),Z2203,Z2203⟩⟩,⟨⟨(R u1 Z205 1),Z3235,(R (R (R Z7439 u77 77) u89 89) u118 118),(R u1 Z205 1)⟩,⟨Z944,Z3823,(R Z7558 u118 118),Z944⟩,⟨(R u21 Z1486 21),(R Z5746 u109 109),(R Z7800 u101 101),(R u21 Z1486 21)⟩,⟨(R u113 Z2519 113),(R (R (R Z7004 u70 70) u99 99) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3333,(R Z7470 u77 77),(R u1 Z423 1)⟩,⟨(R u21 Z1099 21),Z3885,(R (R Z7602 u83 83) u99 99),(R u21 Z1099 21)⟩,⟨(R u32 Z1642 32),(R (R Z6801 u68 68) u118 118),(R Z7847 u118 118),(R u32 Z1642 32)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7102 u83 83) u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z625,Z3522,(R (R Z7493 u83 83) u101 101),Z625⟩,⟨(R u96 Z1236 96),(R Z4246 u126 126),(R (R (R Z7700 u89 89) u99 99) u118 118),(R u96 Z1236 96)⟩,⟨Z1989,(R (R Z6856 u68 68) u101 101),Z1989,Z1989⟩,⟨(R (R (R Z2993 u106 106) u114 114) u126 126),(R Z7315 u118 118),(R (R (R Z2993 u106 106) u114 114) u126 126),(R (R (R Z2993 u106 106) u114 114) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3109,(R (R (R Z7412 u77 77) u83 83) u89 89),(R u1 Z38 1)⟩,⟨Z894,Z3670,(R Z7538 u99 99),Z894⟩,⟨(R u32 Z1424 32),(R Z4730 u126 126),(R (R (R Z7771 u99 99) u101 101) u118 118),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R Z6955 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨(R u1 Z212 1),(R u48 (R u32 Z3274 32) 48),(R (R (R Z7453 u77 77) u99 99) u101 101),(R u1 Z212 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z3855,Z7564,(R (R Z962 u17 17) u51 51)⟩,⟨Z1519,Z6375,(R (R Z7810 u101 101) u118 118),Z1519⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7019 u70 70),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3446,(R (R Z7479 u77 77) u118 118),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1105 21),(R Z4122 u78 78),(R (R Z7611 u83 83) u101 101),(R u21 Z1105 21)⟩,⟨(R u96 Z1652 96),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2873 116),(R Z7145 u101 101),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z631,Z3557,(R Z7498 u83 83),Z631⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z4350 u109 109),(R (R Z7705 u89 89) u101 101),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2083,(R Z6865 u68 68),Z2083,Z2083⟩,⟨Z2999,(R (R Z7372 u101 101) u118 118),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3131 u53 53) u57 57),(R (R (R Z7418 u77 77) u83 83) u118 118),(R u1 Z100 1)⟩,⟨(R u50 Z899 50),Z3704,(R Z7543 u101 101),(R u50 Z899 50)⟩,⟨(R u96 Z1451 96),(R (R Z5186 u78 78) u109 109),(R Z7779 u99 99),(R u96 Z1451 96)⟩,⟨Z2313,(R (R (R Z6966 u70 70) u83 83) u118 118),Z2313,Z2313⟩⟩,⟨⟨Z326,Z3320,(R (R Z7458 u77 77) u99 99),Z326⟩,⟨(R u116 Z1030 116),Z3869,(R (R Z7581 u83 83) u89 89),(R u116 Z1030 116)⟩,⟨(R u32 Z1535 32),(R (R (R Z6780 u68 68) u77 77) u83 83),(R Z7816 u101 101),(R u32 Z1535 32)⟩,⟨(R u116 (R u100 Z2671 100) 116),(R Z7086 u99 99),(R u116 (R u100 Z2671 100) 116),(R u116 (R u100 Z2671 100) 116)⟩⟩,⟨⟨(R (R (R u74 (R Z510 u66 66) 74) u78 78) u106 106),Z3460,(R Z7483 u77 77),(R (R (R u74 (R Z510 u66 66) 74) u78 78) u106 106)⟩,⟨Z1148,(R (R Z4162 u78 78) u106 106),(R Z7617 u83 83),Z1148⟩,⟨(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R Z6816 u68 68) u83 83),(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R (R Z1789 u33 33) u36 36) u51 51)⟩,⟨(R u113 Z2930 113),(R Z7164 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z3613,(R (R Z7514 u89 89) u101 101),(R (R Z694 u10 10) u46 46)⟩,⟨Z1316,(R Z4506 u126 126),(R (R Z7710 u89 89) u101 101),Z1316⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z6876 u68 68) u118 118),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7392,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11117 ok11117)

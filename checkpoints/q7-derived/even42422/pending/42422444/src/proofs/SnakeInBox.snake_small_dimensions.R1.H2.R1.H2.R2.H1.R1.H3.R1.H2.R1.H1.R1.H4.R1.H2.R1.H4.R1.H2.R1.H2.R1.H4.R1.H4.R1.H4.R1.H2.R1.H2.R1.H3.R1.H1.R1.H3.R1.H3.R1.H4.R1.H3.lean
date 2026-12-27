import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s22617 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8781388847497343172622) (lf 1106053) (lf 1106053)) (node (lf 1974445) (lf 135256306434122) (lf 1974445) (lf 1974445)) (lf 17114587295) (lf 6420223621556246741008)) (node (node (lf 1207006484530167821) (lf 909834881834975252) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 48933166964805) (lf 1648379043718479918) (lf 7527091331768779194412)) (node (node (lf 117659959230598) (lf 1099005862762840090) (lf 117659959230598) (lf 117659959230598)) (lf 52232104534087) (lf 3252619) (lf 747672307484491784)) (node (node (lf 1035927981128999046) (lf 134154512810022) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 16577667287) (lf 3539287) (lf 891789696731086860))) (node (node (node (lf 13355786375) (lf 8560172033800502018062) (lf 13355786375) (lf 13355786375)) (lf 2023607) (lf 16443580645) (lf 9371648634557661675544)) (node (node (lf 43432789811215) (lf 135253486813204) (lf 43432789811215) (lf 43432789811215)) (lf 128106595147913) (lf 136905641205941) (lf 93461307203604)) (node (node (lf 102815008776331) (lf 7453250307880231714852) (lf 102815008776331) (lf 102815008776331)) (lf 131405532717199) (lf 3244303) (lf 8781343808202534502408)) (node (node (lf 128104447385737) (lf 1098987172138631210) (lf 128104447385737) (lf 128104447385737)) (lf 14564384969) (lf 3244399) (lf 1107975677682155532))) (node (node (node (lf 9740205152083657228297) (lf 8781695092272004923406) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 1630403) (lf 9076870068535266164902) (lf 6346391615862070296604)) (node (node (lf 7600842271574581174410) (lf 1098968479366938650) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 181425459019851) (lf 2039929) (lf 882798990016725025)) (node (node (lf 1302559) (lf 1098989370759266340) (lf 1302559) (lf 1302559)) (lf 16174948559) (lf 3326247) (lf 1107976776925364232)) (node (node (lf 1053944578930204810) (lf 945864786552864836) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 122610245066907) (lf 878288798956634136) (lf 945864782794768396))) (node (node (node (lf 7379454317793767399558) (lf 765703198936973332) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8412670172895966150788) (lf 9150666052578913616040) (lf 7379454321087469649950)) (node (node (lf 221205) (lf 945863684222648346) (lf 221205) (lf 221205)) (lf 5167947789) (lf 1702429936700833850) (lf 630578715964833800)) (node (node (lf 99517145063557) (lf 1098971778707177510) (lf 99517145063557) (lf 99517145063557)) (lf 119311307530437) (lf 3162439) (lf 1044950571398529032)) (node (node (lf 61026049777679) (lf 8560199086184591867974) (lf 61026049777679) (lf 61026049777679)) (lf 14832803997) (lf 7600743184681767469072) (lf 891790796242714638)))) (node (node (node (node (lf 1597579) (lf 7453232281387094294542) (lf 1597579) (lf 1597579)) (node (lf 12550856885) (lf 134156392218734) (lf 12550856885) (lf 12550856885)) (lf 1827025) (lf 6198808653873847435288)) (node (node (lf 95118293082253) (lf 134153572483092) (lf 95118293082253) (lf 95118293082253)) (lf 57730333745223) (lf 9372026984762366017742) (lf 765686706262515720)) (node (node (lf 14563877001) (lf 135256306040858) (lf 14563877001) (lf 14563877001)) (lf 61029271330887) (lf 3547567) (lf 909801896485748744)) (node (node (lf 57727112241189) (lf 1099009162103078950) (lf 57727112241189) (lf 57727112241189)) (lf 135804116164807) (lf 3440993) (lf 1071933684510261260))) (node (node (node (lf 1368199) (lf 945864782928986126) (lf 1368199) (lf 1368199)) (lf 8120639543) (lf 16443547813) (lf 7379409281792660979736)) (node (node (lf 1216014783430656015) (lf 16510500884) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 128106595131529) (lf 1135043461982748852) (lf 16509837332)) (node (node (lf 981871590655615114) (lf 1098971778572959780) (lf 981871590655615114) (lf 981871590655615114)) (lf 8781650092566125297862) (lf 3522833) (lf 6272631650169745866760)) (node (node (lf 32438747504683) (lf 1098989371161919530) (lf 32438747504683) (lf 32438747504683)) (lf 16711885013) (lf 3457393) (lf 8560036924712169029644))) (node (node (node (lf 84122371432581) (lf 1108016359747207182) (lf 84122371432581) (lf 84122371432581)) (lf 46734412161093) (lf 1621357445551554600) (lf 7379409283991684235292)) (node (node (lf 9346855575561) (lf 7305658335394219212826) (lf 9346855575561) (lf 9346855575561)) (lf 8043708269824413548682) (lf 136905641238745) (lf 115460130480170)) (node (node (lf 14966579343) (lf 134154512793636) (lf 14966579343) (lf 14966579343)) (lf 14027432081) (lf 3244331) (lf 8560054936911655288840)) (node (node (lf 3020251173) (lf 945866985576153156) (lf 3020251173) (lf 3020251173)) (lf 999920078253867162) (lf 878288799225069596) (lf 945866981818056716))) (node (node (node (lf 11476770955) (lf 115459861299220) (lf 11476770955) (lf 11476770955)) (lf 179225630408775) (lf 130857655943338) (lf 7822194193255813709854)) (node (node (lf 5704491029) (lf 1107993270807986202) (lf 5704491029) (lf 5704491029)) (lf 112713566560397) (lf 2072796) (lf 7453115184498247565320)) (node (node (lf 1026915284316102788) (lf 8560172046994641551398) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 134704470319301) (lf 3342663) (lf 1108016359344553992)) (node (node (lf 11745419407) (lf 135254024699974) (lf 11745419407) (lf 11745419407)) (lf 6376087639) (lf 5829873768000938803216) (lf 135249459838990)))) (node (node (node (node (lf 13221568645) (lf 7231889366900686536718) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 135256306729070) (lf 1482805) (lf 1482805)) (lf 122060556402896) (lf 6862891440528599253016)) (node (node (lf 6346382602072256233604) (lf 1044943972181000212) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 114912455614661) (lf 9372026984762097385646) (lf 882782497342234636)) (node (node (lf 3959660571) (lf 7453232293481722200100) (lf 3959660571) (lf 3959660571)) (lf 114912858300559) (lf 3293449) (lf 134149545558024)) (node (node (lf 10920940896786378424328) (lf 945863685296390186) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 16577716439) (lf 3309929) (lf 7305604284502109274124))) (node (node (node (lf 22541666230281) (lf 945866981952274446) (lf 22541666230281) (lf 22541666230281)) (lf 12550758555) (lf 15638257863) (lf 9297870665461944008728)) (node (node (lf 113809185431687) (lf 134156391399444) (lf 113809185431687) (lf 113809185431687)) (lf 8560226109437932765320) (lf 136905775440055) (lf 115459056738330)) (node (node (lf 15944730714125) (lf 8781532974780047196196) (lf 15944730714125) (lf 15944730714125)) (lf 8781650092566125265038) (lf 3195173) (lf 8560027915313891016712)) (node (node (lf 163831125213227) (lf 134154512842794) (lf 163831125213227) (lf 163831125213227)) (lf 9150562459341049888920) (lf 3539321) (lf 7305676342096147333132))) (node (node (node (lf 92919001391241) (lf 747687700647411732) (lf 92919001391241) (lf 92919001391241)) (lf 178126521466949) (lf 136904835899593) (lf 7895918118056491204636)) (node (node (lf 114908697059469) (lf 1098969578878582810) (lf 114908697059469) (lf 114908697059469)) (lf 1679437) (lf 1040509) (lf 115461874810913)) (node (node (lf 270361) (lf 1108016361223602212) (lf 270361) (lf 270361)) (lf 981902380739748034) (lf 3522871) (lf 8560172030501967134728)) (node (node (lf 11611234445) (lf 1044950575425060932) (lf 11611234445) (lf 11611234445)) (lf 6241820749) (lf 981891932425502760) (lf 1071972169431236620))) (node (node (node (lf 13624270987) (lf 135251070599188) (lf 13624270987) (lf 13624270987)) (lf 127007486189767) (lf 200119438671948) (lf 7822203200455068467230)) (node (node (lf 14429708441) (lf 1107994370319630362) (lf 14429708441) (lf 14429708441)) (lf 990906280989769924) (lf 140204243271902) (lf 6051171642093026263048)) (node (node (lf 30239724216359) (lf 945864784539598886) (lf 30239724216359) (lf 30239724216359)) (lf 1098999269854716114) (lf 3293515) (lf 945833996468731916)) (node (node (lf 131403384971407) (lf 1108016363505303622) (lf 131403384971407) (lf 131403384971407)) (lf 14967070927) (lf 6420178585559972954128) (lf 1098962981003411470)))) (node (node (node (node (lf 882795696314450053) (lf 8560054940210190172174) (lf 882795696314450053) (lf 882795696314450053)) (lf 1499191) (lf 1925351) (lf 7895909108658213191704)) (node (node (lf 7527046286980775231620) (lf 115462277513236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 128107132035271) (lf 13577380161132323209296) (lf 765690004797399054)) (node (node (lf 120407194837147) (lf 1098969579549671460) (lf 120407194837147) (lf 120407194837147)) (lf 131405532717255) (lf 3293453) (lf 7231817306008113594376)) (node (node (lf 11342766217) (lf 7453376411968333201450) (lf 11342766217) (lf 11342766217)) (lf 5973401673) (lf 3244397) (lf 1098962980869193740))) (node (node (node (lf 1188972293469110281) (lf 1044950571801182222) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 8389107741) (lf 16040911015) (lf 9297933715856727310360)) (node (node (lf 113811198828687) (lf 7305649328194964455450) (lf 113811198828687) (lf 113811198828687)) (lf 1663051) (lf 1144050661371723958) (lf 115459727065121)) (node (node (lf 120956816408716) (lf 1098987171735978020) (lf 120956816408716) (lf 120956816408716)) (lf 5436416017) (lf 3162407) (lf 7231871349203642138632)) (node (node (lf 102816082649227) (lf 1108013063091322922) (lf 102816082649227) (lf 102816082649227)) (lf 6107521051) (lf 3416479) (lf 1107978976217088012))) (node (node (node (lf 6198790635083801870468) (lf 115459727065108) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8412670172896167502018) (lf 9150666052579048063144) (lf 7527046286976412385308)) (node (node (lf 114908697043081) (lf 8781415875692177211418) (lf 114908697043081) (lf 114908697043081)) (lf 42336231399437) (lf 8389353531) (lf 115462277513249)) (node (node (lf 1315079681447624741) (lf 7453250308979743342630) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1744981) (lf 3195205) (lf 1098987169856929800)) (node (node (lf 1433647) (lf 1108013064836153412) (lf 1433647) (lf 1433647)) (lf 16980353243) (lf 6346364587667236257808) (lf 1108016359612989452))) (node (node (node (lf 1155085) (lf 1044928579017981972) (lf 1155085) (lf 1155085)) (lf 8486466154191170060422) (lf 1957999) (lf 6420241649148895789096)) (node (node (lf 14429905031) (lf 1071972170370760730) (lf 14429905031) (lf 14429905031)) (lf 990904631520952460) (lf 1056889) (lf 8559928836122088685576)) (node (node (lf 161631833538599) (lf 1107994371124936742) (lf 161631833538599) (lf 161631833538599)) (lf 119311441748167) (lf 3490133) (lf 1107963583054069772)) (node (node (lf 1433745) (lf 135254024732746) (lf 1433745) (lf 1433745)) (lf 17114587351) (lf 7526983229984559317008) (lf 7231862345302922264590))))) (node (node (node (node (node (lf 1138821) (lf 1098968478561632270) (lf 1138821) (lf 1138821)) (node (lf 1384593) (lf 1071984268756762728) (lf 1384593) (lf 1384593)) (lf 106390194915959185433296928) (lf 7379454313390888255504)) (node (node (lf 95118293049483) (lf 115461874810900) (lf 95118293049483) (lf 95118293049483)) (lf 57729259987013) (lf 1648386740299874350) (lf 9298086850338686091310)) (node (node (lf 117659959279750) (lf 1108013062017581082) (lf 117659959279750) (lf 117659959279750)) (lf 61028197556295) (lf 3350935) (lf 765686706262409224)) (node (node (lf 1035927981531652230) (lf 135254024437798) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 122609976631495) (lf 3318163) (lf 909804095509004300))) (node (node (node (lf 1171591) (lf 8781532962685419290638) (lf 1171591) (lf 1171591)) (lf 16577388711) (lf 15638241477) (lf 6346391613663047041048)) (node (node (lf 43433863553039) (lf 127557442535444) (lf 43433863553039) (lf 43433863553039)) (lf 128107132035269) (lf 136905641074869) (lf 108856349040660)) (node (node (lf 120409073901723) (lf 945849391242362916) (lf 120409073901723) (lf 120409073901723)) (lf 122609439662223) (lf 3293455) (lf 1098962980600758280)) (node (node (lf 15637749897) (lf 1107994371393372202) (lf 15637749897) (lf 15637749897)) (lf 16711885015) (lf 3309935) (lf 6272640659568023879692))) (node (node (node (lf 9740205152083657228297) (lf 1099005861957533710) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 1663171) (lf 1908841) (lf 6420178592157042720796)) (node (node (lf 7600842271574581174406) (lf 1107975678621679642) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 120410416455883) (lf 1693423836756377656) (lf 891806189405683745)) (node (node (lf 52228882915343) (lf 1107996570014007332) (lf 52228882915343) (lf 52228882915343)) (lf 14027448465) (lf 3424553) (lf 7231889363602151653384)) (node (node (lf 1053944579064422538) (lf 8560181070686570725444) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 120410684874907) (lf 878296495538143256) (lf 8560181039900245147660))) (node (node (node (lf 7379454317793767399556) (lf 882796790993436692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1630279) (lf 16040943819) (lf 7379472335485979164702)) (node (node (lf 1946361877) (lf 8560172040397571784730) (lf 1946361877) (lf 1946361877)) (lf 114912724082885) (lf 2072701) (lf 5682227753418909384712)) (node (node (lf 125906229502117) (lf 1107978977961918502) (lf 125906229502117) (lf 125906229502117)) (lf 134704738771155) (lf 3211591) (lf 1071972169162801160)) (node (node (lf 11745452199) (lf 8781560015069509140550) (lf 11745452199) (lf 11745452199)) (lf 14832738461) (lf 8043465042451602014224) (lf 909805195020632078)))) (node (node (node (node (lf 106661890015364) (lf 945847190742679566) (lf 106661890015364) (lf 106661890015364)) (node (lf 1491124) (lf 135255903846510) (lf 1491124) (lf 1491124)) (lf 1810649) (lf 6346382606463792283672)) (node (node (lf 112710479126669) (lf 135253084110868) (lf 112710479126669) (lf 112710479126669)) (lf 57729259986953) (lf 9372026984762366017710) (lf 639588115115261964)) (node (node (lf 14496768136) (lf 6272640672762163413028) (lf 14496768136) (lf 14496768136)) (lf 61028197523471) (lf 3178761) (lf 115457847885832)) (node (node (lf 57727112241161) (lf 1108016361357819942) (lf 57727112241161) (lf 57727112241161)) (lf 14430134471) (lf 3514795) (lf 134149813993484))) (node (node (node (lf 1630343) (lf 8560181040999756775438) (lf 1630343) (lf 1630343)) (lf 3825639449) (lf 15369543845) (lf 7526983234382605828120)) (node (node (lf 9961593105864873607183) (lf 1071984262045827092) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 128107132035209) (lf 1135043461982617780) (lf 765696601867165722)) (node (node (lf 981886983952629915) (lf 1107978977827700772) (lf 981886983952629915) (lf 981886983952629915)) (lf 8191291231262545068174) (lf 3522841) (lf 7231862342004387381256)) (node (node (lf 1342104577880981547) (lf 1107996570416660522) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14564368537) (lf 3506545) (lf 8781397853597086302220))) (node (node (node (lf 110510650499205) (lf 135256305942542) (lf 110510650499205) (lf 110510650499205)) (lf 1459212463857270853) (lf 1621361843598065704) (lf 7526983236581629083676)) (node (node (lf 10035389081661512728584) (lf 945847191547985946) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 8634004080183119200394) (lf 136905708437720) (lf 1044928579017981985)) (node (node (lf 122056462254222) (lf 135254024421412) (lf 122056462254222) (lf 122056462254222)) (lf 16174948553) (lf 3309867) (lf 1098971776693911560)) (node (node (lf 3020251149) (lf 8781560013969997512772) (lf 3020251149) (lf 3020251149)) (lf 999920078253801626) (lf 900827138461597726) (lf 1098989369148653580))) (node (node (node (lf 13624254603) (lf 1044926379994693652) (lf 13624254603) (lf 13624254603)) (lf 179226167279687) (lf 8389533773) (lf 7379481342685233922078)) (node (node (lf 5704687637) (lf 945864783734292506) (lf 5704687637) (lf 5704687637)) (lf 121509793849485) (lf 2089087) (lf 945832896688652296)) (node (node (lf 1026919682362613892) (lf 8781532975879558823974) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 134704738771141) (lf 3162443) (lf 135256305893384)) (node (node (lf 16040452239) (lf 8781695123058330501190) (lf 16040452239) (lf 16040452239)) (lf 6376054863) (lf 6198808649475800924176) (lf 6051225688587089690638)))) (node (node (node (node (lf 11074117765) (lf 7305676343195658960910) (lf 11074117765) (lf 11074117765)) (lf 1387141674337476628) (lf 1892581) (lf 7379400274593406222360)) (node (node (lf 7526974222789667537028) (lf 1071965570347876372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 119310502125765) (lf 9372022478413690945710) (lf 891789696731193356)) (node (node (lf 3959676955) (lf 945847192219074596) (lf 3959676955) (lf 3959676955)) (lf 114912858267791) (lf 3326217) (lf 135249057185800)) (node (node (lf 11342766245) (lf 8781532978078582079530) (lf 11342766245) (lf 11342766245)) (lf 16577650887) (lf 3342697) (lf 945840593538596876))) (node (node (node (lf 40133852274697) (lf 8560199055398266290190) (lf 40133852274697) (lf 40133852274697)) (lf 12550750362) (lf 15638257831) (lf 6420223625954293252120)) (node (node (lf 96217938927759) (lf 135255903027220) (lf 96217938927759) (lf 96217938927759)) (lf 8560262138234951729288) (lf 136905775308983) (lf 1044919782924886042)) (node (node (lf 85837127663781805736280084) (lf 1107993271479074852) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8781650092016033906830) (lf 3227941) (lf 1098968478158979080)) (node (node (lf 163831125229611) (lf 135254024470570) (lf 163831125229611) (lf 163831125229611)) (lf 1794139) (lf 3187075) (lf 945849389631750156))) (node (node (node (lf 110511187435657) (lf 765702099425329172) (lf 110511187435657) (lf 110511187435657)) (lf 117111747322053) (lf 136904835899561) (lf 8855148809891132719132)) (node (node (lf 9731956873) (lf 1107976778133323802) (lf 9731956873) (lf 9731956873)) (lf 44535388921925) (lf 8523849819) (lf 909835981346619425)) (node (node (lf 270353) (lf 135256306122788) (lf 270353) (lf 270353)) (lf 117661972979906) (lf 3350935) (lf 7453376393276635529224)) (node (node (lf 95119232770189) (lf 1071972173189333060) (lf 95119232770189) (lf 95119232770189)) (lf 6241820701) (lf 927848737299611694) (lf 134154512597004))) (node (node (node (lf 11476885643) (lf 882798990016725012) (lf 11476885643) (lf 11476885643)) (lf 8486466157489772093634) (lf 200119438671916) (lf 7379535385880762466334)) (node (node (lf 14429905049) (lf 945866982757580826) (lf 14429905049) (lf 14429905049)) (lf 8117504253868195217548) (lf 17114775774) (lf 6272532570977943535624)) (node (node (lf 1324087980348211239) (lf 8560181054193896308774) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1098999269854716100) (lf 3342667) (lf 8559928838321111941132)) (node (node (lf 1071952929991475342) (lf 135256306401350) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 17114587355) (lf 6641539514444890226704) (lf 1107970180258152462)))) (node (node (node (node (lf 9597689991) (lf 8781415869095107444750) (lf 9597689991) (lf 9597689991)) (lf 170428463513655) (lf 1892547) (lf 8043483061248158040088)) (node (node (lf 7527046286980976582788) (lf 1044946171204288532) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 114912455614601) (lf 16175194345) (lf 882783596853862414)) (node (node (lf 102814874558603) (lf 1107976778804412452) (lf 102814874558603) (lf 102814874558603)) (lf 113813078204559) (lf 3326221) (lf 7305604282303086018568)) (node (node (lf 128104447402121) (lf 945864784808034346) (lf 128104447402121) (lf 128104447402121)) (lf 5973401625) (lf 3309933) (lf 1107970180123934732))) (node (node (node (lf 1188989885655154697) (lf 1071972169565454350) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 4228309039) (lf 16577781959) (lf 6641611576436974796824)) (node (node (lf 6420178585566483398790) (lf 945846092036341786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 50033081294923) (lf 1144050661371592886) (lf 1071946878649925665)) (node (node (lf 14765236378) (lf 1107994370990719012) (lf 14765236378) (lf 14765236378)) (lf 7583965201) (lf 3211559) (lf 945847190340026376)) (node (node (lf 837765199746654346) (lf 1099009162371514410) (lf 837765199746654346) (lf 837765199746654346)) (lf 121510733439179) (lf 878285499884830736) (lf 945863683283124236))) (node (node (node (lf 7379382255801213173892) (lf 1044925280483049492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7822338331541218279556) (lf 8855486620552901755048) (lf 7600833263271384809500)) (node (node (lf 14026940557) (lf 1098971777901871130) (lf 14026940557) (lf 14026940557)) (lf 5167996941) (lf 1040475) (lf 1071967769371164705)) (node (node (lf 160531650773029) (lf 945849391376580646) (lf 160531650773029) (lf 160531650773029)) (lf 48933972254741) (lf 3227973) (lf 1107994369111670792)) (node (node (lf 25841409253391) (lf 1099009164116344900) (lf 25841409253391) (lf 25841409253391)) (lf 14832853149) (lf 6420151563962208682000) (lf 135256305926156))) (node (node (node (lf 1206988891270283277) (lf 134151827439636) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 8486466157489704943750) (lf 69826572574799) (lf 7379472340983537303592)) (node (node (lf 100066162573446) (lf 134154512711706) (lf 100066162573446) (lf 100066162573446)) (lf 990906280989720716) (lf 1056881) (lf 8781289765007005958152)) (node (node (lf 819750800968704134) (lf 945866983562887206) (lf 819750800968704134) (lf 819750800968704134)) (lf 135804250415315) (lf 3539285) (lf 738667307118788620)) (node (node (lf 1974447) (lf 8781695125257353756746) (lf 1974447) (lf 1974447)) (lf 14967038111) (lf 7822131135164449013776) (lf 7305649321597894688782))))) (node (node (node (node (node (lf 1138823) (lf 1107975677816373262) (lf 1138823) (lf 1138823)) (node (lf 1974441) (lf 134155989565544) (lf 1974441) (lf 1974441)) (lf 1827037) (lf 7379481334988652527632)) (node (node (lf 112710479093899) (lf 1044942872669356052) (lf 112710479093899) (lf 112710479093899)) (lf 40136939708425) (lf 140203907735787) (lf 9371873826633658515502)) (node (node (lf 1253401) (lf 1099009161297772570) (lf 1253401) (lf 1253401)) (lf 43435743043599) (lf 3482023) (lf 882780298318872584)) (node (node (lf 1384489) (lf 1099005863568146470) (lf 1384489) (lf 1384489)) (lf 135804653068499) (lf 3342687) (lf 115458116321292))) (node (node (node (lf 11208351879) (lf 1098986070747938830) (lf 11208351879) (lf 11208351879)) (lf 3825655861) (lf 15638241445) (lf 6420178589958019465240)) (node (node (lf 43433863667727) (lf 130855977467924) (lf 43433863667727) (lf 43433863667727)) (lf 114912455598217) (lf 139104664330421) (lf 127550328414228)) (node (node (lf 120409073868939) (lf 8560054952304818077732) (lf 120409073868939) (lf 120409073868939)) (lf 131405532684431) (lf 3408145) (lf 1107970179855499272)) (node (node (lf 1044928033423917192) (lf 945866983831322666) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14564384921) (lf 3342703) (lf 7231871351402665394188))) (node (node (node (lf 84122371432583) (lf 1108013061212274702) (lf 84122371432583) (lf 84122371432583)) (lf 1728707) (lf 62129453998121) (lf 6641539521041959993372)) (node (node (lf 7600842271574514024582) (lf 6272640667264605274138) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 129207314784459) (lf 136905775554793) (lf 909820588183601185)) (node (node (lf 10671579279) (lf 1044950573277577252) (lf 10671579279) (lf 10671579279)) (lf 14027432137) (lf 3162411) (lf 7305676339897124077576)) (node (node (lf 1417261) (lf 8781541999571487998020) (lf 1417261) (lf 1417261)) (lf 999920078253867210) (lf 878297595049787416) (lf 1098987170125365260))) (node (node (node (lf 9597722763) (lf 891803990382395412) (lf 9597722763) (lf 9597722763)) (lf 47834058006599) (lf 16040943787) (lf 7527046288075924013086)) (node (node (lf 5704458261) (lf 8781532969282489057306) (lf 5704458261) (lf 5704458261)) (lf 114912724082829) (lf 2072820) (lf 6124949611188743929864)) (node (node (lf 810742502202318980) (lf 7305793449980110340134) (lf 810742502202318980) (lf 810742502202318980)) (lf 121510330785989) (lf 3227975) (lf 134154512564232)) (node (node (lf 11745452175) (lf 1107996572295708742) (lf 11745452175) (lf 11745452175)) (lf 16980353181) (lf 8855121781696298680336) (lf 115458250539022)))) (node (node (node (node (lf 9463472261) (lf 8781397854696597929998) (lf 9463472261) (lf 9463472261)) (node (lf 1523892) (lf 16510779602) (lf 1523892) (lf 1523892)) (lf 1810641) (lf 6420169582758764707864)) (node (node (lf 112710479093893) (lf 909835981346619412) (lf 112710479093893) (lf 112710479093893)) (lf 57730333745221) (lf 8855513644349823500462) (lf 738667307118895116)) (node (node (lf 1269787) (lf 7231871364596804927524) (lf 1269787) (lf 1269787)) (lf 114912858300615) (lf 3211529) (lf 1044909887320129544)) (node (node (lf 57727112224777) (lf 135256306139174) (lf 57727112224777) (lf 57727112224777)) (lf 16577650899) (lf 3178857) (lf 135249325621260))) (node (node (node (lf 13356032135) (lf 1098987170259582990) (lf 13356032135) (lf 13356032135)) (lf 1531963) (lf 16040927463) (lf 7822131139562495524888)) (node (node (lf 1216014783430770703) (lf 134155988697108) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8560262142083443769540) (lf 1117027413064843444) (lf 891797393312587802)) (node (node (lf 981886983818403978) (lf 945863684893736996) (lf 981886983818403978) (lf 981886983818403978)) (lf 8781587041621250719886) (lf 3522845) (lf 7305649318299359805448)) (node (node (lf 1342104577880981547) (lf 1044950573680230442) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 16711885001) (lf 3252619) (lf 1098969577939058700))) (node (node (node (lf 92919001325701) (lf 115459055894548) (lf 92919001325701) (lf 92919001325701)) (lf 178125984563269) (lf 136904835915977) (lf 7600770212876601507868)) (node (node (lf 79724190736521) (lf 8560036932408750424090) (lf 79724190736521) (lf 79724190736521)) (lf 8634058123378647646346) (lf 136905708339416) (lf 1071950177184858145)) (node (node (lf 270367) (lf 8781695104366632828964) (lf 270367) (lf 270367)) (lf 14027399313) (lf 3326251) (lf 1107978975948652552)) (node (node (lf 3020201997) (lf 1098989372906750020) (lf 3020201997) (lf 3020201997)) (lf 990912328639266970) (lf 918841536971112478) (lf 1107996568403394572))) (node (node (node (lf 10403045515) (lf 1071947978161569812) (lf 10403045515) (lf 10403045515)) (lf 179226167328839) (lf 7583932461) (lf 7527055295275178770462)) (node (node (lf 46732801155093) (lf 8560181047596826542106) (lf 46732801155093) (lf 46732801155093)) (lf 114912724033677) (lf 8523735135) (lf 639585915219591176)) (node (node (lf 1026919682631049348) (lf 1098986072358551590) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 134705007206597) (lf 3195211) (lf 6051171644292049518604)) (node (node (lf 96218744414351) (lf 1108013064970371142) (lf 96218744414351) (lf 96218744414351)) (lf 105785658223678075989245982) (lf 6198817656675055681552) (lf 7231817309306648477710)))) (node (node (node (node (lf 13221601413) (lf 7453250295785603809294) (lf 13221601413) (lf 13221601413)) (lf 16443154597) (lf 1925349) (lf 7526974227183351070744)) (node (node (lf 7527046280383705464964) (lf 134153706717204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 128106595147973) (lf 1974385) (lf 115458116427788)) (node (node (lf 87421711769739) (lf 8560036937906308562980) (lf 87421711769739) (lf 87421711769739)) (lf 131405666967695) (lf 3178765) (lf 6125012661583527231496)) (node (node (lf 92919941079177) (lf 1098986072626987050) (lf 92919941079177) (lf 92919941079177)) (lf 9076798002144061571270) (lf 3178861) (lf 8559982881516640485388))) (node (node (node (lf 40134926016521) (lf 8781559984283183562766) (lf 40134926016521) (lf 40134926016521)) (lf 4094124061) (lf 16577847527) (lf 7527046284777389129752)) (node (node (lf 113810124972175) (lf 16510779412) (lf 113810124972175) (lf 113810124972175)) (lf 8560262142083443769480) (lf 140204310192311) (lf 765702099425329185)) (node (node (lf 121506572230797) (lf 7453376408669798318116) (lf 121506572230797) (lf 121506572230797)) (lf 5436465229) (lf 3309861) (lf 1107975677413720072)) (node (node (lf 102816082665643) (lf 8781695107665167712298) (lf 102816082665643) (lf 102816082665643)) (lf 6241869899) (lf 3219847) (lf 8560054939110678544396))) (node (node (node (lf 110512261177481) (lf 882795691481792532) (lf 110512261177481) (lf 110512261177481)) (lf 117111747289221) (lf 136905372803273) (lf 9297870667660967264284)) (node (node (lf 114908697059465) (lf 945849390571274266) (lf 114908697059465) (lf 114908697059465)) (lf 51132458688581) (lf 8523849787) (lf 1044943972181000225)) (node (node (lf 1351717) (lf 7231889380094826070054) (lf 1351717) (lf 1351717)) (lf 119860996235458) (lf 3547567) (lf 945864782526332936)) (node (node (lf 11611185293) (lf 134154513055812) (lf 11611185293) (lf 11611185293)) (lf 14832853205) (lf 5756068777307456864272) (lf 135254024224780))) (node (node (node (lf 13624369291) (lf 909820588183601172) (lf 13624369291) (lf 13624369291)) (lf 7896134315035445444742) (lf 200118633070636) (lf 7527109338470707314718)) (node (node (lf 14429708423) (lf 1107996569342918682) (lf 14429708423) (lf 14429708423)) (lf 936861435992506508) (lf 17114710238) (lf 7231763262812585050120)) (node (node (lf 161631296618535) (lf 8781541983078813581350) (lf 161631296618535) (lf 161631296618535)) (lf 1761367) (lf 3391829) (lf 8781289767206029213708)) (node (node (lf 1433773) (lf 1044950575827714122) (lf 1433773) (lf 1433773)) (lf 14967070879) (lf 6862900443329807499280) (lf 6125057700878335901710)))) (node (node (node (node (lf 1122439) (lf 1107978976351305742) (lf 1122439) (lf 1122439)) (lf 1499303) (lf 1925315) (lf 8855139800492854706200)) (node (node (lf 1171471) (lf 1071967769371164692) (lf 1171471) (lf 1171471)) (lf 128107668906183) (lf 132507124957392) (lf 115458251431950)) (node (node (lf 120407060603019) (lf 7231889378995314442276) (lf 120407060603019) (lf 120407060603019)) (lf 131406606491851) (lf 3162383) (lf 945840593270161416)) (node (node (lf 11342749833) (lf 8560181056392919564330) (lf 11342749833) (lf 11342749833)) (lf 5973385241) (lf 3342701) (lf 7305649320498383061004))) (node (node (node (lf 1188989886728896521) (lf 134154512613390) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 466977) (lf 16577781927) (lf 7379481339386699038744)) (node (node (lf 7600770206283894702214) (lf 8560027925209495666714) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 181424653697099) (lf 1117028512710705334) (lf 765703198936973345)) (node (node (lf 120956816408716) (lf 945866983428669476) (lf 120956816408716) (lf 120956816408716)) (lf 14027448525) (lf 3227943) (lf 8560036922513145774088)) (node (node (lf 1053944579064430763) (lf 1108016361626255402) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 121510733439131) (lf 878288798419763216) (lf 8781532961585907662860))) (node (node (node (lf 7379454313395251101828) (lf 1071946878649925652) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8412634141899923931268) (lf 9150634525732254580904) (lf 7527055294175667142684)) (node (node (lf 14026940553) (lf 1107978977156612122) (lf 14026940553) (lf 14026940553)) (lf 44535388872717) (lf 1040443) (lf 16376283169)) (node (node (lf 160532187643941) (lf 8560054953404329705510) (lf 160532187643941) (lf 160532187643941)) (lf 51132995510293) (lf 3293509) (lf 945866981549621256)) (node (node (lf 61026049810471) (lf 1108016363371085892) (lf 61026049810471) (lf 61026049810471)) (lf 14832804045) (lf 6862873421732043227152) (lf 738668406630416398))) (node (node (node (lf 1207006483456327693) (lf 135251339067412) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 1646665) (lf 62129856700463) (lf 7379481348182792060968)) (node (node (lf 117658348617862) (lf 135254024339482) (lf 117658348617862) (lf 117658348617862)) (lf 1695823) (lf 3187075) (lf 1107963582785634312)) (node (node (lf 1035927981531660455) (lf 1098989370893484070) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14564384979) (lf 3424599) (lf 747674506507747340)) (node (node (lf 1417385) (lf 1108013065238806602) (lf 1417385) (lf 1417385)) (lf 17114587343) (lf 8855148803294062952464) (lf 945846091231035406))))) (node (node (node (node (node (lf 1597575) (lf 7231871352502177021966) (lf 1597575) (lf 1597575)) (node (lf 1974417) (lf 135255501193320) (lf 1974417) (lf 1974417)) (lf 1827033) (lf 5829873772398985314328)) (node (node (lf 86321394720901) (lf 1071964470836232212) (lf 86321394720901) (lf 86321394720901)) (lf 57729796874311) (lf 140203773485263) (lf 9298239972726016966702)) (node (node (lf 10330573028833030774804) (lf 1108016360552513562) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 61028197556239) (lf 3514795) (lf 891787497707831304)) (node (node (lf 22542605918217) (lf 1108013062822887462) (lf 22542605918217) (lf 22542605918217)) (lf 14967038163) (lf 3408225) (lf 1044912086343385100))) (node (node (node (lf 13355835527) (lf 1107993270002679822) (lf 13355835527) (lf 13355835527)) (lf 3825655833) (lf 16443547845) (lf 6862900447727854010392)) (node (node (lf 1216014782356914191) (lf 16376283156) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 128107668906181) (lf 1135043461982748884) (lf 16509050900)) (node (node (lf 837756402579759242) (lf 8781415881189735350308) (lf 837756402579759242) (lf 837756402579759242)) (lf 131406606491791) (lf 3490065) (lf 6125057697579801018376)) (node (node (lf 1400875) (lf 8560199070791429079082) (lf 1400875) (lf 1400875)) (lf 14564368585) (lf 3441009) (lf 7305658327697637818380))) (node (node (node (lf 110511187370119) (lf 1099009160492466190) (lf 110511187370119) (lf 110511187370119)) (lf 1613893) (lf 1621361844068098088) (lf 6862900449926877265948)) (node (node (lf 1187857) (lf 7231871359099246788634) (lf 1187857) (lf 1187857)) (lf 8634058124478226456770) (lf 136905775456473) (lf 115460129767457)) (node (node (lf 122606218076303) (lf 1071972171041849380) (lf 122606218076303) (lf 122606218076303)) (lf 16174948557) (lf 3195179) (lf 945849389363314696)) (node (node (lf 24741897609229) (lf 1107994373138202692) (lf 24741897609229) (lf 24741897609229)) (lf 8191345281055680184474) (lf 878304192119652376) (lf 1107994369380106252))) (node (node (node (lf 10403029131) (lf 909818389160312852) (lf 10403029131) (lf 10403029131)) (lf 1468220762757857351) (lf 15772246187) (lf 7600833264370896437278)) (node (node (lf 3557007381) (lf 1098986071553245210) (lf 3557007381) (lf 3557007381)) (lf 121509793849541) (lf 16980541660) (lf 7305541231908302716936)) (node (node (lf 1026919682631073957) (lf 945863685027954726) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 134705007206611) (lf 3293511) (lf 135254024192008)) (node (node (lf 16040452267) (lf 134154513072198) (lf 16040452267) (lf 16040452267)) (lf 1826911) (lf 9297843639466133225488) (lf 134149948211214)))) (node (node (node (node (lf 11074084997) (lf 1107976777328017422) (lf 11074084997) (lf 11074084997)) (node (lf 1523894) (lf 1108016365787005032) (lf 1523894) (lf 1523894)) (lf 1777873) (lf 6641530511643681980440)) (node (node (lf 112711552966797) (lf 115462009045012) (lf 112711552966797) (lf 112711552966797)) (lf 57729259970569) (lf 9372026984762365821102) (lf 765688905285771276)) (node (node (lf 2080612379) (lf 7305658340891777351716) (lf 2080612379) (lf 2080612379)) (lf 131405666967755) (lf 3227913) (lf 1071931485487005704)) (node (node (lf 10920940896786378440712) (lf 7305793452179133595690) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 14967038151) (lf 3211625) (lf 6125012663782550487052))) (node (node (node (lf 1122313) (lf 1107994369514323982) (lf 1122313) (lf 1122313)) (lf 3959775259) (lf 16577798375) (lf 8855148807692109463576)) (node (node (lf 87420906365067) (lf 135255500324884) (lf 87420906365067) (lf 87420906365067)) (lf 7969930299079227113608) (lf 1135041811574325428) (lf 115459055951898)) (node (node (lf 981886983952621706) (lf 8560172045895129923620) (lf 981886983952621706) (lf 981886983952621706)) (lf 8781650092566125297806) (lf 3178789) (lf 945846090828382216)) (node (node (lf 163830319906859) (lf 1071972171444502570) (lf 163830319906859) (lf 163830319906859)) (lf 16711884953) (lf 3449251) (lf 1107976777193799692))) (node (node (node (lf 110511187370117) (lf 135250265194516) (lf 110511187370117) (lf 110511187370117)) (lf 178126521434181) (lf 136904835915945) (lf 7822131141761518780444)) (node (node (lf 9731956877) (lf 8781397861293667696666) (lf 9731956877) (lf 9731956877)) (lf 8634058124478159274122) (lf 136905574121688) (lf 134151827439649)) (node (node (lf 270365) (lf 1108013062688669732) (lf 270365) (lf 270365)) (lf 120410953392339) (lf 3506485) (lf 945863683014688776)) (node (node (lf 11611234469) (lf 1107996572161491012) (lf 11611234469) (lf 11611234469)) (lf 999919527894007962) (lf 954870333990141982) (lf 1044950571666964492))) (node (node (node (lf 11476787339) (lf 134151558971412) (lf 11476787339) (lf 11476787339)) (lf 118211393167559) (lf 8389238829) (lf 7600842271570151194654)) (node (node (lf 12282224793) (lf 1098987171064889370) (lf 12282224793) (lf 12282224793)) (lf 121509793800333) (lf 140204310388959) (lf 5682236760618164142088)) (node (node (lf 1368103) (lf 1107993271613292582) (lf 1368103) (lf 1368103)) (lf 990910679573217476) (lf 3244363) (lf 6272532573176966791180)) (node (node (lf 131403384971431) (lf 1099009164250562630) (lf 131403384971431) (lf 131403384971431)) (lf 14967070935) (lf 6346391609265000529936) (lf 945840593672814606)))) (node (node (node (node (lf 13221798021) (lf 945849389765967886) (lf 13221798021) (lf 13221798021)) (lf 16376045732) (lf 1876163) (lf 7600761203478323494936)) (node (node (lf 7527046286980976582794) (lf 135253218344980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 110514274869385) (lf 7584211049) (lf 1071933684510367756)) (node (node (lf 102815008792731) (lf 8781397866791225835556) (lf 102815008792731) (lf 102815008792731)) (lf 122609439695047) (lf 3244301) (lf 6272586614173472079880)) (node (node (lf 128104447402149) (lf 1107993271881728042) (lf 128104447402149) (lf 128104447402149)) (lf 5973401685) (lf 3195245) (lf 8781343810401557757964))) (node (node (node (lf 40134926082057) (lf 1107996568537612302) (lf 40134926082057) (lf 40134926082057)) (lf 4094074925) (lf 16040911047) (lf 8855211858086892765208)) (node (node (lf 113810124955787) (lf 6125057707475405668378) (lf 113810124955787) (lf 113810124955787)) (lf 8560262142083443753096) (lf 1144050661371723990) (lf 882795691481792545)) (node (node (lf 10537353356) (lf 945864784405381156) (lf 10537353356) (lf 10537353356)) (lf 7583965257) (lf 3326245) (lf 6272640657369000624136)) (node (node (lf 102815948431499) (lf 1099005863836581930) (lf 102815948431499) (lf 102815948431499)) (lf 6376087627) (lf 3244411) (lf 8781415867995595816972))) (node (node (node (lf 110512261243017) (lf 891802890870751252) (lf 110512261243017) (lf 110512261243017)) (lf 125908377182341) (lf 9150666052579048063176) (lf 9371657643955939688476)) (node (node (lf 9731940489) (lf 8560054946807259938842) (lf 9731940489) (lf 9731940489)) (lf 5167996997) (lf 1024059) (lf 1071965570347876385)) (node (node (lf 29140078370853) (lf 7305676356389798494246) (lf 29140078370853) (lf 29140078370853)) (lf 119861130453186) (lf 3178821) (lf 8781541966586139164680)) (node (node (lf 95119165653132) (lf 135254024683588) (lf 95119165653132) (lf 95119165653132)) (lf 14832853197) (lf 5829855753602429288464) (lf 1108013061078056972))) (node (node (node (lf 13624500363) (lf 115460129767444) (lf 13624500363) (lf 13624500363)) (lf 8486430125394151096454) (lf 200119438377004) (lf 7822257243650597011486)) (node (node (lf 14429905055) (lf 1044950572606488602) (lf 14429905055) (lf 14429905055)) (lf 990906280989769868) (lf 1056893) (lf 945833996200296456)) (node (node (lf 161631833489447) (lf 1098987171870195750) (lf 161631833489447) (lf 161631833489447)) (lf 188022797303895) (lf 3473749) (lf 1098956383799328780)) (node (node (lf 1433769) (lf 134154513104970) (lf 1433769) (lf 1433769)) (lf 14967038159) (lf 7379409277394614468624) (lf 6272631653468280750094)))) (node (node (node (node (lf 11208302727) (lf 945863683417341966) (lf 11208302727) (lf 11208302727)) (lf 16577388711) (lf 128658297356482) (lf 9297861658262689251352)) (node (node (lf 25840603766799) (lf 134153975185428) (lf 25840603766799) (lf 25840603766799)) (lf 119310502125705) (lf 136905641205973) (lf 1071934784021995534)) (node (node (lf 120409073885339) (lf 7305676355290286866468) (lf 120409073885339) (lf 120409073885339)) (lf 122609439694991) (lf 3211535) (lf 8559982879317617229832)) (node (node (lf 15637749925) (lf 8781541985277836836906) (lf 15637749925) (lf 15637749925)) (lf 14564384981) (lf 3211631) (lf 945846091096817676))) (node (node (node (lf 1188989886728962057) (lf 135254024241166) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1614019) (lf 15503777959) (lf 6198817663272125448220)) (node (node (lf 7600842263877932630150) (lf 8781388854094412939290) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 181425459003467) (lf 1144050110474928310) (lf 882796790993436705)) (node (node (lf 14765236364) (lf 8781559996377811468324) (lf 14765236364) (lf 14765236364)) (lf 14027448521) (lf 3309863) (lf 1098969577670623240)) (node (node (lf 1053937981860438154) (lf 135256306171946) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 122610245066955) (lf 878287699444989976) (lf 7453376395475658784780))) (node (node (node (lf 7379454317793297612932) (lf 135250936365076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8412670170696942895236) (lf 9150666052579047833768) (lf 7600842270470639566876)) (node (node (lf 936828446616682632) (lf 7305793443383040573466) (lf 936828446616682632) (lf 936828446616682632)) (lf 51132458639373) (lf 745531) (lf 5239505895649074839560)) (node (node (lf 160532187676709) (lf 8781415882289246978086) (lf 160532187676709) (lf 160532187676709)) (lf 1531274456747122708) (lf 3342661) (lf 1107996568134959112)) (node (node (lf 61026049810447) (lf 135256306384964) (lf 61026049810447) (lf 61026049810447)) (lf 16980353237) (lf 7526956208386795044880) (lf 882783596853755918))) (node (node (node (lf 1207006484530069517) (lf 891820483057057812) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 44535120453701) (lf 1648386740367253550) (lf 7379535391378320605224)) (node (node (lf 117659959279768) (lf 8781695098869074690074) (lf 117659959279768) (lf 117659959279768)) (lf 44535523139655) (lf 3219847) (lf 738665108095533064)) (node (node (lf 1035923583082487942) (lf 1107996570148225062) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14564384967) (lf 3490135) (lf 882782497342128140)) (node (node (lf 1417361) (lf 1108016363773739082) (lf 1417361) (lf 1417361)) (lf 14966972575) (lf 9297870661063897497616) (lf 8560027918612425900046))))))
set_option maxRecDepth 524288 in
private def p22617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c0d74b79851609aa5bbc2bd05fa09dc13e8b4c96eb005c21581c516ea06140b44b7585a211b412e827d089129161828a4505792dce13e826a96e301b45b7c14515e12db61f2813e96d70bbc1304b69819201fa5b3c1c916c12d9610884ac96c70a141354b61831a056a5afc5190a952d7613e824c96b706bc5acca6502b52cb60ec84950919293e52782bc95df156c2c684768b6b019c00a85b3847e002a238c4e3092a11c22d7c42b04c116b60e582db08ed166615e827d05a209722c5c2410b15016e14b802100b5163e16d82bc8aff06c4116857e8b1700ac55c4583842208322bfc20d0422057a2aac30504d913e603a8b2c8267053c09944c389f2130a083c151020d14b62aa852c8aa7162c2bf451b8aa6146a289c5530a2514662c185188a23160c288457d8b5e15f22c6c5ad0b31145e2d685168b1316d42c7450d8b6a14322c3c5b30b19100e2c484028b0b161c20143ed8b0a0fb22a6c23f0a99032e0a980ca8b5700542d54ab584862bba553c02b15692a8611f8aa095370e9c5534a8b80262a2a27dc23f1535097611f825c8597090c165425b847e096a130c23f04c10d4e122835286a309141a8433789f60cda12cc23f04b109e6120827884eb090413a4277848209da1aac24506a90b1e12182c6859f090c16742c984860b22166c24305992a3603b8a8c8a8716bc2a14b57828a02f25aac437064a2d4e013827a96a301940668094969f06240bb4b0180da2c02199c1e103be255a196c33308120cb25a6c2d704992d2e2b682c0969309a45a3c5630a612d16039823103852c4e0148b1296870b045a0c3b306af09141ab4b3f958e09aa521ca4305812cf60148102967707b4012818295932b241344b39958e093259ac46716692af60a28abc966f003455c4b358486107a599c21906ea2bfa548ca9102f1148e2c1852296631a142688682960b08645824b2f831605da596c3c3059d2cae0c5867c965309b4593c5630a8d2c960268100964708c45864b2184da120458fc5a10ac92c7654281788b4316b42d04b1b942e156258cc3b9148d2c5e1dc82c0961f008c5874b158b5a16842414b13843a040a588c56704d92c3e0a28102961b08841074b0b843a083a584c54703652c1e0088a62835b06b4582c22d041d2c0e26a84d314f52c0601181450189167e2da859e95ff29d40bc4afd802605a257dc00d14c5168e141824c80c706540b4406180c6000403042b38a76168a158c2b1081e0aca57cc00d0271139e1a283d70821126627d8498894b12941ef84e695ef040c07f801d02150bde202840905ed2bd61d083f715e70cfc2084af1804602ea577c06b05912bb62a081768a0b14141274aeb80d2002a574c42d08b116ae174806b0125149e2d5858b0a4d2b9e2108ae5885e107a571c24100220a5c12e4ae188620ada56fc25305f528861208a208af308bc0d8455180e2002a283c5070af11426284855095a301c45684add80ee002a56dc32f04f52b6621484a895af01ac0054ad5885205aa569c24d15832b040ae4a2d80de28b2294c5090a512b46012800a8b530934282cac102b5118628285a888bf1184209845e959f06840b44acd80ea002a565c26b1593093c563c5570ac114be563825089fb13f4297815e958f157c562c53702bd2b0e52c8176958314d42aec5830ab914ae284852a892301b4519448f892210642474abf8462083a55ec06d025d2aee0a281289573019c0054a5185b2294255bc03d14e714e4285c5b30a1515062a08a7304d52ad61c5827a956700ac13d4ab180da002a557c3fd08212ab6090814a84f7090413d4aa7868a2a9a555c11b00152aa60338094954f094c1574aa587e21042551c3a706e10a4e11f833f07e22a84149841105860e9c1304aa187aa0f5c1304a9f892e1202149c33f0526104212fc23f04bd0a4e149832a8b73019c04845758b7215d254ec3ad09992a6e211825e95330af42b8c57103612a5e2908564952b1194549c435083d2a460568a8f8a7a14862d68520951b090c23382ce84e7090413944f789ee13ec23945b78b5a16da545c06903a60242544c429083d2a1e2a285958b661652542ca6d04d1159e2c185668a930dd408145018a021522541c1db03652a060ba8a7f82ba296652b85388a9b019452c45038a06153253ec54d049a140c2af4a7b858215c40d94a79948609a253bc5030a8129d62a0826d14e7140c2b4451f8b6a147a538c38b0056040a537c00f02d129b62b385830a7d29ae0088a2c8adf16b42b745378a0614da534c243002a0ba41304a6782be299652b854494c700740054a6183ba06ba52fc18902b929760f0817894b70a0c1344a59802a002a52bc5b30a5d14562d9851494ab019405f4a538a760b02528c2bf149f28f412645718a9614ee2c1857089ff077451b8a1482e713fc29d8172949b28e41074a4b80ca009c0054a498606291e1608a4584da290e2b1856c94830b5c51fc2bf04a228f62b585578b66155a51dc18502e928e610c8178946f151c27f853b02e928d60328a338046002a098c131010128c6006841d145f0194516c01b001528ae032800a94530b5c1284a27943206ca2b1c5b50ac515262a481b0944b16b42a44a23883a28861c58356943f077450eca15143705e450cc547142f16d429d4a1583ba06ca509c1dd02f10cde19b84450931) (q (ReplayFast.packedGroup 6 0x884105482b9056210418188329a63106420982e304ba0cfc1654d2f87e613d2696c38d06ad34ae1c4835699eb0c8467a4d299792120a693c36906a9349621084c508ad348e21084c508b1348618381df173515f62ba835e8807100c2be83769a3f00a40c04d1d81c2216268dc3db027534660e3815a9a2f106c00d8ab08c93053c0a9814d0bd2014c324407b829e054c03d4d158756042a689c465091932762338c9c811f023c6574d118946133a1b6c36b06da10420e1c46503e2070a687c279067e09ea686c2cd067a0b3a685c01104b534260e582db0ae1341e09182329a0b0a3c0c68b610892340e2c4853098370a5c60d4abb80062aea680c40109e533fe10a84ae99fb003c5164cfb87860d5a5b5c01516d533e617482c895c3101c204827b15c209d267bc16d03fa2b52627c303189e2e3a63fc33d18ca0d5c63f835489f70d8427d4cf588c60b3a517c00d145d33ce2178b8099e309f40c2845c984f061c6138b9694b329640ad4cef850a061c2d44ced898a12a22b8c571057d33ae10480fa99d31084673c4c508b90f1e2ab8a57049e03b40ae40c387aa0fbc1e340c1818200140614ce580da051455e8ce3824e33861ed813e99bf0a84010827699bb07fc02c4a5b8616296a66dc33b0931336600e810299af052c66ac38707ea0d5a669c41917fb2ff40c14cd1874e0e7c13c4ccf8aba1642666c07106360b2a25ac27b096a123a665c46306420b2a664c3f106612f6600f842517b2018e0fa8062998f10040a54cc587b213a2661c00102c205fa660c1bf000600140bf841302d132e60e98cb9037d300e20282fa95e70fcc2794493891207ec24945af802e10ac2d782cd18060e9c1f883d515e532461f78c90997f125c23a4cbd85b2093265dc3fb029532e60fb8afc996f01cc0e04cb583b206fa659c465037d28f616c8a3c9963119c0fb81be995f0f8c09f4cad8a1a15641274cab87c204fa28ec5150a3932a6147824c994f032401e4ca587ba1042651c393020132860cb843302d200040c04c9f805a09ea64ec07705950be603181950826060217ac2f9081a0bd264dc3fd09e93266289855e992f0a141264c01887e3002641cc83089532561f88c9387ee0d5a648c3a109cd323e18382c0991b1194197411f823e04ea645c07708ce10fc016817f191307f40df4b4b8a3e2d2a61cc4671871321e0cb843308b909be137832a982710ec6094c8584d2320e2b385909903007455c4c7f873e31f61fb841098f700042b1850d142e09ac01f817706ea041410c810098f30b5c15e4c778966132a63ac3a3099931ce2168b9e98e30e341a944b587f212d42794c6f88ce07fc0df43af875e042a636c18b089630940bb4c6b801a04fa609c02b182531a61fd8aac96bf072c5e78b5f035d319e1d784ce98cb0f5c1ee835498c702640ff809298c32c9c1344c5f8a6e057262ec2d105fa0b2a62dcbbd02bd2b06560824e98b30c6c1674c5783962a621e3c34f078d31560c5817498a7005c0b44c51801a2f92627c3b9148530b611f8c2c96af01b45ab4c4d845e06ca625c073025d31261dc822f14f5311e0e58b9a988b04ec04b4c4383920b5c2d44b51801a2d42620c53b0a6928f651e8a28987f163423a4c3d80362f8a61dc07507860b325cec1b3173a02b261cc077038130de03b81c294f30c1453c4c35805a09e257ec1d315f9018e0078062986700ac13b4c3188ca107a617c18902e930b600b800a98570bf457f4c298312056c613ca5902e9309653b859298470864108820a97372e6c15e4c218786288260fc04b017930760f081749837008413c4c1983ba05d25accb590361305e0368c15828a02ea043c06d024e021c05d4c13872609ea608cac302b5303e1818a7994f20af2606c5130ad1302e0ca8c09803e05fa59cc2831671301e563826896732ce413440df800a000c06f805f8406017a602c3d50795300e00b825c980300b40c14bff83e600b45fec1f703012fee1d3839f04e52fe613e845a943b0834105822d043228725fbc0c517eb07e405e4bf3843a05ea5f8c30305792fbe28d857297db0e940854bbf86b22efa5f5c35906a52fa617e826c97670b5c5d94be781c221aa5f2c24515712f8e1228ab097c310dc13b4a3b835e071451d816897bf0b6c16b87a497b310cc5ec4bdd851609a25edc30505792f660cb817e97af0a3c5a64bd58ade0afa5e9c21504152f462b58557145128ae0098a2a979f072c03f4bcd83ba077c5e687fb004a243a5e6c02d004e1fd25cdcb9b0ae52f2e20982769793140c2d24bc786062f1616083b306ae2f0e1ba8b8e97830d645144b9385522e4a04dc35906a9025e04d8003012d21fe070887e977f0ecc1aa4599860a16625dec5010a652eee070885a8b3316641344bb981c221525dbc38706ad2ed60ed8a4d15052ece15f8baf87662eba5d8c37504d52ebe1aa835904a12d061ba8b40975b10b420f4bab84fa09725d4c3a106a52e9e1b28354974b259c0ed881e97470da41a94ba1892e11225cfc421083d2e76291854a9737140c0d74b99852209da5cbc18702b52e560ef81ae9727004427d4b91867a09725c4c43117112e3e181826c949b08b45264b8d87660b025c5c1db02f12e2614a8278970f115c5c2c3a309952e0e2168b81847e108c20f4a3d947a0af25bfc1c90afd2df6141826a96f7) (ReplayFast.packedGroup 6 0x13560ff820302c904ae15f8bef00f9048612286a10242082407086ab190213541ab812b06a91356110820902a2053c1e083bd09e604fc32380f701de0d4c3088621094a135430f4647841205440a7814d0c0e195c32380f309aa0d4c2528654825703dc655812a82431a8409080e10d5538ce022800a824308341228c81024238cc092813f19c20f841aa4e3786ce0d52719c14501ee38cc1ab412582a2053c0a9814d0c0e01242f44121803a09140a8814f029a298c5558121024a181c079835689a705440a7861b0c3e134c3104a878836001c5fe41af950e06ba68fc2231a3d05b6218841e82d705ac0fe816c9c6b0f541f984109503061c54041a381ba068c15580609c67048c66b4e318fde0ee44184e2f91c20ee44e44e2d805203ea715cd8506a9385e6b28e169c5301dc23381be9c4f0f5c1e54167842a10a40b34e25844212fa07fcc71071a088466c8d1501fd388e21a8d12998333041e64e2185c635ca0c9c1e3032533061e483d71939064e0c98cc099870f8409d4cc1839e330420c841519852fce0148bf29c3f08c403981ba9983073c0f18cc09c3b000467bc21519ed0f1e2858187078e00fa650c3530002109c648417d832e10cc65081f502f9386e08580fa9c33106463fcc7f0599385e1cf82ce9923324412f4e1585b20afa648c26119220d52709c3f306ad329612f825d073e3292708c2e904b9264e4c981e112a9383e0e6815e9c1b33142574e0b886210ec4dc4bf988422fe2676c42119d937f62108dfc9b2310e46c84d8d80d2363269ec0691a79016e008805a853b10c414e4d6388c6358a6a9c4311aa5353e21d8d4e9c130034066801b00b9381e05683b3045a05040974add84862b72525c2411495381658d8d349be70bec1644de7831230426d3c077082a104c0f88321037e08046894cc382ce330c0b44cb980d232e25fcc42f0542379a568c24315a12d4e18d8b52963f37cc5fc4a9f953e2c7c1344bf98ac6285c1348bf902e932d61418cb50ace15746d34e03838a13f26bfc2111afd38060e48e009473077451c4e0185ae15c26ffc463152537f626284a6996b14d429f8cb49bf710bc59a4ce7830a339a6fcc3f909e137de1a682b697f306145fc4df583b620ea6f9c495090137c653b8a5c9bdf06140bb4ded83be06ca6f5c2e1049935de6bb815a9bd30fe427a497d92fa118c4c44c9b993612da6bcc2111af1379e2628de59a4a378e102845c96cb13045b24de187c2318a6efc2d10591377626284ac9477077451d45538aa6153a6edc4c5096d37661dc82be981712b457f84a880c7018c6054dd7864a337a6eacc75094d374e6b283509793077450a8bc9090137462098393097916c628485b09b9f072c3d04a87950e11d26e6c1c9035d2f465e88c789a07340c5d0452d8a5a15ea6e5c323062610426e4c55d0a762dda65ac1891969333e6678d9c9b8f30fc1284a598312077452c4dc5912a10844484dc392ba10844b04dc1840e081402e4a43860a290c2aa4841892e21026dfcdc1084a36fa6e0c8bd084223026dfc429120136f61f584029b77146429a4db9913e108444d4db7839606c26dacdb5129210945024db5885210844a24db3839a2b126d8cdb113aa108c5024db18842109c4e84daf85c207340404dad8312346252cca59185d36ae17085a282b3295c0ac4c07850a301a6bcc4e31af136a614185690abe369e1348c5d0b452c860ef830b16413696260844a996b056c65a8c2e9b47368c44484231159368e21084271109368654b80a69b3f105420984929b3b06245d04c07980e325a6cdc2830e61366614282688b530a3c0c685a89aef35dc23a4d97880a10341944c3f987e156a6cac285159121062408841185d1cee0c4818d0e75364e1418a570aae161c0ad85a308da11226c8c1ef03050dbe1cf836e9b1f024404a83e3027536360e881c09b170fc460246f98312061c37c4d8980d63504208830d0595361e07b81269b0b0e7c1b94d8385960fc41e44d81843e05f26bfc18502b935f620683309af70d241784d7982be11dc6bbc58d0a65036606c80949a830b946a04c7d88260de46688352859f0b3c6868c7c9aeb101420383729ae71034207837298a3007c6284d7186a60d5c1ea83729adf0874105445188a212f26b6c21f041535ae0ee8c2e9ad308bc50a4d67845a08321bfc285049d0a76015829d06fe09e26b2c3d507ba0b326b1c06b061e0b941654d61820a00fa6afc37d06a535761428aca9ab7105c57d4d59830e2e5c0ba8cb5838a32d263fcc7f059d355e1d483529aab0f542084d5380420a8413c4d51846208326a7c3931a9b00ac13c4bd597aa156a6a5cbb106a535260e48c5a9a8f130425e4d458632304a6a1c285030e2b026a0c2eb082134fe2c6855a9a7b07440f381be943b077450e40878002021a25ac437096933de2148cf6996301dc6584c6f80ee31ba2d7c5af059532060068c809a4b10bc6924d23885e348a67fc42919fd13ee15384fa99f301ac67c42f9803e0be2650c425194134ee0e581ae990f10946434d398462312a27cc24509f134ce2338d329a230ea468841c380de070a64fc43f193d337e2188cde986b10fc61a4c77874631da61bc467186d34de1f284e89a6b0a3c1274d3380ee0b3257fc3df09d10f3e18581e115fd0f361e78405079921062d0853c9067))) (q (ReplayFast.packedGroup 6 0x11ac31b408382a2054c05985d880b3020c04281f903ee016206fc117026d0216042800a811f022c2e48047034e014c00781d6811703bc0224053808a03bc00e800d02a2054c02980cd00ca16ec005405381ae014a042c5c303521712041c5c70015014e00e800d008a011c0a881530b76187c02c85d903ee176c0d485dd022e331c0a5800b040a0fd41ff808500d6179424785e30bc2177c23e82bb0db501160a88153029a01142eb80d702a605340a880450bae06f4045800f008e054c0a68151008a175c2e0808303f218940d480530c4d022e0a9814d02a201142eb804703fe07e431186250352189c0458011009631ac09c8caf0c520f8431582490c59022e041814d02a201142e08053803a2aaa022c08b1956011404780530116037c6578d0a81bf04fc07983e307b60d440ff814d0cc619943688668808b023c02980510092022c0798047038a011409f8caf19c20f84685835101be05a421486dc81bf053409c820901bd01160478051009207140b28053008a022c0418047029a04fc65783e11a1604e40dc811b01bf07e409e80df04920482047c08b02a6053404785f1029a054c09f8caf03f60f942fc85fd08d617fa047c01d011603cc041804702a6053408e85f7009e023a08ec13f07c232bc13e8d0b029a054c09f8ce107c217ec1a881b6811f05340a980f30b7a2aac2fa81a905e617bc03a811d011e04fc2fc83e106a21a5416d86d8811700740418067001a035c179408382a60534041801b011611b409b80cd017607d42f7446d8106071409d813707c62d42179c153029a16f400541b9838a0534024805100a6059412d813903720bcc12485cd00150bce2e7800a8373172c005413d8ce606a433541398d22071c35b41218cee06a433840df8cda06a433a40b38392072c346408b8106019409b4089885605a2041c089026e054c0a6808b0bf2021400680831b1d022e0068153029a020c2f7808b008e037c2fa82090be603cc09d80b307c20f6c2f88351024217b40b281570d7104860a9814d0bf60b4402b81990bee096c124869b03b61afa06fc083008e05340a985ef035217c4059c14d02a617bc0fd846d0bf9020e0a9814d03fe16f409b800d0106298a045c14d02a2054c2eb808981ae04da023c121008e0224039806900de022c059814d02a2054c2eb8005000604e406f840d027904e60a6815102a6175c103862f00aa3374311813d07c611b431540b381160484044806f00d201cc0a584050271022e090808900de01a40398077008e05440a78153029a181c2ea8cc70296081c310840508120fd41ff861d01be186c30b847b03f2123c34f86db060a0aec36b8615052e0bca044c04702a2053c0a9808b0baa034c059814f02a2054c023808b0baa16fc044812101ee11bc00e8c810016004402581b9029e05440a985d5024607fc269834303f231bc64681be89a7053c0a886130c32185c546827504ca0bd434986d305b61852237c40507ea100427484d28167053c0a88153008e022c2ea80d7011203dc0a7815102a6011c04585d50b7e04840598cc70296081c00e862107fe18740ff81f90016185c23d860b091e003c34b81cd0d7502ce0a781510c32054c2ea85bf003602cc05a8a2d18de185c008804b05ea184c13a864b0c29022e237813701ae022a237c08b0112048408b81b983f206e2045c089008e04840a881530b76022c2f38631145a28bc008846e8c6318c400681368c63011c0a881530b76298a2f3c121008e0224045801d02a2054c2dd800b00220034237814b080a2be2237c15102a6176408b8d371872179c17a846f0bbd022e023808b0b93007430f408b82a2054c635808f07ca08042ef85e708d61792044c151008e053c0a686071a6e0544023814f029a181c3188089011632bc315408b808e05340a881530bae022c0dec1ff0c45022e023814d02a211bc318408982a2053c0a6860702a6175c04580890c5611bc31141b983fe06ea023c047024104960fc81be808f03bc079814f029a011c1d5801d024a2b74322805100a6191c2e486510c9218fc516800b00e607fc32781bd0372081c32984450d461a9432b8405081a0994195864c8d47354c35146a5829a053c32b82650c9a0d0c557832d091610b4351c6a501c21aca32bc6a301c21ab2327c14f029a18fc3288419082a119413c8207065a194c22d864d088a099436a464b84ca1b4c16d8692837b07e40de464787c2035c09f4645829e054c0a685bd0bd2002c1f0807300d204e2092c12507c231aa023c153029a011c02780490bee054c0a685fb024a004463583db06aa06de0a9814d07c61b442fc4047808e03cc1a986dc808f03cc02381b7082e1914531807300d204da322c417029e054c0a685e9008a2b74005835300d20bd45f741b78c8e011c32b8c4b036e04fc1f284ae836f053c0a9814d0bd21724324864f0c96191402280510492002c56a863f0d6e055c32081b70419312e0a78153029a01a462585e90b9238ca625c6571a6e12ba32bc647008e03cc104835317de195c0348a63083a36325f7c14f029a1924327864b0da309243684657826e33846254655839e06740b44647808e00740a78153029a191c034800b0b92022c2de464795ba0bd2023c23f084e097c130827d008e19241f1800b010a01cc09c461f83fa3372090c1210d8d) (q (ReplayFast.packedGroup 6 0x14542b5835507660afa3cec6c70ef602d635080e1016a1aaa3bdc6c706d21b3a396c15102a609ac606803a8dbb054c0a686db814e2a5c13646d99696029a2d7c06b0b5d1b5e011854c811304041d784bc808705440a9827d052a010c36581850316063435e80890d6901060a8815303162cbc539804080732e24365815102a630d435e818b165e14fc28880388dab32b401d46d3885e1084673417383b605cc54146d18416083411686bf843206a206dc3ef0795024606d80908d770c2c54f46b9961e0e0607d838102151ade0ea819f02d11a3607088768337066c346454982821522359c07118b11ab600086a588760e2413dc35706a609ec68783f107aa334420846a3887609ec25f83fd090e13d234fc3891ae11a6e1f8833d08211a5e1d684ca8d2b0fdc6524693884600446a98b9315c6337c1cf83dd07ee178c208416d848205b2348c42f1bb51a362198c09003e0aa400881f900b907a60f4817a88ef0b840e584768d170c14134467786aa0d4c1dd837b08210fee1e182e905c60b9c03a8361082219dc1fd8cfa8cef32bc0944675972a0c2c630467385c2325a338c3070cd70b6415e4669986e07d461c466385162d245b0465781920b6c5af4653831a317a328c14b0205193e1018af08c9b2d8c5638c968c970d5c1a983b306b22902324cac302b9191e2b3855d0c8b09ac321c37517d6093a320c3750c5903d607a812e8c7f0a140c38ad28c732d74619463785ae29e231ac30305ae2ce2319c5670aba09a462e824c814714342b1828b014609a2313c3c30c4e0d5a229c38d08a631c224fc38b093d18c66328d7a8c5f0e341c588968c5b0a0c59f85a28c4f10541e180750c4d18ae1418b3f1b5505d60ba80a3814600f224fc49f06ad18a61a983bb15e9189e70b83548c4b179c66b80fe8c4708746004621803a011a04cc00500020262197c3f1065d187e16382c9082a000c13044d98396057c29a85330a7628942c684d9057d18761d084108a4f336c293833a8a57115454e4059840e0162083c52b020d186e157832315c1186655d84908c2f0f741a2841086770cec06546158c2a07240e687b08c2b1e740e5891e8c27267424b899e8c2310cc014821d0842334c543841e82ff073416d84971aed022600b802d087e05fc0fa80888c1f0d84208460d882a10645c344d9839616b426c81b08c1706346818b668b5f118c17485ae8c130c0c0ee8a7a8c0f0da465040a9861607840544601828a03ea2ffc8510316216a2fec1890e0117ee3968d9b0e5517e60e48b9a8bef0e9c5d445f583961dea2f9c145024d17c61f88ae08bdf10fc64f8d0f15490a4e1f883d506c2372c2088293172117b668a80fc8bd3008c0a280fc8bcf03fc1c68b0d02460d5a2e2c0230b890a76218802b154e28841c5829d07e2177468783bd0821179623284f48bc70cf42f0c2a304b9177e1fb825d067a32922eec3531b160d5a2edc3690bad17660ed8b9c86a30ecc1a845d799220d4a2eaca7502e9127e015841304f60fc4687835318fa3552229c4130052088c0c084bd08a6127c1d484ce8b9b0b8c2e685cf80060b2a2e6c29105c60b2c12e80051795172e0388cf4828f01b40a38bf68b9307fc09245c7844233622e2c1450b87042c07e427180220a5c1c5827504f2104c138825f1442319419e8361154917061c383c106ad09c6209827104b916fe2158c528b7b004409b45bb86062c5a2d3cbab04d1154629d8bf080bf003c02f454380e2332a2a0c1c7177a346227ec4fd0ad513560e384d394ce2dea23ec54b0b3606c426b847688df08b462d446d830e2adc0bb446b88ca2e0a222c18702b910062a0817887cb004456e40338cfa1804019863287bf08b451343ab838e316a19bc56d0ae6285c179c503176906a60d48a8284ab09541aa42bb88662e02054c0a9151e05d2132c18702e9092613e8aec847b0da463841bd886a12e4242845683730b6c0ed8c46836f2dec0d4ca19171500de0ec8c2a806b00dc01a85da82e705cc2a341919ace06c20c7c1db18510596185826c826f090c09b415783b605d209ec1dd06062e6a09cc02b194504de00d855082430f741b8411d97da38b208dc40d05690466211845c822f085421484ac822b0a0c56540df85b228fa05ac3c306a902ce21e8d80815f01c4062408f899a31d46ab408b89ca331471b84e8810b0e941d5835281070e94081405f884a2b3a02ac1190295014e1cf83df0821014601181008097007407d404784862b32022c04b01de053c022814d02a617a4069804b008a011c0a78153029a00bc02a80530bd2192402882070c7e194c22281f903fe190c320805f0a86169c19b81df03961a2a02fc23d031e06440ed81c70d1501660fc848e80ab012c0778045029e054c0a680d70bd1014e077804b808a053c0a881530baa012c0ff860a809700740a8814f008a16fc0a68607008e012c029800b02a6175402c80550c12081c30e81f90c1a06a43088aad08020ffc1048621091e185c30784d508f6055c35d4059803a05440a78045008e014c0a9805f0ba9014e0a78151034e003c00681d70166182a025c14f02a201140a985d5029a181c2df801b016a02bc30b80f7028a002c30c804b0c2609d41328656808b011400e808f0116014c023815101be04dc08a8059001e31ac65783e50106081c05986350c72) (ReplayFast.packedGroup 6 0x319c6e84b7f86ce10425bdc359159512ae1aa8421198a12aa35ec1890d7a1b0402ac56900a92bbe51482d715dd12161a98357085e09142108ae70d222b3c2628363090a38d4155845683df087c0f78a95000e36420f4c19903d107be0f78415043e02cc6c8800519112d7e0138be296bb0d54655812c96a3189c5534b2986162ca46f64b4b9746349c1ba83b3148515fe0e3857e969314d429f8d58968b003456b46bd94ee14dc35e4adf8052087456f4b43842235ba59fc41503812cf60128bfc89570d4c10584ab0966023a57cc55f17652b7e2098bfc87bb0f7456f463b86921d42062c0230189038e07180e70c752ba66978af31c4608ca56bc24315ad2b8e1478ca6835f072c0d7431f863e1042570c2e90a85264e18e841085df0bbc12d4807830e1c7a31ec13505e118165128dec806b062c60e40339bc6115a018c033006a1814018863c8df7264c37d88069327264c0ed81df12d52b561dd841095a70b5c514824d06b209f42384acf9a5e1a42566c4a907fe12ba563c21f17f92b0e0c386489537126c574461b87ae0bdc1e5426f87ee09ba30bc1f503f2363a129c61704a62a6c013861a956f088c59e45ef87aa33442f74aaf898a10842178d2308ba0d2c1574aad831a057230dc4090c3506f620a81bc8d8f11943634107873a041a555c00518c51b3e18c86ce8bdf00b42f741e9804a07a2553c2431bfd2a9600a8e108cab003c32a4a9f88423772361c3250d851a6e1eb869a8c2f0e9c30b468988ca34f2021c0430d112a7625e83f909712a5e014821d020100ee218803a823310bc69284c5040a0462547c3a308212a1e0e68b9694f710dc6a646d583921b52539c77d01c21e3a37dc82303ba20422fec0bd064e17f22ffc5ff0df520360e386988beb07242fa45ff830e20322fec3150821052e1fa8123029508ae2fe822b0bfd1d461eb83ef08211ce6322875103121ce2238cdfd08e23492533c43b071209ca51bc0b507821042513c5730a0615ac52b8b7e90b708841c68d2f0db91dee10f843d17f91b76105835706a609e425f842f1a2107060398231168a07d40e046a380560904110843b0d46107a36dc00d14951b560e5876c8d9f10ec03b84670712326c18b83bb1ba50c5e18b830d08220ea433b46cd8b1e0b6c064856b0a2a2f3a365c2310cd11b1e0f8806f0d8b06fc0ff80be8d87009c5f046c18abe14dc2ac8a170d7b05dc35acc2302b91aae1418ba08d43076c51b8b7a8d33306450c8a6089030c2c60e81e10a7a1684240403b852a00ea34ac4db09051a3e00185db884e176a115c187031a21aa083c0ed04560d7c083857a8c8b1cac497818b121917f638685fd0dfd190e0a580fc8bd7243448a8283121d178e0c381890e911736014821d17f9171657a825c8a3f15b42b18b8e86270c4c013829104e9143e17184108943062432443ff8752133213cc4bd097610d469742718002088c0444181898a105420c8de482a70efc204840506ae0fdc6f9414f861a17320a6c4cd022d040e25e8de9097102e61c5802b016f17b41a940b586ae0d54055c383014f0d9420840939a36024a03ec33f069a02f202bc413097a12841054055850601363218b7c808b0c44165403b884609e413b85e308461a5201cc0a70d8e0d4c01d827d00721b04021868902a2054c1ac86d4807701f4361802b0d8e00e436080430d12029c0a8815304f210c41a986cb06b20a3c69a8c990075010e053807d0d861b1c0a78153008a00846a986cb19b202d408080430d7a02ac13a83ff00ae28841a9800f009a01241ea86b51b96062402a85ea8157011405386c700fa1b0c01080b519b20a6c510835307ea355202bc07d0d86029c02286c70042336412283ff001602dc556820e8087008421f8c3500ae060201cc07d0d861b1c01c8041804209c201cc0a700fa1b0c0a9814d0d1200ac01c86bd186a327c02182fd0a1e14840208103180202e40ec80ab0d31010601c821d0d7900e6053807d0d8600ac5c486cb0d12171428f8219007209f402045c58d8e029c1a9451f814e01f4361802b1a2a0402095c42706d2096412a825e814f01f4361838b0d8d01f609586c50d8e054c0a6864500fa1a6405386dd0a3e0dd42b68b4280fb1714344807d0d1e1b1c1228a2e8c8b1714344812b0d8a01f434786c7048a0c1451786988b8b1b1c2e286c102a2054c322412b8b8a1b04363815102a604ac3448645850a00ec286850b0ab21584322412b8d8e01f4347806b048a2bea05ac37d0212040203ec6cf0d8e04ac05a834f00fa1a6403c82450a3b18641f086d8816b1b1c2e286c106aa1b1c0a78153076602d2095c5c50d821b1c0a7815306ae0ecc35086ab016b0f0c36282d9025501f636780b50b8a1b0403e86c50d8e054c0a683c300ea0d5c1ba8e1708c61b3418586da816b1714360807d0d8a02d4363407d829e054c0a682d9060a01f428e80a68d9f1aac350c0e10d4117162e2877b00221b1c36785d68f3b29a4174806b0e5b105416545c58b8a1b3e21386ce8b8b1714347877b002a175c36345c58d121b1c2e2827d0ef60d4c1ba872c8b8b01e4363824502a605343ce86c510b60d941b086a101c21aac2e2835706ea1b6434c83051b42155236cc13f0c31171635080e10d561b1c0a9814d07660d3c2e28699060a1b6242dc6c7029e054c12c82d100fa)))) (q (q (ReplayFast.packedGroup 6 0x1ad6609839319351a2634484dd13262382344c8f30d12346445d88f705ae1ad466688ea8d6b0b5c518871d00421ad45ce857316ed28c65ce8bd68d1323cc26e8d19117611444758d3d11aa23ec2108aef0b2e07140e687930d1223e403482d706062c7c60381d903c21c740df86a394621fba228c2210726353c22886a29a7b072457788fa9a6f0a141e34d2f94ae297a694c221020504e609c8d1f8726088402b86a29a1f07245774adb9a1e2b6a68cc4dd13270e344c94d0b86062ce2681c1c914b134061d98a40977b0c0c6034ad399860d522cbc5590b2e2b4a577c2d7177a0d64577852f09c608446764c99843232625c9c38d09092c7e2cf8b1e89bb234c46184dd121223f421383690bb604ac06d8b93002a09f414a87250f3623c40c38d0082570da40958ba304b20fbc7134d0198f614c454340db86d22e8c6938bf501b5332e10c8cca8bbf00440108c1b052e177c13b4b899712332a530ca6514c133d61aa835307660dd452444dd89ba23a25e0c2d91b91137647988c311a623f464688f109ba1af448144dd91fa09144618cdb11ba24245cf84651782241a159c1dd060633d426e84df09060acc1604cf58606077430481b309b634a2678c2d717b5339e0348afa99bb08cc1074cdb85ae289c0e48cda97830b5c5f8851f0ad60dd42ab8bc106a5336e0c88bbf057d310e0c482831885334616b8ccd83121b042d14ccb8416083c237c21108dd32ee1088ac2820303ec65d8100819300a40644cb1887a040a656c43d1a3d329e1168b0c8bcb33cc21785e5194b131410b45e5953a179209cc39302721a8a01dc02b0075328e00b8cf68bab0c2c0f085d49943003c67b4a9f84220d6454f4c97842a20ca5c8c1771846111225fc43d18e2088c1ab83f3097d23d62128ae491e7325c479899311e9065610e819496cb10a410a8cc515990fce1f98c0493270d5c1a9899301fd0be65c88b65168d06560ca801f05f207d40bd4c9f8866173264cc563142e09ac6788176992f23cc1c688f48bcb12e42f28232992b38145974b1b9a6a2c6c62a4c919b9609d2646c38b190700ac13d4c7d9aea3012635c42706d2349c5d184af07de0f641e54c67843a2f4a0b6c42102d9173e14785ce98c7316c6df46bb83c21aea630c3630ced317e1418636858f076c69d42a5854a0b1a42dc85b06ad317600f877a98b722ec461838d1186110c1ab835310660884688827893d70c0c0ee8a8486df0d3c1b7482b9056316c4fd830513d5316e185830713c12a3e1f78a8e8c3b0fbc30e4c3b838e286a53aca7502ed16c61be84108987130c2d8821a950b0a2c5428c5496cf087c21e802917f91a860e386a0932733546024291899e12da053c02b071609d4510829107ea029c1a946299b9a29945b3414f85220c340a78c3b0c5119de33b83bf06a91cb603580928b8b0c3c4c942cf80d60d942e282cf1732024c1a683430e5a0972167c36106ca0d5c1678cf915ea18a620a825c8b8b0f0c31383570b8a33e212dc25b04c20cfc31449598546096218fc311063d202640481e103be2562404c80903ba205261dc00100060b2c20c827694470f0c5118c3a86e310142038370974f0eec5d34c5988c60b2c166830f15a9314e01585ed07ea28825a9cb53199929ee2158afc865f29ec1978a20899b1334625c4e9094d2d5e0118b568c1f0d5c1a983c10c1d311e0088c3c984b008c05f45cf892e173a52ac02714a92e661b08ad48d671acc5a9c41916a50c5e21d8317193516ce00885b28c3f07343c142c7873e029a055c37907060b9c05582c7082a187a055c379061a02ac56a83548c3f0e0c1bc82e7058e106430f8291184a2e6230fc38306f20b9c0558ad50c3d0b1e0a78ad5058d30ae0e58c2b0f3d31162088d650ced30fe0fe8cb098730f642534c25800209725fac4271baa0f6469342ef88222c04177842305690bbe00a836505dd2f860fe8c4496030d945b54af983921a822e7cc550a1f30943b742e785ce143a022c071008914b612c8261067e173a099c52d02652ace0368bf516010a96152825c8a3f147c5f849698ae62be22f7c43f06a617bc1ab4739887a34ac1c485ef06a50bce53b82f2871f01d41e18e188633118c21b83191a8a2acc1c784370925191639c864517c206344b44c3781c222a253ec2e114f930ce3cf89231866072c6064c3588c6090c5cf4c3385c21e7a615c1cd03921eca606cc3f0499302662a8b2d0edd300658d8ca895ab0efc56a449389e6124a5fbc88317df03844704bed8e3a03843854beb911603844744a7d94fa34ea39dc73b02b92f860c386448edf062c22446d58daa1dbc0e687f6979710d46804b8388c62e0a293c54b0a8a14642ca807f0a4e11d250dc1dd14362982064c21d19a502a606480a8977b2a7c6bc8dfc83230944297855b042228940c84bb385da0054554412184be048412e40c580e2150c2e5832107ae2c040628149079118a620a8c9506522ecc3148354976735941d3841087fb1054209848b1a260ff42794bab81c21e2a5d4c3f7017917be01685ee8d6b14dc53b86b4973b15642af8a170a6e1ad60c486b5169d2e6e1df83bb0c1e0d4a09cc22102712d1e5568b4716f12e5e22584c1176212f25c8c18d0516320c5bc4b8182f20bf45c04b8b80ee31fa5c4c21918212e1e0428d709703076458041398272) (q (ReplayFast.packedGroup 6 0x90421b8c309a730a4c5998e591cba396c69c4e5d8572314a72ccb330526396469c4e5b838210646464e59991a10640e08cd7170f0e2c0158b8701f934e64df8a110d2b076c1838a530b4a137c2818a828b4b0c1c2b985a50d2a323a314c1df0c510a4e51b829299c708c40398ce31a711fa607087e890c703844314e57845a06ca149c62519060ae472b898d12de0a4c2138e3f17460da41bc84cc9caf0e2c3254e5588ca0702629c38b06a62884602804118a50a4e4c680db12dd029e1498361014e170a729c01317c90d461ac83509ca3004c67b4e4f85b23762152c011054939360118ab2865f0e2c197431786320c5a095c42702552f861018be0859f00541674e4b8826312a615c1a71855314e1c58c5297eb0da45fa43dd868a0f7226cc2db09b1014e2028052872710c41c9452d85c614b2129c3a704a509e613c83568be30fbc2f84aab80022aaa228c43108a10dbe1ea836e9327179c4c94c638852318a724c24500152e2e2338b8a9c8f0914544426f867e09ba0a7c2e3029d047e1ed811e84e310f41384e4584420222362c4650d89390e15c829c857f2f7c15f4a37887e1732029c3d900a60d5205aca37077a02d2720c38b0bdd38fe1de8e3699070e2c2188c828d8b0c9403781f1004e1b125d0cba1183138f651787068493086412447878f0e28bc386404d8aba013215fca27057d38ee0e38b889c730384443429b853609d271ac9a5132626aa719c53f1c4f164460448739a0621ca711c7b5145e1d2270bc06d14d5384609c898e9c0b27943af86db0f9937fe1008d229be728bc28e4ab3828a2aca6f4c37504322c3a5e2c303178a28526f1c35b1b7936fe6df8c39830e35325dfcc39177e378a535c23f14d5379657388a09bc738542b5857314ae140c2bf4ddd855204626edc27d19d1374e1318479061607cc19685d2960f08fc5834dd199c604ba25cc42f0971372e18382bc89bb0c0c26e4dbf850a191a599c43719191a4632582d70d45175660e85d50a7e0dd429d83570766323a25cc4c50d222ccc25c4a5394a62ed2674c42f19d1171e2e38cc71c4936860e48a649b37038444c4d91908a340c4244d8d843229726c5c219042219226c0c0e110ad35fe0708852964f2c9c6e64d7b83921a62046c491011a18626bcc0230bb12c461858b111769359e6538a809ab3071c53246c785161dba2ecc3210d8d0a7e14f84e68a930c2c59485490bb11fee3fd8319100135560c58ae298f70a143194bb58a7e152c5da4a4d851631ea50ac54b0a7e07745268a149a9f22c457388b29a9b14d429f8b909a8b08445404b49850a18cc5a44d2f9a5e00fa69ec1c7199534be2868531088905d60c38d99050a05d2665c1db0355299666581b6835720cc5868211045a057c53281aa858f26f416387d89a3f2ba42474a1d943a2a0268cc0e111452e8629c85871741333e3e889af031e20ea34cc1870d3128761088a1c9977102417d4cb180422d12653c2110da12b1e0c48af894c3071c530815e958318944d146b1803a2d12357c0e1111d0ede617853d144a37321dac1c71821063e0e3818e851301bc0f88cb2850f23cc1ff8a3d02fe22ec5608287119610f447e428784c623dc23c816f0882062418186b10d5e20cc108815d0a6214d42b1853b171e09a4160828705120ed41db840295830ffc47585b782fe10ec47e44e189c2241c21c88d289c7232c21c88f889c310f421a88ce895322ec1ffc99311e605fc1ff8ca7147a234c21f843911e2241c181890901b616cc474447b83b211266b78d7f17e50ffe51e844911d20ffc65388c311e6334447843ff947a0ffc224c0db12110ffe47488f302fe10dc65388c3031228f4209890712122b1c392802114420e2c1d983530bba09d41ac83ff04fa2b0412782110ab2156c10684a90b1215bc2db822d09c61124160847b09c1329e51e89931205326e16c8baf975e3852642c3030b6530e60e382d90321304e6178d2f0a712b1e1478ccf17ad28f60bf842f11fa05fc217843311a6304c0bf8ac7187210bc51e8908987310b4479842f1872241c474884f0606106c1e38725056a339c3cd42b586060ad261cc431085e23c2609c17f085e230a1e3c2851b320f1c2b04bc58ace14ec5e24ac782fe10c4216842f086623cc46988dd120e0acc4784a3d88260da40958d2717460a8c2268c390c390eb61b48cf4856b28f41ac8cf484bf30ec0e38cca83070a1426e40b3843e02cc00f81e3030502ce10f8ac70416040c00280011a22078c0598c89082a097c1308345075a0ad25cec5670a7616625c6c4c519612d062b18d988d470dd4522468996820b0225fc38d097d1796281896882ff17340bf45b3850613761348ac90aca0d642b78b8d06a905fe0bf8d191195121e11f842715250a46303868f0b6505fe2f2868909ba121c148817f1a3223ea240cc410b1d0fce10c8cba82ff08fc4798427083e0fcc47b88eb0312304c5ce88eb0312125c0bf84810d461e4a609c427047e1c741458b77173b23e454a88d50392329c5ac4b77860632145d043f3884e176c6938ba3002204ac1c2837b056a10341e5429189ba1a242f28d1f11f60e24695835306c20fcc1484b1f96821552525c015149528c60378a328d6b0a5408c45e589ba1a244198b0d04421792243c99311750e4e26286b502da304c1c984870d21) (ReplayFast.packedGroup 6 0xd645c5830d006a04544a687ff1622249208ac115054a24c4493829916f90a9658882a4822b04543fc42a58fee247414186ba806b01d41e1835706ea2e2c1aa862704b6349c1fd8b5d059208b417e83f704da0a942b285690c4a289453b8035129a1ffc5948924806b212c16380350e690c361e1835706ea0d541ac8275061a24bc1cf8d5d0e610c3613a83c306ae0dd41aa835917160e7c08a872b05160c321cfc3c306aa09146f9427587860d541ab839f00ea0d941fd8274871724dc49e8945128e0e2c3fe830b03c20f54496828314b62c742b4821905e62afc49143d58ffa0c2c0f08a850e5e01d4583438b928a0e2c496828307aa1cbc0c586cb1742248a1eac38b125a0a0c121801b166e1e7c3658923074f077453e438b8b7a1cbc1c586cb12450e2e0c5828b17410e264c98942870724dc0a7893a84b70ba400a82cf04b61e72197c32f06f3347445d434d8c4a217a197c27b04aa316a18bc0e10dfd0ade220841e853b217c46142998ace2ed213dcbbb117909560a7885e84a7189439a41af9222245c0a4891300ea090c48a890f071e0f0c3138b3506aa0d5c485835906ea0e7c24b8b210fea06bc005825304aa0d9413ac31f0591094e48785eb159624320d7c01b0e4e2de42b085571a6a2464303890c829f0e3442d4149853222da097cc8f060e077c7038dec821b051432740df838e0b6469040b983be169205ac02b0b6d013e14388f88083125c0d7402b8056009c1c5835300820c6c5a980df04a609d2020c02b008202e4020838b06a60d5c0158027021901061c5835706a60f5405a802b004e1a945aa8263005e0104027827b180a05245c38ca104660834108812f1c6a250c4ff8a611c0904be015838b004e17bc05a86a512fd037e1c5802b004e0c6c359814f16a502d6015802707160ae41ab8353016a037c086cc530be2301206fc0b5017200aa05ac0b507160d5c1a983d505720a7401580270d4a010402782b707fd013e1c5802b004e090424885e90212013c64840b587160d4c1ac835707660ae414e80b50056009c5aa810d18a6301413d81490be22e1c6508a4101c2221442a8873110d02e60a280b8816b02d4123832f00561b6c05a8e4107160d4c1ac83570766009c35280df0f5d02d615c838b025e0c5c05a8c52865f0ae418bc38b0056009c51083530be230140a285ec825f0ae401580270d4a0e2c0208d53025e003c5af82b6825f0e2c1ab83b300561b6c02085ef057209ec097431381c221ba186c645125e24c45d0891c816b00ac1a9831306c202d215fc5171b5d0ade1ab8b6514750a7e1dc822f1a1109ee015802700de39241ab835304f60f5420c81c10bba0f2c13a8cd5183e17c214dc1c90af10a660708850852703841ff427381c221820cec1cb039a242a097c955057e243207ecc01165d02ae0ce8a6e814f0a3c305402b825e029c0558a7104e60e2c0158c83144203f41a98b6507760e9a139c0a7015604bc21d83890d5a34ac1a98cf707760c5c5fd869e829f09d41df829e814f04bc053832f025f04bc14980ab8156053c5cd8a20825f098c149830d025e1fec40287f907121ce413986a505320d4c3fa87f700422f343ff835916361bc2097c29b0d7e0c341498a71056e0f0c511807519060d5c695812f108a0de41c1881d045a06246a085410ef10ade35f816f05260c640f9830d0fd210ec1c486ad0d4a34ac14c8353000a00841dd83bf06b2069437c831714ce2fec13e82b7069a139c04986d503ae141437d86788fd31fa43f946bf8c4a0c3451b880e861b0a4c186887d0d7e0f0c5118355171634ac1688359125624cc128855d17691afe149830d10fa29c431286bf053624aa35fc6bf11852cce312892a94e3308466b487d861a28dc312891a861b320c186429988620e24695835307760c5c5338bfb05310c3614d829318420c3466b887d158e189448186bf94e208bc35f487d8c4a237434bc0e110f90c361868a3705261a5c3128add91a61b3e07088708d2f0f0c51183551a560b441ac896303920642278cdf91c2613c2321c3c300ea31fa186ca370536098c32186250619190e7088996861b25bc56389d885370a4c23381c100560a6c56e4293852618944a18625052620dc1c58c8d083217bc1498625053a0c340e0897f13fa2b1c4d5430d8c4a0a4c1ff80e111410a6e0018c8d083238641df83bb00020e2c321808515aa362400c830d05350a6614c8ad484e710ec1c48d2b0d9e0d4c1df8c9d04e62fec27340478056011a22cc69708b128ee1ab8c7d06a5127e17e8c48865f127c19746958a7e152c51d43a7810a0dca149c293074e127e67b8215001e0834510814b01710e9e14980a705720cbe1c5802b06a635c46b983a7065e09d2053c49f00560e2c00b804106ae029c2eb42938c4a1a544028e430d2a2ccc1498241071600ac6468a2106a610641d9884b17460d8c4138d391b22207269cc35306b2070466b85c319ce037c3bc43f39aa20fcc55f46958526390c5998d39191a28841d9869512a2396c49546958d2a062456389bd03c23074507ca770b491a567058695141d34e61498d391c862ccc15c838b005632345108353174610641d983590382335c1ff85dd14e209d410c827d1cba397c42fc0e110bd397e0c481770a7e157429d824f191e277272ec0e1115d396e19b8c8e9cb3))) (q (ReplayFast.packedGroup 6 0x4bc17182b9066e053c04383ad90be0ffa043c06f048a28cc1188145157a049c1de813f03ca021a171c29d05c60cda14ec337029e0a721d4c3a9096d0a7619b812f17160f0c14e42e3829e250a0f6c06f03d9095619b812f05c60ae41d6864f04aa0ffa327c2171aa10b8e19b814f12860b8c19b46459ade087455f8cd7162638b41be82170522042a313c4a50de1148623385208c1b0a14304c2d9181d17be12280a48bc3119c1d845b185da1782296c01515d514861e184f91a1a324c19844f188220a8c2a0825889930e8c72543b1884e0da46938ba3174e14b41df85b0866f251c19b812f129608841d844b99a662a346868c0306610c5e0bc84b9062e14f2252c2d7180d0f266608a8c876321640708abf050d0cde097846710b203840e088ba83db08740f68b3b17e61064644427b87e235f41e441b985e6294c2b48b1e825f04bc0a78951037204bc0a7892a821317dc1b1810906fa13241d8408d848a0294046827a84e30e341118cad164a09c2173c3631abd06e613182e705720cdc1968303025e06e40f9899319ea13c440281df0d0a129448d41b9866e0b9c09781b90a4231742e68433126632144a745ed99020ffa290c2b9132633d410e820f1a2a08b454b83750a410cde173812f0bda0cdc15c89930bdd17b609785ed05cd180e39385f1850a13722f6c2b9132617b42f7cbc5123517b608e85eb843a33722dbc0250ef50f56128826d05a20bf416443a797d20b22173c2e7074d094e1228252866f08740f442e7866e04bc1ea82e70d6201d41e18d2d06ae2d741ba822d0a432ca440243d5866e1ac4097827b05cd0cde19b83a7871204ba1a0c37516f50cde19b812f0372098c0a783d509d600d41d3829d029e098c313838f07860d5c1ba838706fa350455a82fd06620cfc1a0826d08b615a40c28a771832246a1d3c12f0372053c1ea84eb053a01d41e1835716ba0dd41168b290de21fd43b68285074d13ae2e68029043a0e3c66b8b1301f6139e1be810a87ab09140388a3307aa023414e43d58046091403880190015023612283c3011a2aea138c38d04e10cde0dc812f029e24ca13dc2450786094e28e8354811b023409a8cfb156a0df418f412f928e0de449181b9125a04bc12982b904f6244c0ee83d50ffa374c640879f066e19c21eac30309d6159429e8b8f1bd2284a025c145009300740258cd9021201245d48394825f251c49182530572139c1ea82530e5e16dc18182851b32303c2b282d90a4228942b7879f025e1ff22dbc303023a13ac2b2853d171e36641ba872714722c3a275ca250ade0b041d98abd045a06cc0ee891287ab06e4496425384c609ec2758034837306e41ea8253132625422a0c3490d362d5a28bc02517c50f564a381b98372248c12983d51251141614882171add06e60dc825313261412287c303058215b450b8609160a284a282c1b90a0a0eb44a944a58da22c0c2528682811310f40148223071a0222282c1b904a60e22220c77b1ada181c10b41b98882094c28284e70a1e244c70b87fd060608fc64081b90f3d143e00f877b1295141613d84410e5e244c4f5894509d70cbc4a544e79a3a0a1a097c067025d047610e8145023a2c3a220c25312790d36217834c87ab0eb4490439f884e0a9c2648032862f13ac58a425384a6098c15c8035065e0c5a1c5c42f084600441548ddd0066131c090434d898a040a197c42f1a523294419431792960b8e13182e305cf053c14e42e3857201d432183c304ea027c1aa83571a4e00d41b283fb05920fdc1988af50682053c30642a581c222fa129c25304f72d9c4a54253813e094c14e425b80d6096a129c21f19b9027e1c785cc806b00d404f893504a624da02bc38d0442015a129c4630c86360445c411381c222e204fc035013e0e2449e40a580e228ca050c46300d6358c63f8c6115a9027e04f894508c6190c13d409f813e244c23186430291027e1c582e3013e02841c583788143028408980a51afe2ee414184630486094c0388a2f0c6603842a585f50af1094e66b80ff1009029608980a1048602946d38a9510bd044e050809d0699028646088c318c62a9a04fc2e3071606941bc809f022602846bc80a48227316c15880a50b96150c19082d1062e062c1458c5b045e19fc089855d19522ee2089c53f0b2231543b781d9092a347a052c6251009028623187f7123a1ca40388321050624ac31984351c65027e158809d19ae044c173807704a60a2c0c5866101422a140ec809f196607fc30140a183160a2c05280a1054a07e43014113813a335c62d82b104a60a2c0c5815702261982173c09d16650b8e1c58463065e110417182910b7a18944a942e3834a118c1cf83d50516062c62d822f02ae139c2e5854315c20efc17182e703ae2e642fb86771b9e19ea273c803090e20120abca831432055a220cd7908c60cbc1a68c5a87ab1ccc2438734873f24a4243892a8717118c321838b125a0a0c231864300ea090c0e0894b124610d41cf83d50ffa28bc190879f18662cb453e43d58c662ed21cfc28308c61cbc319853f0b222ed460483210ff90e2e2318643065f2524243894a861b01dc53142c78442008c0a286b8854b0a2c59541af86ea08845874035835e0cbc1c5803507110a662878b2e806b0cbc0d7838b006a04562f3893a806b0f0c1ab837506aa) (q (ReplayFast.packedGroup 6 0x44168836b0b85088e49e81b30069078e2318c72837331cc01a41b3885a30d20cdc115129106664968cf11279063618e8a8c822b189408a802b12750456312811482f729dc02a4115813e0454015817b006a24ac14e842d08ca06320bdc29d057224ac72a83ac822b00ac016809f0c4a00ac49d817b085a04544a18463031b19fc4a9417b805600d408ac91b01bf0c140dc409f803e037c014821d022a24dc04f843717f9045600f80df0056045206fc01f0b6d027e00f85d4805b0a741c1401f803e189400f817b01be00b40c6809f0336209c64f8d6f03c608441ba8845106e2d1c5df8198833700ac41741998ef2314437e418d805a05ec2fd881c82f7007c66b821d162638b4107837d02f62fcc0cc810a81bf138c00f802d031a037c0d3846905761734264884a831b138c06f819b005a007c01582231026206c64f850510320634379419b805a007c3228814805b138c01640b986a6344413c402d8172007c016819b0c4a17340f1838f06ea0eac10e820f045a27fc2aa85610aca295c512847b03650eae0ef8b2702c9066e00f8625003e00b42fd81e306ea066c4de41e3843a083c1ab81231625066e05c81650aca16842b08a570616007c016809f0bf611240ec84831356136c521417b83c608ca016c01f19ae02e40bd86bf07ca2c4c1ba802d03362c4c1ba821d041e327c1d585310a6e158c02a855513f500b666b802c8337066c4e543e5803e02e466b821d1626083c1ba81650ac2295c1d5c3ab046507be4fe81a30ebd066e1dc8a428173138c05c40b38166082a05cc01f00560f9400f843f074a07bc0cd82b9060e077c62483ff0c4a2efc01582450f8e327c6b78c8113da08443ad8653017110fe0cd801f005617ec21f830707c910fe00f82b907fe2c5c2b58a570757078c22441ef8336007c01581ef0c8a0e941d583e58c4a27c21d5c2b9060e077c62483ff088200ac014821d1ade16d410782110f8e08b41d541ef805607ba111c645003d066e00f802b0446066a1d2c02b1581088e04f817b82f617aa0f7c625138d037e00f850509d500b6282821d1626139c716401f803e2d9c41f401f89c62d9c01681ef003e05bc4fc8a0b074a088c2fd89b30b9a037c0ef841b08661f542d28d6f140e320429b82110c150e962dd856d0ac6327c3954395827227e20f7c3950b99066e5b389e4805b138c016821d02f6066c40b402d803e00b40f7821d16ce282c2e6876d041e1594116860483df2d9c4d9817b88ce05ea016c7f703de00b43bd87f313650e5621f843d13d105ee10e802900ee078c644817a83df069c290401f803e2d9c4eb401f8c4607bc62e801f043a26cc0cdcd6f0167087c107401f84c6066c059883f04c6066c059801f15be03241d2421f842219820f7c4e303de188c1f286f71076205c1ca8839107e087c5c6883c87cb07bc64f8b670c5226ca0f7c5fb03dd0e960f1844917e614c429a85630a7632244fc80030b3107be10e802907490636145818d16ed007e00f83e4816710f40f780b28c47138c31147f796ce27a2311cb6713d2188c29047f583b2071470f462383c6188a3f9c1e3191518a65038a0b0c521d9a02ac55f00a91e7e16d8c568d9b0c14366479d892a34923b6c43d0866282c395ca5b140d163e182858e8b83170420844f997620d5a04dc09b0e5613e2378c5670de11ce626287338116129a398c9b315ce26b2397c6c908051cae17e872a81370f0c04d837e8e572d042ac47298ce634fc23b4727860a1292051c0a30a611bc61858d988dab1d9414289d48d7f05bc0bf828709c119461828b16874b04040858407074a194235dc3c300ea118c63f452d847e14b235cc37b155d1ace57388968d5f00a455c404185c20102356c1c917291a9600a85da8083077c020469f822621722d4cdb312d1145e0e685a8897f158c6a54271804a09c42f78025097e09c428b434186ae0d041aa46858766094a341c285197919fe1228b9e899b107c264c36906a60da42098bf50992133233dc42706d22e8c0458dd4858b0b144ac8ad48cf3084470746719ade08445858661845a35222dbc29d09c710e42e643f18606163a0a3c0e111f5012e1f88146809328dc2db816f0092012c61b8223850e138c0bf404b844601b408e821d0096345c2e64049804a1dec0248c3711f9189e35788ea8c172ab43b34049804a1dec0388ad1043a0514024811c88b3116422d422398ba088a1b5c42706d5131e1b78ace86d70dac12c43958516182a153c4c7054e00ca12ac40508160e542e1411596ce24ea089c627005611e412a8857022611e412a862700560452313c4790ba9180e20c81c08bf708c458545d5870211464a5813988a204e2290c43f043a2ffc31144b7803e2d1222ec1e503a2387a1c0c29d126d088e012814504460e0455b43db80e600ac2904337884e2dac2748dfc854b0f6c1e2429d84aa12dc40082a512620cdc14e8691127d0b8e351864a854b095419b82e3096e20045a58255025e217432782a484ab0b8c15c84b70606095419b812f029e117466b83ff0b7615b42b18a17126636642ea8c4f01c20dd439a8cd9029236343ee45d596260dd4627445d9266193c55f821d19ea0d6410c81c11aa208c459f8073048a128c22e8ce71a022d7222ec4190606098c313860303c2175458e818504fa0a1422e85fa896f) (ReplayFast.packedGroup 6 0xac0bd813711de0ea60e7830d833e059a125c17b026e0244122824b001e328427588e7061a144a125c4c90496148c1d445498b221aaa291c137187e02440bd81cf02ce38a40f287230f32240430787f0875313240bd824b01220ea4289c8f30f3228ec48082d90c81092e0bd8137084a092c4798c3f1bf6148c484424b848a04dc21282f3099202440bd85130a9214fc2b3855d0a7618c41428d9916c60c0c1ba824b0f2d18c639086e3060619aa289c9050e4618343cc44c982f61c6428988e30516239c5e982150432022c2648c6c8a2705ec09b8245084a0bcc47288e70a9214fc2b3853b178e23cc6fd88e882f700ac0bd8513194217ba289c02b02f604dc32985130c620384383889511222f4c10c82e101f918c6048802b0dce1f143e18bd304323254045835919fd144e0158245084a0bcc070889500560d4444b417b826e09140bd800f145a32840708625116905ee31886bf01c205ec1d4ce1d085208540458661159905ee04887110f1622b41428055031605ec2898219007e2b8c08287e70752014235fc0e1110a2224382818b17a608541458219165e022c29c85871b4a2b62318c13709d604dc21280e10d7e18c43748c3f1bf6148c45a46e9848a109417986e90a9214fc2ae853b1c9e19cc38446e991621c44306889e8c63091421282f301221e2c370878919ee1524001853f0a7616ec318846718f51afe122842505e622241a8888a8c63091421282f301221f2c37485490a7e159c5b183750b4a1f322a4cbd3043205dc0c28523839e059a275c4250ca90ea61ba862a85e711945d641378a46328409b88db026e148c65086308353328447741378a46328409b800f07ee242209bc523194200ac2f785231942003c12283a901c208bc275889f026e1f9c17981a900aa0864456801d084a152404c88b089d7328404883a901c22eac15c82d91476376427583750ada07142b1805f16fa22b235bce1d033e059c0ff868383ea02fa329c02b10fd0f7e0ee8bd3042a086410683df1425148e29186830002198432989088d1728946db46838a46000407086610ca622d2330c14f071a10d47224653842a05a231ec29f110118c6070887a8c1f01542898d548bdf038444a452387ee33dc48483f719ee139607088b487ef264c2f7862487530384444409988c62eb202cc1eb00b20302048c09901220bae0338013167e04d611881ba81230244009809919ee179c4df40998132058c09a8a7b04062a2a04cc013013201ac09a81d3059f185c71441358122004c67b82ef10f6038446e4099802604d40e980691c92363c0b18631013104d6048801319ee264c51d8245146a0dd44ca884b005626a44d082d7148902460098cf701222b5c16783a90786033c175813503aa0262167c01308560b3a1d4c01319ee069c17788b506e7038448442cf859e175a177c2331619024612280911902264c1228091145e004c67b82ee856f1f7c07087ec8123004c04884250d6d058e68d8ad281f30dbc1d48372819f38ac1ab40c388d20ada048c013012201941228a328123033c00980c306aa0d4c1f783f700ce2f941de80f906fa082c107841102c6047c04843f7802633dc4c982ef81be00ac45a80e111dd030e067802b0186069c0098cf702de0d646b98d75065613944c984f31b3e07cc06f884b03b6280459882ed8a460c1c4158b1b0ead05a6119820c819f030c0098cf703aa05a410182ed06aa0d4c1f780cf17ca16e408f80f9041d033e1e58d1b019d0bb66b982ed0b7218f455442ed9476330c6c280cf98ca025a061c42b0156004c21585d706c22c0406781d50b7e080c1fb8cd71b1e2f8400282ed05de2edc06180b687ef2ecc17783870c1d033e009842b0bae0d84580806503aa033c2df8d8f176607dc177860f19aa0fdc06040df9096037c50040ab83aa02aa322ccf70c5300ac4f94623802633dc4f9460b801e1882302c01b182d17fe00781a100be0aa40ff805c8bf72e4c48345eb871a02da2edc3211c99173612983b31a12170e1168ce48b6f005c2ed45b5804e0c945594351871a1692125c2d91c2a0d4412545a5959e0d5a2ccc563142e2e046cc457188c6154206cc06b05ca03622a8c24515251506142807118f60c847134523860a0c1c4e245218ee21bdc4148683106106ee0e7816903ee06ea282cc7b0a7d13ae11783b90ae1139e2ae853b1935129618184a489b7154434a417b82f62cba266c5e51a7511f623e8a5a8993130456c448785fa1254689448383ba37d223eca6d183911ee14388d888a3061c054444b9c462062224c139141911062478468887f009c55843ab886a062c1458b790756112a1f2c1e7091d0eae1ba8d46854f10bc1534383848e2f7a177c02b05dd007e00f85fe817302e41054379881e150212dc02b04b50b3e17482ce814b090c0524053881a014a1b5c0491225007e0aa801e8093012404f431d839611f2092c06902490aee2328245084e11ac24384cc815b02b43ee80ad0ffa03843f585e7100909e62b584d70b2a16b2111c2b91325066e2138e58822b175418c84650382347405a40ad822a02b422889368333109c2ef40ad822a027c0cd8913053a098c11182b9015a0de472a8923176a14ec0cc40ad860a0a742138d1d1176395449181db176a159c291853b0aaa1a2c056859917b60dd413e81410002))))) (q (q (q (ReplayFast.packedGroup 6 0xcc40588a2a81bf024445381cf0176182c05d809101be229c04881470122275400b804681bf024445380df0122279a06fc1cf012202ec3b280df084a024412189d5141a026400b816b0fa6282415381cb0242042c13e817b0cea20f206fc09113aa2834502842b154e0a2c0c58ba1141102ee04880bb01be2f4c11089b281bf037c05dc1af0176024410a883313f102ee0d780bb01c603f2086c2fd16ad03f60868e51042a02443c282d919ee000c0078bd3041a1c2c10c80fd1146059c1864173853e21320b3c22d0f0a38740e281b11532152c17e851900fe2da406386830fc90436048888281c706bc72882f7035e02441b280e1027223f467b8bd3042a08341168219001e000c04880e302ce06140cf81f702e604343b886f710720b6407e40e399ee2f4c10a820d045a003c00184291c3a02440e281f5040207fc0d88c0b182a152c1d7851906de0b6454c808105fa038c25a848286df1b443b8436585ee06bc10a8cf7041a08cc048800f17a60854106822d0432000c1b281c502ce06140b981f702ee14fc2ae810d0a410d96048800f17a60854106822d0432000c70e81b10a8e152c50b855d0da20d946f7816686cb07d40ff8c150a410bde17b81af042a02ec04883650da2207a1b2c1af012202ec67b800f0e9e2fbc10a820d045a0d944e8816d0b6a11a21b2c18b09fe16d44e942f7835e394405d8091138206bc10a87bb17de33dc10686d1000608b440f82f713a21adc17e879e85ef024467b800f0e9e0854368881f17a60864145818b165e2bb429f83750a2235842f441d58ec635a438e41af835e024422441af812202ec0d789f70122229c04889d513ce0bdc1b281d500bd0d9604889d50daa02443b282f7141a10bc3938b4d107a15642b18b6300460dd472242f781220acc50482f7140a0b5c62f8b39107a0bf407080cd16ae23ea17bca050eca283414182d7169a03f417b8558835f02444fb8091114e06bc212809101760d9400789d513ce1f4c16c814709b6282421684250342017c0fa81ff0936181422d883d04fa18da1b2c0bb012227544f386d50fa632f4528855b09be1a2a0d7c0910176229c04889d513ce1f4c502828305b2051c53c862d141a06bc41e42f78432158c2c483aa8177005c67b80ba84c3038447540bb81760982176c1390ecd09860488a0d0272279a05dc01719ee02ec06fc091136102ee00b8cf70176024406f89f6839f02440a340df81be02440e7425d8dae1bda0e7c6d7107902ee00b8cf7017506ee07088d48177024405d89b082c303843c940df802e10ac09b40bb812202ec06f81419b3623ca06fc7d3053e23ea05dc0bb012210ac00b80df028208fc30c89f7002e10ac0488137107902ee00b842b0175050655083c4826f2e745da40df86e20bdc13040bb995632bc13040918056024409b80bb167e39540e082311aa201cc6718603157e119c10a8141043219540e781bb1c3e005c0b081d903ca07ec07b85e706a635c41ac85f708b628044258a91060a0bb205dc1370122037c1ef813704ba328405d425d826e09740458cff017702ec2f3862884bb02ec015809101be04dc1ac825d131e26643d882d9147e0ecc12983a484bb02ec01580df026e02442f3825d0c520854368882e84bb008c129814506de02da0bdc02319ca051467540df8176005c0bd8644817704dc05d842b002e175c1b280df078601d41fd835704ba2bd416440df81be02ec00b8cf702f626fa06fc17b0176005c67b8137048a124406f40bb826e024405d83df878601d41aa8153195604a41e1835506ae190c23180750056023407b8bd3019e35cc63283310591092e5e9821509662b6205dc0bb02f6092c4cb8091135626f41a1c2b50f71092e05d817b137e08542148408817700ac122816f02f6092c21484cb0992030c09b809119ee000c70e802b09d60f7c1298145033e0f0435b816706520d0c0fa80ba87bf085436883df106913ae10a820d045a067c0b381c50bca06c2265c1370496085404886d107be132441189cb0b9a1ef2264c24b042a10a40bd84098812022c566440988523284015842d011633fc0cf8363067f126c0b3845b03ea0abc204833f09e6123a125c17b049602442648a010fb60ad450844c9939a0acc4ed424b82f6024409b824501be094c2488023028a0f041de800f016e2bcc1be8411062a01620d4c4cb170a355a0bdc5e7026f05ec09b801719ee00ac2f788ee82f705ec09b842b002e06a412588f319ee0244122879905b613244828a951211092e27585d6835305ec09b8017085633dc048824b11b61e640e581a9120a2a9c484424b82f604dc00b8cf7132624220bdc1370856005c2eb817b049613ae03b8b8b166a34c45cc424b826e10ac00b8cf702f6038443d824b11622a9c45a41a98352286a125cd690a8e285c50981a9843233720bdc137002e10ac67b809102f606a4122824b01c222c454a88b48993303c28f827d06ea097430d835684970ee41818a490b760dd42b683570ac6186c2d341a981c2227a0bdc091026e005c67b80e110f61e2c14f889e803b00742ff4137805605ec125813703521c6a09bc24b005605ec09b84c911e62e2c23384eb11de2f4c21482151c8e2d942588c0a89d700ac2128dfb11e11326125802b02f6237c048879105b2132447680fd04322f4c47744c98496) (q (ReplayFast.packedGroup 6 0x2045e781d90222031c5b884a8803f00dc09b801f0552207c02380ad0392090c0d3816f104a209c1b288210842078c39c84c5085e169437d836706c6040c1c28c270432104437a8c1105561b4a1b2c047015a09760c482f6803f04dc01b82a9003d096e312882e803f007c41e883f084e2a9c2418047015a07246148c271072012e1c586f6803f011c05681c904ba096c17b80b306ca0ebc0c281870432012c61d8849108e377400f43af808e02b40e482f706ca1be4148884284bb011c056846317060ec41b28842826f00dc09b825c8553011c6d080ac84bb011c0568da1103e264c4134137806e04dc12e8047015a20a4154823f008e02b43138c810eaa0e960c38af885531b4410884d50f81097612e8047015a1b4410882a90d4a18944f942a983b62a0426981c70dce0a443e2425d905a08f44174137806e0aa411f8047015a0e9400a825d0da2076c1088a81075e2b1c6d880e1026e23cc640875c875f22644538427026d097611f8047015a1f9417b80e1030e097464087ee874b011c05683a50da2084461584d2874b011c05688310ee20e9441f42b381c217b2154c047015a072405982f70432061c0db809905220da463886fc81331894425404b8ef21dcc36f8777055233a201bc0370096026415989c08757083c5878232874b20cc10884d88567275c15983a5008e274c4198211065e27440c48a7f1ad50e960f580c482e705cc10742b393920e944eb83ab0566274a1d5c065034e2c341d580cd02e50eb60c48b5887570e3c3a743a593ae1eec0e3883308de2c320b9c23303d62dba04cc047009600dc496404b806e0e9404c86d7009622a42de87d5038e045c2ed87670d32282a025c04b1c2e045c44c81730f09012e11f804b17da061c12a43a9947a23da12ac8fd0faa071c103c22f16b1026636b83a5047e00dc04c8047047e081c2548e170097008c0a282550db2012c1e243a5834e2c341d28232843f20cc10f8b0c874b385c16342ef8952081e0238d1c80fb085c4194037840e0bbc03e8036873f118c2e583210a86358c1df83bb1a82124c1b18353151e392a01bc037011a2faa01bc9c7008e00dc1cf83fe806f0e9471f8245145e01940118145016e0dd41c3837d0216104430080d104322d5c01b8af0874b271c1d2804707520ffc71c8a1501c214ec2dd888087530e944e789dd0d0a143a1d2c3a9008e09d41d243a9808e00641228491074b0ffc070863d0efd0e7e070888a8727008c1228a2f00ca38fc0a280b7070e0df420880d10bf909d60368e3f04a605141e082e70187006c20880d50bf901f66938369084e09d403e83b1083219ec1cf82c480fb069c03e8ba31a4e0fbc2138369048a05bc0618393079604ac1ec84a7089a11a45cf4393884e0da471f837d06f30fbc27840c3884e0914061407d808e0a443528ba31a4e0fbc1ba842706d2069c03e83ff079604ac1ec84a7095e14ac108823309e6083c0f58219091e2b0c17e83790dce13643a94379808e09b42b080e114ae17d40af4275808e00b41228371075a01f6352807c840f0bbc4ef820705de091404c85bd034e09d466e821906f21dac3ed818707690de6570825a81330ae4023816f006a00b42118098840f0bbc4ef82ef040e011c27283fe840f1b5c1038e1704a601f41d98379071f061c17b437994021da42878758840f1b5c023802d00fb385c036802304a6051402583bd016e0d3c1be84110bfa0c541bc807d040e09642798413082a122202bc14f00ae15c21b8c2b9008e05bc01a81e300590bbe4c9814f034e2d44177424986ea09221b7c21906990d960c48de7160a2d62186c20f09661cca17bc1c9171102ae21480aa85d70e3c72342a780560e4c4eb429f99d2061453a420386b21ce20e9c3050ad215cc3448554839f090c04c418d877e06320dfc7b305b226920d7c1390f81045e07088fc81230ea410a8bd3035e12c408b8aff15b1011e04881bf0752011a0dfc091042a20cc0d7c21508522b3457f84e9081605320c5cb3f0ca905ee68c88f6816310141fa813f016105ae1188cb682cf07040904091808e0244096ca0d1646048647d80fd81c2229a06fc01303a601a406f8415167e185c0df40df80d2074c0098afd05d6080c6c740b1846201cc0964047816208540238091017720cc4d940b1812226c4023c0b1008e085405d820d04660854106822d17a6086404886d1143e0c6441d831b1c9902c60238ca1012202ec0238429042a02c467b800317a6083406f812101fa08ca090c83313d103f604882150da203f4106822d17a608641108a0b107e07742cc8b0881fb1bdc071c2c70ecd037e10c824308c62a9c04c8a070ece27a42828b2e8163011c04880b11946220a058c0470176024410a8cf7002e2f4c10686d1103e086411680b1143e274a058c5db17dd011e02380bb01620244224806b0026090c531809113ce1d940aa806b0486037c50481dd0b9e36d40488a09002628d441e86f10d29037e5068463154e10d463d8db50a7e2ed42a0883c8163024422480bb01620244453800f012218840a340b18122011c4f387650fa6072c33987290ab6135c28040478176037c05880910026038c441804717dd038e0358013085629a41748aa51bc22a8a058c0df017602444ea8013048602442158a690b5e2a941b88aa3081a2a841f08cf90b56) (ReplayFast.packedGroup 6 0x7c0618047063200ac2ea40c3808e007c01585d5003e069c023802b022102be71e87e080cb03345b74057838e2d6a00fc037003e015c10f89e880af011c49b401f806e007c0578245008e030c02b80650c4a20bc0ed86d104222a043ad86b11902033a032c245145e0194065814f0eb635ec4f84065848a28bc02389930eb6061c03280cf81ca0ffa032c02300ca09145178e3f028a02dc1be83870822042c068860116de08640ec81770c9214f41088a251cae083202bc0570c4a20bc6ac87c680af033c061808d00ae23c4072c0e1112d033e4c987c7177e2792061c04700fa27ca057c037008e02bc1228371132624ea057c04712710296099835e806f007c0728037014a02bc06780c281c731343f740c38186038c29f8bb5048620fc09e81e304ba20e209ec48302f230bc10c834d1071038e03580e318f6118c241810d8392309a071c0c30d62157437b8767158e038c08640cf803e00dc07280a5015e030c06781ad0a6a14fc0c881ad0a96090c517813d03a906b603581a70ace14442ae81ad030e0a146cc803d049a0bf406382d1156a1cb400080bf03b208cc2c18a80835b090c5178bec8323061c5c8413d8486150c0f182d1199a1d82067c0af048628bc067410d84861d8c3b081dd098a2b9c21781030302086413e83170802093417e837505a22b3c55a40e38486078c3b040cf871e038a061c0c3141a20f4358883303b635143b240c3914e090c5178765030e34dc29c81771832086410582110c7e0b442a18a08815f36fc05780c31b421ac437680e10ddd030e32181d708c614fc2a58bb50c4a21240ee8a13039208640d640af818601e41218a2f011a032c6df86bd0486091c06780af0d82061408681378d721692057c243019e02bc086c72501c21c4a067c78701c21c7a065c0a1073d030e0658bb50a7e02640238243034e28bc0468cdd043205dc0c380c28197090c0eb80cb034e337410c81c90321032e0d38cdd043215742888a2f008e030c0c3828506fe00fc561824d07a2041a061c07d0ed5029600f80e5006e090c05280c30196033c0e3825f021a078c09b8da1107104de0e381ab0a3201ec2ae8567050633345638b7d04d2093c16e82df0fca1a746f140cf8196090c3b88ac7019e078c3e740cb8d7a36fc065825f0356075c09b81b70c4a22ca09bc24303c6189472e890281971af412180cb0a7e2ed43b981e30eea04dc3bc40cb83ae36fc35e80cb0c4a04f43c641d78aba159c03a83c306ae0d541ba835907a9032e6d087728187029406181ab0196090c12e87cf03c61f54023832e8197030c0d580a50d7a36fc04680ca8357152c29a857e826f0dbc50940cb819604dc0a7879a826f038450a8788815f10840388247015d032e12181e3026d030e052824301861af46df808d019606aa057c73906b20d8c1b384c7015d06ae0d5825f036e22ac3878b93116506de07088ff0bf61c820d5c137027a1b845c9878c827b03843718b930f35032e6df86bd00e2090c231854303c618cc168828104fe15741288519013a04dc0e3807f0102032c07483d30afa149209bc1370f29030e06180cf038e097c086c047141604f4586822d0759033e02387d10faa340c19787ce8187157403884630a8618cc168828304a2090c0f1851911461f3c0748dae815f0c7c6ef8250814b091c05281b7015e159c0d58463021a038406180cf04be2412061c075018506de29a854b176a15fc3bb41ab834e02bc3218cdd0432033c0e38191836e0262067c6250fb502be506883d1a7a1f4a052c0cf014a02bc0388247034e04340c8853f011a337410c8a1301c224120c8c567018605c6070814f121104363c5825f1161033e023836481870f0c1ab80cf06ea31941d340af8a860b4419084630036011c0d380c30a7e0d943218cdd043205e40ec80af01ee01f41a987db06b2071c0c840c38a860b442e583d708c601c412381a70aba09441ac836502a6190c1a98cdd01ee0df406140a5808e091c00c80a481cb011c01b82b9048605bc14e84630372011c03e8952806f043401b801f02e20e2402381ab113227e417b80e5028206140c4875d00ce27d41978d5b098a2a6a0d5c2451b7e06ac38481c9016628bc10c81b70fc506ae122804713260acc3af417183560e2c0b881c703ae080e4fc8ccb1061075e0e3899314ca20da0d5c38911321e0c30f86bd05c2228444d8db9040606420b8c047034e075c12382f50716071c1d489f905c20bdc11081ab02e21a021d4c0e111e601b40238247071209144c98a33003209d412f89fe87171f244c987cc871327dc4c98a0085531d9c6878760821b007c01b8cdb0552043462188a31a1e22a2086c01f006e336c08682a8827b0cbc50140e5830e0a14360824f01ca03ac697410d821a0b5c666813d03b60c142fc413d907e343c41c410d827a334402381c905ae0bdc0708cef030a0ea407180cd1c1209f40868a4e827b011c1c481c705b20384666813d19de0ea40e3809d0a4e170c0d8438985ae33343ea8d0f0f9d0d9603e8a0c8553087c66d8a0c82e709d400c41118222252a09bc0e10f0d00de01b80471296011c14e81a70223011c68e84a9015a01b411082c701a605ca01bc047003e0e2432582d706ea19341228047015a00dc51789930e6900de02380ad12d2140c28d82d713261e8426681cb1b6e))) (q (ReplayFast.packedGroup 6 0x174c0f089ae800f107402e841b001a010c24682d7000e29e413e8dc08087019420e81c10022091412082430836010c168833d148a0cac1ba89b309de3892021c0430012003406b809482af004420e81c1048a08fc4c84043842200bc20e81c10022010c03280ad048a08fc0e281a903ea055c12d8991060a057c16982d50a6214d42b1853b0aaa09a4160839907d21cba12dc245040f09044cd4157802207140d481f5048a09040af8c4102ad07d612288168353091412189a480cb0174004806480bb001c11f8009048600340fb80d703ea017404a85b9068a0f8c1784063882e106c0318048832f081c40540db8c4a02640d48837032e0a4412280db084209cc179802b04b620bc4138849056a1de212dc197048a339c13941a984e6091406d842105e60f6c3f44197832e0974103405386d22e8c69382a3094e014c30e419781b600ac04f825b0866065c21284590352321c2fb834b055e08042df425d909600ac1398047015a20bc37e81871b7e209c08dcba30bc20dd408d82110c92057410c8531157e158c5b9812a8237354463540db82360974312827701b6212a13bc11b0522026212ec2730131046e08d82070132096e04f819304e5046e015825b04ba011c05682771042062408d82b704ef011c05686bd0c4a211212ec01100560974409411b808e02b455f8d8b1aa1036e0158ba31a4e17841f780db06f609dc1e5811b025509de2138ba306d208c418640db8d4a109c5d1868f06d2375406d8b6d157e08c46c3427384be081c00886251039097e633809e84bb011c056801110221af440c425598d2083a04cc09910790226229843d0111081e312880e8113018c0444083892e072c1708dc6800b001404180fa83ab07544364203823a027a066c2fb019907b60c9819083c70ffc088817e83bb01dc0c681dd081e0c3c62c83470c4a13cc1f241dd80ee31fc2e48ad5010b30fc2fb808500c1076e10c8375079d075607088ce838f006c2ec41b781c205fa0d7c1e51c5106b607087008357091457241a781c2219a0ccc273118906460f6809e831f1204543415797b6266a01bc047006e214a088c157022105860e0816082af10d420c88a9002226cc08bc1c1022d04f607088f6826700444cb4111886a10e44c1410d919603ce0708868818b07c406240e381c22342068c0e111a5033e7148201091d03361668cc90595030e6c182cc80b70dec62240578cee0d8c622401f89361232008c05b0186007c02b8011063232c4067401180ae016c0618011003e09040668021166e011c05a802b1b4220c4718822f1c01033e015848301e6033c368821115020342067ca1d0ded03360158da1071e1bda02bc05b0186007c06680e300560c642418263019e071c02b8a65031220f441c8bf9107d038e00f805b019a0c64061802b04c603cc06781c7101a061c53286f6819b016c00880c3003e00ac13180e30042033c0e380cd0056071c0d58bc10405038e015838f02221d74154876480b7007c02d80c30db6038a079c02b0265038e1c780d180560bb202dc01f0186004402d801f004e030c068831b19be038c0e380cd04ee09f40d5855d1bd5038e18c802b008e1f443e781dd185630a2068c01f004e030c0158263019e071c0d580cd17820e52066c02b087610c421b8a0714b2282a02dc02700560334375876700b606ac21d831b0aba09dc13e8dea819b091c02381870056090400c843f0272095202dc02b0dd61d9c3ae82d9035610ec6e4403b850e23fa008c01f018603340158241034e00ec0108011166e034402d89d311c227441178cdf05420bf44ea89d70f3a2f2202dc02b0d26016c21d8a0681a300841208011166e033401580d113a623846b48547142e35aa068c02b034e016c21d8d0314150046066802b0022274c3dd81dd038e27544eb805714b206144e882a119d10046066802b04c61a4c008813d031e20e45018ca714c1004601580110d26090402385bd087e02d40e48d190312081a01dc01f0186033401580f30906034401d874f1ace207a01dc02b0906038c08680150075038e0158015185e14f45128ac70b16038a09ec1a70312333c40680ce81e7007c06180cd005603cc09c89d681e7007c01380c302ae15340798187005604f43e987d50d6a1f3a079c02b01e61d840c282950eca33a43b34157803e030c013854d031200ac13180cf027b00ac40681338272282a079c6eb101a1d8a066c133019a10dc18c802b0482069c023816f00422cdc05a86db01e6016c4e489d1174a127c66f40f3819a1b6c02383190042090459b80b5086e00ac0d3818900b6207c117815680b700841208b371836337407980d700b504ce066802b0266097409e874f074a207a09ec015071e00ee015803b0ec104ce066802b0266292c4e8802b054e2752099c0cd0d862d541d083250886292c6fb8a5503b20eda066c133019a10dc015813d031e06444e8881f05421a840c289d519d2275a0c8c437005606643498a04831f00ac3dd86930f9d04f60158263019e063c40f8199107904ce06680d18056098c068838f00561d3c3b087650d6a1d9a068c0d102231bac0c786f6819b00ac18c86c3019a375c14b89c90f7627440e381891b5a2d6429984d70b1a16b2066c0cd0056098c068c1871c76033e0d787d4819b00ac18c80470e1603842da80b48187) (q (ReplayFast.packedGroup 6 0x6340f6810d04ce09a403b846704de06ac115426f83da1b3a134c1ed021a024404e83db0276218a133c1ed021a02440c6809d07b604ec133886303da04340c6802b01f607b4134842100bd09a613381ed031a01dc233822b97ce0a0c070863310da08ac2a44267821a02440c6809d07b607b409d802b04b7232446788c70616096a09dcba705d214b409d8aaa84b71c5401588c91b2a0d6463888d2831b02440f6810d031a0b9c02f41cf88ce15442058363166a073c1a98c751c9502460f6805f04b607b403b810d0056119c15c8243006231fc1e188c70f1e1c5417088d315ce024446685170069024623380911c8d096e070810d03da096c0cb8d7904bb053c438425b83da043404e80e10c4a21c20c6c077031a350462c420f80ee119c3658427041d04360f686cb021909661b184ad07460d4a036c3bb0826103c036425785c21e9a11ec2d90ae6157c5d7403b947a00ea044c089013d013e1ff804e81b3003406c4015802a16c20d0c1a1084a10b424d845a841f29a41748d650185081e16b80ba8407119c5a441f78ac616245cb41d9818e25520d8c381018a02b20d3c1f918dd013e0f1804e82af0444618414b83c611ea0a2c2fb018504ae03b8467097209ec093cc9d19820f5c65d41238326011c214805e823303e407d80cb00bd03ee0a7897881f3264c4bc40c78062017a036c0f90ced01661b5802b121d014e0138ab2807b01b42f94031828a0da41a984270062102c1d18c4a806f02ec0088998806300c41b483550b6e0a44303810b02ae00dc10780fb02460a4a01bc03d06d20d4c1aa815700621a9467085b70d1e082407b8127052500c601e8211006200da01ec36906aa109c706403786d20d54148835300561c1c01b86110e0200441be870302ae11ac3848cf50e1d00de1488607006e1dec38940378b6e0a4437f802b0e0e1c04115801102361c0a018c5b706d20d4c0158053043200c401e862f00b200b442882bb006d01662db829104560da41a98375084e0be44358011023621e201ec36906aa0d4c1f785b70522181c3bd8cd317ea0ec410183ca806308642db80310866026a018c219041e0da41aa835307de0dd42db82910d1e181c015811909e601641be8157021600c407d827d0546052c683861d03ca11ac6cb802d184a09ac06385610a1600f40c3887080b30464015889680a716dc303802b00a601644488119112d016642b8aad0a62285c59788650ef6225a029c36906a6109c63880531baa2fd4274405386d20d541a983ef18e20df4279861102ae00c41b4835306aa0a8c30e84270b6e0ef41ff823f00a6113420f845504fa0fbc27983750d4a1a3c095846b0466083c07b805901b609bc24781d908021df443086570175016602c82fd04ce15942b78b170176004443a412b87fe0dd4015802d065211a413585650ade04ac06d81e5184a031c23688708257194405d878308a22272018c36906aa055c148810b06a60dd4213823f04b204ac1688c650ea21a6c31d8379068e036c0d381b10c0610b42278a4503e600c4404889c8363107c22d81fd03ee387c22041a79c96115a08cc427023213140294157884e0da416283b0828b08f433d40f58dca1eac5de87a4818307c407a80c0826b05740e485e281eb123c5e58d1281c731c40a783f71326095c553409b967a027a033c1d1035d017e4c08157005625dc122806712da081c48c809b0e7e003c61e8c810c42065c3d680bb05b20c1459c8bdb130a15ac02f8515038a020443780e917a1026e017809b032e008c0a285eb1319026e015897700ce25b40c580e3017625f404d40e3805625dc033896d060a060a033c2071232038c4b0823f002e0c4c46889810056069c4bb80bb04b61cfc03387ad09221b340cb4067862623441038919002e08fc09a8207123210ac4c08b010626234400b806709f616c42e04067840e24644c0831311a2394c015825b01c6069c05d8977060a019c39f8961130a0a2c5ee8a790ac215942c38a250ade2dd416081b1076608b407a835684b70c4c468809501c626040d380bb005625dc18988d1188e065c18289610f5a163c13c879e840f2634071821f12c107d6031819683530a141a0418b88f226340a78980826b12440cb4007800e339a071c31311a2193c07180df0f5a062c09a873e831725b418988d1130206a405d802b12ee39541428609131104d60c5815681c721bc0718017085601cc09a41a9835226020b5c00d00ee119c0b582ce8353119c3218156834f0c4c46883c31a5a26320abc31311a1035e43580e1119902ee032897a815710841794095800e3202032c97f034e179c4794063800e28ba021c00d0016001e0038047048a018c055898080130a7448740078086090c20d800702fe002400882450d190026004800d01ae01760e88d8e8087090c20d800702fe091403180f2800f001c021824500c6090c4bd4043848a018c003823f12ce09140318007048225c4021821100ca09140318007032e0c14056841d0382256c63c81c909f9010e1228063000e20cc4c14007800e091420e81c1002202ea003c01100ca10740e082450486001c02189a5060a09140088206808700440fa4007883a07040088065048a205c20e81c10022091412189a502ae004420e81c1048a09044cd80650022017420e81c1048a09041218007065a) (ReplayFast.packedGroup 6 0x23f2006c45f18ee082a000c01b08ce070400088f1029e23aa000c6cb003202440048047053a015c000800d17da07440b5400d801201dc10189d68003006402d806100022e2c1df8077001a02146a080928003335c0308b8b077e058c03b80011a82074404b400186fa02dc000805c80b7019c00c40578032015c0a7805a80c3119c0ff812480b7019c004846700ee016c023826300c2101c110832f0722133c57b8cc70975015e00c826300ee119c0e88e29035e05ac0fc86170002015c02d8061080e042c110810080c30cc41e4405b881a0b94061405783a201dc2338b8b02c60efc04b82e500ad006600c814f0012119c0e0801b0122011c14e879b00d223a417081cd00b60944297855b01ce0afa02dc1cd01d603a40af8dbb1b5d006e0708068803301a400c8467022d0066004809108ce006c0e0806d080a13d4206840b04c6016c0348047053a01dc1218ae7055a07940d78c8903fe0714518883304422bc400c821100c2057c07885310a6e12ec2c484c1027a36a44e984970312111a00dc009008e006c1b2406d80ee119c0618145067a049c686405b8d9604aa00dc46700d2190c070801b01b60274482401b80122e2c03480e10776024403b815309ea119c3218047053a006c484805b081e01141a4813a80b7119c3218b8b00ee002456a805b00da1b740d781ab043207146f388071821006e2338c3f00ee006c054840f008a03541888d71068a02f4078806081532e2c56a81a7010902765c583bb0122098c03b84670012027406680a9081e082c0ed8d7081530024023821681230244365806902e2051a048c0690122119c0e080310012011c14e80770486038447c8b070e3a061c54380a911fa14c43f78cf31462293447b40918062083c233816080d300ec0488009008e228c19788a9007701a407c80f3001200ac048803b1156224c443870f113a22c4459842f090a108426283750b2e3264081403b80d203e4015824501220024023869f01ba00ec44888951b8a225c446873906b20b5c5148aef0ab607342b787811b9602ba01dc069012200ec44d889f06a2228201dc00901ba03e4079809106060ad401d8419082a046c08f8137021e1c4209bc4c50e721694263810306ea0d0410c827d053d047e087870c8237043c389403b8012011c06e806901e602440e0803b0b76313c2b584dd19ea0dd42ab828104fe0d6451d835704a20d9c1e582d507ce335407f86a90d4e100a087c2450d22036c03187870f161e342cb85a50ac62f0a06ec0f901e6024444287051112368c44587390b4a0d8c1b3838508220aac67482051a4901a6233802b048a04dc03486b3112901a61228467026e353c00480470d3e2e2c08d80f900d2119c1228ae70e2619a408f83c308ce0914573884f0776002400381090f1a2b5406e813b01b6335c0f0830b030606d40c6833d039a0b84332810f0cb106360e68667021e196a0c1c2e103060b0c32f810f0cdd060e336810f0cb904ee03b81e5063e309209bc091029e22ba08dc46701e60914048888511122b9c44540f981720024023869f030e03cc04880f9110a22246d1888b035613142d2842f0302092408140f98012011c34f82850012191c61c40f38062024445680090062011c034c32f1169010e03480428173037c01580b881bf22a409c888e81230024023869f0312024432482110416037c11088a881bf0024023869f03120244324821102ee29dc105802b01be088444b40df8422082c02a80df0062088444540df8422082c11088b481230024023869f0312308c0ae853701222294458802b0062224c02a888681230024023869f0312308c0ae82190a621624609823b03c202443f2806f092e367422384c101be220c535870b0d8e223c454843b0205037e114828d0985024601580910173053c44b40918012011c34f82190312308c0ae85371826078406d806f00aa024408d814f1115024622188b5111202e45358375168e1c42002c0051c35014e71b83671c190026004819303220026004805311962c8c4c14053801203ca01ec23100a62af401e8323054900260158009012203e2004c0910012017c01881368013002423280df085a043633f805e81bf091406f819700120a240e2809102760bf40c1810d0012037c0cb8289038a07c404880bb050a0d0416b8c0d092a344c247843515e5060e04880bb05060d041d9818317aa168a0c1c091040d04ee12280df032e002414481c5012202ec0c185b3021b1cf467e806301761ea443582d9047a146c02f813104ea0ffa06fc09101760c140c1800908ca091417182d9038229cc06f8ce7035a0ffa004c0910176017c018800912d60b5c08682e3032d0436043810c8013017c01880910276002409bc99312dd002602f8031005600240868d510422024405d85f1031a0b5c4b48d0b0a6e1d0439e815d030a04da0c6c09101760ad4122814f19ce1eba09dc10d00be08546a8410d80be00c404880bb021a075409d88c71942394438a860d0f1d04ee0188863012202ec1818ca10b7615b407085631b321c02086c09107fe038412e409183da043423380910c8603ea091c0630f5d03ee0a78adc812304340488467038e0772048c467012203ec0918cb881f702440f680fb00ce065a07dc18d012207b4086802b013a0f6c09d825b03da04340c6802b01f6)))) (q (q (ReplayFast.packedGroup 6 0x1ec170800d06b209442ad856f0032001c01d88db016e01e41228bdb0a3a026200cc2e1001a0d64128855b0ade01ec00c82b91c2a2f6c1f883b3004600ec03c80071036094c46c40198032003403d803b048e001c019834f006a06cc1e184c711b900d600389ab00462b3a019c019001a0b841ac82510ab2158c03d803b00f200cc0118007048a26ac2348ae68067001c0d9803311b201d45ae8aff137a33b4104834c80670d5c1ba842106ce0d8c003816501b60c7c03882c91c320f7401984a3011a05a200cc07b0076001c00c8283006a02041ab838d137100d6003807b0076006414188d705c200341ac82510ab615bc03c8e1517b60ecc129881880330b84006835904a2156c2b785590ac6006470a83b309f1006603d803b005600640b780470682020435e803480330b84006835904a215642b1807b0076006404084f880330b84006835904a2156c2c6807b0076001c00c80bb118a0f0c35d835712be2bfc65f89630496067200cc07b00762d9c315837500320d5a006c2e1001a093425f8558801b00346628354801b0a0c03d803b001a166c29d80a506aa0ecc70a80811bfa0062052c59b0a7600ec00380b8801b01ec01d8007001a14ec05280b991b60d5405bc00707660f0c70a89a8814b0a0c13e82e100760d541d98e15010211c400cc00711ba001c1e189aa801b01ec01d80070a6a003423c8019014a08447078cff025d029625584ae80330d4c1ba83550766001c46d83c3149226a2006c53505060a1413e807b05c2001c00c89b713761d2c0d08929039a056c7078475030a08441a98495001900661418007003231c44dc401986aa001c01d827d050a0a0c05283c30a6a0b842108471095e0844707874d000e00640238bd90046257a052c71711ae23640d081b303c5020600389a70786235a03dc2e1039601ec04085190a96166c6db84d708ed01ee05b82e1007601ec23b859b0b3a1574281824d1b6e0a0411a80a480f708e4170807b049a0a04052c0e907a6029203dc2e100f502de170825100f7157418e403b80f601fc01d40af84260d7c283854e80ff001c3128221071a0eaa03dc22f03960b846db854b0a8a140c28c855d0b2a01ec03f8081026236ac339824d04a213dc23a833907a60a041ac835306aa0d7c1ba83b30af615dc2ba852908c2161419d84990612050c27683ec8153048c3a0409d8d621cf204bc00712be2d9c4de408f81c2052a045c14f137d022610e81e90239021e1388088810b2d8429b805480cf001c0cc406193c2020c4f14025804a28aa00cc007025e006405640239326008c214821504b201845668aff029901860118ca1132608542148259006200ac2168429033e0cfa011c9930062138c011896f0062008c003899302650176003802b131e00444b24023800e138c0158023006e01740088cdb00b10176003802b1326268a011c0071326008c4d5805d0d22036a02ec02313260064027803b800e1a5a011c4e3002202ec011801109c6336c0a440238032336c056401980620914248839302e5001e00380db007607c4037824500ba02ac1448e5500320ae44c98023011e07fc045820115e202fc1fe8cd5062a1774253837d16fd00ee00c82b9000e036c004804700ce00ea02ec061000e036c00480190572011c0334007812e00ec04b800700ba006400481d30a6e29dc042808718462d3a04bc009008e006415c809700ad021e004805d14be021600c82b91326021c1228085006222d204bc009000e006455f821903a6027453b8096813b3544108800700ba006456281d2810f0024003805d003202a46a88abf0422086404380db03a614dc53b809c810f021c054c0090152006415c8047052502a6004800700ba1af400c82b9048a018403480ab132622ba030c0190572264c45a400780c2006415c89930056002402380190572001c072804e800f002402e8019057200ac6a88abf04220864561899301521d6c00384a10f8616a44e140a98012011c018864e80c302a405b800900320ae4023802b048a0184057804e80c3002402e8d5104222b0c023802b0c9e1d6c0038060816f02a400c8009008e0ae410c8abf009e00ac12280af93e602ac07080b88153088c00c409d82be025e3fa8178812710b424d848a8123131c39c408593be02ac4ec405d8012011c015802d0012011c015805d00320ae472a8d81009d01762328009008e02b40f88e5503860174048848f010a2ba41ab409184020a22042c48f091a0fe421a84f280bb002400c80470572013c17e85dd06ea2c6200cc01900ba02146bc8624810b000400c405d8032017445a846703820dca02ec01900ee119c63f83bb077e13cc00081e71c52033c10085c507fa073a026c1890506364c3558561009a164200cc0190012011c0b7802b048a017414e84650372250202ec00900ba011c327805d113e0024023805680db0384118804e80cf021c02b405d8062002400c824500ba00ec44084650d7a379444d4061821208c40398abf1c7e2d741e08dd1082203bc0d1405d932600c400c8009008e273c35e8dbf13fa1d7c003810901c2013c1188073157e38fc5ae83c11ba2104407781ee80b7070402bc0e1009d0066015801913ca264c00cc467038200ac0008d7919ae006407f88f0803300ac0008d7901c2189444b4001800200ac00d86cb0272) (q (ReplayFast.packedGroup 6 0xce00b8029017601140054029802e002c00380110052036c0198691135500ce0038996805300a4008800700c6265c0058007068626aa014c011000e26f200bc017005200dc002803100060d3401a800b0022001c0198996806f011c008800700620014001834d00160a746df8996806b0044003874c805300dc00b40258022001c4df40178006082c005801700be0854059829c802f000c002800700be0d344b14003829e000c0128007002e0044005829d0052265c6df874d00671ac400687b8802f00a4012800b002e00d401986b1000e002c4aa800508861cdc0d4896300be370c0484035829e005c0058003053a072401a802f004a00a436788d3001625bc4c5800d03ae02a42a58b9501b500d600b8035029e1d0201ac017001600d4014828506820f0c07d4035804a002c001829d002e014a014c0250016000c14e8017005200d405d8041009a014e10f896e809b005c01a80bb004a00a40058003053a336c020c00b000e257c4aa84a50e6d00d601480250016000c14e8005000e00442348035005b00440058005000e09140168dbf15ce1d32016c0110016001c6df874a8053005c02080bb0006002c012829d008a01340cb806319b600b401487a4809b002c00b80250006010405d8045053a074c281804d0d5a25aa026ccdb01750116003895500661a440fa4041800e00140058025043209140088469006a00dc57389ab137a0ad402080db00c61ee2020cdf103a500de0088007011500d60038245132a2b9c4cb4025800e00c4012801101c626fa014ca2707e10096018801700bd000e00b8047018e005c0018025008e002c05d8e51042a32840168033041a0c0c11680290f3e1e92014c00b0706003407a4003800a109400180288067001c4aa800d0f4500b6005896b001a1eaa001c215041a33dc0018e51000e08cc02983c3027e0d5c07b81288053005c012c04700bd00660be809a8017002c00bcc9f0009002e003802b0016053c4d1400b829e00440158978800b006400b8011001600c40c5800b006200140158b6713e500660058031000a00ac4f74017805600140058031000e2682005c017000a00ac5b389f10056005c5b38019000a002c311809e801700a4015801716ce00640058005048a018c012802d0eb6029c4f64029802e00140158b67138d006600b800500562d9c4e3802b002e2d9c00287c70056005c00280190052097c4f74029802e006400280db00162d9c015804113d9006600b800500562d9c4f880170016001400c8089002e2d9c0058005005600cc1d9835506b2271c002802b00520ee403087be806700ac014822f0f8e34244f24029805623c200ccb67005602344e3802b13da00ac24b88f10032072c3e340198af21f1c2a282e10b2a11d200bc00b00220014015800700ba25cc4ba8497002e1e9c12b81cb010611d41ac859b0b3a0d542738503006e15e41e188c8802f00ac0088119005600444ba80db002e39440c54017805625d40ef849700b237340e485470a8a167c2ca847f09a211ca005c0050056001c309899f133a263c00580db002e07cc4ab8333008e00a40568c2f108230a44d1853d060e071430a85a1006e036423f8677093a134457f8686801700140158007131e184c00c87b100c600a400589568053001c015899d0e8a0a3c023876f0532247c2c982191a0a14dc10582110269006600280070056263c4ce861300f20b8400b8957008e247c30a81891aed005e0158005000e002e5b389a2800b002c043800b0032097c00289df0016006404f80170856175c1b08195021600a410e8a971c5a095461640198016001c10e808919b9002e002800b00be00c40a7896e801700440028007003204bc0198047001600c40038b67137d00ce0038019025e011c002895516ce265a00cc005000e00640a78996803305540038031002701f44df400b800e0762002c007005600340058013000a26d400c895d008e0a7401989a7006a07cc40c81e1008a1ac43a44045808e091c0178187050a0ac40d2867c806b00140058007001a00644ae8047053a09146df8e228067001c12282d706061a44603844a8033002c003800516ce26e2002c013000e00440028019025e394402f40198022002c002801319b6019404e81a90786035a002c0050ce20a72002c0050027002c00687d7001a002c00387b500222d9c3d4400b801a002c0098011006600d431a8018806b00440328b670f9900ce006800b00260044141805506820f0c00c807f0a061f6c3cd8b650536044a00cc7ab16ce1f62009c0070f6e00cc3d18b670f71002e00580131ca200d414e8283000e01541a08537078600ec5b384b700321d3201dc6bd00cd00d6009806b048a2bec0058e51053a072404286bd006a01fc3a040358016004c14183411ca2027c1df82e701922b546a080448067011c026829c8027002c00980071ca20a7435e803300ca18d44af40339ca20a7435e803305ae342c04b403396ce001c4d5401380163944008829d19b619c405d400b8066011c02f8005832a0914012801300521abc10e800b19ae0012019c29d0066027c031803316ce001c4df876b03920212019c6bd00bd00665a18aac801b0b8401d8079048e001c03d800d06b209442ac855b0ac615bc00c88db016e00cc4d4807506ae0dd413682fd0592319471082fa8067) (ReplayFast.packedGroup 6 0x24023802f009e00cc18283b9148e0dd42e34033800603843f2402f800600246a88abf042208642508649030a00bc41e883f005620e2017c003157e086472a8009005e00c64fa802d140500be0018abf04323954004802f13ee00ac4fc402f800600b45048a0b1bb618da016c1e1141e2972015cd231bfe07ec70f40018012011c00580ad004a003c03b8467196a00ac3658001000605ea000c1b3000100ae001846702cd00a6009801d9646000c5f64007800a001c007801d004b0c64000401d800e003c09c801c8047000c44c8e4f0f09007600e8003141900760018009004a00740118c3913f2281c2ae8bd68047001c011401d800600940048007001e090421880ab02da007461c802913f1007616b801c805315742628181020609f410c824f153e2b0a00ec029000e003c21880250012007461c4029801200940c38d4d05fa14ec15e40258006001c00780158012011c08a4007800600240238263050a001c00a82850012061c01283c71b32301c2b0856907a2142c52b8a77007e11140ad8177073a089c11b80ae804b002400a802b050a00a412683d10a6211140c38107007e1444285853f0ac209940bb826b047608941cb83eb004900ae1428009002a00a412683d1066a061c2b1850d142e09ac0ba803f02ee0dd41cb83eb020a054410c84030006014434e4029830e0a142ac855f0ac6143450b853704d600fc0bb844502b60e5c1f580ed044e08dc1bb8553042500561428009002a35740c3837f159215641f5850d142e00fc13281770736089c11d802586ee086c2848580802b000c14282630012011c003c1b1015a0a7449e81f102220a240e282d7181a121c603400580060014491804712b62d9c4d94005800600540028007102e00a40128e170375009658682c7046500560018015001e04e44d940158006001c40b8015135a000c0aa89b3161a0cbc0f5823316e2034c163401580060554024801f132200543d982e11999001e01280031366000c0aa8991027220cc110800f042200ac4d6832f0006084401589ad002a26c4001842f098a06cc25e80070d462692015c00302aa012400f8189050611f452f89af0a6204440fb402580060554024801f002a1ecc4d889b3084e04e4419800f042200940c48c1302ba078429a89af0a762a9c2c789a4804b000c09c800f0442055411f80150f6626b439884c5065e06f45c1827d134a0b6c53c4015800600ac4d889b3084e00944d68015066e1314217836d04422a72012c003004a000c0aa8049003e06244d9802d102e00bc09c8833001e084439d80a3182500b636b802b800600ac4c88029027220cc007821110ee000c4d281550d9200e40168747012a023a016c00302aa012400f8d37078e350c142856105fe0c041ae835b080609aa015c00313221b2401481550092007c01c81390d6220cc007874710ee084469b83c71a860a1431f8561066a0d741ad8dbd04d500a600189b2804b1d1c43b800301c2025446a40238272003a00fc0030012256c001821f130500762ae8638801f003c0088003003a01244b8401d8006279c001804718ce25c2007c003001e266a00cc003000204442138b34801f000c44782611646000c4f4400d801a004c001898300060654024400d800600444d9800d000601bc00789d714d6004a00bc04700d9003e00189e90006003c023894b0006004c03187d505b23334503801714162fc42b58a57003219e41064019808e08c400d804e802f000c088846503e2007c049832709e5004e0018766801f000c4fc400d800600340058983002226ca005c00300150036001804915a2003c3b3400b818a0002003c003037d001643b8003801618940068017000a004c00389bf0062000c4cb86bd1371005e0058625001a001c01589a28007000c0d98022801b0044002c019000a0034001842d08c60432006c01d001a00140098007002e087c4aa401d801a00144c6803112dd0036002800b032e0074012800d05060d0403f869101760f0c068400d804a001400581970006003434887a90176017c0508986804b001401589790026001c10f8956803b00140158865000a002c0cb8013048e000c34880bb0d76007402a850300760a6c02f802d0142234a00ec00510d5004e00e8003001602b40238005002602ec2318245086a2a2402f401d800a002c05680470006004c05d846308f2007472382eb10e20384270401d801602b402380051319004e002800b015a011c00e400b800e00940058033008e004a005c0310016000c014802280670044012402d800a00ac3c788c7001a2322012c025002f00c400b4025801600140018025017600a62e5854300e20c841dd82fb0692000c0f58c24804b001400ec0030572008c02f400b801601fc0018007004600a400580198006008c00bc00500bd002e00180cb00fe0094002c4e300070014001800b08660062005c0170006002c0028007048a11a400e8033069a33cc47a829d00be0044016899480670074003801708d2000c105800b004a00c410a829d0066004401b802d0e8500ce00580030416009410a829d0062007400b80bb01660102012c02500bd00a600889be803b000c1058005005200c400e82168053001c00b84690006082c002824500520d3447a8216805300a4019896f002e02ec001820b0016263410a8cdb0539))) (q (q (ReplayFast.packedGroup 4 0x1b2c007c00317ed003600180070002207c15c800f001a0052007c003000200140048e55157e274c10c802c801b000c00080e11105002e00280030259001e0078005000e003400e8009008e008423280690832002c0db8009008e008423283f3053900860e0800302410076005823f001e109c00b80690012011c00b829d030e007420c80e102fe354455f8211043207940bb8e1f0a7207140ac401d8012011c02d40178006055a006c007001e003400e8017000600140048001008e24b40018005001200040c38021051239540e283cd1c5e07f40ff82010ba2030405582fd0cc62742010c0030002001400489c913a60c0c0c7401d8016001200bc00300022752006c003000a00043dd845d17ed001e006800700060014005806f14d600040048883002e2c3200ac001000a002402381e3050e2392003c005003a0032000c005000e000401080030012011c00a800f053a11940e082ee802b000c00a4021800200a4011800f0042000c06f4021805e002402380e1016a3954301823100e600840218dd101622afc07b8ada805f000c00480470d8a01a4070803d0169008e00080290012011c131802f00c6003459188330422013c070806900460a24701856a805f0024023802f009e00d4019801a806b000c61b4033800600bc0a080030222) (ReplayFast.packedGroup 3 0x3a004c0030016000440f89d50016000400382a70006002c00080050012274c0f08047125a001c4e88841060e00944e4400d804e079470f81ff182d002e002800700120094023800b009e39540018603167e177c0048025008e17546a88abf0422086456187630eba004c01682c70ded002e0018005000e006c0cd80fc800f00140048047000e002c006823f0032109c00b806900ae002402380ad047e109c00b80191aa22afc1088219002a000c55f82190012354410884a10062000c55f82191aa208440048649030a00ac4fc802d141500560018009008e02b425088391586012c41f400d80060004002800d1392)) (q (ReplayFast.packedGroup 1 0x1c10e800316ce2f4c506400780060014023805f192e260a002c0030092244c000c011000a001c72a800b0002003a003c007000a00240058001001a) (ReplayFast.packedGroup 0 0x4001801f0009000e00380030091001e0aa8005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22617 : (runProg 6 (evenMask 217) (s22617,get4 s22617 0) p22617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h57 h61 h74 h75 h88 h89 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s22617 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7091,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u88 Z1242 88) 96),(R (R Z7815 u58 58) u59 59),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u112 Z2437 112),Z4785⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R Z7249 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1820,(R (R Z2810 u51 51) u53 53),Z5445⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R Z7476 u58 58),(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,Z1988,Z3322,(R Z6751 u74 74)⟩,⟨⟨(R Z986 u81 81),(R (R Z7615 u41 41) u58 58),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u75 Z2225 75),Z3724,(R Z6908 u74 74)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7131,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u89 (R u75 Z1402 75) 89),(R u113 Z2550 113),Z4920⟩,⟨⟨Z309,(R (R Z7270 u59 59) u74 74),Z309,Z309⟩,Z1854,Z2987,(R Z6185 u74 74)⟩,⟨⟨Z658,Z7504,Z658,Z658⟩,Z2019,Z3385,Z6789⟩,⟨⟨Z1031,(R Z7657 u58 58),Z1031,Z1031⟩,(R u112 Z2273 112),Z3821,(R Z6957 u59 59)⟩⟩,⟨⟨⟨(R Z166 u3 3),Z7159,(R Z166 u3 3),(R Z166 u3 3)⟩,(R u113 (R u65 Z1701 65) 113),Z2626,Z5058⟩,⟨⟨Z350,(R Z7408 u58 58),Z350,Z350⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3052,Z6453⟩,⟨⟨Z724,(R Z7543 u58 58),Z724,Z724⟩,(R u112 Z2064 112),Z3506,(R Z6816 u59 59)⟩,⟨⟨(R Z1093 u81 81),(R Z7734 u41 41),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2334,Z4056,(R Z7002 u41 41)⟩⟩,⟨⟨⟨Z192,(R Z7215 u74 74),Z192,Z192⟩,Z1763,Z2680,Z5198⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z7446 u41 41),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u54 Z1943 54),(R u61 (R Z3129 u53 53) 61),(R Z6714 u74 74)⟩,⟨⟨Z923,(R Z7575 u58 58),Z923,Z923⟩,Z2164,Z3642,(R Z6863 u41 41)⟩,⟨⟨Z1167,Z7770,Z1167,Z1167⟩,(R u112 Z2387 112),Z4743,(R Z7044 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7099,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 Z1281 89),(R (R Z7827 u41 41) u58 58),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2474 112),Z4905⟩,⟨⟨Z287,(R (R Z7254 u58 58) u74 74),Z287,Z287⟩,Z1826,Z2834,Z5981⟩,⟨⟨(R u75 Z600 75),(R (R Z7486 u58 58) u59 59),(R u75 Z600 75),(R u75 Z600 75)⟩,Z1994,Z3339,(R Z6756 u74 74)⟩,⟨⟨Z993,(R Z7627 u58 58),Z993,Z993⟩,Z2229,Z3760,(R Z6913 u74 74)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z7138 u41 41),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u32 Z1420 32),(R u113 Z2557 113),Z4927⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z7276 u41 41) u59 59) u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1860,(R Z2994 u121 121),(R (R Z6227 u59 59) u74 74)⟩,⟨⟨(R Z666 u73 73),(R Z7509 u58 58),(R Z666 u73 73),(R Z666 u73 73)⟩,Z2024,Z3399,Z6794⟩,⟨⟨Z1044,(R Z7664 u58 58),Z1044,Z1044⟩,(R u112 Z2280 112),Z3829,Z6965⟩⟩,⟨⟨⟨Z178,(R Z7168 u59 59),Z178,Z178⟩,Z1723,(R (R Z2651 u50 50) u51 51),Z5063⟩,⟨⟨Z354,Z7414,Z354,Z354⟩,Z1919,Z3092,(R Z6467 u41 41)⟩,⟨⟨(R u75 Z768 75),(R (R Z7549 u41 41) u58 58),(R u75 Z768 75),(R u75 Z768 75)⟩,(R u112 Z2071 112),Z3521,Z6823⟩,⟨⟨(R u54 Z1102 54),(R Z7741 u41 41),(R u54 Z1102 54),(R u54 Z1102 54)⟩,(R Z2344 u125 125),Z4124,(R Z7009 u41 41)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7220 u41 41) u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z2731 u118 118) u125 125),Z5215⟩,⟨⟨(R u9 Z466 9),(R Z7451 u59 59),(R u9 Z466 9),(R u9 Z466 9)⟩,Z1957,(R (R (R (R Z3208 u94 94) u118 118) u125 125) u128 128),Z6723⟩,⟨⟨(R Z932 u81 81),Z7591,(R Z932 u81 81),(R Z932 u81 81)⟩,Z2170,Z3651,(R Z6879 u59 59)⟩,⟨⟨(R u88 Z1180 88),(R (R Z7780 u41 41) u59 59),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u48 Z2402 48),Z4751,(R (R Z7051 u59 59) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7108,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R (R Z7849 u58 58) u59 59),Z1307,Z1307⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4910⟩,⟨⟨Z294,(R Z7259 u74 74),Z294,Z294⟩,Z1845,Z2838,Z6061⟩,⟨⟨(R u9 Z624 9),Z7493,(R u9 Z624 9),(R u9 Z624 9)⟩,Z2007,Z3357,(R (R Z6761 u58 58) u74 74)⟩,⟨⟨(R Z1015 u24 24),(R Z7645 u41 41),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u75 Z2234 75),Z3799,Z6937⟩⟩,⟨⟨⟨Z158,(R Z7145 u41 41),Z158,Z158⟩,(R u89 Z1509 89),(R u113 Z2604 113),Z4935⟩,⟨⟨Z333,(R (R Z7287 u58 58) u74 74),Z333,Z333⟩,Z1867,Z3034,(R Z6323 u41 41)⟩,⟨⟨Z676,Z7527,Z676,Z676⟩,Z2028,Z3489,Z6800⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7670 u41 41) u58 58),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2292,Z3864,Z6973⟩⟩,⟨⟨⟨Z184,(R Z7202 u74 74),Z184,Z184⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2668,Z5067⟩,⟨⟨Z383,(R Z7420 u58 58),Z383,Z383⟩,Z1924,(R u61 (R u57 Z3106 57) 61),(R Z6541 u41 41)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7562 u59 59),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2130 u121 121),Z3579,Z6842⟩,⟨⟨(R u88 Z1124 88),(R Z7748 u41 41),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u48 Z2359 48),Z4296,(R Z7018 u41 41)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7225 u59 59) u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1797,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z5228⟩,⟨⟨(R u75 Z545 75),(R Z7459 u59 59),(R u75 Z545 75),(R u75 Z545 75)⟩,(R Z1971 u118 118),(R (R Z3258 u125 125) u128 128),Z6734⟩,⟨⟨Z941,(R Z7598 u41 41),Z941,Z941⟩,(R Z2185 u74 74),Z3668,(R Z6894 u41 41)⟩,⟨⟨Z1190,(R Z7792 u59 59),Z1190,Z1190⟩,(R u112 Z2429 112),Z4770,(R Z7079 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z7112,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1360,(R u113 Z2511 113),Z4915⟩,⟨⟨Z298,(R (R Z7265 u41 41) u74 74),Z298,Z298⟩,Z1850,(R Z2865 u24 24),Z6121⟩,⟨⟨Z648,(R Z7498 u58 58),Z648,Z648⟩,Z2015,Z3378,Z6783⟩,⟨⟨(R u88 Z1021 88),Z7652,(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u48 Z2247 48),Z3813,(R Z6943 u58 58)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z7152 u41 41),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u32 Z1535 32),(R u113 Z2614 113),Z4964⟩,⟨⟨Z346,Z7402,Z346,Z346⟩,Z1871,(R Z3047 u121 121),(R Z6373 u41 41)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z7536 u58 58),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R u48 Z2048 48),Z3498,Z6808⟩,⟨⟨Z1082,(R Z7676 u59 59),Z1082,Z1082⟩,(R u61 Z2315 61),Z3875,(R Z6980 u59 59)⟩⟩,⟨⟨⟨Z188,(R (R Z7208 u41 41) u74 74),Z188,Z188⟩,Z1759,Z2676,Z5093⟩,⟨⟨Z392,Z7430,Z392,Z392⟩,Z1931,(R u61 Z3115 61),(R Z6601 u41 41)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7570,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2136,Z3633,(R Z6853 u58 58)⟩,⟨⟨Z1148,(R Z7757 u59 59),Z1148,Z1148⟩,(R u112 Z2377 112),Z4736,(R Z7032 u59 59)⟩⟩,⟨⟨⟨Z247,(R Z7232 u74 74),Z247,Z247⟩,Z1815,Z2787,Z5313⟩,⟨⟨(R u75 Z558 75),(R Z7470 u41 41),(R u75 Z558 75),(R u75 Z558 75)⟩,(R Z1975 u118 118),(R u48 (R u32 Z3283 32) 48),Z6742⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7603 u59 59),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2217,Z3713,(R Z6899 u59 59)⟩,⟨⟨(R u96 (R u88 Z1235 88) 96),(R (R Z7801 u41 41) u59 59),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,(R u112 Z2433 112),Z4775,Z7085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7092 u58 58),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u88 Z1244 88) 96),(R Z7819 u41 41),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,(R u48 Z2471 48),Z4789⟩,⟨⟨Z281,(R (R Z7250 u41 41) u74 74),Z281,Z281⟩,Z1821,(R (R Z2813 u51 51) u53 53),Z5564⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R Z7477 u59 59),(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,Z1989,Z3328,(R Z6752 u74 74)⟩,⟨⟨(R Z988 u81 81),(R (R Z7616 u41 41) u59 59),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2226,Z3756,(R Z6909 u74 74)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z7133,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u75 Z1406 75),(R u113 Z2551 113),Z4922⟩,⟨⟨Z310,(R (R Z7272 u41 41) u74 74),Z310,Z310⟩,Z1856,Z2988,(R Z6197 u74 74)⟩,⟨⟨Z660,(R Z7505 u41 41),Z660,Z660⟩,Z2021,Z3388,(R Z6790 u58 58)⟩,⟨⟨(R u88 Z1034 88),(R Z7658 u59 59),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u112 Z2274 112),Z3824,Z6959⟩⟩,⟨⟨⟨(R Z167 u2 2),(R Z7160 u58 58),(R Z167 u2 2),(R Z167 u2 2)⟩,(R u113 (R u65 Z1704 65) 113),Z2628,Z5059⟩,⟨⟨Z351,(R Z7409 u59 59),Z351,Z351⟩,Z1899,(R (R Z3075 u58 58) u59 59),Z6457⟩,⟨⟨Z739,(R Z7544 u59 59),Z739,Z739⟩,(R u112 Z2065 112),Z3510,Z6819⟩,⟨⟨(R Z1094 u81 81),Z7735,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2339,Z4064,Z7003⟩⟩,⟨⟨⟨Z193,(R Z7217 u74 74),Z193,Z193⟩,Z1765,(R u113 Z2719 113),Z5212⟩,⟨⟨(R u9 Z460 9),Z7447,(R u9 Z460 9),(R u9 Z460 9)⟩,Z1951,Z3158,Z6716⟩,⟨⟨Z927,(R Z7576 u59 59),Z927,Z927⟩,Z2165,Z3644,(R Z6865 u41 41)⟩,⟨⟨(R u88 Z1175 88),Z7772,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u112 Z2389 112),Z4746,(R Z7045 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z7100 u41 41),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z7828 u41 41) u59 59),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2477 112),Z4906⟩,⟨⟨Z288,(R (R Z7255 u59 59) u74 74),Z288,Z288⟩,Z1828,Z2835,Z6029⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z7489,(R (R (R Z617 u74 74) u80 80) u92 92),(R (R (R Z617 u74 74) u80 80) u92 92)⟩,Z1996,Z3351,(R (R Z6757 u41 41) u74 74)⟩,⟨⟨Z999,(R Z7628 u59 59),Z999,Z999⟩,(R u75 Z2230 75),Z3763,(R (R Z6914 u58 58) u74 74)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z7139,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u32 Z1425 32),(R u113 Z2558 113),Z4928⟩,⟨⟨(R Z325 u3 3),(R Z7279 u74 74),(R Z325 u3 3),(R Z325 u3 3)⟩,Z1863,(R Z2995 u121 121),Z6301⟩,⟨⟨(R Z667 u73 73),(R Z7510 u59 59),(R Z667 u73 73),(R Z667 u73 73)⟩,Z2025,Z3439,Z6796⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z7665 u59 59),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R u112 Z2281 112),Z3831,Z6967⟩⟩,⟨⟨⟨Z180,(R (R Z7170 u58 58) u59 59),Z180,Z180⟩,(R (R Z1734 u2 2) u33 33),(R (R Z2652 u50 50) u51 51),Z5064⟩,⟨⟨(R Z378 u24 24),(R Z7416 u41 41),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1920,(R (R Z3101 u92 92) u128 128),Z6469⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z7550 u41 41) u59 59),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,(R u112 Z2073 112),Z3524,(R Z6826 u58 58)⟩,⟨⟨(R u54 Z1105 54),Z7744,(R u54 Z1105 54),(R u54 Z1105 54)⟩,(R Z2345 u125 125),Z4216,(R Z7013 u58 58)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7221 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u54 Z2748 54),Z5225⟩,⟨⟨(R u9 Z469 9),(R Z7454 u41 41),(R u9 Z469 9),(R u9 Z469 9)⟩,Z1959,Z3211,(R Z6724 u41 41)⟩,⟨⟨(R Z933 u81 81),Z7593,(R Z933 u81 81),(R Z933 u81 81)⟩,Z2176,Z3661,(R (R Z6881 u58 58) u59 59)⟩,⟨⟨(R u88 Z1184 88),Z7783,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u48 Z2406 48),Z4752,Z7068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7109,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1330 u25 25) u58 58),(R u113 Z2506 113),Z4911⟩,⟨⟨Z295,(R Z7261 u74 74),Z295,Z295⟩,Z1846,Z2839,Z6065⟩,⟨⟨(R u9 Z630 9),(R Z7494 u41 41),(R u9 Z630 9),(R u9 Z630 9)⟩,Z2010,Z3359,(R (R Z6762 u59 59) u74 74)⟩,⟨⟨(R u88 Z1016 88),Z7648,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u75 Z2235 75),Z3800,(R Z6939 u41 41)⟩⟩,⟨⟨⟨Z159,Z7146,Z159,Z159⟩,(R (R (R Z1516 u94 94) u95 95) u125 125),(R u113 Z2605 113),Z4938⟩,⟨⟨Z334,(R (R Z7288 u59 59) u74 74),Z334,Z334⟩,Z1868,Z3035,Z6325⟩,⟨⟨Z694,(R Z7529 u59 59),Z694,Z694⟩,Z2029,Z3491,(R Z6803 u58 58)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7671 u41 41) u59 59),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2295,Z3866,(R Z6975 u41 41)⟩⟩,⟨⟨⟨Z185,(R Z7203 u74 74),Z185,Z185⟩,Z1749,Z2669,Z5069⟩,⟨⟨(R u88 Z385 88),(R Z7421 u59 59),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1925,(R u61 Z3108 61),Z6569⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7564 u58 58) u59 59),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2133 u73 73) u121 121),Z3613,Z6848⟩,⟨⟨Z1127,(R Z7750 u41 41),Z1127,Z1127⟩,(R u48 Z2361 48),Z4392,(R (R Z7019 u41 41) u58 58)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7228 u74 74),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1812,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z5258⟩,⟨⟨(R u75 Z548 75),(R Z7461 u41 41),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1972,(R (R (R Z3260 u95 95) u125 125) u128 128),Z6736⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7599,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R Z2188 u74 74),Z3670,Z6895⟩,⟨⟨(R Z1200 u95 95),(R (R Z7794 u58 58) u59 59),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u112 Z2430 112),Z4771,(R Z7080 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z7114,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1383 u11 11) u25 25) u59 59),(R u113 Z2513 113),Z4916⟩,⟨⟨Z299,(R Z7266 u74 74),Z299,Z299⟩,Z1851,(R u88 Z2873 88),Z6129⟩,⟨⟨Z652,(R Z7499 u59 59),Z652,Z652⟩,Z2016,Z3380,Z6784⟩,⟨⟨Z1025,(R Z7653 u41 41),Z1025,Z1025⟩,(R u48 Z2249 48),Z3816,(R Z6944 u59 59)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z7154 u41 41),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u32 Z1577 32),(R u113 Z2615 113),Z4966⟩,⟨⟨Z347,(R Z7404 u41 41),Z347,Z347⟩,Z1873,(R Z3048 u121 121),Z6385⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),(R Z7537 u59 59),(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,(R u48 Z2050 48),Z3500,(R Z6811 u41 41)⟩,⟨⟨(R Z1089 u81 81),(R Z7682 u58 58),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2326,Z3976,(R Z6994 u41 41)⟩⟩,⟨⟨⟨Z189,(R Z7209 u74 74),Z189,Z189⟩,Z1760,Z2677,Z5094⟩,⟨⟨(R u88 Z395 88),(R Z7431 u58 58),(R u88 Z395 88),(R u88 Z395 88)⟩,(R u54 Z1934 54),(R u61 (R u57 Z3117 57) 61),Z6613⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7571 u41 41),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2151,Z3635,(R Z6854 u59 59)⟩,⟨⟨Z1160,(R Z7763 u58 58),Z1160,Z1160⟩,(R u112 Z2378 112),Z4737,(R (R Z7034 u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z7235 u58 58) u74 74),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1817,Z2795,Z5317⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R (R Z7471 u41 41) u58 58),(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,(R Z1976 u118 118),(R u48 (R u32 Z3284 32) 48),Z6744⟩,⟨⟨(R Z983 u81 81),(R Z7605 u41 41),(R Z983 u81 81),(R Z983 u81 81)⟩,Z2218,Z3715,(R Z6903 u74 74)⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),Z7804,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u112 Z2434 112),Z4777,Z7086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z7093 u59 59),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u88 Z1245 88) 96),(R (R Z7820 u41 41) u58 58),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,(R u112 Z2472 112),Z4816⟩,⟨⟨Z282,(R Z7251 u74 74),Z282,Z282⟩,Z1822,Z2815,Z5565⟩,⟨⟨Z565,(R Z7483 u58 58),Z565,Z565⟩,Z1990,Z3335,(R Z6754 u74 74)⟩,⟨⟨Z989,(R Z7620 u58 58),Z989,Z989⟩,Z2227,Z3757,(R (R Z6910 u41 41) u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7134 u58 58),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1414 32),(R u113 Z2552 113),Z4923⟩,⟨⟨Z320,(R (R Z7274 u41 41) u74 74),Z320,Z320⟩,Z1857,Z2991,(R Z6209 u74 74)⟩,⟨⟨Z664,Z7506,Z664,Z664⟩,Z2022,Z3393,(R Z6791 u59 59)⟩,⟨⟨(R Z1039 u92 92),(R Z7660 u41 41),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u112 Z2275 112),Z3825,Z6961⟩⟩,⟨⟨⟨Z172,(R Z7161 u59 59),Z172,Z172⟩,(R u113 (R u65 Z1705 65) 113),Z2647,Z5060⟩,⟨⟨Z352,Z7411,Z352,Z352⟩,Z1905,Z3080,Z6461⟩,⟨⟨(R u75 Z761 75),(R Z7546 u41 41),(R u75 Z761 75),(R u75 Z761 75)⟩,(R u112 Z2067 112),Z3517,Z6820⟩,⟨⟨Z1095,Z7737,Z1095,Z1095⟩,(R Z2342 u125 125),Z4068,(R Z7006 u58 58)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7218 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1770,(R u113 Z2720 113),Z5213⟩,⟨⟨(R u9 Z463 9),Z7449,(R u9 Z463 9),(R u9 Z463 9)⟩,Z1954,(R (R (R (R Z3206 u94 94) u118 118) u125 125) u128 128),Z6718⟩,⟨⟨(R Z930 u81 81),Z7588,(R Z930 u81 81),(R Z930 u81 81)⟩,Z2167,Z3645,(R (R Z6866 u41 41) u58 58)⟩,⟨⟨(R u88 Z1177 88),(R Z7774 u59 59),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u112 Z2390 112),Z4747,(R (R Z7046 u41 41) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R (R Z7830 u41 41) u58 58) u59 59),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2478 112),Z4907⟩,⟨⟨Z291,(R Z7257 u74 74),Z291,Z291⟩,Z1832,Z2836,Z6045⟩,⟨⟨Z618,Z7491,Z618,Z618⟩,Z2004,Z3352,(R Z6758 u74 74)⟩,⟨⟨Z1005,(R (R Z7630 u58 58) u59 59),Z1005,Z1005⟩,(R u75 Z2231 75),Z3793,(R (R Z6915 u59 59) u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7142 u58 58),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1466,(R u113 Z2602 113),Z4930⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7280 u58 58) u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1865,(R Z2996 u121 121),Z6313⟩,⟨⟨(R Z669 u73 73),(R Z7524 u41 41),(R Z669 u73 73),(R Z669 u73 73)⟩,Z2026,Z3458,Z6797⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7667 u41 41),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R u112 Z2285 112),Z3854,(R Z6968 u58 58)⟩⟩,⟨⟨⟨Z181,(R (R Z7195 u41 41) u74 74),Z181,Z181⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2662,Z5065⟩,⟨⟨Z380,Z7417,Z380,Z380⟩,Z1922,(R (R Z3103 u92 92) u128 128),Z6477⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7553,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2074 112),Z3525,(R Z6827 u59 59)⟩,⟨⟨(R u54 Z1114 54),(R Z7745 u58 58),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R Z2346 u125 125),Z4220,(R Z7014 u59 59)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7223 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u54 Z2750 54),Z5226⟩,⟨⟨Z475,Z7455,Z475,Z475⟩,Z1963,(R u61 Z3225 61),(R Z6731 u74 74)⟩,⟨⟨(R Z934 u81 81),(R Z7594 u58 58),(R Z934 u81 81),(R Z934 u81 81)⟩,Z2179,Z3663,Z6887⟩,⟨⟨Z1186,(R Z7785 u59 59),Z1186,Z1186⟩,Z2427,Z4768,Z7072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7110,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u89 Z1342 89),(R u113 Z2507 113),Z4912⟩,⟨⟨Z296,(R (R Z7262 u58 58) u74 74),Z296,Z296⟩,Z1847,Z2840,(R Z6073 u41 41)⟩,⟨⟨Z646,Z7495,Z646,Z646⟩,Z2013,Z3372,Z6780⟩,⟨⟨Z1018,(R Z7649 u58 58),Z1018,Z1018⟩,Z2236,Z3810,Z6940⟩⟩,⟨⟨⟨Z160,Z7148,Z160,Z160⟩,(R u32 Z1522 32),(R u113 Z2612 113),Z4957⟩,⟨⟨Z335,(R (R (R Z7290 u58 58) u59 59) u74 74),Z335,Z335⟩,Z1869,Z3044,Z6353⟩,⟨⟨Z706,Z7531,Z706,Z706⟩,(R u48 Z2032 48),Z3495,(R Z6804 u59 59)⟩,⟨⟨Z1070,Z7674,Z1070,Z1070⟩,(R u61 Z2303 61),Z3868,Z6976⟩⟩,⟨⟨⟨Z186,(R Z7205 u74 74),Z186,Z186⟩,Z1756,Z2671,Z5071⟩,⟨⟨Z386,(R Z7427 u41 41),Z386,Z386⟩,Z1929,(R u61 Z3109 61),Z6577⟩,⟨⟨Z883,Z7568,Z883,Z883⟩,(R (R Z2134 u73 73) u121 121),Z3620,(R Z6849 u41 41)⟩,⟨⟨(R u88 Z1133 88),(R (R Z7751 u41 41) u58 58),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u112 Z2375 112),Z4733,(R (R Z7020 u41 41) u59 59)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7230 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1813,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z5259⟩,⟨⟨(R u75 Z556 75),(R Z7466 u59 59),(R u75 Z556 75),(R u75 Z556 75)⟩,(R Z1973 u118 118),(R (R (R Z3261 u95 95) u125 125) u128 128),Z6738⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7601,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2189,Z3708,Z6897⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),(R Z7797 u41 41),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u112 Z2431 112),Z4773,Z7082⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R Z7116 u59 59),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u89 (R u75 Z1400 75) 89),(R u113 Z2516 113),Z4917⟩,⟨⟨Z300,(R Z7268 u74 74),Z300,Z300⟩,Z1852,(R (R Z2887 u118 118) u128 128),(R Z6143 u41 41)⟩,⟨⟨Z653,Z7502,Z653,Z653⟩,Z2017,Z3382,(R Z6786 u41 41)⟩,⟨⟨(R u88 Z1027 88),Z7654,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u48 Z2255 48),Z3817,Z6950⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7155 u41 41) u58 58),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u32 Z1637 32),(R u113 Z2616 113),Z4969⟩,⟨⟨Z348,Z7405,Z348,Z348⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z3049 u121 121),Z6401⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z7539 u41 41),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u112 Z2058 112),Z3501,Z6812⟩,⟨⟨(R Z1090 u81 81),(R Z7683 u59 59),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z2328,Z3984,Z6997⟩⟩,⟨⟨⟨Z190,(R Z7211 u74 74),Z190,Z190⟩,Z1761,Z2678,Z5106⟩,⟨⟨(R u88 Z398 88),(R Z7432 u59 59),(R u88 Z398 88),(R u88 Z398 88)⟩,Z1937,(R u61 (R u57 Z3118 57) 61),(R (R Z6641 u41 41) u58 58)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7572,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2154,Z3639,(R Z6856 u41 41)⟩,⟨⟨Z1161,(R Z7764 u59 59),Z1161,Z1161⟩,(R u112 Z2385 112),Z4740,(R Z7039 u74 74)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z7236 u59 59) u74 74),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1818,Z2797,Z5330⟩,⟨⟨(R u75 (R Z560 u73 73) 75),(R (R Z7472 u41 41) u59 59),(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,Z1977,Z3318,(R Z6746 u59 59)⟩,⟨⟨(R Z984 u81 81),(R Z7609 u58 58),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u75 Z2219 75),Z3719,(R Z6904 u74 74)⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),(R Z7806 u59 59),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u112 Z2435 112),Z4780,(R Z7088 u41 41)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z7097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u88 Z1247 88) 96),(R (R Z7821 u41 41) u59 59),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,(R u112 Z2473 112),Z4904⟩,⟨⟨Z284,(R Z7253 u74 74),Z284,Z284⟩,Z1824,Z2827,Z5582⟩,⟨⟨(R Z588 u11 11),(R Z7484 u59 59),(R Z588 u11 11),(R Z588 u11 11)⟩,Z1993,Z3337,(R Z6755 u74 74)⟩,⟨⟨Z992,(R Z7621 u59 59),Z992,Z992⟩,(R u75 Z2228 75),Z3759,(R Z6911 u74 74)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7135 u59 59),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1419 32),(R u113 Z2556 113),Z4926⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R Z7275 u41 41) u58 58) u74 74),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z1858,(R Z2993 u121 121),(R (R Z6225 u59 59) u74 74)⟩,⟨⟨(R Z665 u73 73),Z7508,(R Z665 u73 73),(R Z665 u73 73)⟩,Z2023,Z3397,Z6793⟩,⟨⟨Z1042,Z7661,Z1042,Z1042⟩,(R u112 Z2279 112),Z3828,Z6962⟩⟩,⟨⟨⟨Z176,(R Z7167 u58 58),Z176,Z176⟩,Z1712,(R (R Z2650 u50 50) u51 51),Z5062⟩,⟨⟨Z353,Z7413,Z353,Z353⟩,Z1918,Z3086,(R Z6465 u41 41)⟩,⟨⟨Z765,(R Z7548 u41 41),Z765,Z765⟩,(R u112 Z2070 112),Z3519,(R Z6822 u41 41)⟩,⟨⟨Z1101,(R Z7739 u59 59),Z1101,Z1101⟩,Z2343,Z4080,(R Z7007 u59 59)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7219 u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1787 u3 3) u33 33),(R u113 Z2726 113),Z5214⟩,⟨⟨(R u9 Z465 9),(R Z7450 u58 58),(R u9 Z465 9),(R u9 Z465 9)⟩,Z1955,(R (R (R Z3207 u94 94) u125 125) u128 128),Z6722⟩,⟨⟨(R Z931 u81 81),(R Z7590 u41 41),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2168,Z3649,(R (R Z6867 u41 41) u59 59)⟩,⟨⟨(R u88 Z1178 88),(R (R Z7779 u41 41) u58 58),(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2401,Z4749,(R (R Z7050 u58 58) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7105 u59 59),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7838 u59 59),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2481 112),Z4908⟩,⟨⟨Z293,(R (R Z7258 u41 41) u74 74),Z293,Z293⟩,Z1834,Z2837,Z6053⟩,⟨⟨(R u9 Z619 9),Z7492,(R u9 Z619 9),(R u9 Z619 9)⟩,Z2006,Z3353,(R Z6760 u74 74)⟩,⟨⟨(R Z1014 u24 24),Z7643,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u75 Z2233 75),Z3794,Z6933⟩⟩,⟨⟨⟨Z141,(R Z7143 u59 59),Z141,Z141⟩,(R u61 Z1486 61),(R u113 Z2603 113),Z4933⟩,⟨⟨Z328,(R (R Z7281 u59 59) u74 74),Z328,Z328⟩,Z1866,(R Z2997 u121 121),(R Z6321 u41 41)⟩,⟨⟨(R Z670 u73 73),Z7525,(R Z670 u73 73),(R Z670 u73 73)⟩,Z2027,Z3488,(R Z6799 u41 41)⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7669 u41 41),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u112 Z2287 112),Z3861,(R Z6969 u59 59)⟩⟩,⟨⟨⟨Z182,(R (R Z7200 u59 59) u74 74),Z182,Z182⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2663,Z5066⟩,⟨⟨(R u88 Z382 88),Z7419,(R u88 Z382 88),(R u88 Z382 88)⟩,Z1923,(R (R Z3104 u92 92) u128 128),(R Z6481 u58 58)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7555 u59 59),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2110,Z3569,(R Z6841 u41 41)⟩,⟨⟨(R u88 Z1122 88),(R Z7746 u59 59),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R Z2347 u125 125),Z4228,(R Z7016 u41 41)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7224 u58 58) u74 74),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1796,(R u54 Z2754 54),Z5227⟩,⟨⟨(R u75 Z544 75),(R Z7458 u58 58),(R u75 Z544 75),(R u75 Z544 75)⟩,Z1968,Z3254,Z6733⟩,⟨⟨Z936,(R Z7595 u59 59),Z936,Z936⟩,(R Z2184 u74 74),Z3665,Z6889⟩,⟨⟨Z1187,(R Z7791 u58 58),Z1187,Z1187⟩,(R u112 Z2428 112),Z4769,(R Z7075 u41 41)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7111 u41 41),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1359 u74 74) u92 92) u94 94),(R u113 Z2509 113),Z4913⟩,⟨⟨Z297,(R (R Z7263 u59 59) u74 74),Z297,Z297⟩,Z1848,(R u54 Z2841 54),Z6085⟩,⟨⟨Z647,Z7497,Z647,Z647⟩,Z2014,Z3375,Z6781⟩,⟨⟨Z1019,(R Z7650 u59 59),Z1019,Z1019⟩,(R u48 Z2243 48),Z3811,Z6942⟩⟩,⟨⟨⟨Z161,(R Z7150 u59 59),Z161,Z161⟩,(R u32 Z1530 32),(R u113 Z2613 113),Z4962⟩,⟨⟨Z341,Z7398,Z341,Z341⟩,Z1870,(R Z3046 u121 121),Z6361⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),(R Z7532 u41 41),(R (R (R Z718 u74 74) u80 80) u94 94),(R (R (R Z718 u74 74) u80 80) u94 94)⟩,(R u48 Z2047 48),Z3496,Z6806⟩,⟨⟨Z1076,(R Z7675 u58 58),Z1076,Z1076⟩,(R u61 Z2309 61),Z3869,Z6978⟩⟩,⟨⟨⟨Z187,(R Z7206 u74 74),Z187,Z187⟩,Z1758,Z2675,Z5072⟩,⟨⟨(R u88 Z391 88),Z7428,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u54 Z1930 54),(R u61 (R u57 Z3112 57) 61),Z6585⟩,⟨⟨Z894,Z7569,Z894,Z894⟩,(R (R Z2135 u73 73) u121 121),Z3632,Z6852⟩,⟨⟨(R (R Z1146 u94 94) u118 118),(R (R Z7752 u41 41) u59 59),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R u112 Z2376 112),Z4734,(R Z7025 u59 59)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7231 u41 41) u74 74),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1814,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z5261⟩,⟨⟨(R u75 Z557 75),(R Z7468 u41 41),(R u75 Z557 75),(R u75 Z557 75)⟩,(R Z1974 u118 118),(R u48 (R u32 Z3280 32) 48),(R Z6741 u41 41)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7602 u58 58),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R (R (R Z2212 u11 11) u41 41) u59 59),Z3712,(R Z6898 u58 58)⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R (R Z7800 u41 41) u58 58),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u112 Z2432 112),Z4774,Z7083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z7130 u41 41),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u89 Z1401 89),(R (R u113 (R Z2521 u81 81) 113) u121 121),Z4919⟩,⟨⟨Z308,(R (R Z7269 u58 58) u74 74),Z308,Z308⟩,Z1853,Z2986,Z6153⟩,⟨⟨Z654,Z7503,Z654,Z654⟩,Z2018,Z3384,Z6787⟩,⟨⟨(R u88 Z1028 88),Z7656,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u112 Z2269 112),Z3820,(R Z6952 u41 41)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7156 u41 41) u59 59),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2617 113),Z5057⟩,⟨⟨Z349,Z7407,Z349,Z349⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z3051 u121 121),Z6409⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),Z7542,(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,(R u112 Z2061 112),Z3505,(R Z6815 u58 58)⟩,⟨⟨(R Z1091 u81 81),(R (R Z7685 u58 58) u59 59),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2332,Z4052,Z7001⟩⟩,⟨⟨⟨Z191,(R (R Z7213 u59 59) u74 74),Z191,Z191⟩,Z1762,Z2679,Z5107⟩,⟨⟨(R Z401 u80 80),Z7444,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1942,(R u61 (R u57 Z3124 57) 61),Z6713⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7574,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R (R Z2159 u41 41) u58 58),Z3641,(R Z6861 u59 59)⟩,⟨⟨Z1164,(R (R Z7766 u58 58) u59 59),Z1164,Z1164⟩,(R u112 Z2386 112),Z4742,(R Z7043 u74 74)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7248 u74 74),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1819,(R (R Z2809 u51 51) u53 53),Z5363⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z7475,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,Z1978,Z3320,(R Z6750 u74 74)⟩,⟨⟨(R Z985 u81 81),(R Z7610 u59 59),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u75 Z2224 75),Z3722,(R Z6907 u74 74)⟩,⟨⟨(R u96 (R u88 Z1241 88) 96),(R Z7813 u59 59),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,(R u112 Z2436 112),Z4782,Z7089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22617 ok22617)

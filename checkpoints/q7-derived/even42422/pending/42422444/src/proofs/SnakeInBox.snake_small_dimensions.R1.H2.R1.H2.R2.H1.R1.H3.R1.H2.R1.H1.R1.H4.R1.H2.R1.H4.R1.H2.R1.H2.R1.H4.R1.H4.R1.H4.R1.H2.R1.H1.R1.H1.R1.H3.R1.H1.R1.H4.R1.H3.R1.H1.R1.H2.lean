import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s24930 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9372026932528314974224) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 141303619682337) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401683) (lf 107762474844186) (lf 5973401683) (lf 5973401683)) (lf 2039929)) (node (node (lf 12013707411) (lf 9150566931048665137180) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610995) (lf 1157552657918656538) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820701) (lf 7231862351899992031258) (lf 6241820701) (lf 6241820701)) (lf 9445881518900173848766)) (node (node (lf 8117414157133615939732) (lf 9371873823335123632168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445588753034933305504) (lf 137448349712396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16443547813) (lf 3359031)) (node (node (lf 3020201997) (lf 8043744288718243676218) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967755) (lf 1071954577379409970) (lf 131405666967755) (lf 131405666967755)) (lf 7584161873) (lf 3506545))) (node (node (node (lf 11342651525) (lf 9371864807339775852568) (lf 11342651525) (lf 11342651525)) (node (lf 9002839869819446395028) (lf 134151224279156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385241) (lf 135250937036836) (lf 5973385241) (lf 5973385241)) (lf 9445854496202495295672)) (node (node (lf 99516339626131) (lf 7600869293167915466782) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107381) (lf 141303754309750) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 8781451909986754379812) (lf 6376087583) (lf 6376087583)) (lf 3416479)) (node (node (lf 1319069) (lf 9372026947921477763116) (lf 1319069) (lf 1319069)) (node (lf 8412670170696942895236) (lf 801722107062272020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789159081) (lf 3211591)) (node (node (lf 11745419407) (lf 8855401035659521736776) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 1108000966584483922) (lf 14027448465) (lf 14027448465)) (lf 16846315731) (lf 3187075))) (node (node (node (lf 1207006483456327693) (lf 8855148809891132719132) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1107989974220161190) (lf 1157560354097512468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909905995) (lf 134152364916786) (lf 52232909905995) (lf 52232909905995)) (lf 138005018534075)) (node (node (lf 12416393365) (lf 9150422816960100646942) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 1157552661676752978) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 945866983562952778) (lf 778329) (lf 778329)) (lf 3178773)) (node (node (lf 1026919682631049348) (lf 9297996781644673400884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1044953874766045380) (lf 15570419816) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 8389484589) (lf 3391829)) (node (node (lf 11879702701) (lf 9298122896727891165262) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 134150351650836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104933028021) (lf 3473791))) (node (node (node (lf 113260302041231) (lf 7600896313666168111132) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622825) (lf 16375513121) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 127557442535506) (lf 138003676356811) (lf 138003676356811)) (lf 1153060609606975708)) (node (node (lf 120409073868947) (lf 9150666011339979096094) (lf 120409073868947) (lf 120409073868947)) (node (lf 96718788214909369626001440) (lf 9530605580) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 8781596042767016542276) (lf 1810593) (lf 1810593)) (lf 3178789)) (node (node (lf 128105521160359) (lf 9371900852629469298742) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996941) (lf 909817294212382756) (lf 5167996941) (lf 5167996941)) (lf 13503584177088541573198) (lf 3260771)) (node (node (lf 133602945179827) (lf 9371927891819419615318) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510330785941) (lf 1044926382948024340) (lf 121510330785941) (lf 121510330785941)) (lf 69826975031351) (lf 981902379597906006)))) (node (node (node (node (lf 1155205) (lf 8043483061248158040088) (lf 1155205) (lf 1155205)) (node (lf 103915996995733) (lf 1157522970164740108) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415315) (lf 130852219371546) (lf 135804250415315) (lf 135804250415315)) (lf 66528306077753)) (node (node (lf 14161436819) (lf 9372080982320913285148) (lf 14161436819) (lf 14161436819)) (node (lf 16845856947) (lf 1107974029354909722) (lf 16845856947) (lf 16845856947)) (node (lf 14832853205) (lf 7453286331179692605466) (lf 14832853205) (lf 14832853205)) (lf 1056889)) (node (node (lf 1288081174635479071) (lf 9372026945722454507560) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1613893) (lf 801732002532704268) (lf 1613893) (lf 1613893)) (lf 66528037642313) (lf 3408193)) (node (node (lf 12684992677) (lf 8855419042361449857082) (lf 12684992677) (lf 12684992677)) (node (lf 131405532717199) (lf 1071964472984059972) (lf 131405532717199) (lf 131405532717199)) (lf 1153054011731804368) (lf 3309941))) (node (node (node (lf 13490135185) (lf 6198817663272125448220) (lf 13490135185) (lf 13490135185)) (node (lf 11437512784544570728498) (lf 137449759162490) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564384981) (lf 13557350474) (lf 14564384981) (lf 14564384981)) (lf 68727732002907)) (node (node (lf 117110136348821) (lf 9150395795362336374814) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 1157540564901183538) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 909824992404389938) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 29140078370853) (lf 8043618181331607306286) (lf 29140078370853) (lf 29140078370853)) (node (lf 712777) (lf 1044916486940721172) (lf 712777) (lf 712777)) (lf 1080992018976014504) (lf 3539273)) (node (node (lf 16040452239) (lf 9372026963314640552008) (lf 16040452239) (lf 16040452239)) (node (lf 14027399313) (lf 1099009160492515438) (lf 14027399313) (lf 14027399313)) (lf 68727597867093) (lf 3309947))) (node (node (node (lf 112711552868493) (lf 8043537106642709839900) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 11946696754) (lf 8120639541) (lf 8120639541)) (node (lf 50033349713947) (lf 115461874925636) (lf 50033349713947) (lf 50033349713947)) (lf 1135045111048782010)) (node (node (lf 1269787) (lf 8043699237328807100446) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1157555961688080488) (lf 12819325087) (lf 12819325087)) (node (lf 729169) (lf 1126010968658100298) (lf 729169) (lf 729169)) (lf 3375385)) (node (node (lf 12215189671) (lf 8855392017465150701620) (lf 12215189671) (lf 12215189671)) (node (lf 1486246156383649867) (lf 16778379386) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 7583932461) (lf 3539291)) (node (node (lf 11879686313) (lf 9298239990318203011150) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 7231817312605183361044) (lf 1744981) (lf 1744981)) (lf 139104664461493) (lf 878304192388087836))) (node (node (node (lf 1187857) (lf 8855274910680699322396) (lf 1187857) (lf 1187857)) (node (lf 67624193450035) (lf 17248993398) (lf 67624193450035) (lf 67624193450035)) (node (lf 120410684874907) (lf 137453047332946) (lf 120410684874907) (lf 120410684874907)) (lf 2089087)) (node (node (lf 981886983818403986) (lf 9372080983420424912926) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564833) (lf 1044913188271620108) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 9224444009022999085138) (lf 2105553) (lf 2105553)) (lf 3326245)) (node (node (lf 128105521160357) (lf 9372080996614564446262) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793849541) (lf 1098968478562287652) (lf 121509793849541) (lf 121509793849541)) (lf 140203907735759) (lf 3211625)) (node (node (lf 133602945163411) (lf 9372062999808240975958) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704738771141) (lf 1125991176240840724) (lf 134704738771141) (lf 134704738771141)) (lf 140204444672243) (lf 6862891436130552741904)))) (node (node (node (node (lf 10000375941) (lf 8855148807692109463576) (lf 10000375941) (lf 10000375941)) (node (lf 101716973625493) (lf 2105486) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101266) (lf 11141414948) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 113643749955257345633878072)) (node (node (lf 46731190542357) (lf 8043555122140730982430) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 141300801519690) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 9224254827052323602458) (lf 14832804045) (lf 14832804045)) (lf 2105593)) (node (node (lf 999903581619609754) (lf 9371765739143089799212) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178126521466949) (lf 1044926382411153420) (lf 178126521466949) (lf 178126521466949)) (lf 1621361844068098120) (lf 3522881)) (node (node (lf 1433647) (lf 9150666026733141884986) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 945866981952340042) (lf 5436465169) (lf 5436465169)) (lf 1153054011328954544) (lf 3277175))) (node (node (node (lf 109961364504708) (lf 6715326497336932417564) (lf 109961364504708) (lf 109961364504708)) (node (lf 135802102669479) (lf 1157515274120101908) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 16375922804) (lf 14564368585) (lf 14564368585)) (lf 13946297033705294348346)) (node (node (lf 7822230220957885309074) (lf 9297978755151535980574) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980091053) (lf 1157555959272161348) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 1098976176754294834) (lf 17114587355) (lf 17114587355)) (lf 3293453)) (node (node (lf 160532187676709) (lf 7896134300734210031662) (lf 160532187676709) (lf 160532187676709)) (node (lf 7047028805) (lf 1125981280233537556) (lf 7047028805) (lf 7047028805)) (lf 1007723) (lf 3293515)) (node (node (lf 8781505959783715618958) (lf 9371909871923351961676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 185823237144659) (lf 90169885884436) (lf 185823237144659) (lf 185823237144659)) (lf 1675407239156768820) (lf 3441021))) (node (node (node (lf 918820095555379332) (lf 6862972507520915324956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416639157) (lf 13154394180) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 135253084520516) (lf 121510733439179) (lf 121510733439179)) (lf 68727732084797)) (node (node (lf 50031738740763) (lf 9150512888952648220702) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 1157562558757945448) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 1099005863568244840) (lf 1827037) (lf 1827037)) (lf 3490073)) (node (node (lf 1333122668064800809) (lf 9372026952319524274228) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 981897982156300482) (lf 945840593673273370) (lf 981897982156300482) (lf 981897982156300482)) (lf 1639371844128178220) (lf 3440993)) (node (node (lf 16174686353) (lf 9150548947436481200212) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 9224065672569438814228) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040563618382004) (lf 981891931754414110))) (node (node (node (lf 10035389090458612408332) (lf 8043681221830785957916) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 11585104750433446281242) (lf 91270270894106) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8191345281055680184474) (lf 137454523727976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 115457138711704186634616894)) (node (node (lf 85837127537679366701088780) (lf 7600896320263237877800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548449) (lf 84671790792716) (lf 1548449) (lf 1548449)) (lf 1990885) (lf 3522857)) (node (node (lf 8560118009301034123428) (lf 9298077849736501100602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936861435992506508) (lf 111061815640138) (lf 936861435992506508) (lf 936861435992506508)) (lf 139654084813006) (lf 3309933)) (node (node (lf 1089971177462849682) (lf 9298276037806919712880) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470204565) (lf 8781559987581718446100) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983) (lf 8043492064049366286352)))) (node (node (node (node (lf 13221666949) (lf 9297969744653746339864) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 141300801323082) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 115459727441956) (lf 5973401685) (lf 5973401685)) (lf 136905775456441)) (node (node (lf 1243039680132513813) (lf 8855220868584682405918) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074909) (lf 141303217438830) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 801732004143317028) (lf 14832738461) (lf 14832738461)) (lf 3252619)) (node (node (lf 270365) (lf 8043699245025388494892) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 9933275156) (lf 117111478853765) (lf 117111478853765)) (lf 136904835899561) (lf 3227973)) (node (node (lf 11879702671) (lf 9298086864632337252424) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 1126010967047487562) (lf 7583965201) (lf 7583965201)) (lf 16443662515) (lf 3449251))) (node (node (node (lf 1155085) (lf 7600770212876601507868) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 1157540562887917588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 111062620389426) (lf 14564270233) (lf 14564270233)) (lf 139105067032763)) (node (node (lf 1253401) (lf 7822257243650597011486) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 1157555959674814538) (lf 8523341883) (lf 8523341883)) (node (lf 14967038111) (lf 1044942876830400580) (lf 14967038111) (lf 14967038111)) (lf 3440913)) (node (node (lf 125906229502117) (lf 9372026949020989390894) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 11946541106) (lf 14564270277) (lf 14564270277)) (lf 8255266891) (lf 3227987)) (node (node (lf 3288702993) (lf 9372081008709192351820) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 111060607123476) (lf 118211795902611) (lf 118211795902611)) (lf 139104664576181) (lf 3359103))) (node (node (node (lf 96217938927759) (lf 9297969746852769595420) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622761) (lf 17248698450) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 130855440597066) (lf 121510733373595) (lf 121510733373595)) (lf 8389566525)) (node (node (lf 120407060603027) (lf 8855419026968287068190) (lf 120407060603027) (lf 120407060603027)) (node (lf 516153) (lf 1157562559160598638) (lf 516153) (lf 516153)) (node (lf 1826977) (lf 1108019659892768884) (lf 1826977) (lf 1826977)) (lf 3440925)) (node (node (lf 11342766245) (lf 9371864823832450269238) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1125984578768420890) (lf 1679437) (lf 1679437)) (lf 69826572574767) (lf 3539297)) (node (node (lf 168229171789875) (lf 9372081013107238862932) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311307530437) (lf 801732003069575188) (lf 119311307530437) (lf 119311307530437)) (lf 2023543) (lf 981891933633462330))) (node (node (node (lf 11879456909) (lf 8043708243428550230044) (lf 11879456909) (lf 11879456909)) (node (lf 12685107355) (lf 1157536165243994138) (lf 12685107355) (lf 12685107355)) (node (lf 6241869901) (lf 135256305746036) (lf 6241869901) (lf 6241869901)) (lf 140204578889919)) (node (node (lf 86322065875085) (lf 9371846801737359360040) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105529) (lf 107761535320076) (lf 2105529) (lf 2105529)) (lf 16443580645) (lf 3277107)) (node (node (lf 1425580) (lf 9150512904345811009594) (lf 1425580) (lf 1425580)) (node (lf 1695823) (lf 137450094706810) (lf 1695823) (lf 1695823)) (lf 139654017433774) (lf 3244399)) (node (node (lf 33538661834789) (lf 10805690497) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 9224443974938138624020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144050661371822262) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1597573) (lf 9372080975723843518480) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593222676) (lf 137449759055994) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6376054867) (lf 111061009776666) (lf 6376054867) (lf 6376054867)) (lf 66528440393833)) (node (node (lf 14161191059) (lf 9298140883638609985564) (lf 14161191059) (lf 14161191059)) (node (lf 12819325083) (lf 1071945232335880218) (lf 12819325083) (lf 12819325083)) (node (lf 8389369933) (lf 882796796765044762) (lf 8389369933) (lf 8389369933)) (lf 2105473)) (node (node (lf 8117414157133615939724) (lf 8855401018067335692328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 7231817308207136849932) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3359035)) (node (node (lf 11068316686594672459788) (lf 9150548933142830039098) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300559) (lf 1098976175143682098) (lf 114912858300559) (lf 114912858300559)) (lf 7584161841) (lf 3539313))) (node (node (node (lf 13490135173) (lf 7896161310237346398232) (lf 13490135173) (lf 13490135173)) (node (lf 9002857884217955877012) (lf 141303619895412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 137449960325156) (lf 8120901705) (lf 8120901705)) (lf 2056315)) (node (node (lf 117108525670547) (lf 7822230222052832739358) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 137450094862458) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 9076599815166644076580) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 1319065) (lf 9372062976718496792620) (lf 1319065) (lf 1319065)) (node (lf 8412670172895966150788) (lf 882786900355088404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835670185) (lf 3293511)) (node (node (lf 16040452263) (lf 9298122893429356281928) (lf 16040452263) (lf 16040452263)) (node (lf 14027432137) (lf 1126015365093998674) (lf 14027432137) (lf 14027432137)) (lf 16846315699) (lf 3219847))) (node (node (node (lf 1207006484530167821) (lf 9150296715071022415900) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825655833) (lf 17248321572) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905947) (lf 135251876560946) (lf 52232909905947) (lf 52232909905947)) (lf 1144052860663513306)) (node (node (lf 14563877013) (lf 9297996769550045495326) (lf 14563877013) (lf 14563877013)) (node (lf 8523341855) (lf 1157555960211685458) (lf 8523341855) (lf 8523341855)) (node (lf 778321) (lf 1044946175365283914) (lf 778321) (lf 778321)) (lf 3277077)) (node (node (lf 100617059377319) (lf 9371864822732938641460) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 15973073006) (lf 1663051) (lf 1663051)) (lf 7181279277) (lf 3424597)) (node (node (lf 11879702697) (lf 9371909873022863589454) (lf 11879702697) (lf 11879702697)) (node (lf 8929188018558074372242) (lf 135249863294996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641205941) (lf 3506559))) (node (node (node (lf 113261375783055) (lf 7822257242551085383708) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622809) (lf 16375881844) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 130855977467986) (lf 122610245001371) (lf 122610245001371)) (lf 1153060609606975676)) (node (node (lf 837756402579759250) (lf 9298239963929923944478) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564861) (lf 801718808393170956) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 9224317900536851087428) (lf 1777873) (lf 1777873)) (lf 3195173)) (node (node (lf 15637749927) (lf 9371909859828724056118) (lf 15637749927) (lf 15637749927)) (node (lf 5167947789) (lf 945846091231412260) (lf 5167947789) (lf 5167947789)) (lf 13503584177088541573166) (lf 3309923)) (node (node (lf 102816485367955) (lf 9150666042126304673878) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470319301) (lf 1071947980712296468) (lf 134704470319301) (lf 134704470319301)) (lf 1684415537923154006) (lf 1144046259834699888)))) (node (node (node (node (lf 1220741) (lf 6862900447727854010392) (lf 1220741) (lf 1220741)) (node (lf 134702859460787) (lf 1157559254048997388) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804653068499) (lf 134150754304026) (lf 135804653068499) (lf 135804653068499)) (lf 113643749955258445950943288)) (node (node (lf 945853788618653843) (lf 6862945487022662680606) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 138001260109979) (lf 1157560354500165658) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853197) (lf 8560172040397571784730) (lf 14832853197) (lf 14832853197)) (lf 1056881)) (node (node (lf 105014032031887) (lf 9372062974519473537064) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 882796795825520652) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642281) (lf 3440961)) (node (node (lf 11611185293) (lf 9150566947541339553850) (lf 11611185293) (lf 11611185293)) (node (lf 1071978771065200842) (lf 1098986070748332100) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 1153054011731804336) (lf 3342709))) (node (node (node (lf 13490266257) (lf 6346391615862070296604) (lf 13490266257) (lf 13490266257)) (node (lf 1396180759832100919) (lf 141304022548602) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14564384969) (lf 14094221394) (lf 14564384969) (lf 14564384969)) (lf 68727731871803)) (node (node (lf 117110136283269) (lf 9297969747952281223198) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 1157552659529269298) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 945853789423419442) (lf 8523603999) (lf 8523603999)) (lf 3383707)) (node (node (lf 1315079681447624741) (lf 9297996778346138517550) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 712783) (lf 1071938084704993300) (lf 712783) (lf 712783)) (lf 1117020815994978472) (lf 3162443)) (node (node (lf 105015105872015) (lf 9372062992111659581512) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1126030758256787566) (lf 1728595) (lf 1728595)) (lf 68727597867061) (lf 3375485))) (node (node (node (lf 112711552835717) (lf 6862963500321660567580) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825541145) (lf 17248436274) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 127556503011396) (lf 67626072694811) (lf 67626072694811)) (lf 1144052310303523002)) (node (node (lf 32437673631771) (lf 9371864810638310735902) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 1157559260223012968) (lf 17114325179) (lf 17114325179)) (node (lf 1056857) (lf 1044950573411795026) (lf 1056857) (lf 1056857)) (lf 3408153)) (node (node (lf 12215238823) (lf 9150539922645040398388) (lf 12215238823) (lf 12215238823)) (node (lf 1486246157188956235) (lf 738675010813853722) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 8389238829) (lf 3318163)) (node (node (lf 11879686289) (lf 9372062995410194464846) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 7453178241490100633620) (lf 64327135158341) (lf 64327135158341)) (lf 139104664330421) (lf 981891931620196380))) (node (node (node (lf 1225023081257508876) (lf 9150422815860589019164) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 67624193450011) (lf 16778535034) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003407855771) (lf 130857453863016) (lf 138003407855771) (lf 138003407855771)) (lf 69827243729007)) (node (node (lf 981886983952621714) (lf 7895990182247599030312) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105535) (lf 81373255860236) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 9224471030620763357266) (lf 1712289) (lf 1712289)) (lf 3424553)) (node (node (lf 15637749925) (lf 8043681238323460374586) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 1125990076326559780) (lf 112713566560397) (lf 112713566560397)) (lf 140203907735727) (lf 3178861)) (node (node (lf 133603213598867) (lf 9372081014206750490710) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311307415701) (lf 7231925398996240449556) (lf 119311307415701) (lf 119311307415701)) (lf 136905775538391) (lf 8043483056850111528976)))) (node (node (node (node (lf 11074117765) (lf 9150296712871999160344) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025317) (lf 88521021964314) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254427492562) (lf 97867541135396) (lf 135254427492562) (lf 135254427492562)) (lf 136905775554793)) (node (node (lf 46732801155093) (lf 6862972508620426952734) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 141301338390610) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 9003083049351756234778) (lf 16980353237) (lf 16980353237)) (lf 2105585)) (node (node (lf 999903581619609742) (lf 7527109346167288709164) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117111747322053) (lf 1071947980175425548) (lf 117111747322053) (lf 117111747322053)) (lf 1621357445551554600) (lf 3547567)) (node (node (lf 1360147564766560303) (lf 9372026955618059157562) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 7583965261) (lf 1044946173754671178) (lf 7583965261) (lf 7583965261)) (lf 16577896691) (lf 3375481))) (node (node (node (lf 109962438246532) (lf 6862900449926877265948) (lf 109962438246532) (lf 109962438246532)) (node (lf 105015642841255) (lf 801729254290505748) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 16510140534) (lf 16711885013) (lf 16711885013)) (lf 13946306040904549089338)) (node (node (lf 7822230218758660702340) (lf 7379535385880762466334) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341815) (lf 1157559257807093828) (lf 4228341815) (lf 4228341815)) (node (lf 14967070879) (lf 1107983376009052210) (lf 14967070879) (lf 14967070879)) (lf 3326221)) (node (node (lf 99517413531813) (lf 8043744282121173909550) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321028) (lf 10335928346) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 876619) (lf 3342667)) (node (node (lf 3288719377) (lf 9371927886321861476428) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 11141283860) (lf 185823505580115) (lf 185823505580115)) (lf 1675405039931916340) (lf 3473789))) (node (node (node (lf 918828891648401540) (lf 8043564128240474112028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639145) (lf 17248583748) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 137452107808836) (lf 138003542139091) (lf 138003542139091)) (lf 8389615709)) (node (node (lf 1270064576834273307) (lf 9298086841542593069086) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819226783) (lf 1157559260625666158) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 1108013062823002216) (lf 1827033) (lf 1827033)) (lf 3522841)) (node (node (lf 10920940896786848227364) (lf 9372080995515052818484) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 113263389532354) (lf 1071941383239876634) (lf 113263389532354) (lf 113263389532354)) (lf 1639378441197944876) (lf 3473761)) (node (node (lf 1466419) (lf 9298122900026426048596) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 747687708029386772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9150688575524852891828) (lf 1080971123556745246))) (node (node (node (lf 9731956877) (lf 8043699236229295472668) (lf 9731956877) (lf 9731956877)) (node (lf 12685107379) (lf 801729254693158938) (lf 12685107379) (lf 12685107379)) (node (lf 9224371956933029675162) (lf 134156391448686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711704186097745982)) (node (node (lf 85837127663781805736280084) (lf 8043618178033072422952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 90169349013516) (lf 2105533) (lf 2105533)) (lf 1876163) (lf 3391789)) (node (node (lf 12550791341) (lf 9371864826031473524794) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989769868) (lf 115459862151250) (lf 990906280989769868) (lf 990906280989769868)) (lf 139654084812974) (lf 3342701)) (node (node (lf 1089973376486105234) (lf 9372063014101892137072) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9003002018649834406084) (lf 9224281845351552991252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204310421719) (lf 8855148803294062952464)))) (node (node (node (node (lf 13221798021) (lf 9371765728147973521432) (lf 13221798021) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 141301338194002) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901719) (lf 127554355527716) (lf 8120901719) (lf 8120901719)) (lf 136905775325369)) (node (node (lf 86321931657363) (lf 9297942726354516951070) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107765) (lf 134151559979124) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 882796797436133412) (lf 6376087639) (lf 6376087639)) (lf 3285391)) (node (node (lf 270361) (lf 9298077842039919706156) (lf 270361) (lf 270361)) (node (lf 8412670172896167502018) (lf 693635716005183508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108474212521) (lf 3260741)) (node (node (lf 16040468655) (lf 9371873840927309676616) (lf 16040468655) (lf 16040468655)) (node (lf 14027448525) (lf 1044950571801182290) (lf 14027448525) (lf 14027448525)) (lf 16846348531) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 7822131141761518780444) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287311026) (lf 1157552657516003348) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711884953) (lf 115460666966066) (lf 16711884953) (lf 16711884953)) (lf 140204578857179)) (node (node (lf 10330573028833030774804) (lf 7896044219945569435678) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228309023) (lf 1098989370558283850) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 1071964474594672708) (lf 17114587343) (lf 17114587343)) (lf 3457297)) (node (node (lf 810742502202318980) (lf 9372080992216517935150) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012101) (lf 13154500676) (lf 15638012101) (lf 15638012101)) (lf 8389533803) (lf 3277139)) (node (node (lf 3288670225) (lf 8043744299713359953998) (lf 3288670225) (lf 3288670225)) (node (lf 120410819158163) (lf 115458653700116) (lf 120410819158163) (lf 120410819158163)) (lf 134706483601589) (lf 3383707))) (node (node (node (lf 113811198713999) (lf 6863008536317934354460) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 17248878696) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139035) (lf 134153975529546) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672658288700)) (node (node (lf 102815008776339) (lf 9150566932148176764958) (lf 102815008776339) (lf 102815008776339)) (node (lf 516145) (lf 1126035157578367094) (lf 516145) (lf 516145)) (node (lf 1810649) (lf 9076897060438632464434) (lf 1810649) (lf 1810649)) (lf 3473693)) (node (node (lf 128104447402149) (lf 7896134305132256542774) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996997) (lf 91270472122404) (lf 5167996997) (lf 5167996997)) (lf 62129856700463) (lf 3162467)) (node (node (lf 168229171806259) (lf 8855419057754612645974) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704738771155) (lf 882796796362391572) (lf 134704738771155) (lf 134704738771155)) (lf 69827109511255) (lf 954875284275494988))) (node (node (node (lf 14026940557) (lf 8043735265026314502172) (lf 14026940557) (lf 14026940557)) (node (lf 16845873339) (lf 945844442769276954) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 137455329034356) (lf 8389369947) (lf 8389369947)) (lf 9445881521099734106334)) (node (node (lf 103914386186389) (lf 9371864816135868874792) (lf 103914386186389) (lf 103914386186389)) (node (lf 1450145) (lf 111060070252556) (lf 1450145) (lf 1450145)) (lf 15638241477) (lf 3309875)) (node (node (lf 1523884) (lf 9298086856935755857978) (lf 1523884) (lf 1523884)) (node (lf 5436465227) (lf 882803393029505074) (lf 5436465227) (lf 5436465227)) (lf 1974385) (lf 3285391)) (node (node (lf 29140480991253) (lf 88520619204628) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 90170288537626) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1117028513516011702) (lf 8043618164838932889616))))) (node (node (node (node (node (lf 1597587) (lf 5829873772398985314328) (lf 1597587) (lf 1597587)) (node (lf 101716973740197) (lf 17248124940) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667603) (lf 115459056353306) (lf 7986667603) (lf 7986667603)) (lf 66528440393817)) (node (node (lf 12013756563) (lf 9371927859933582409756) (lf 12013756563) (lf 12013756563)) (node (lf 16845889723) (lf 1098966830100152346) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 1044926383350677530) (lf 6241755165) (lf 6241755165)) (lf 1056895)) (node (node (lf 8117414157133615890572) (lf 9371909852132142661672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 8559982881516640485388) (lf 1663171) (lf 1663171)) (lf 1099005867796758692) (lf 3350935)) (node (node (lf 11879686309) (lf 9298122885732774887482) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491851) (lf 1125997772907954226) (lf 131406606491851) (lf 131406606491851)) (lf 111225898279995991730552880) (lf 3178869))) (node (node (node (lf 13490266245) (lf 9372026936926361485336) (lf 13490266245) (lf 13490266245)) (node (lf 9002857885867424645268) (lf 135250735906934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973286937) (lf 11946737714) (lf 5973286937) (lf 5973286937)) (lf 69827377979483)) (node (node (lf 117110136283283) (lf 8043591150937750011934) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107357) (lf 141304022745210) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 9002893903664964468772) (lf 6376054815) (lf 6376054815)) (lf 3482023)) (node (node (lf 1319057) (lf 9372080991117006307372) (lf 1319057) (lf 1319057)) (node (lf 5839118409) (lf 909808498119360532) (lf 5839118409) (lf 5839118409)) (lf 1117024664621449416) (lf 3424585)) (node (node (lf 12819226767) (lf 9371909869724328706120) (lf 12819226767) (lf 12819226767)) (node (lf 14027432081) (lf 1071984264193359976) (lf 14027432081) (lf 14027432081)) (lf 16309182643) (lf 3244411))) (node (node (node (lf 95118293082253) (lf 9297870667660967264284) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 1360033) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195803) (lf 137450899849266) (lf 67626341195803) (lf 67626341195803)) (lf 1144052860663513274)) (node (node (lf 14564139161) (lf 9371783745845017919518) (lf 14564139161) (lf 14564139161)) (node (lf 12819325111) (lf 1157560358258262098) (lf 12819325111) (lf 12819325111)) (node (lf 761945) (lf 1071967773129556042) (lf 761945) (lf 761945)) (lf 3293461)) (node (node (lf 100067236446375) (lf 7822347327737772490804) (lf 100067236446375) (lf 100067236446375)) (node (lf 58829979623499) (lf 16375726196) (lf 58829979623499) (lf 58829979623499)) (lf 8389533773) (lf 3424599)) (node (node (lf 11879702673) (lf 9298140911126400680014) (lf 11879702673) (lf 11879702673)) (node (lf 8929206032956583854226) (lf 137448886583316) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905641074869) (lf 3539327))) (node (node (node (lf 927837191354318991) (lf 7896044218846057807900) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 16375619700) (lf 1531963) (lf 1531963)) (node (lf 138003676356763) (lf 134154512400466) (lf 138003676356763) (lf 138003676356763)) (lf 1153060609606779068)) (node (node (lf 981871590655615122) (lf 9372026940224896368670) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 909805199450259468) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 9224480030123436720196) (lf 2105561) (lf 2105561)) (lf 3260709)) (node (node (lf 11879653541) (lf 9372026953419035902006) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 1044925283033743396) (lf 114912724082885) (lf 114912724082885)) (lf 13503521126143666798638) (lf 3342691)) (node (node (lf 102816619585683) (lf 9372026971011221946454) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 1098969578476568596) (lf 117112149942421) (lf 117112149942421)) (lf 1684415537923153974) (lf 1144052856904466556)))) (node (node (node (node (lf 1351813) (lf 7600770210677578252312) (lf 1351813) (lf 1351813)) (node (lf 134702322573477) (lf 88520619311124) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568621101266) (lf 135250265948186) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 113643749955258445950812216)) (node (node (lf 1220629) (lf 8043537107742221467678) (lf 1220629) (lf 1220629)) (node (lf 16845856923) (lf 1125988427864424474) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 8781532969282489057306) (lf 16980353243) (lf 16980353243)) (lf 2105599)) (node (node (lf 122608365592719) (lf 9372080988917983051816) (lf 122608365592719) (lf 122608365592719)) (node (lf 178125984563269) (lf 909818393589792780) (lf 178125984563269) (lf 178125984563269)) (lf 62129453998121) (lf 3473729)) (node (node (lf 12684992653) (lf 9298140900131284402234) (lf 12684992653) (lf 12684992653)) (node (lf 999913480378728590) (lf 1107993270003089476) (lf 999913480378728590) (lf 999913480378728590)) (lf 1153054011731607728) (lf 3211639))) (node (node (node (lf 13490266265) (lf 6420178592157042720796) (lf 13490266265) (lf 13490266265)) (node (lf 101717107957927) (lf 17248190484) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 15570616424) (lf 16711885015) (lf 16711885015)) (lf 69827243499579)) (node (node (lf 6641530511650192507012) (lf 6863008537417445982238) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980091061) (lf 909834887673495620) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 1044932981225750578) (lf 14967070935) (lf 14967070935)) (lf 3178765)) (node (node (lf 160531650773029) (lf 9371783754641110941742) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167328840) (lf 1098959682469265428) (lf 179226167328840) (lf 179226167328840)) (lf 1117024664621220008) (lf 3244363)) (node (node (lf 131404458746023) (lf 9372081006510169096264) (lf 131404458746023) (lf 131404458746023)) (node (lf 50033618231379) (lf 1126034056791670900) (lf 50033618231379) (lf 50033618231379)) (lf 66528305913909) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 8043555121041219354652) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 13153894433) (lf 8120639529) (lf 8120639529)) (node (lf 67626072629275) (lf 130855037943876) (lf 67626072629275) (lf 67626072629275)) (lf 2072701)) (node (node (lf 50029859676187) (lf 8043708244528061857822) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 1157560359734657128) (lf 12819292335) (lf 12819292335)) (node (lf 729121) (lf 1071972171176067154) (lf 729121) (lf 729121)) (lf 3424537)) (node (node (lf 1384489) (lf 9298113875234985246772) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972619) (lf 91269801033754) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1639378441600843852) (lf 3375457)) (node (node (lf 16174686381) (lf 9372081009808703979598) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 8781343814799604269076) (lf 46734814781461) (lf 46734814781461)) (lf 9298276040563618513108) (lf 878304192522305566))) (node (node (node (lf 10035389090458612408332) (lf 9297996768450533867548) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 67623924949019) (lf 17249026170) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407790235) (lf 134155988795496) (lf 138003407790235) (lf 138003407790235)) (lf 69826975227999)) (node (node (lf 1286173) (lf 9371765736944066543656) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 5682263784414951669772) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 9003083092232709718120) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457321)) (node (node (lf 15637815465) (lf 8855337977568157040698) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 97867676106802) (lf 121509793849485) (lf 121509793849485)) (lf 132507191861423) (lf 3195245)) (node (node (lf 837769598330101906) (lf 9372026973210245202010) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134705007206597) (lf 7453286327881157722132) (lf 134705007206597) (lf 134705007206597)) (lf 140204444672215) (lf 6862900443329807499280)))) (node (node (node (node (lf 13221601413) (lf 9297870665461944008728) (lf 13221601413) (lf 13221601413)) (node (lf 103915996881045) (lf 11141390478) (lf 103915996881045) (lf 103915996881045)) (node (lf 135254830153943) (lf 107763145932836) (lf 135254830153943) (lf 135254830153943)) (lf 136905775554777)) (node (node (lf 1243039678521868309) (lf 7600842271570151194654) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124061) (lf 127554490212456) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 9224443978236673507354) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1107976777194455052) (lf 125907840344261) (lf 125907840344261)) (lf 132506789388457) (lf 3178821)) (node (node (lf 1360147564766560303) (lf 9372080998813587701818) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 7583965257) (lf 1071967771518943306) (lf 7583965257) (lf 7583965257)) (lf 16846332147) (lf 3408249))) (node (node (node (lf 109962438312068) (lf 7379409283991684235292) (lf 109962438312068) (lf 109962438312068)) (node (lf 135801968418983) (lf 1157522970701611028) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 16778575994) (lf 14564368537) (lf 14564368537)) (lf 140204713140467)) (node (node (lf 7822230220957683957892) (lf 7527109338470707314718) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341807) (lf 1157560357318737988) (lf 4228341807) (lf 4228341807)) (node (lf 14967038159) (lf 909834888009039940) (lf 14967038159) (lf 14967038159)) (lf 3375377)) (node (node (lf 125905692598437) (lf 8855401021365870575662) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 11007016996) (lf 14027399365) (lf 14027399365)) (lf 8255299691) (lf 3162451)) (node (node (lf 7583703087) (lf 9372026965513663807564) (lf 7583703087) (lf 7583703087)) (node (lf 185823505596499) (lf 97866467393556) (lf 185823505596499) (lf 185823505596499)) (lf 1675407238955171892) (lf 3506557))) (node (node (node (lf 918828892453732493) (lf 6862999529118679597084) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 13557309514) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 115462277578826) (lf 121510733439131) (lf 121510733439131)) (lf 8389615677)) (node (node (lf 87421711769747) (lf 8043735266125826129950) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325167) (lf 1157560360137310318) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 1108016361357885550) (lf 1827025) (lf 1827025)) (lf 3293467)) (node (node (lf 97318121824421) (lf 8043618185729653817398) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860459299010) (lf 1098962981004148762) (lf 119860459299010) (lf 119860459299010)) (lf 1957999) (lf 3490145)) (node (node (lf 32439284441139) (lf 9371909876321398472788) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 7231862348601457147924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298262528114529304756) (lf 1135014319085289502))) (node (node (node (lf 11879456911) (lf 9298077833243826683932) (lf 11879456911) (lf 11879456911)) (node (lf 103916399648923) (lf 882794047985975322) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 135255903092846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138711701987074490430)) (node (node (lf 85837127663781805736280076) (lf 8855274917277769089064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 11141218316) (lf 1515697) (lf 1515697)) (lf 1990851) (lf 3359023)) (node (node (lf 12483674284) (lf 8043708259921224646714) (lf 12483674284) (lf 12483674284)) (node (lf 990904631520952460) (lf 127554490056808) (lf 990904631520952460) (lf 990904631520952460)) (lf 131957436039342) (lf 3162479)) (node (node (lf 1089973376620322962) (lf 9372081028500401651824) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8117540287063797563540) (lf 9224317874148572020756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310192311) (lf 9150296708473952649232)))) (node (node (node (node (lf 11342585989) (lf 8043618169236979400728) (lf 11342585989) (lf 11342585989)) (node (lf 9002857885867424759972) (lf 141302814589032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 130852890460196) (lf 5973401625) (lf 5973401625)) (lf 9445854497302812229816)) (node (node (lf 99516071190675) (lf 6862999530218191224862) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 141303620092020) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 1071947981786038308) (lf 6376087631) (lf 6376087631)) (lf 3318163)) (node (node (lf 270353) (lf 9371864818334892130348) (lf 270353) (lf 270353)) (node (lf 7822338331541218279556) (lf 738671712278970388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905372803273) (lf 3293509)) (node (node (lf 131403519221927) (lf 8855392028460266979400) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 1071972169565454418) (lf 14027448521) (lf 14027448521)) (lf 16577880275) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 7895918118056491204636) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107986675685277862) (lf 1071945231933227028) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1794139) (lf 127555295051826) (lf 1794139) (lf 1794139)) (lf 140204578857147)) (node (node (lf 1261056277933719577) (lf 8043618172535514284062) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341879) (lf 1157560357721391178) (lf 8523341879) (lf 8523341879)) (node (lf 14966972575) (lf 1098986072358944836) (lf 14966972575) (lf 14966972575)) (lf 3490065)) (node (node (lf 1026915284316102788) (lf 9371765743541136310324) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15638077641) (lf 13557153866) (lf 15638077641) (lf 15638077641)) (lf 7584178253) (lf 3293523)) (node (node (lf 7583703081) (lf 8855401038958056620110) (lf 7583703081) (lf 7583703081)) (node (lf 120410953375891) (lf 127553281785876) (lf 120410953375891) (lf 120410953375891)) (lf 139104933028069) (lf 3408255))) (node (node (node (lf 113811198828687) (lf 9371765730346996776988) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 15973228654) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 135253487173706) (lf 122610245066955) (lf 122610245066955)) (lf 139105067245789)) (node (node (lf 120407194820755) (lf 9298140884738121613342) (lf 120407194820755) (lf 120407194820755)) (node (lf 1056831) (lf 1157562559697469558) (lf 1056831) (lf 1056831)) (node (lf 1810641) (lf 8781560013969997512772) (lf 1810641) (lf 1810641)) (lf 3490077)) (node (node (lf 128104984289447) (lf 9150512902146787754038) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 801730903155294244) (lf 42336231399437) (lf 42336231399437)) (lf 69826438324303) (lf 3195235)) (node (node (lf 102816619602099) (lf 9150566962934502342742) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330785989) (lf 909818394126663700) (lf 121510330785989) (lf 121510330785989)) (lf 69827109511223) (lf 981896882039767116))) (node (node (node (lf 7674638256168252850316) (lf 8043744272225569259548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001394393243) (lf 1157540563290570778) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869853) (lf 137455463252086) (lf 6241869853) (lf 6241869853)) (lf 9445881521099733975230)) (node (node (lf 121506572230805) (lf 7896134297435675148328) (lf 121506572230805) (lf 121506572230805)) (node (lf 2105521) (lf 115458116829196) (lf 2105521) (lf 2105521)) (lf 15638241445) (lf 3326259)) (node (node (lf 1523886) (lf 9371873833230728282170) (lf 1523886) (lf 1523886)) (node (lf 6375989323) (lf 909824990793777202) (lf 6375989323) (lf 6375989323)) (lf 7584211049) (lf 3457393)) (node (node (lf 64324987412517) (lf 88521021857818) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834291348) (lf 11141333018) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1144050661371592886) (lf 9298077826646756917264))))) (node (node (node (node (node (lf 13020315780) (lf 6862891440528599253016) (lf 13020315780) (lf 13020315780)) (node (lf 134702591025331) (lf 725164211797442572) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856315822162) (lf 127553684439066) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 66528440393785)) (node (node (lf 14161240211) (lf 9372026939125384740892) (lf 14161240211) (lf 14161240211)) (node (lf 12550824091) (lf 1157559254988521498) (lf 12550824091) (lf 12550824091)) (node (lf 8389369885) (lf 1071947981114949658) (lf 8389369885) (lf 8389369885)) (lf 1056893)) (node (node (lf 10551960982613844549658) (lf 9298239969427482083368) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1728707) (lf 747687707492515852) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 3375425)) (node (node (lf 11879686285) (lf 9371909862027747311674) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 909834886398427204) (lf 122609439694991) (lf 122609439694991)) (lf 132507192074417) (lf 3277173))) (node (node (node (lf 11342651537) (lf 9372080980121890029592) (lf 11342651537) (lf 11342651537)) (node (lf 1499191) (lf 141303754113142) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 13154697284) (lf 8120901657) (lf 8120901657)) (lf 69827377979451)) (node (node (lf 117110136316053) (lf 8855247890182446678046) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091067) (lf 909824992068845618) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 882803394640117810) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 1351717) (lf 7822230230848925761582) (lf 1351717) (lf 1351717)) (node (lf 647241) (lf 945837295138390036) (lf 647241) (lf 647241)) (lf 1117024664621449384) (lf 3457353)) (node (node (lf 16040583343) (lf 9298239987019668127816) (lf 16040583343) (lf 16040583343)) (node (lf 16174948553) (lf 1099005861957632104) (lf 16174948553) (lf 16174948553)) (lf 2007157) (lf 3277179))) (node (node (node (lf 112710479126669) (lf 9371657643955939688476) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639449) (lf 2105510) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694859) (lf 111063828348996) (lf 67626072694859) (lf 67626072694859)) (lf 1144052860663316666)) (node (node (lf 972878685320454292) (lf 8043681222930297585694) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325103) (lf 1157562557281550418) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 1098989370893828170) (lf 761937) (lf 761937)) (lf 3326229)) (node (node (lf 11678318759) (lf 8043735278220454035508) (lf 11678318759) (lf 11678318759)) (node (lf 12175328519692063703115) (lf 16509943926) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 8389533741) (lf 3539287)) (node (node (lf 16174686383) (lf 9371927887421373104206) (lf 16174686383) (lf 16174686383)) (node (lf 8929206034056095482002) (lf 747682210471165972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139104664461525) (lf 878288799225069596))) (node (node (node (lf 113261375897743) (lf 8043618171436002656284) (lf 113261375897743) (lf 113261375897743)) (node (lf 67624059232283) (lf 17248977012) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003407855819) (lf 135254024044626) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609204125884)) (node (node (lf 981886983952629915) (lf 9298275992726942973982) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 945833996469288972) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 9003083075740035301450) (lf 1777825) (lf 1777825)) (lf 3309861)) (node (node (lf 12416524453) (lf 9372062982216054931510) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1071946880798015524) (lf 114912724082829) (lf 114912724082829)) (lf 13503584176538449985582) (lf 3178857)) (node (node (lf 133603213631667) (lf 9298276023513268551766) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 1107976777731325972) (lf 134704470319253) (lf 134704470319253)) (lf 1684415537855774774) (lf 5829873768000938803216)))) (node (node (node (node (lf 1613957) (lf 8043492068447412797464) (lf 1613957) (lf 1613957)) (node (lf 134702322573461) (lf 1319054) (lf 134702322573461) (lf 134702322573461)) (node (lf 122060287959250) (lf 137449289236506) (lf 122060287959250) (lf 122060287959250)) (lf 113643749955258445145505848)) (node (node (lf 29139004497941) (lf 6862963501421172195358) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 111061815795786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 9076680874462378754074) (lf 14832853149) (lf 14832853149)) (lf 2105597)) (node (node (lf 999887088878043278) (lf 7822230229749414133804) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 178126521434181) (lf 945847190608822284) (lf 178126521434181) (lf 178126521434181)) (lf 66527500509225) (lf 3506497)) (node (node (lf 846773498580074636) (lf 9371927876426256826426) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1071978771065200782) (lf 1126007668512604228) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 9445818464106941382832) (lf 3252619))) (node (node (node (lf 92369178460292) (lf 6641539521041959993372) (lf 92369178460292) (lf 92369178460292)) (node (lf 135802102669491) (lf 725164212334313492) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384921) (lf 15973269614) (lf 14564384921) (lf 14564384921)) (lf 13946306041455445884986)) (node (node (lf 7822122132367603810436) (lf 8043600158137004769310) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992669) (lf 1157552660737228868) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 1071954578990022706) (lf 14967070927) (lf 14967070927)) (lf 3244301)) (node (node (lf 160532187643941) (lf 9371864819434403758126) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 1107966881724022804) (lf 1646665) (lf 1646665)) (lf 909419) (lf 3260747)) (node (node (lf 131403384938639) (lf 9371900864724097204300) (lf 131403384938639) (lf 131403384938639)) (node (lf 1522266157846528083) (lf 84672327663636) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727329169461) (lf 3416479))) (node (node (node (lf 774704907479523460) (lf 6715398554930970476572) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120639513) (lf 13154656324) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357895706) (lf 134153572876356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389615733)) (node (node (lf 50031738724379) (lf 8855364983772758523934) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 1126027460996972648) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 1098993768940339282) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473689)) (node (node (lf 1333096279248805924) (lf 9371900851529957670964) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 120410416455883) (lf 882790198889971738) (lf 120410416455883) (lf 120410416455883)) (lf 1639378441600843820) (lf 3408225)) (node (node (lf 16174686377) (lf 8043744303011894837332) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 9002704743684521541652) (lf 64327135158293) (lf 64327135158293)) (lf 9298276040563618513076) (lf 927848736225869854))) (node (node (node (lf 1225023082331373585) (lf 9371783744745506291740) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 11585104751533025091634) (lf 738678859909857306) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675210) (lf 135255500439656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138711704186634747966)) (node (node (lf 15944730714125) (lf 7379535391378320605224) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 747678911399362572) (lf 1548465) (lf 1548465)) (lf 2900074) (lf 3506473)) (node (node (lf 15637881001) (lf 8043699252721969889338) (lf 15637881001) (lf 15637881001)) (node (lf 990906280989769924) (lf 107763280756804) (lf 990906280989769924) (lf 990906280989769924)) (lf 140203773255855) (lf 3260781)) (node (node (lf 1089973376620331187) (lf 9372081016405773746266) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 121510330671253) (lf 8781532965983954173972) (lf 121510330671253) (lf 121510330671253)) (lf 140204444672183) (lf 7600770206279531741200)))) (node (node (node (node (lf 11074183301) (lf 7822230218754297856024) (lf 11074183301) (lf 11074183301)) (node (lf 134702859460773) (lf 17248338062) (lf 134702859460773) (lf 134702859460773)) (node (lf 135254830145746) (lf 111061680865316) (lf 135254830145746) (lf 135254830145746)) (lf 136905775554745)) (node (node (lf 1243039680132481045) (lf 8043564129339985739806) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107771) (lf 141302814785640) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 9224470999834437779482) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 270367) (lf 7822320301741961707564) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 8781451896792614846476) (lf 112713432342661) (lf 112713432342661)) (lf 136904835899593) (lf 3195205)) (node (node (lf 11879702695) (lf 9371864833728054919240) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 1107996568537972810) (lf 5436416017) (lf 5436416017)) (lf 16443662547) (lf 3424633))) (node (node (node (lf 109962438312080) (lf 7526983236581629083676) (lf 109962438312080) (lf 109962438312080)) (node (lf 855785096552530086) (lf 1157532866306408468) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711885001) (lf 107764085456946) (lf 16711885001) (lf 16711885001)) (lf 140204713140443)) (node (node (lf 7822230220957885309060) (lf 7600896314765679738910) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228341791) (lf 1157540566511796298) (lf 4228341791) (lf 4228341791)) (node (lf 17114587351) (lf 945863685028069444) (lf 17114587351) (lf 17114587351)) (lf 3408145)) (node (node (lf 99517413499013) (lf 9150548926545760272430) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 1360014) (lf 128107668906181) (lf 128107668906181)) (lf 7449960523) (lf 3195219)) (node (node (lf 3288703017) (lf 9372062994310682837068) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 107762072190996) (lf 120410953392339) (lf 120410953392339)) (lf 139104664576213) (lf 3539325))) (node (node (node (lf 918828892453707908) (lf 8043591149838238384156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622839) (lf 17248632906) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 127556905664586) (lf 138003542139083) (lf 138003542139083)) (lf 8389566557)) (node (node (lf 102814874558611) (lf 8043744273325080887326) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 1126030759531855982) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 1126030759867400302) (lf 2105567) (lf 2105567)) (lf 3391773)) (node (node (lf 101716168335525) (lf 9371846809433940754486) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860593516738) (lf 1107970180258906138) (lf 119860593516738) (lf 119860593516738)) (lf 69826572574799) (lf 3514795)) (node (node (lf 168228903354419) (lf 9372026969911710318676) (lf 168228903354419) (lf 168228903354419)) (node (lf 102762974726248130400518164) (lf 9002749779680795328532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9298276040562678857908) (lf 1144021519950659638))) (node (node (node (lf 14026940559) (lf 9371864809538799108124) (lf 14026940559) (lf 14026940559)) (node (lf 138001394393267) (lf 909815645750247450) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869909) (lf 137454926381166) (lf 6241869909) (lf 6241869909)) (lf 140204578889967)) (node (node (lf 85837127663781805736230924) (lf 9150422822457658785832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 97865930522636) (lf 1515681) (lf 1515681)) (lf 16242213058) (lf 3162419)) (node (node (lf 12483674284) (lf 8855364999165921312826) (lf 12483674284) (lf 12483674284)) (node (lf 990906280989720716) (lf 134151559823476) (lf 990906280989720716) (lf 990906280989720716)) (lf 1144046262788145326) (lf 3211631)) (node (node (lf 1482805) (lf 9372081032898448162936) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 9003083046053221351444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144050661371822294) (lf 9297870661063897497616)))) (node (node (node (node (lf 13490069637) (lf 9298077831044803428376) (lf 13490069637) (lf 13490069637)) (node (lf 9002857885867424759956) (lf 141303217242222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901717) (lf 134151425392676) (lf 8120901717) (lf 8120901717)) (lf 9445854497302006923448)) (node (node (lf 117108257235091) (lf 7527082316872943042590) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107741) (lf 135251071606902) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 1098969579550310436) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 1319071) (lf 7896134299634698403884) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 91269398380564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136905372803241) (lf 3342661)) (node (node (lf 12819226791) (lf 9298113886230101524552) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 1098993767329726546) (lf 16174948559) (lf 16174948559)) (lf 16577880243) (lf 3539321))) (node (node (node (lf 1206988891270283277) (lf 8043492070646436053020) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1107989974287311014) (lf 1157559254585868308) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626206978075) (lf 130853829984306) (lf 67626206978075) (lf 67626206978075)) (lf 140204578660539)) (node (node (lf 10330573028833030774804) (lf 8855274911780210950174) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228243487) (lf 1126010968322555978) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1107993271613702212) (lf 17114587295) (lf 17114587295)) (lf 3522833)) (node (node (lf 1026919682362613892) (lf 8043618184630142189620) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638143177) (lf 14094024786) (lf 15638143177) (lf 15638143177)) (lf 8389484621) (lf 3342675)) (node (node (lf 7583703057) (lf 9150548944137946316878) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056162730178) (lf 130851816718356) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104933028053) (lf 3441023))) (node (node (node (lf 95668115996815) (lf 7527109337371195686940) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416524441) (lf 17248927854) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 137452510462026) (lf 122610245066907) (lf 122610245066907)) (lf 139105067245757)) (node (node (lf 120409073901723) (lf 9371927861033094037534) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 666610819571810316) (lf 466993) (lf 466993)) (node (lf 2105565) (lf 8560235113882099269700) (lf 2105565) (lf 2105565)) (lf 3359007)) (node (node (lf 12416524455) (lf 7896161326730020814902) (lf 12416524455) (lf 12416524455)) (node (lf 6241755211) (lf 882795696448110628) (lf 6241755211) (lf 6241755211)) (lf 69826438094895) (lf 3228003)) (node (node (lf 100617462112403) (lf 9298140915524447191126) (lf 100617462112403) (lf 100617462112403)) (node (lf 134705007206611) (lf 945847191145693204) (lf 134705007206611) (lf 134705007206611)) (lf 66528440148023) (lf 1144026468625399884))) (node (node (node (lf 10403094675) (lf 8855419025868775440412) (lf 10403094675) (lf 10403094675)) (node (lf 12819325107) (lf 1044923634571608090) (lf 12819325107) (lf 12819325107)) (node (lf 8389369941) (lf 747687708432039962) (lf 8389369941) (lf 8389369941)) (lf 9445881521099197104318)) (node (node (lf 121506572181645) (lf 9298086847040151207976) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105505) (lf 134149814779916) (lf 2105505) (lf 2105505)) (lf 16443547845) (lf 3391797)) (node (node (lf 1417261) (lf 8043735281518988918842) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 945853787812806706) (lf 7449731147) (lf 7449731147)) (lf 7584211025) (lf 3482023)) (node (node (lf 64324987412501) (lf 141301337702433) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 97866870046746) (lf 1761367) (lf 1761367)) (lf 1144050111280234678) (lf 9371864802941729341456))))))
set_option maxRecDepth 524288 in
private def p24930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x259c35b89570a12108c34789690d060bf41798deb1bf2244404680a7127a0a6c124861112c21e540c786a1024e36d26fcc7d70d1a1a444b3868f12d216ac49e80a7122137ae346869312ca1a3c6ac89689baf1a343488967049e258601c868d0d26259434889670d6e255c28484230d1e25a46eb85450ff201244ac491189ca0bfc17c80c68faf1a3434989650d22259c35b89570a121a3c4b487d712c216a44888deb11ea35626f5c3211b3213fc56549118d1a258426f84e90d1a1a3c4b4869312ca1adc4ab854512b20ddc01c869112ce14243eb84e505fe0be42a389110092012c3fc8deb049e092440d893d000e02740634df78d221a3c17c82f309fe175c2e683230b32006400d821a9be7020c6f8c011000d37be02580069baf1a343498965073206fc08e869112ce1a0c6eb4deb8d1e1a344b4869312ca0e640df811d0d22259c34185a9083e375e308885d8f2e1a8c35c806c8d6f1a3434989650d1e25a46f6868d0d26259434889670d6e142c476802b0ff200b440d80251be637c43eb84e909be37ac1bb8313062a37bc6eb8911007621746facdc7000d375e346869312ca1a444b3850b11da1a3c17e82f3031e375c09985d69bdf1a3c34689690d22259c4b085a90d26259417e82f31416151c2eb89110266063a6f5c68d0d2625941cc869112ce109c08d80391acb01c44b1c6b90d461b3405e46b78d1a1a444b3869312ca1a3c4b487d709d2139426f85470a8a24444ac8df71bea37bc1bb8039009201343fc885d023a06fc243829f1bce1adc35086d701ea03dc0468deb07ea106c4b183b91ac937de34686911be6259a6fac68d0d22259c4b0841f0d1e25a42d486830c221e6c35286ed0f2e1a8c35c869312ca15144ac8547122213a426f82fd05e637c46f38377031e0c5419d81271596054c2eb813311d9379e01c80490ff204746f34df3849a093c476802d103537c60de81bf11da00ac3fc4def8d1a1a4c4b2868f12d20c4c6f6c54512b137ae064868d0d22259c34989650d1e25a434184e909ca137c17f82f3011a0ff408085a710ba184407787970a8e1514351891112b21ae41bb80490ff237a60df8de7873201c26f2c44d156d378e3d787ac9bc30f546cf87949bbf13bc6a8875a9bbb1b9c6edc74b0e3937662cb84f68f631e643d84dd78d1e1a344b4869112ce25842d48a668da71aa43694dd5804a001a520ca410c0628ea6e9c085000d37466bc87949b9f0c346e6c4ef0e2a372e3d0875a9b93002c0034dc789be0bfc179810500fe040a0f6c28703d937162d1828b010a07d2688c5010b3234426e1c087000d370610081309b7f1a3425d84ec9b7b1a2420d849b099d36ee06b80069b73133c33887b90e9936de1558121014203640804daf8242123c6d74db58dfe080a6d9c121054a0b141804db18b2a13da6d7c4af09d90e36181839d095e36ac1c684ed069e10c41914dad89ae136418045918d2616426d5c48909160c8a384c70905c115962be8564871b0e741c64da986060c826cecd9d05c1369e2cf81f29b4b1aa43ac4da38d461e5a6d0c4cf0dae1ebc3a743d388ee126c20c83ad099e0f4c3a78d9f8f5e1d023aac6a70eaa133a6cec7070f731eec3dc4d9b8f5e1bfa6ccc4fb0641365e1f8821c9b2b0a0411985a303e9364e29186209b230c4c1f94d8f8b3613da6c6c133055208726c5c2a903920c026c4c4970ccd361e1088157027d35d61818d749b0b168c27b47398e5a1ce23d4c6d50e961ea26c1c30506ad360633b85fe9aff1eec3814d7d851205f233ac6850ce935ee343848705c203dc3848d798f5e1b5a6bbc68b0b0a0b843be877f0e1935d61f283c49ae71ce46b8c78f0f4935be0c5804e9adb140427b4d6b8b3e13da6b4c081000d1a7639e85b50d3a1e223b5c7a10ed5359e10c814092731d74277492f8d261a3c346893b127215144974d6589d2137c003800f11ef00241bb48f585fa0bcc00d8015031d23be349869111ee23bc28488f49a7b167469e47238e961c8a6afc6930d22357a6aac68f0d1a355255ac32f06622ad4007831e9ac7003c0034d61802e001a6afc50d0a1e278a39bc5a109ed1c8639087a30e6d35762998d0e8e5b1e3c3964d5b8e2a1e8437b4d598a8e2442374c3cb1a851a7e34f86e89aaf0d641884d558b460a243224d53860a00541b583229aa31a5437081309a9f0ecc6a6c3111a97340439a4d498032001a055c0ab1a8f029400346c18f421b02069c0ef01a535163a5873c9a8335042774d4389de0ecc6a0c7611a7f1dec39d4d0b8ec2342a68cc4ef1a32076a69ec6910d1a0be417582370bf134ee0498a3e9a4b0d846924d3981de026269bc083000d34d634d8d338ec213ba698c1fd1a4e34be09886f71a5b1e843704d2b9a4e34a668c84ee9a431a4434782f905e6173c690821a9a4f07f40ec46ad8f421ab2692c5331a11348e678872c9a431a4434783e70b99347e0ff8d1d89de346e0ec8d198ec2345e3bd86f89a2b0d646844d138bbe272a688c6910d1e08342e74d0f9a0a0d32686c4ef06fe1d8c1a687318e961cc2685c52f09dd3426682834a9a0f00540034d058d321cb2681c35b06960c443958d018f421c5267fc07300c533f60c0836119f703bc0214cf98012001a67bc7a30e411a6634c8cf58ebe13ba679c40f0bed33c63c7875e99df1a4c34681a30ae5) (q (ReplayFast.packedGroup 6 0xbf417982eb04e205fc003818f00fe259c04e803900a204443fc8965022e120c2a28193104e22244ec8421049e02fc24286cd0caa03c2241c6930d1e1a344fa89d7110e2094241841f053e093c0dac0bf0f5e03da0c9c117027209c4347868d0d061514413888913b2108412780bf01961b2436889950d561a9c0b986f50f3a24bc30881b5057e15f40c949658d261a3c34688e90a8a23923c6c7a30f19255e348868f09e613d42e6441b82721a4c347868d08361f8c2a287e48fbf056443b441b87ce255c348868d09d2139426b841b06821f7c2c98cf28fbf13e447c88f507ce04e427284d705f20bac20682390d6e1f7c550441b87ce002c09c86910d1e139426b82f905d626c44b285011a2221dc2e7816b02b2164c11c840d08361adc3ef8ab515991f7e34986910d1a1f7a4b2c13904e20f9c4ab8139136226cc27c84f100161a44347868d09ca135c17e82f905d6001c040809f081e00d42fb81710476052c0b9864512c926ce4ab81390d221a3c2e7859512cb25941ad8a5292cb002c4b249b1814a04dc13849af8762265e194830e92af0c0c4ab441b8d261a3c34689ad0a8a26a2138c6930d1e1a34138841b13e9259626f84d7000e01fc239835514ad23e6348868f0b32083c2e748cb8a1e242243bc501027d208628588f88fbf16ec2a289f30f2b177c4f245bb8d221a3c34689f70bbe27aa20dc549124909c6349868d0a8a152c49041398d1a1f7c2dd80070272023441089650b4e1c0c01c82710a0e1a4434689b70d1e26e434184e509ae0bfc175807f01060444465811712ce21dc243829f01ee1b5c35087950c22182c20d85d9082226c24b3c6910d1e028c05085d692af0fc46fb41398b761a3434787df000e09c44b284f90d22139426f81390b3202242e6895707e904e6138896509f204e434682f30b761f7c17c821b12ae24724a1c2f905d608ea410c1390d1a16ec3ef8691136e0be4179824f0492091441089430d6e001c04e81df0435259634685bb0fbe25946b4896702721a3434789b90d2226dc27284df05f20bcc112891107ee250c41089af12e716ac69d496792ca1a342dd87df0db12596348868d136e1a3c4dc813905f20bcc10e89430b56299a4b1c2f905e6365c10d495786760c7a47dc3111bba04ba47ac6930d22058c29347ff8342051a2ddc1390d1a1a3c4dc8693136a0bf417980090b751aa635486be8e070bf409c868d0d1e26e434989b505e616ee0c785ba84e31a4434689b70d2626d413888fb0a16296a138c6910d1a26dc34989b511ea09c44cb86a38a12296a138c2f305fa04e40c780090d1a1f7c003803912ae1a444db868f13721a4c4da868309be0bfc17c82eb005600b43ff8051104204740df839900e2109c12786b50d721aac35187030d9a1e5c05f860d011a176408080c9010a36ec06c821b047625cc4d989430d6e0a5c0ea862b04e104e6346868f13721a4c4da85bb031604e248ec6910d1e139426f85cf0bae165c1fa46d98112001a32ac7990db104e609386910d1a26dc34789b90d2626d426f82ff05e604e4284850b132e23ec01587ff0caa047447a813312860a6c48e810510ee09240168821084e023c05f82031b361b2a48ec6910d1a26dc124868f13720a6c34989b50a1623ec2848997011a080c37f86a10d9600b44108427017d23d63468693136a1a3c2dd89b88cab1a3434889b70d2626d409c850b11f61a3c4dc85ab128604cc2ddc547123904e6348813909fa1a4c0b5852682731a4434689b70d1e26e434989b50a8e24742dd850102722b2c2d589428b771a3434989b50d1e26e429d8691136e16ec56585ab0c9e16a456886550b42168c2cd8ac115562b3469a86f90e76075c2ef83b08cab1a3c346864504ca0a242778d1b155516ee3468693136a1a3c4dc853b0d22344455585bb0b9e17340fb83c90caa2b041f18aaf0eb7373418847158eb613ba32ac68f0d1a13bc3b0869b0df21cec0ec83b304ca18ac3228ad08b77169c3468693136a1a3c4dc8547123a049c3ef8691136e137c17f82f30b2a165c56885bb0caa250c2eb871507e223d40828a3b027e0c7c43b808f005a208238ac3c904922b0434184e509be0fd4557808d0622080c38a86ff0d2a1a8439a87950762106c30845bb8b2e2b0434687df043228ec2dd8df7135e0f34557496189de348c1a44959861a377409649578d221a344db868f13720be417985a70b5616a44a189af044a023405480a710ee208408c8487053e03dc213824f127b02fc3d7c6d70f5e1b2a3bec6a50ef9248e4b9862b136504de17e82f3000e04dc476c009031d206e34986910a4e00b429247f98d261a44347868d13ee27cc4918545009226da393c61106661e6c3bf87268baf175c27885d08faf0bf417c81710e53003400346b78d261a3c346896912ca3564346869312ca1a3c4b486b71bd91bc604683fc8d6f1a3434889670fae206c127811b0d6e255c211869312ca1bc402487f9037e258c6f346f18d1a1a444b3868f12d225642d5893d0fae206c127869312ca1adc4ab850908460e5427484df05fa0bcc1bb818f0612049c099833311da1ca40de81530d521bc24acc68d0d22259c3eb881b049e1a4c4b286b712ae142421183950d1e25a434184e909be18442a2879b12b21a9439383331bae0c241bb47d78fae1a3434989650d22) (ReplayFast.packedGroup 6 0x13a426f83768de713fc55a46dd80fe358236cc7570db91b5e2c984f68d971adc2ddc5bb14d11aae2cc84f68d4313fc27b427184e2221443780d1108d09c613888c5019a263a34dc2fd05e614040c741b79ada06da34bc31306ed09c606780cb11bd06de17e82f3031d04e617981b709be0bfc34686930272221c082800b1b8e1a6a0c1c41f0232093c048893d01e504e63d5868d0d2606dc17982fd0272063c4908181148504e60c186ab0d421d04347868d0d2627d424381b70d2227cc27484df02720ddc184831313ae16a420f827107ad04e635586a10d960034349868d0d1e27d43f1869113e6139426f82f905e604e42d385ab12a21a5c04683f70db2087a34dc7e3000d1a5e34686930d1e27d434889f3027216ac4a886ab0d421b2c00687e31a8e28b209cc6ab0d421b2c3d686d70d1e1a3434989f5053e121c341865b0272188c347868d0d2627d414f8487023206dc17982eb01ea282c0648d11051e26d450441398d1e1a3434989f502720a7c35586a10f5a121c341865b0a620f2400681b70fc613a417f82fd007a0d84400807d000e13bc3ae87610d2e1a6c3bb873b14ae0d4c1aa8379071210f41dd856107662b0a365c1390d1e1a3434989f50d2227cc4eb85a9083e1b2c3a086d7090e046407b836307ad1b2e349868d04e302443794183801a1a3c346869313ea06dc3f1869113e613a426f89a90306275c2d486ff06ee04e418582711566175c09986ca8dff140c190420384e204e20c1c68d0d26080c365818312a2023c379c82505fe0be404684e5018d1b2e349868d0d2227cc364852d14b5060e101808d001a049c35586a10f5a1bcc347868d0d2627d414f8487036e1f8c34184e909ca137c17f82f905e60bac099815902d624840c186cb0b4e344432d862304e21c0c1b9800702f205ec14780e1018e0d5c02d80308d971a4c34687e309ca137c17c82f3043e0fdc04487d683071a3c346869313ea0a7c0db84e905fe0bf403e8801007606e40c14203801a049c35586a10dfe1a3c346869313ea0a7c3f1869113e6080c4a886cb02b205ac51680a50fad1b2e3498691006a1b2429680a71475080e2d5824904051aae346869302321a444f986cb0d562094213824f01791aae34686930d5625443f184e505fe0be406388e5813a3722355c68d0d221a4c4f986cb0d56209427282ff05f2031c347868d0d2627d434889f30b5607dc3f18a670016175c04f80068f5706dc50246ab84920464213808f017506de347868d0d2627d434889f3007224bc412811b084e093c0db895115560024346869312e62394497882502361f8c26f82ff05e6259c08080c91b76258c00389930f56036415b86ab13da1b7c520c4a1020d259e347868d0d2627d434889f3036e25442d580090fc6001c4b38a6692c71a3c346869313ea1a444f981b712a216ac14d80090fc61a0c6dd8007132603644f6847b0c56196a484c4ff0b9d1fe608d8487011e03da0dbc68d0d2600243f181b7148e1bb4003808903be346a3caca41147d1bb6348868d046a167c2fc46a79366001a352c77f0dd91a5600486a6836f1a540048a4705f20bcc0a481b70b4e1a9410d85010d4f062c09e41b5823606d2352c68d0d221a4c4f9892f104a109c08d868305f20bac04686a6836f1a34349869512121a444f9892f104a093c213811b05f20bcc10f821d011a049c05f86cf03161a9449086ed036e053a34ac2f90d2a291c179815904391a56565808d029a07dc3468693125e20942d3821901e20d644b186948d4f08ec2ec87f88d2b1a34348869313e6093c213811b0d1e27d434180bb1496290c52986cb0da223ec35086a7025e11fc3a0879d0dc20f5430686950756176437b879503ad258e348868f05f20bac27f8963156a17342c9823b1a371e5435b4acb948e0be4179815904351e5634686910d2627cc27284d714d210443ca4ab58d221a3c1f185970b9926de3cc86cc92e71a3434987e312e633e426b82ff05d60214088497385f20bac4db823b0d1a1a4c3f18cf90d1a1a4c3f182eb09ae0bfc0888a010192176434889f3125e20941278427023600e434789f50d060354043888712e6121c14f85a701ea37443064a0180221eba4dbc68d0d2624bc41287e30d2228042fc85930b3a25cc008800700fe26da4b9c68f0d1a1a4c4fa869113e6139426f82f905e6087c1fb897294031adc34686930fc6280467c4aab910e121c047893d01ed2a1e38582e094031a34348869313e6139426b82ff05d629a42ef89e50822021c08849b789ae0bfc175811081ab137c17f82f301aa04024dac26d132526ce17c82f3043a0204112497393ae25cc4a849b18112087a4b2c11b017e01c44abc6cd0f321ae242ec11b10b91c063dd8700925f002401c86930d1a1f8c00382ff05f21394063808d0d1e1a3434989f50d2227cc34184df09ae0bac03f8083013e027404d811113ae25442eb888711ca11fc2d4829b140203dc54386dd019a1a9c4f687b508e6188c32d48cb8232033425088219b4203d23fcc24f0c1a02fc3ce87b18eae1b423d7c07f000d03de14f80f68e87020c1e146c98d261a34364850911951b26349868d104226a232ac4830e99121635286ba89071eec36f441b89ca135c041840e83271ec43a140f18836255c34786910bae086400585a7011a04e434684d705fe))) (q (q (ReplayFast.packedGroup 6 0x37d44448703007a24944dc81330626254c07889d90b5a28fa022c03902721a34347869113ee007c28489ad0a1624340158803005a209c01284e909ca141c1a080210fca0bf417c8171008a027405286a701e302cc6e380b6814b1a3c34687e5062626e401e88890146001a04ec0210d1e1a3434889f705f20bcc3ca8a3f044a28c4376895303fa28d2022c0210d1e1a3417f84df05f20bcc0468105044a22240478952803f02940838a1d067603c4346868f003e200c08e80450eae1af403740458d1a1a3c0528a1d067603c4083869113ee04e434186ef0f0216142aa809d02c624341268150803f029450e833b020e0084347868d0d2227dc3f282ff09d20bf400f807d005600a401c890d104e093408d8427036a06f44ec83d3124a01144448007012204dc05f82990da2254c3ab89b30dde049c0a941bd8d1a1a3c01087e509ca137c1fe8d3707e506d6347868d0d2227dc213803900421f9427284df0092011c003892511120a7409b89d907fa020c1f94137812212040da40f180421a3c346869113ee04e417f84e909ca137c17e84c9098e0e641c98803137201f401580290092011c01c890d104e2494444824d053a06d404880f0820f04e4347868d037a06fc486802b1005027627484d705fa0bac04e40ab80421a3c346869113ee139426f82f905e608941fe89530b5a2762052ca1d0d1a1a3c09b8827135a1f9434986910a5a058c0b5810714863724347868d0d2227dc127802102721a0c27284df05f20bcc1128953040602ac51f830901260292083c68f0d1a00844d9810712a60e541018a42872b008454e4203840228b209bc68f0d1a0bfc3f286930d22139417c80c7001628742968163000e041e348868d05f20bac0418081083608dc2fe841081e30234052c3fd13b102761c781b10d1e1a344e681391276156c34686930aee287a038c7570d7900860788507014a02742d3868f0d1a1a444fb86930d060bfc26f82f30042080c0838105111204dc413824f084e18443cb87990d7201c408c81390d1e1a3417e82f3100600bc0df839902d60fd209bc0f1014a206a083c0f1014a1a3c34681071036209a083c03901e2141c2d3868f0d1a1a444fb81390d06046c12784270c221e5c3cc86b9020e37a440141078d2203c410180a50d2601c6015852680471a44083402181e2141c052809d0b4e1a3c346869113ee1f9409c86930d060bfc26f82f30002003c004891d020a222408c8023135a14b41ca8423004200744138803049e06fc30887970f321ae4038803b026e2492011c68f0d1a0bcc04e84df05fe002408288890232003407885070b4e1a444fb81390d060bf4011801f104e200c1278427037e0e6430887970f321ae41fac0710076063c49242038d2203c405281078d261492078c2f3013a137c17f80f1020a040406485a70d1e1a3434889f70fca1a0c27282f90012001c6dd808701aa0364042899511d227bc0638411056e045c25088270bb2093c213860d0f261eec36f810681e3080c346868f0d2227dc09c84e909ca03c4347868d0d2227dc2dd8427049e0fd444445bb8d1e1a3404e832185fe139417c832084071a34347809d0b4e1a444fb81390d060bfc27282f90612080c4d680ab049e0c86063882684071a3434788890d1e1a3434889f704060934127890d005a209a101c6f3013a169c347868d0d2227dc09c86830642209c21385bb0a1624340158803037e0e642e8860d0bbe26e418989d90122080c51c45df823200f46b245d182720e640df868f0d1a1a444fb842702321e5c3ce87990eae1ae43688071017e00f404889b9062627622ddc68f0d1a1a444fb8321104e109c1fac1190b4e1a0c308879d0eae1b4405e43218de6046405285a70d1e1a3434889f702721a0c014802d100624340df83990a162b041018acd0c16164c3cb85cd0f320c4c35c89b9007a01c2101c68f0d1a139426b85d9080a10344f540ab872a14242118726814b1a3c34687e50d220be417584f10156080c0048321000e02241dc85f704760292190c20300120c821e9c68f0d1a04e42a489b8840713fc34d8202864302ac179809d05f2140434786910bae086c044868d0fca001a055c4f909fe0274347868d0d2227dc09c84e909ca137c1fa89d9015603c62848341135902ae51d8aaf079a2b0204ec68f0d1a1a444fb813909d2139404e84ff09f20c8204ec09d11f2002c2ef80ab0b2e3482055c0f111ea23e427284d705f20bac0558593081a08e436540ab8d1e1a343f28691015503c6347868d01e21a444fb813909d21394190c3410d4626b2078c00b011a1a3c34687e502721a4434184e509be135c18486f307e227642e683210b2a164c19d80f1081a27bc4f583ad13fe2b042c083d281e31ebc23940a58b7625a204ec09d01e213a426f80a507e20dda052c09d0d221a6c34785cd11f2165c2c98410813b03c404685a70d1e1a3434889f70fca04e401c80110092200c0df8399000e020c04084110b2602944ec85d1083e0274413824f12c9029604080830822176409c8399037e1a3c346869113ee1a0c052809f12a6209c124842710ba1832055c5cf015617323d5c5930ebb13e427b45df8a02359a208c68f0d1a1a444fb84e509ae0be41758411047627ac35b85df14d11d060d080668e0704e4347868d0a8e00ec44442038406) (ReplayFast.packedGroup 6 0x1bce348868d09d2139454b8aa1152219ac1bf81391396180c2848a9d13361bcc1a046d1860e1c7427484d70e0616141c746a78b0a287a2ddc2ff09ae0bac0d080070222007402f44758342018c0a3801d000d0e4e04485a5060e139426f84d7050e11d420a83c683cf16ec0f3832107ea0e4c353817d03421aec365c1390afa2872353c30509ae1c7427482650b0a0e3c1ab843d0d4e1aee3358a268d4f14d42db8a1a8b0b0be4175823b0b590fd6550866b0eed0e4e19084e509ae103431184df08de16ec274871d09ae0e2c353837f14ad0c8638e8a5e83cf16ec190858507ea0c140f384f709ca135c20683930a1f05f40d08a1087270c14311871d09d2137c26b82fd05e60a1c2398d8306aa0e3c35b81a10a1e05e40a5813503ca37bc0c741e7864216141fa84e509ae1034311859903ce05f40d085bb014a0e4a0f3c71d09d2137c26b828703ce11cc6c1838f0b5b06840a543f589ca135c206871d09d20e2c2dd84df09ae188c237868d0d4e0fd41bf8287157a1aec33589e08b0b139426b840d05fa0be454b8aa10da219ac1c985ad0c0605c46888a9c8643139426b840d0e3a1a4c34784e915322b2456a86cb0726180c5698599064213fc2988341156213bc1988763134626843a585450b090c86190877f860a13da1c9c6230d221a3c34684df09ae279c4f486270c4a260c4ee828708e50c8638e8ac30c46137c26b846f15720fd42238a1f0fc2068427b81e7029506d6347868d0369007e190801f07251d9609c86930d1e1d921c9c68f0d1a0e4a3bbc1390afa2a5a3b2c9770c4e27223abc6910d1a139426b82f905d608dc20785fc8e4f167c679471d99de1a3434985730352285a35bc4e909ca0c541a045e18d221a342f08d130d6d17862ed85e112b91c0e23483568dc3119c321450d8ef61e42263c77b0f4d0e561ca84c70aae14322bbc57713851b2e3658ad4862f13a42728317068114361ca86910d1e143431388f10a1625e2366c6cd15b91b463688aa08dbf1a4c34789bd1382151c48f46d1880a2a4a366c405158d1b2e2028ac28d9314dc68646bf83f6377a35ec4ef1b961b8235dc6bb1bca29f235dc44b088e29e235ac4df09ae11d4043846e8a1b23fc28689988a1f1a4c346850f15022b04225893313c215644ed46a78d1e1a344e089c30c4a26ea1fac68f0d1a0fd400f89870c4a2612351c78f0ef11a0e29a866b0d051a6e33586328d3314e4226834c87eb1a3c34683f513011a0e31986558d321e92305c44b0991177e29783d28b7716ec534441b8d261a3420d89308ba31a44346813913d214244d2457792b617744df450f898e15dc2ac850e8b77101452c450f8d2616ea1cac4c70d261a441ca862711de2644287896c872b1a4c348868f072916ee4818d5f1341131e348868d02721b24263850d135516de3198d73076915de34986910aed16b6348868d027227a428589048b0b1c741864577926e23ac28589348ab71014264cd410769131e348868d0d92242a211c66b0acd106e4e18559137910463d1877687eb277c31389e087a71d9427743a38bc218ca1cac9f1120e143c4d3401f8c5a18ac00f43938642271c31389c486431a3c346897512fa18944bd431986620c3205fc1190122092c05f429d8b6e171c27b424d839601f2101c4b10d0106f606080b2820f0e8c24584ec820b1a2c2c240f1875201f206ac68f04ba170430e40b782420412058c59f01120f1a055c0b7000202c2016c255004100ae21584b5073a13b2013c4cf0caa0422012c119052a033c07940238b2e0c1c04183e70789008621780c6803f1a343478023104e2444346868f0046209c00f80210d2227dc3f282ff09ae0bac00588e5000e254c04f807f13b204442d68a9d0342051c013805e80471a3c346869113ee1f9409c86830236093c213802d017e1b4436687570f321e7435c80230016001c04180810822176430785090a1626b448681070056200c1cc806e8047008c010868f0d1a1f940128a3f000e0034055402d80460084347868d05fe139426f82f3011a0ff4016810501e100b6004801f0d1e1a343f2813905fe137c1798073000e200c016811d037e0e6403788890d6a04046dd80d501b21eec064899511d227bc36f82b7148106d62cd8644805b008c010868f0d1a139426f83fd13b200940488320804b1a3c346802109ca008c26f83fd13b21a444fb82f905e628fc51b85ad0796254c4d88a388047009419d802509f6008a012c0210d1e1a3434889f70fca04e417f84df05f20bcc0da89d9083e296c284850b135a24340158025005a041c0038803104e04741cc806f049e1aec3bf86cf017e0234049809112a6222410f8085020106d652d80210d1e1a3434889f70fca04e427284df0a12142c4d6890d06260c640158107005a26e40038803104e0e4c08e824f084e01bc35f86bb0e261dfc3ac86cf017e02341fb83b9077627ac4f784791b7904de0d0817c81e327640488888814b288c50e8603144d02761268152808b0dac028401f8d1e1a3434889f70272007c284850b135a2434083802d0056209c401811b049e109c1cc8d650d1a1a3c09c869113ee007c28489ad0a1624340158803005a209c01284e909ca141c1a082ff09be0bcc01c8045013a023408288890076023c492813312a5027601c868f0d1a1a444fb80210fca)) (q (ReplayFast.packedGroup 6 0x1e1e00785ba8f0b0dfc196477b9b461efa3bcc35907920c8a3bbc35b12c11da618184fb09ed1d9e00580348ecb1c743224763844e05340a446eb82b204ea30ec6eb09dd085e30e8159042e051c0a482cd06011d860ac81488ebf05640a3475982b204f23abc35b089234223a9c21302ae21da370c5030dc11d4610a8140833b06743a7c155028d1d362d9867f0ded1d2e16781128e8b0d6c3a1c3cd06211d060a3814d02591cf61a687390d8d1cee6a286e68e4f06bc0a34725865e0c3238ec2b10a1d1c4e0fd870c8cbb165432e86488e230f3436f470f83fa1c3669781d68e170c0c003470786061654350470583ee05fc0a046ff8eaa1f0a37ec64d0af6153237cc50306451bd61ad83108de7168c14586ed810a07ca375cd4507611b8600d81408dbf35341d846d58b2a35b2368c07f01f203a2366c36106911b2e224834c8d8f11241da46c588fa232a08cc1191af5060e2408182817f108405f41bd801606f207bc11901ed1a4612c8d8a8ce71a446c946118d121842307c6890c1d03d608c80f481e7046407946718d0a19c2337c6850ce51836342866e80d70474035411b8d121832036c11d00d902ee08d80ba817b046c05e465b8d0e196a361c7050df91aee38286c68d671c1435946b78e961b5235ac74b0d891ac63a586b08d5f1e643a246a78f321c92349c77b0f0d1a3e3bd86c28d1b1e3c35746818f461da233fc7a10f0919f63d0876689df1d8c27744cf8eb2133a33dc753099d199e3a884ce8ccb1d3c26746638e9a133a170c70f05c1198638682e0822f0c0c683406f823a01ba084c1170211080e3468202849b049412640f1824a03c2022c015008902c618380b08043048c010462180361bfa30fc11d1bd1009623e80248c3b00343ef45fd860e1d0a2f0c3031b5517460098d6e8b770c0c6cc458f8d1e36222c6c2591b19162e00b8d8682030484080431f86060c7a03ec12500f9040e090810286a70c141a94113823e044a088c11f02211626349858e8b0b1a4c2c645778d26162a2aec6930b110c76181831c86470c0c19143c3860e0f0a1e0c30707810efe18383be86370c0c18d43c5860e0f121e3c307078d031e09180c686a30c141a84355860a0d52287c68f0ccd13a6348862089cb1a3434044df8d22187a26bc6910c39043e08f810e88eb1a3433f44718d1a19f2237c68d0cf5108e347866488371a3c331440d8d1e1982016c12300590fd62478db682a30544170870b07471e6437543958c9a19221c9c2e1099e369438843578e0e0b82190c2e10e261c4218bc07300a50bfe039806085fb13bc68c87630ebe1d2c3c7873d0f4a0e8c1da42f980e6017a179c405088e0d3439c83b485d713bc678877883cf14d421141b78f761bd200fca11003e291c0dac1a1014b058c0a3401f803e0294346859d0e3a1a3c17f84e909ae0bac0db8d55036a190c69e828d08ce04441c58741142106de052801f0b3a079c69e8a11060e139426f82f305d6068409b8179028e0a3c0438007003a003c004800b00be06dc1fe80df0789079e05286ed148d04e6143817c803f0294348868d09ca135c00f859b19e5007e27284d7081e079c50e80a506420d5c38e81e7003e29b405286910d1a17dc27a84d709d21c741c783530bfa089c278813909ca0bf417985351496346427782650ec205f40bd877b02861be41ca81d706820c5c0fb836b027e063a00fc68d0d2217f426b84e9071e04e426f846f0eee0be4132801f14d90d5e38e81e7143d0c8650b81e7814a04e438e81e7034216b40be826514be0be653682270a6a346452541e7814a1d5c09cc6910d1a139426b8726814b1a3c34682f9014a04e42d086e0827302941fa82f902720bcc1758aa50da20a3c0be81a1145502961908a1d0e3a0be4182839306a60d5c21e8321027228ac50f84e509ae1034349869103ce286c5138405076a1b2c39d85570ef6278c3b080a5083636c20f3c3f507260c8426b84e5081a079c513432187ea0c8220dc6b709de15742e843938e3a0fd426b84e9071e0c862c28a4685f304e438e868f0d1a13a427284d707160c841c983f5083616143bb8a2b0b42190c21e8471082a079e17c82eb0476079a20dc3f5072604e419084e90e3a135c1c5868f0d1a139420685850eee11d420d828d0c8e10f44a181e708e32af429b8d0e883704e4190839307ea16143bb841b158a2af454585370892343a20dc13909d21c7426b838b06420e4c1fa85850eee11d4346868f09be11c4323826509ca10340f38227083610145548ab70a6e346220dc41b02e61b7a23ac4e509ae1034349869115ba2b4436681e7137e106c4de850b028623f21fac1391aaa29b21c9c13906421c7456c871d1aaa1a9a190c4e90e3a135c1c5868f0d1a139417c82eb15322a845488aa50a6e0dfc6aa823903ce10342d08643087a343a0f3c5e10d221a342bb413985e60bac31181e7064204e41fa83930da20a3c287439386420fd40f38307011228440d0817d028e0a1c2dd41398642079c18386230e3a13a426b838b0de60e4c23a85850eee007c35a813888eb0e4c0f3832109d21c7426b838b0de60c1c31182f305d60a3c04385850eee04e650e86bb0d221a3409c89cb0a1614244808dd513350e4e0f3832109d21c7426b838b0de60c1c3118089072611d43bb87650afa296a3bbc37f1431) (ReplayFast.packedGroup 6 0x214691c1f304a207d2690c36b06a134760fd8d1b8262344e0ec8a0b82fe09940bd47a1873616844ec85a10f42282c1e24d11879a0eca686c52f0e29188618186209a0f1a3c3724cf39afa0a240bd81c10b46360c677864b04460b7c678c22f040e07ba677c2e3050a2a745494add824a048c004803095b314bc49745b78a6a16da56ac64f13852b4e092811f02420004028834f00c1146e17b812505f6048c004802f0062146c0b84ad18c26173a566c64f0f452b2e4db8a8695930a7c32d4ac789f2184c2954ac582fe04c2561c25904a20522560c44b07692af6071848f016d093601780350752093248fc537123d255e0df83990209105e1278427017a255c0374413882e134c2094ab9849e046a55bc4bf02252ad61d88d4b061d06b635d871e833b00340ac87590ebe067409f81ad12fa007a559c13f0eb205241668251003d2ac6281813e92fb0034552897c955f062c0bd497d805e03c44be4aab8836143c268848d09ca192a554c48d08451d8637582510ec12a9612a8148954305ec0be8189030a16260cf82228027062c009439f873e16240bc81850b211db6208876c802705e40bd89db00250c9619283b4953b0b54165817c95330b34162817c952f0b5416f4a938c8e29f632585950a1d29a600d850314d2050409e817b05422a0249acb6d071232ba37cc6f906a5071e2b88579038e164237cc01b0a061be41aa8935086212bc244839d0601041e256810694bf15f42a8469586ba0c32009c01303161a5452f8a7d02812a4632785b492bb257432d4a7d854229f2545c28d01d12a060bd8179058e29f60e1822294f7126405b4a79892a02da536c00d14d3059c09e4a67801a059c09f4a5f8316004c34a825902810dd6006815906e9296e0d7814a86eb04f4154813e86e30dd426e837094b306242e8801305560502375c00d0dd5295e00986ea85bf12ec16f4a5382be0512525c4af096a0f1a523c331061d290e0d08a35946a04da520c4670f4128fe0be82a302f128ee0cb81cf028d041e2158106947309ec0bd4a3782fa28d60a38179058a094c51544b9859e12e40894a318592044a516c4bd097e15e2515c1c90546088a513c125024600340ac802e9447049408f8a1f8342017a50ec73f0761286e6a583b2943304840918081015d285e2d283c28b130e7c2b681c70b1128460d1814a8abb0e9c2ae410f8972043a505c429141312d41804a058cee17da4ffc5a303e5037e16484b301be04424f9c07300120c5c02889f1855e0402488c5f10fad19ce21684de899b131426584cd0c4e0ae4488426184c219ca124c2490b56046a4f6c4b705a217d423849eb8562108a4f4c43b018d146e28d84f693cf16444f1c42313c31d7428745b98b7213da4efc0c3067200c24eec46706a9276e0bc82c702f5276624584910789240e0b082310291007e00f8902842f007c10b4107803e041a015c01f00550e3600f838c93af007c6d74691803e1a42276c01f1b650c0600f84ec8447007c180422184460bb411049cd880a0cb24e5c92f127205fc2088179032215924e4c43d06f2360a4e3c9a911b924b6066886c925724ac4968625125127160fb85b4938716d41d98d450f111cee39d83b2938314c468e49bf879e350a4dec4ab058636e24ddc9390d021e5a4dcc19105f126d6147817c90e721cc46480cb12dd07ae0f584f6912320ac44880cf111d26ce039803093630a340bd49ad80161eba4d5c07300a10bae1758564935326340658882934f021407549a5810635d2487c949129a151c487431780120c5a4d1c31506dd250e6d186668bc7250c2f149a1802203e403f80b48b6f19ac2db499b88d20d524ccc6251189264e1b58352932300bc28d8030931f14cc4b049878cb20e4a4c2c4050c39260e299834892fb00340ac80348eb300343ac497b801224122f1c66b0bc51e8e3d1855292f319fc38a4977840204ba0f3c2eb03cd25ce0bf8dde92db180c2f14969879618724b3c089078d258e1ae896092bb378c33246db8efa1b6a4adcdcd061d254e1ff89430bcd254622383b48993111c26449438a1a34ca49ecd2903ad24ee146817c926f0cc46e742df8ade139208ec11d0cf6199c24289b700de0b7c05d493580360c7a499c161029124c60e38584925f15f43d18550924b16842358921810e0f1248fc37f069124760ad88cb029204fc12882cd0475042e08581ab00cd1cce35987329223196c6f187088bb715f428885db0ac11eee1ad87ba921b0f2421e83c49217089c0a4490788520ff42688414920b0c1c6e149038552070418047e18c96191424687e0920329f453d830091ff0d6c38848fd8b2a172c32448f9879616d247ac3cb17c923c61b0835b161523be61383cb186123ae0e6858491cb30f41988c369197056c0a348879b3a19ba43bc21310ed221668086f490df0f2421e83b290bb18042e64847811207d23c3c33b0f0d209e6ed8310904b356c0ec481b8c92191416882029003192c32182a70a1d1f960b187e3801200d23f0c2ad0a1d1f7e0a3856d0a591f5e12b84d6848302240f9423d84820b9411e47bb869610f41e283c906211eb627f83e306451e9e04780ba8f4b003c18e47a38ed61c523d0c5a1078d1e661bf89608f2f15f4289415d82ba051a3cac2650da11e461e783b08ebb16543ae473d88921cf23c7c6b30e3d)))) (q (q (ReplayFast.packedGroup 6 0x9ae08f8121107e12ac34381250fd6045427582fb0b0a155433787bf0f861f146d183210c2206cc32b88530eaa15b41c8887882371a1c09081250fd601ac08f811509d6176408d85070c1e1e4c3cf87b9064206e40d981bf109a214c43f88eb0ad615543068270823717640358687024204943f584e7023e045427584e105f61644567887f0afa06fc284850b0a8a151c1908871109221cc42687c50f3e183408d8d5b049209c42d3887b10ae163418983f30b3e02240fa85f50161047614b86870c9a047c090883f056e04943f5841900d6139c17b811509d60bec08e864704e209ac2c884df09d22b3c43f85d90b4e15f40df860d0f7a1f146f183210cb6091c23f88570b8a21ea135c121023e09ac43f85450a8e21cc4268407824a13ac2708123080e148c19d88f7005d101e09282f105f6048c01b803102d623b2135c125024608a62ac851d006d047632684e709b20bdc174811d08e2135c2ca8648823b193403585e90c9229aa035c4d902420bc427082e90c46108c0358471023a17a42f785ed045209ac136843f019626a43e58406887f047c27082f10c46108c3e888dd080f292432781ef14c6170c27b426b823e048c27082f10c46108c0928115024213ac17d88bd0ff62634433881d130225543438487053e107425282430576193c53186130b2226240df8399072508a631184d905d211c42ec847509c20bc4211811f022a10fc22584450452099c32986870e8e033413588bb083a199c35784068e8f048442d88650486107420387470ca31b4c05e4229823e0484328411d80d6138417886230846047c090811d0452194606880cf0c562112114c62309b20ba423885d908ea049409087010452194413580cd0fd20e641c888690ad22182328c267084e093c27082f10c46108c3298687088a10fc0928115024213ac17d81510eaa141c3ce8591023619441c982dd019a1fa40df886885bb049408f87ed037e22fa114c4e105e2188c211865304ce1364174847508e2176416e82288e03047c09088c1019a21aa329c11f024224b216ec125024209ac06682bf0fd221441cc856b10d109ae092811f0fda0e641c888bf0ad222da133c11f0242048c40380cd101508a616c82dd088a10fc08a84270eaa1e74114411d8c461364174806b08e2176427082f10846049427582fb024604742c8879b04ce1fec4c6881d1316262412784270ca61aa4369861f01de02ea133c125023e0454133826b0832032c46d88dd0fe21c0446c479b824a0454090812310ce220c44087eb101221fc133826b0e031a1c1278427037e0c84329c79f0453193c08d411d8c461364174806b08e2176423a84e105e2108c08f81210a0e0474136826704d6194c11488810196236a114c4190bb2049408a81210d12093c213860f0f261e6c3cf87010efa0c8440781511256032c25484a50fd621e443e8229036615bc2fa884e92571554092811f0fe2255c0d988d90ad6225a407c555024a047c33d80cb0fe2255c1c888d90ad2233233dc555024a04843f58957072221fc2b488788ca7138417886230846047c090851f0ca6220a28fc0cb090e237220cc11f0242048c40780cb10110546344824f084e250c307411d8aaa049408f81150242048c45e87fb131a219c40e898b0d0e121c12784270c1e1e6c3ce877d12ae26242b4897509520e443aa406b89c20bc43118423024a047c08a812109d60bec09182710d0a271c6c588bd0ff62634433881d0956121c0a88419037e06ec4c488f30b22147c290898b12d6109c1cb867b023a1214077806a8833048443384e105e2188c211898d090e0a7c08f88bd09560b0c091881d024a1fec342811509d60bec20c83210f8a1e7c33a85d9125626242c88507152a262c28e896b072e10941c94a9589c20bc43118423131a048c40e84270c9e1842495c11506421e0c091881d024a1fec27382f70732255c1c98507084e137c4c54419823e22f425582c30246207409287fb0d0a139c17b81150496090c127824711e625544c5893f0ab226241cc892b09be35642ec85f112fe19d44c084190dfd24ae2838523020a25ac3c084250ea9156627582fb0a3e16420a8c4e105e2188c211811f024209c44e38d8b09d60bec2aa8585131215640a8892a8cc319ec242806e845701bc242866082a3138417886230846271c6c584eb05f615542c289890aae04943fd81bf0cd6047c45e812110ce263414f82c302462074342811505d22a6c54a81b102a223cc0a1895504860d5c380822a82a306fc125857d02a12a562aa84eb05f616144c487d9034215f454a87ab153d2a6e27082f10c46108c4e38d8b12ea13ac4c684d9071e06843278a9a938f047c090862d0c4e271a6c5c11f02421894496c92d11853626092812105e20bec0c7801500a1361e53b8361140d35ee04f80c69aeb094411f4d738b42119c6c182df0c9535962028790994b07040c7465d891619725ebcd6517ae0f346524d6f891e27c26b3c081010a12f408882e305ca0b3c164822503dd35961e583cf17a93586139817a9abf12b42074d5b883e16a408d47e38eba11c203ec7e300f9356612e85c509d135561f483ed060135360d4817c9a8f370410084ef1a7b15042da4d3b885e10d41df421b8552086a69bc3550736360a69ac28702f51c0e18287029a5f06940cc82229a53) (q (ReplayFast.packedGroup 6 0x216c253826f10d21c041cc8416817f047c09080cb117a046c4c480bf05860afc13884a7125102fe09080cb10ce047c45e87d909d60bec08d89890b0a16440ca89a9053e121c2aa8123103a02fc4c58427049e035409287fb00d6045411c8271095619bc3e187c50eaa0c841c881b312ea15b4494423989d60bec2c281250ff6047c45e8115094e15a44948975036612a41c88392832b0bc427089e28237032c05f898b024a1fec0df83990246207409284170ff502fe06a80cb0fb2048c40e812110ce04943fd811f117a01ac27382f7022a0bc42708291017e092c121824711e6255449f855904de262413883990956046c28784d704c226a42ec896b090e10944de411b824620740908867023e22f408a85a70b8a17044bf89a9090210844ae40d581961f6408f88bd00d6048417884eb09c20bec3458687140626244d489e10b2102fe065829905220354091881d0242219c09287fb023e22f403584e705ee045417884e105f60b843848a8700e21ec40ca8de3074625ac11c88f3017e25fc08d850f09d226a4283851d02a6262409383990a8e01b448a8039031d08e6065829905220354035823885331f6408f88bd02420b0c15d827104de2552148c1210196219c08f88bd05e2138414c829f127e10fc4d44239824620740908867024a1fec08f88bd09ce045417087090f62378c0ca896b04c2046c4bf84210c3d06563d88071084a183208dc5a70b7e26a4243865a81ab04943fd81bb037e23cc2ac8988819701ac092811f022a048420c811b01960a543e887f101aa130426584c508421074212842711aa235c46388db032a08ac138823905220c840dd81bf111a148446c429189ce047c1258247111a22942e282608473139c17b811f0f8a1edc33885d909ae169c2df83568457139c26c82f705d217b426f87e309ad065608f87d102420acc15c88af04de09c206ac11f0236032c09287f10fa20a5420c806b05ee045409082f101aa22340dd824b032a09c411588d90d160e6411c82b3115e09bc46d850b05222594036808d011e1ae44528da30746184404e85a7024e0892148c24b0376047c09082f105f600e401d80ef112202ec0c786cf024e1a9404e4239849606ec17085e900e20a42115c125023e1fc408a84eb05f616142b484a7119a019444b8391056a27e411541958832092c092811f01961fc40dd8295022a13ac17d8685057217a419082e101de1f14038806d09860e6433788d90aaa161206ac11f0236032c09287f10fa21064035811502420bc4270819504720b64121824f048e22bc46d88a50ab223641cc826f04e203542ec85f111ae128c33887c30eaa147c21fc5c10a1d035608f812101961f441378271024a1fc41cc829509ce0bdc08a80d509be1f5c28f88dd0c8e141c2d38adb0cb61ecc3da877d0eaa19b44ab426f89ce136417b82e90bde137c3f187d68473046c065811f0fa201ac090826f056a0acc15c8897115e09c40a184a711b210fc46e85cb0ade195c26c82f705d211c411c867b8b46192232bc6770a7615146c18d09157d172e26c82e90b9510fe0a182f705e2138417d84230a1e047421f45cb89ca11d42b5c59b0c91129e27582fb0ad61612137c11b01960654092811f0fe201ac08a812105e213ac27082fb04de06cc0df889711b2161429085550ada15ac46388cd04e22a4c1cb84a7084619bc28f86fe84df046c0658195024a047c3f88295083201ac273811506422a1c17087b7136e01c430688c70cae229413788db04c2169c2e0851f06af196c46e426f8236032c08f8657114a106409287f1022a065414a8a87136e0b84038860d118e148446c83571afe0c843db82f109c209bc28785cb0c3e235232bc1150236032c0ca8295150e26dc3d384188c3f024405d426f82360a54065806b023e048428f88dd0cb616ac2a385a7114a22442c681d304dd148627582fb0a421642306c397088b02ec148c0ef00d9065608f868b0d1223642ac88da82371064092811f022a048417884e1024620fc3f582b70236220c28781950b8216fc42b80ab10f60a441238093084227ec2f488490ab221fc0df84448bd306ec222cacb0175065627082f10242046c44184230a1e165408f883f056e1f2c20c84eb05f622040ca859110fe11141488857094b172427b4445824204943f58399037e093c344811505c201c4090812500de1faa21fc6d502e109ae53e8422836f165432541958242138417884230a1e16543e5864b023b136417487ab0fc5046e08f8121107e0adc09287eb083213ac3268297023a220412784270236191c1358507032a06e40d981bf109a214c43f856b11d506563268647084e093c343812109b20454174832106ae1e7c3c181b70c1e176427285550cf635dc43f856b032a214a135c64d049e109c08d86470d0e048409287eb09b2045427582fb05d2164443f81bf07320c84170879f00e21ec4135860f1aee17642aa84e484d7048417d84eb0b2221fc28488710f6e04943f58427049e047c03585450a7621cc135865b0b5216ac1e9861f01761aec69c426b89ce0484275847f10f60c4c1a0411b8d0e048409287eb023e20fc03584d9022a13ac17d82e9023611c413884ab04d6141c2c8887f037e15f4443426b823e048441f84ab0d0e04943f5811504d621fc0df839906420e4c3cf86570c21) (ReplayFast.packedGroup 6 0x143c2e540cb8242047c3e38123100a1074213883d0456210a05dc071024202fc01380d1024a047c06787e7009621041cc81bf0d161f1c091880500d604542d380bb108a11ec14b865b0f6a1d54210841d084e20ec41e88430b8a08ac4178271048e133205dc121017e009c068811f019e1f1c17884e10846165425284e105e2108c0388121017e009c068811f019e012c4208a930242047c41784e105e2108c2ca81250fce0e643e38123100a136408a82e909ca176427b829d0b7a20ec055884308ee024c0a8857d147901c605f802701a2048408f80cf0f8e048c40284d905e21384174849b093e20f4138807109ca11d42fa85f3106213dc324850f0b8e172441d882f015607bc04981d5146502762e485b880e3009c05f80d1019e047c090849f04e2127441c856f093620f4035811913da052c551404b817e009c06780d1023e048427582fb0b0a012c24f849d04e215a441c404b817e009c06880cf00e2012c08f81210f8e13ac17d8591032a211414b847b0d0e141c092812300d604543aa84cf0cce1ed437786d30d4e196c04e883506660c2405d88430ab200da05dc5a7023e048c090880509ce138412785a901761bc441d409d8b4e01c408f81210f8e13ac17d8591032a211428381250fce048c40282f705e2032c29088431052093c2d581bb013a20bc05d8127011a0892038c11f024604844028425084e20d406588428097009c08f80bf01a2033c09087c709d60bec2c28591032a211414b86870aaa04943f38123100a01ac08a84c307220e5c41c8835012215b40658271105a210c15c81b3049e221a013c0bf00d6049408f811502420bc427584e105f6099c01387cd10661fb4038804b0e02093c06a84c307320e4445f88b70b0a02442b689e70aaa09c44498653058206cc14f888681ab02fc133804b0e02109c1278071023e0484013883308fa04943f6806b022a13ac17d80d504e2127c3aa84cf0f8603dc2c285550cde0b6c11440f7817e099c0258701084e045408f8121004e20cc23e807101aa09c424f823881ab01c405f826700961c04213811f0242009c419847d022a035426786d30d521d543ce824f024a1fb43e684eb05f609ac2c884a70a0e065444986110ca606cc2d4860d00da22e407b88b284d7047c0138071017e099c0258701084e0484419847d022a035411cc4cf049e04943f682dd04531b4c354844481ab02fc0258701023e0484013883308fa099c24d8443093a22ec45b80d502a715bc0be41198cee139c26c841481ab109c08f812110661f3426c82f109c20ba427284750bb217cc32484f70a1e17242d385c7113a2ae445c808f1bc103363d580d4812313ac17d85690b09012e038811f004e1f3405f8121019a012c048849b093e22ec115827080e3047c01387cd02420bc427584e105f61a2c3428687117e09c44618591023a143a025c11f004e048441987cd017e099c27382f70842107421288b9117622cc115827101960b7407b804b09be13a46ac85f10b7e227445686530536023c12382bd0231012e06582dd023e22fc06681250fda136417884eb05f6048c28385231116092c03686b900e20e8c3c08153020a049c2aa8557116e0e2c0bd8355031e012c01740f7823e04943f68121106613ac2708039007a1a5c45a40cb89d60bec06540cd823e04943f684eb05f60e641cb88bf1166032e28e8590812302fc08f8121004e20cc23e81250fda099c08a84eb05f61d5433284cf0f6a1bbc6bc86a90da6024445f85910ab2147444588b30376092c3064091817e047c0908027106611f409287ed04ce01ac27382f705e213ac270857b037e032c2d3850f09d2194c28385450a8e22d444880911172033444e82470ff2183401c86971165033608f81250fda033401c806c819b0bc427584e105f6063c1bb84fd02660c4c2944091823e048441982f105f602442d780f7113a00e40c781270266222c12581528197047c090883305e2138456488c30a1e16fc2e088b9113a091c30f4027804e1384178826b0472049409080bf019a1fa41148869073206fc08f802704e21a1406584a104ce01ac08a86530c8e11ec56b85470a8a15f4425885f159e101c380824f084e0e4c3aa86590f3a184211cc125024202fc06687e9045221a41cc81bf023e009c138868501961284133806b09ce0bdc08a82f109c2155433787c10f861df4082850704c2108c329847b0eaa109c380823909d1098617884e1152508e62d387bd1bc61f0c08a812108f6196c3aa829b084221542e288628453047c090802704e21a140658125017e03343e484a104ce01ac27582fb024616142c885550a0e065433786530f7e1f0c3e2847b1b4608e411487008473049409087e9022a093c21386110eaa19641c8832110c206cc2b68850804f032c0928121017e03343f487c9094201ac27382f7023e045427582fb004e21a42c28591094e15a40ca885110c2019411c865303660e4451486870cee1d7451284d714421c043028607130d009e0658027017d03562878648804f049409080cd0fd20e6434587c90942099c08a823901aa1c041158865083a009a06ac42701a908e609087c905e2138423d847710da218c08dc29d0a1d035609281210fd20e640df868b022a1982065c125024202fc06687e90f92099c08f82db05860afc15d827110a2))) (q (q (ReplayFast.packedGroup 6 0x29dc092812106b2361c1ad80550ba2362453a403d823e04840738027004a29dc299864d0f450096038806d09b20ba4049806b007a0a54038866900da019408f812101ce009c4fe84e705ee045409185550cee2a2432484f10b4616842ca84d7150a009453f86030b06160446d881311ce11f429d89390f1a17944b682b30486126c20e8392804b2a1414a857b024a047c09185070a4e1494025802511b6204c45487f508fa023c4ab86db01e5012e17b82f1043a056c5384025824a047c091804b11ba1fdc40a88ab12ae023c3c086d90049012e273811f09c215142d585a9113e3644451403d80e201b4032857b023e0484073802709ce0bdc0468677151200f446186490a8e13c42d18595111e135c54288c10b56180c025889c807b0244036808d00e219dc08f81250fda1f34032806b004e048407384e705ee0bc4270850f032a29fc26f88c10a1222cc0588a07007a027445a40b189ce049409084eb008a0d0204ec4eb09c200e43838376812301b408f812101ce009c17884e114ee024428780b1013a22d2058c35b0e0e29d204ec4eb09c21c1c1b74091804e047c09080e714ee01b404680710cee019409287ed073201ac45e847d0246202c4fe84e705ee045417884eb09c20bec17488c30c920a7c2a285a10b2a22d448084d706e611044608039084e2082046c11f0f9a01c403680650242039c01384d905d22a0c272857d14fe166c17884e1019901c6130806d804e047c09080e709b20ba4546806d00e211d4046862b0c4e237a046c999117901c608f812101ce009c546806d0c9e2a14032854509b213ac27082e900e2024445e87cd116a224c312808d1189024626c811f09d61384174862b0c4e1f44464889711be0236238856f0b2613dc27f8d8306dd01c60c8817c80db047c09080e7004e2a3429884e105e2108c032806b13fa136417b82fb05d22374461847d0c5a0a54474847508e201b403882b5056609a444d88b114e615bc2fa80b11b0624042238a7680e3047c09287f7037e045417086d901ea00ec01e87a280db048c08f88150faa090c12788b104de239a032c027023e0484073812505e213ac27082fb00ca108c54680710b0a023446e88c30c5a01b4474408d85f613ac08f84e105e2019421180270242039c54680710b221364174864f150a024445e87cd0c4a0234462409189b2047c174862b0c4e1f4446f808d8f5611c2038c8bf11b218ac471406580d6047c09080e7004e0ba40328261011a129c467856f00e20b7a046c26100ca047c046889501222262046c26100ca01ac013811f0242039c17884e1024602ec04680bf10221f4c471809d0a1d02fe08f84eb05f616442b487cf032a234a046c677023e048407389fd09ce0bdc092811505e2048c3268487053e19242d1859509ae2a1405f8569116e20343f788d1056a06cc12785ab05c2023445040bf853e121c17b8125023e04541788123102222fc3f988e1056a06cc12785ab05c2229c046c6d9011902ee130806500d6009c08f812101ce136417484e500e3166c1ca8a830a5e047c09284eb05f616143f98669024215843ba876b0a9a153c1ac803d02fe0154503406580d6009c08f812101ce0bc4270806515260de4092811f0176129c03840bb89c20bc408f88e30a1e1f4c09188110242027604e829d114e02ac0478a2e80cb1364174864d0c8e024c1bc8027023e04840738125142601940d78a70811b087c04680f280d7009c08f812101ce049427582fb106620fc3e3806b108216142c88195108a18ac546864700db129c2b4807080d7047c090883f1066039c01384d905d201ac03688450c562a3432380938ad61392036c11f0242039c013806b150615f453f87c705e21384211850f023a2a4a035c121023e009c073806b00da2112038c065142501b627082f10a1e048408f87c70246201404e829d105e20ec0558093145d01ae2bd811f024220fc41980e7004e139c17b864d0c56151c546882b0c8e19dc3248a8909e2168c2ca84d7150a210c2d58603105e012e53f858d0a4d009e27382f7024a047c08a812105e21384091806b017e009c06880cf100a1f9c02588410d1606fc1cc807101761554036827104c20ae4211866f108a1ef43e087b908f60a5c6f1877d0cc6196c08284270b4e141c274884280db02ec2aa8071024202fc01380d1024a047c06787e7009621041cc868b0f8e045417884e1019601b44ab878101aa1d52036c0bf004e034406780cb017601c40908125023e1f9c0258841073206fc3458123100a01ac27382f7022a0bc427082fb0a0e01b42ec86770846211423d82970a8e199433387551122378c6d1865b0b4e13a4421824f0a1609241708829105e0acc099858d106208d40b8406d8a0e032c0908125023e1f9c1cc81bf0d16048c40284e705ee137c421824f0a1201b441a40d588f611dc422811b107501b60908125023e1f9c0918805022a13ac27080bd0d9e26dc242866700da11e423b8039106e1a5c41d40bb80e2048405f802701a2049408f80cf0fce012c4208399037e1a2c3e38123100a01ac27382f705e2138405d850f108a11ec14b80d504e2191c15c8ad70afa2b3c07b841d084a109c41e88351086135c28b85eb09ed03de08f81230242201427381150cc60e4c3dc8243049e19c441888430bb21f5a06ac4e105e2) (ReplayFast.packedGroup 6 0x1c441d884190e69135e22483b3110a1cd2267c3090a09133611a81f0899714cc6e68744898b058c01a42db89de376c16d89be898719dc15944c1838a06c2258cb7707962dca254c4f31be5129e29785311755129604481f0893b14c45d5846709390ad627882b508ce360c69b84bb071d128e297829a893b0b045d484f106aa0d642c783110c921c7c13282890d86349c5c043f387e610d405642db887a0b6a24dc48909220d521a3c35b068d121e060803489030fdc59e42eb879228841e882ea88f7020c58c4479802202ca1c0c38106ce0d4a23bc4ad0829111614480f4888713cc67c4441967e119c5a443af93920eba21fc69f0d26351a212c46713ba1e846c144218a661d5a20ec3f716e10fee14386ec80d709bc160806a87f30fec26d83f888330804696867f1b82152c47c4417851a192a203c6690c650fde29983a386b61d6a1cbc39104e20e4e188871f0e361a7c3498d3d026109c62a1853f026209c42da43919a660f4c3ad86930d3e16d42a58130864b111c1ad832486af150c29f813111f209c634986e480d719dc278828904e201ac3224349844e0ffc0a942719afa0a240d3827103dd0c9627787311bb634cc69f8347064a0c32199c33112b50c861ad8b7c862714c42998b9885f7111c29c8d0285e3111c29c8d4285d7048c09080ab14190b862988ba285bf0ffc11386010bf50b7633b82b485b7355c1aa42cb858213c428282b3087a115c1d982cb0e7e099414286c303b6088c11386190bf10ace27882b306a90b662988b84859713c43b2817a8583063451c42bf86da0c0215dc17b031a088c6d684e108e6009215cc08101120ade59383d1173d0ad623389dd05670db4400429f86a6360c1ac843d1a9d0a761e583cd16590a6e6a1875b053310f41ac8354852f0f441008d3307a61d6c347869f06b20a5604c8dc1052703b40bf80568523112c2988d4284e308bc111426f830e066c0bc426b891a1c72134c52f05d5099e0c58a5684c714d42f142618a5e26ea125c5330eed09266b9817c848705644be419d944e067205dc39b0175090600c89de8473067c0a3422b946e052a114c1970e9d079e00489b280cb109c03241bf886a35ea0ddc4ff00320fc46d441b38b4a259a0cac59919e1060e12a80c682e3290c52d41538b3636020a8c59b140904ce14389a6811b0b2c046411d85ae2ada08dc42d122104660448a16822b098c4f44105892e27aa07bc5a5108d03d62d2824081e70d641a940e78292052c0ab81550b11035612f80c681a30c441ac83550dea2d82066c2b10197124c21140bf8a062cd205dc4dd09c60e7418f831d09fe0fda058c36b008a03641aa409384e634ba046c63f096211d2035c2f109c2143a032c24f0c1d01560fe869d0761012e32486470b360b7a01dc53503cd00de1c48d82804f19ac2f3402580aa00ec08f812101ce009c0358a770a66012c0128a8d0c9219342a987710e620d241bc8125023e01845094025823e0484073802700ca01ac0258a7705ee0bc417d82e9004a0c1c3ee84471201009608f812101ce009c035804b004a29bc53b85330f4600ec08f812101ce009c3278d6d15090096032803b023e0484073802700d629dc299804b004a27f4092811505e213840918127006e143c5428649151a193c2a9897110ea1ff440f891b0ee21dcc15b82951b12376c34f8a75061a37040968425049617a201bc12700ca00ec08f812101ce009c035804b011a1924546803714ea362448c891b0c56244a01bc027023e0484073803b011a1924546806500d629dc299804b006e024c2a989230c4a189c4b74093823e0484073802700d629dc299803b011a192426c82e908ea1af4049409d89f2184c2924093825a053453880918346051a047c4f90c26149a01bc12502461dc43b98ddb0d3e00da046c11f0242039c013806b14ee14cc025812505e21384091864d0846154c3b887731bb61a7c3838a75006f0c34096832f029a00da032c03b00d613ac270836f06061a8403240718822158a032c12109d61384035837306de0054092804f02fe047c07380270ba229bc01d8a770a66012c17881230a1e2a143248a8d0c9e154c3b9876f0d3e1a4c6e08a2f00ca286404083c9138a02b2032ca8514de0bdc09082f1024629cc10e81fd10b2250440c82950b6a060c2d8403b804e047c09080e7007601940be403b823e0484073802700d629dc299804b09b20bdc17884eb09c20bec1748585150602342728a9308462a3401d8a850b2e01c201dc11f0242039c0138a890cd601ac025802513fa139c17b81250b4e193c01e84d7111227d44f78803132a0a4c01d89f70afe1814362408d85f614cc17b82f105d2166c2ce8a8d00e32404036c4471a1101ae08f812101ce009c17884e11b0605f40bd837906aa06440bf835900d601b42878a85011a023c2cd8070811f047c09080e7004e2a0c29784d905e213841748a8909ca079c5498a8c811b047c09080e7004e1924038c03d151901b6541852f06b205ec0bf817d03220de4182806d09ee13e453f857d0aca1db42a8406d8b2a164c54681e7151101ae0be811f0242039c0138065834629c201ec53115990096013811f0242039c0328071004a00f4182806b02a6360a035c4e105e2143c541857d023a29fa01ec11f0242039c013804b007a01560bf817a8097)) (q (ReplayFast.packedGroup 6 0x3dc150829c82430484092804e85772b0c111414382860ad215cc44715a90ad65a28b3503ee0e5a154c2a9054205ea14ecac30449087614e808100fe087417182ef05420aea14ec221044a078c154817a830700840c182b505390ade3278630856b0a4c5bb83d109e637c458f429d883a060c01081f716b60a4c50a8b77084a0b0c5bc42938112020c1104183896210740108b5b03062dca118c39106ae0e4a0c1c1f7168a0a6c284839282bb0b3400f402d8a120c4438f871b1bb610fa010cb3700420bac1e484f1005a050c04185fd078a11e41f0842f095a0c04184815d0a09050e5a283cb167d00b601682b70612050c282415d8012058c03d833d0065050e221829305d60f2418484f10002021c04485190462050c0ae84d109b610541df8453091e122c189897300ad057600082b5030e0ae4172829c82870a4c04482310a320bac4818089010e00041848161057205ec0bc89db04ca065c0ae828f03b20ad423a82a50df6136c26e81830286015c0278ddb06b21c9403e42b582f60ad402a836f00ad0ae60bf818d030e1c341118227033e052a15ac17b00aa015c1d2804e82c314a40d1826f029605f41628222822b0d9c15f402d856e0c24282802d088608c428c829305d60f2408a808702c2068c0cb819f056a0a740bd828f05da08ec1dc429d82fe06343868223044e24ca0ebc36706a60e8402889f100a5045627881d7077e119c08a423197060f4459041d7877a10241aa836d021d04560b0819f032e068c00084750462089c0a1822303ae063437d817b1bb613b402b804f06b20d9c1868585065e14b408a807c805b0a4c14e83090a0a0f2427882b903e20464016847705b310ac3f242b796d20f4458e4293853a0ada084c2c5021101561528100804301542548020823714bc1ad8798821f360c69b8a0880432cdc010805482130b1c0a5406580ca088a068c4d109a60ff2032c23102be0522010c3090a0a0084149806501a2146408d810881a3034408742c38a620e42087c2c3021e120452082d8821f138c26d85190612043c28c8321077610c42198d8306aa0d6447d814d0fbd0c8628c84f1077e119c2a2832112990b0e28c83090586120216cc51905b224f4205c53116910c8628c832105b32e0c16c839085870b0c24d83fc858713c41df845108ba0b0a149c021061213c404480f503e208b427582c509ce1492010c021085210bc1498b350a3210ac184850509e2102c1e284810756119c2a2894d168a193c220440b80021312149c02109ce13c404480f503e208b4162852480430c2423b80210526102c28c8109082a134426a84b7096a0ff44a789450aae157c4a48931124d102e5b48b1d16ba2d9c685852f03fe1a4c27785b51bb6193c37a8b6b056a2d82149c021061211dc28280650526105425b84b50ae214540a44293844e146418484f1082a134426a84ad096a0ff46c183c5021f147c1b7829280cb0c242828b69163a2d740ff806501a3089c1dc406583ae24f437d85310a66376c5b58b6108ce0342010c30908ee14142838021021e2cd403283b982c6052208dcb450a5e0e42084cba907ee0e4424e8b9480cb146420585d909e212e4016811b0bea019426e89d9071e0d4c240406586120ff445188171296253c03284ab0211043e18484770a0a141c2aa851d021e2842161c46707021514180894d1442193c514427185a6044a087c519061213c411384b9005a17d408783fd076e124c24d86430a3e0c4c49e410f8bea228c40b894f0956148a010c3090a0a141c04383bd0772240c087802104e2151c28c89471146205c1618475056a1202161c4a10bb2046c2fa894b129e0194084c2c30f26120c084454781a22d9c6ed85278a5e13ba138c3090a0a240c0108087021e0ee41de80010a0e155428e8519128e228c40b84a10a4605240a688fb168a11ec13882968a47176408d85f51296253c03282c30ef619d228ec51d16b911de27884cd08ee149a1f0c08300220f8407f80b48a33148c59681fb170513ae08c81b309120ff2190c1d70e1a1bec2a5882682bb0b04111819702b90a4e000832109d60264149870c88eb13c40a4814b0a3217ec2fc840b05aa11d22a2c48d08190c8634786b50e361bec18881d7064113ae59084eb164914a60d18a3e8a4f02240d98907078914961398525032e088a292c27302f2061c111416182fa05e40a3814b02c22a64515451d96d213c458e81ff0a4a2d8437a871f0e361b0c34981d70b6a16cc113864f0c0214745b54525963a2da40ff84f105ba2dac32785b50f121e2c6ed86c301a20764234826d1695133604484cc8a2f1a7c36185168457068c11544eb8dea0d6c38f84eb11f5148e0fe8201164101ae0fe851680ab2cfc59a806b168a0154240452186620b2e50d830e80ab004450783090a422ce402a82cb053514862798d6880d701ac5a244eb8d8613aa035c06b0901147e1fb8b7c8833068c6be406b80d62cd41848b190832283c59c82db05971014298852f168e2d245a1826f0cee0b2a035cb351632106416d84050a6214bc5a38b4900d62d0a28ec6770bf1145e275812e8a1707f428483110e3e1a7c36181311416349a284c35906aa10f41d989c30e6a152c6a8405583fa0ec402a87351a5a3404098854b062113ae0a6890b03ad138639a873f1a5a13663618d1c8833) (ReplayFast.packedGroup 6 0xbf2012c02100020354043807900e602c403e835906de060c05c8123017e360c1c38115067e00cc0a68163004904ae1e681fb11f500960128c1918ca2eec0ca8cb6804b04ac0128bc103ae0f3462741d7989e23ec0fd8c40804b00940eb83cb176d075e5db88fb03fa2ed2012c201079e0092095cbd71762307c60a83110e3e304c35d81ff012d02fe1a780dd00c101f6000835501b2014203cc02101aa021c05f851900020b944c980b106d602ec092807906aa10f4257846d01b211641808057067205fc18e83c9086a01f40a6812b0dce35141d982e11bbd035601081d709e201cc06a836f0116060c09183931b060e1c69d811487270d3c17f41d780420b941b583910116264c1b58355095e00040eb439180023624090431584da14c469541d788a20eec0eb830105b30ce43d242c98766350c4e187350a82354214bc5311bbd09be1c38114830700044c840d580e600041aa829713e5009604b8d0712ed00860108025010a02040c180d483df14cc1e941e3879a0c3a06ac1ef09a2135426989f3134601cc00080d4835b0a240bd4183804a021404081ad09fe060a0d6c025010a020404484f11ace06b20c1c183097a0444164805d02f906b6039805f0002060c0d480bb035a0e2c4f984d3062a03560f380d50065060e039805f035206b40c189f2835b134426e838a832b08041e88097009306b4188402d85b200ba012c02d01120124012899318910096024802d01120de41c4819509f213fc0128cdf19c2338c29881e306aa0d644e541e3870e078a0cac38707220654283836f06aa078e0398392832b0124016808918c213ec6244049810a02240ca8d8306a601241b6826e832b00b404483790712078c0128397066231a42988195127233dc3408411065a176c6314195811230ac0ca8c66872f022427c8c60872702140448001069e11cc14bc48f00a1078e1c9802d03c60204044853117760224000829718c90e4e1c4802d03c602040448001072233ac6748bf50a5e0a5a1c8c0850102000427882c1051235f40bd805b020201441a7858f0c910bfe03981ef09660182137c47309660bfa024c3530092360a0cac2350b59023601581e6804b0214040800105820a246be817b00b60404028836d069e0094679402d805a13fc27c81951b060d4c1ac839304de10f46258c4d15b2342c0bf8d3f076a05ec046839084df06541a9836709f206a413785910ae90e4e175835306b2360c0408bbd0632376c277853100922f120cac4ff06f20e240ca8c4d09fe13e404284f1189630042be8d0b04d214bc69f8191127210442b0866907220ed4560843d18a6309c32581e502950e4627883ff080a31442ff8235184d065604084f907120de40ca8391177a0cc41348261032205340a38bb2872302045df419589f20e241e6829b072210f41aa83590e2210142978a5d18ea14c40ca8c7687230f341658d11066234fc6858c6a86df0dac28242958002080414a435784020e5a016c1e309e200b41ab8d6707120de4040836f177a0e445df436f89e200b41ab8d6707120de41b78c6d18e60e464dc826886df000410083cf0a0a0dac1aa843d07661cd43608d2d05290d5e4c98504805b00b41ab404988c201221abc4fb01020004613807302c600bc0a4822d05b100b6016835680930214024435781020a7c1e583cd178100b61c48081005a2efc040852f05360f2c5e0402d87120f3414d83cd0a5e31cc100802c83c7078c1ab4049851235f40d2817b022201240304357811230620cac2c1051235f40ca8d2e83df01cc67f82ef00c1078e0f784ff09f2078c60a42ef85a604420f1c08103c60f345d841e398360cc40f1895a85d70f3414f42c38a5e0b6a0f7c08103de133c60a8c1f17620dac1aa81e3087a26fa0f7c4fb182a020427d8bd7183e2ec416d81e38a5e14c460e8c23035235f2010c089167e078c01084ff16750086010808501022ccc59e8b4516320f3c22485331a85078e0448b3f004202040f1848082870cc46968d010cfa04b418c85490a25008601084ff166e2cec0448b3f0102050c0f1c3cd1631050e14d852f0a622d0c20c8b488043020401080850002050c59d836b00a6015c16180468287022404081430042000459d899306d602ec1aa84af071e078c1168a1083c7022404080211676264c00080bb06d60d54257838f1b1205840a140bf804202fc5af414383c6020401080850002050c17682ea82870b0c0a141e3811202040108b5b000213c40bf8b3b13260dac05d8355095e0e3c0f781f703c605f42b787e10642377a0f7c2c3010202140108b3b06d60d544c98143020201141d084af087a020404481ef05120bba0f7c43d05ee0bd4040808909e207bc12a825300fa0ce4180845705df2dcc17783218a622de2177cb77137e2c7a0a1c021010a0204000814305d70afc023805706d62cea0a1c101044a0b9402281250396050a172c0211675054630a8150828713c41758223028607ba080c101009a0b92175c27f0445011e080804705cb123c1aa42d9818e10e401942c3831a358215fc04f00a6126408042b5881e357c25a8d82815f03e4057429d8a621c520c1c39b06dd050e166817c804300840a1818284430974274414382860a4c2798df1061214140a1829309e20ad41e483c3078a12b41108415085e0b62110c221046a))))) (q (q (q (ReplayFast.packedGroup 6 0x3862e881c5031606c413387610552087a06bc2e500020b840c58aaf024205e44ed80e104f2035c6c185d100b607140d8876104450b8617080b118310bfe0ff882506310b9617080b1183202c4000818b024201e461542e1824e0096046802485b3037c1e9411588da360a046c50100fa045404382d902a20232097c1fb025d045616c8151016230aa046c3931b060e1c1b6850109e2001428d811507b60efc217808c85b3140401840c583f60312161c079034614a417489b4856b01141e942b388da360c095c4f108da04aa14fc00106da0d542478056853b1a4c132843d072a16d2067c6b5019e02620f2c3891a9a06a46c1863f0af1039e000818b024202140f28273057e039c26042979802021461b426f8a62314a130c191127509061e78d46817f1bec3738d1c816302fc05880ff8a062cec2818a4f01fd02c6120836b0161090605f8a4f006203fe07f8c26815700c4055807c84632ec40408c1283af2f545f58bef032b07f4062409b8136360a061cc4f09f631b205fc0c3079a02fc1758379032a0cc40eb4195832a030c17580bf09fa0f345a08389058631aa0cac0c305d602fc1188331032908c606182eb079a02fc28084fd174e0e242518cec84372f040408c408187030c6c180bf0436028c00286dd0a020bfc5a2421b81860d4c1ac8d83017e140427e821b01460cc42808001165a08c45fb826115b205340bf813b07ea01cc02742318a022f9410ec1590e4d086e0518c6c81870de405f80c3066206541e581d7861e0b2c38b8ddb1a0210f467b84ef139a075c0f3cd0d02462d0a0ebc50107122d1c261840a832b0de42808b45071231cc1348261032205340a38c308187065405f80050dba0de428084fd018631b45a083cb07120e1c635852f052233d430e8d4318e21a8c202843d056631bc33486790ace04444dc4195817e065419881d707960c3c6808b190712343408041d786f21404596838917ee09a41308191029a051c5f24195817e13f45de418382ce084409d40d58a6203520b0c0d91769030e00280c2825724ec146856f0c9503565d7846d1789030e5de8a01180d02fe03e80310042035401280c31b0601cc67f8061017e0b4c2598110818713e4055835901860c34680812b0e29054651180fe825714bc091ca5d01fe30ba080ca3d01fe2f8a061c073070e0dac1ac8001065e0cc40f38add006604540a680c311ca04ac5de40ff834228d42d640df8d3e1b0c68d40d9879607f411840d580fa00c401280ab09f20d6406a830d1bb613bc2978c1c81ab0cc460d40ab80e60e246c180bf0725028e1e5829e813735340d480df00cd01f601880b1004a0d4c1c18355095e0004039807d00a202ac050809b01fe028c4eb808303ce11cc21b85d70c7204dc61540c58a5e342c38a8d171a5a346a058c025006213e41d5835307120e0c1bc8355095e2b4c00084f100e60c5c03e8051015605fc050809b01fe028c4eb81e7005e11cc197802b086e05342eb86390c6e04dc2fb80b1025a1b8c67b8681139a334c3cb8cd48163306c1308c1c813f0f342708d11087a0d541ac807b86221c7c022c69f09b100c601284ff167600940188359008a0c646808a0f1a1a2d0c59b807982c2068c0af8146808b13e45a04031808a020c59f835306aa12bc0228031071e13cc500808306f210f401284ff09f201e426d847316762d04198807b07fe10140a88b4680f70ed4390832c80f3008401284f906aa10f41a98045167200c42798a01010612bc27f82b5068201e456e8457060100c6000807b0062026c028407989e22ccc5a4826d0a620bf468c8d33168e089c26384070bfd011e13689c0808b01140108b3506a60d5405581250742011c26d8001018a0d4c59c835501560e84257838f00f2277423d81fb0e2604c41138d2d0e2a2844190407996722c9c0fd8ddf05c211b40454047895e00044eb830100ae114422b817f16fe2c9c17086be808b0d4c1aa84af01560e841c7843d004a13fc27c802100020eac022807909b6027c0238b7b164602c4062c17f00ae036402a817a816307ec3898ddf0262089c29886e7171e35141da83ff080a054c5c6409f89b6000421a80c50876022c23680d900ae086c4f585d6808f136c1d5835306aa12bc05583a1071e000404f817f00ae036402382c108e5027e21e8001013e053401a832f05960f340488b1e813f04b437186e71a5a1a046ed8d450e2a34445948331063214f428940798042009427c84ff06aa0d4c055809f00f102ae000807d00a601441578100813f048c1d5835306aa12bc01083a1060211640454079887a011425780010062275c1a0805715ba00d40bf8301029a115c03c8b7b16462e3c0fd829680f304b43738d2d1a8a344414e8b30808b2c745af8b6500530f342904025800200940148073008a01cc2798a0106de0e4c0c18d830246030c137404586aa0d4c02883830136275c0c182410a0900a6014836b05c900a6012808309e62804010835506a612bc1728391015600a4018807906022dfc5a88b9f16c6115c5d182e104da34aa014c09b013e011401487a480f300941a982e5015600c403c40ab87d60b62018c00100f60e740184079804a0d4c1aa84af0106103c01084f3140210f4172839109f613c418089d707de115c0558221043a09442fd8b3916662d245a3826d0a62) (q (ReplayFast.packedGroup 6 0x2c4079813501b20652024c363009234e2120c6b10dcd079e3b1812e829f009459e81511851030e1e583f68163016c027408d87a20e8a02dc53306b624da027c0b109f2030a012c02500b6053a014c2651a99009601280290112060a012c2410a0213f40148087004a030c09a80b106620f440ff830f011a1c7c68086bb1a72079c0278bfc8483016c07640d589fa318204ccc3b01022eea021c78f0085016e0148089030600a404c80d503fa04d40c0812b1bbe1b946968d1703ce349c132805b1a9a2cda06ac029013202c427c84ff0302030c09a81fb02621b9c6ed80d4826b020c09a847a843f2edc27f8bc08437302c27f8c00842b30140428c3a83cb319427f8c4883af2eec03f8c04805300a4073c0e7167d06e625e8110832b2c9c0a88bde8083010428184ff183d010660a8501189d00a60208029029f031428180ec81c32bcc2818af8817b2bfc27f8af8805300a40408041004a031427f808d017a05840588201079e028c35a8d38805300a40c140bd80520722051c7890dce0902020c029008202040c14095879a0f2c10d406f962e0e245714041808213f427c8161079a02c405182db0a5e0d5c0704041805202640b083cd01860cc418787170e321c7c38d8cf70d021a3435d8d3f032a10040e480ef1a7202546888247087a02f41aa86cf06b212143528043008206e403783990a2604a40a741c9830602140e2cb3302a22ff20cac3af0659060e61281511671058658c813582a22eca095c1811b81048e1b1875a81c330741c48b348053038401484fd01d90406157817a81ff14c432a82b681e300bc078803481c3038407f802901d903ce5e98151163903860148099018603b428083310612009405883cb059610f41aa8d3706ee126c07040ed82022cd2070c331061200941b183190e36376c69f84ef076610f41aa8d3706ee136c24b8341133e150429d8917133a035e0e685908143068c3af404f834605e409a8146808f0e2407940298052009402784ff011a02c40fe80df07a6016c59b80470a5e028202dc151030214bc387805b1685013e0278ddb01ae03840a88c3101b2309a070cb4501b22cea06bc4f90132030c06ac0d502a201f461340d580fa2cea062cc2702a22cea061cc2d02a22d02027c6e7009e13ba058cc3102a22d12027c099009e02ae298852f166e028661a81e50245013e0a881810a5e04b40278b4281330094046cae102a22bd203ec363063101ee1e58a4680b7089c508405797c20544594405583461d02027c14d012100a6014807f009e13fc0128c0b15e207f40c08ddf0a6214bc6078c0903ca2cca027c04f09f2300406c8c0a809f00946038c0115e20cc41b1818112b22b640a68c0901222ff2014c02909fe01540fd8343008a02fc270878b07a61ad40278057079e0ecc1d88097013216d42d98401080611f4314824f00b5015e27f85310a5e325c64981e516a9013e1a1804f00ae0f3c1d983b1012e02642da85b30802100c23e86290c12016e22786510e91015e27f85310a5e31ec1598c72809f14bc0274055804a01545e78aed03fa06046ef85310a5e2f445e681e5163501565e08aeb03fa06046ef80d50a6214bc6c18bc502562efa027c4fb09fe0c2463580c305660f3c2da864f18e100a601484f9009e027c012804509c20f4c57c8c4f03020f3c6b285310a5e1c3c1d88c5118a60d24626404f805213e45db81d302c22f02014c127004a013c1aa843d00aa016c03d802916060114270805703020f4c1da87130a620ffc20282271922054c647407b80f6322c1b18b0480b710f4236804509c20f4c688826e80ab013c1aa8bbd004a03545db8aeb09de0d8c02a404f86b2013c02d807b024e011438f83d30632015c2988c9103ca2d3a03dcc8b079a01ea02dc05b004a011438f83d306322be40c08ad90a6231341598c5280b7011438f87431895013e1ac81270a0a00945de804f15da2f240c0833115b225645e6814d01222f1a027c35900aa0094027828d08da197469b837680ab376c18c8bb6809f13bc2988b3102a22fa2018c1a30a5205e40a381c9031d009601284ff0a0613ec1b7807c804b023401280870112020c027803103162abc02d817913b60a7c02a80e101422dba018c025009e022461b8025010602340278089006202ac0a88cbd03ae32ec0628c9a80af32040628c8c809f0094046804f00ae022402d8b3880af020c0c5829f010e2abc02a817913b6022402d805701c1016e0c58083053e021c557805500e6174202bc18b0002020c14f8087155e015402b835902f2099427e80a103522ddc5ba82ff163d013e012808d016202ac03e836706da0d64149808301123104018815117b20f44188871f1bb61aec34f804f0a4e3282027c3d1000208046e0809902fe03b40bc804f1262016c6c184670776103448740b180fa0d6405880d707a20c4438f8045006204060a88c1081af02c4055808300620544080819517a502c6018815118610286044808709e201e40d182c305d20bdc0a582dd0475009617280b1004a062c0bc89db01ae0284073c1511855028605080e7036102860c58001038a070c2e880a10275039e000818b024208a40c186eb042a088a06bc2e5004a035c0c5829f02f22abc4ed80550ba2087c03980e6843f00940c580d7053e2abc02a85d102f20b9404689db00e6) (ReplayFast.packedGroup 6 0x112c1cb82e8840314c4159828f0042080217ec4050b6d0ace22586e905660a3a100c44b04da0bf46a18d331a320f2410082270b2616b45a342b384da346411385ad16890a3e159826d0896008414785390a6a30a461782e5804a2cda147c2fd051e30ca159c44b186214c4374428f8b260a3c6a142918b26184c2e6428f879234cc100cd17098e0764100863082c3284429481a302c205f20f4c1a1147e04dc2d68161858a0a3a024c7150c3a34044cb4045800a00846b582e5004207a4022804903a60bdc62e82dd06ae31d41bf8160809301140e982f7008a008417281e918fa0e6463a40458092008417281e9010a02040e98291073601145e88317068a0aca1cdc1d305320d5c170840506fe1cf21a2c37f05e50a461e6804900420b940f4840506ae18720f4c005142207a427b404983a60d14027834503a6008402480950b321dfa024c1d3052201221a2c2eb079a0eac2098085080a1c441ac8355095e11cc24d848d13a61c4429f80bc85cb0b9404283cd17fa0a4461a40e181c224ea188c3cd0e7e1c7c1e98d11068a0c4214ac29517050e6629a80bc852b2d7414a8ae2872f3504688439585ae13921c9c5350d350e460028db0859714d4165437d800224721bdc1fb0a2d0c5e18b85350a722fc218bcbf30a6e0c5a1b7cb590a6a2d4a1b3c1fd06950d8605881d7088e0f2c0fe83b301be1cfa1afc0b103ae14e422386e886af0d5c29c853518b10d5e62f853718ed086e10d854c869b02145fe4099879a02621a5c51707a50d261e5829a865b316c2ca8c5e8643303c03f8bc4862f325403f8bf885ff2ccc03f8b1885ef310c0408bc285d33094172c08117650b865df8081187d0b7e547801316190b76606808518850b6e606807f17850b2e699850d004d0b266c28d8f19450b0e32685d4857706243a840438042000402141cf844e073a15bca2702b50aa62c982a8809331140408bc4808701243828042856702040428bcc8553184c2e9429f977e01fc604429d981e02146224299987202045dc429789ee363c2ca8cda819b174c06685ce852709e40c6817482b70dd43af81590eb2052409f81c1059a0aea048c15b012109be0ff8a9084cf232c0ad8ab284832b0c00f41218026062c090421b8c9a217210bc5d50b9a0974339421583fe0122100c64d03ee17520f3c7530eb21d7c0e08216809f013c0408085175d079660180851871075e605807f178107465d8807f17f5073e13281da83931a7c361806a80f314cc03c418383f6079a0b0c449069a1ce4688412b88da0d52032c19700c9039e0fe80de81c32a5c236841680cb067c032404386c603bc0218310818b172432240bd879a0a6a04dcddb1a8a026618882990765023609486010a9e010632685d6806314bc1b18181125d00961c4809a804300c4010850301ce009461b80891891009601280310042140c0738c47052e112404681270a6626fc020408d986e02045db404f82c22ed2010c025009e02340448081010a30645d88c1717f61124299809906960d6c1b0802101c10266395872f1a0234fc3a28041079e0eca046c04f0062304a019c5770aba07440e78032809f00c401280c50612013c0a7808d0112315404c81e500422bf4095824119f9013e06284ff0612013c0c181c903ae14cc2248021137e02f41b08cfd0e660d2a0ebc1c9018a13fc0278183004a316c10083cf01461ad469c802115f5072606284ff009e060c0408025049e2ee20c1c085010200946058baf180608041e785331bbe0b240bf8447035a303a027c0250062013c1278c3882c301fc5ff40c581ce03120a7c215010e02245ff40e7829e013c04680890102039c1ad853308920d2c0b0872b1a021d12046c0310305013e01881c8808b0114040808517950116644807f17d900c601880450436140c0128c170a66013c020808d09f6347c132817d0322306c59a81a903ae3072123cc19010e2fea10fc28502f901160188025008a140c10f824f182d087e0228031009e009412385030062013c020853317f601fc5d889bf04ce111c6114045843e0114127c533018501162998031009e13c402284ef1a6635143498041079e07fc4df82671aca18742d9893d088e0b7c672421f804a00c410f824e84cf07fc1e784f11a6626fc14e8d1e849f00940278c46848f311c10fc503182d079e1e9893d0d3e079a10dc04f018907be6158083176500c601881fd01be07bc0a741d786fe09a20cacbb300fe2ff2022cc0100fe2eda018c195008a0f4c2998030832b013c012821b032a13fc62d81d70a6611242778d0f1a12350c6a2837b06fa0d7c363840107ae367c5308a650cc90656027821b032a00946238c01089214cc2778d0f1a12350c6a2837b06fa0d7c363840107ae367c5288a4d0cc9086e10f808303c9075e10d819580fe087a03cc52f198900c6012812700f213fc55d8cc7008a00c41e9852f19cd01e6093804f004a2ab465a804500620f4c2978cdc806301e401841359a0201ea079cc61010e301a02bc0570106075a06cc327061903565de807f180d030e22484ef1a1e351419586c681632ee403f8c02811b2ec40418c1880af2ebc064808703ad013e02b814f0a660d6c49b808d009d015e0a7853306b602c427e8057010624dc02780c301a9015e49b80568163053c05880d90106030c07340d9829e))) (q (q (ReplayFast.packedGroup 6 0xb6e08f82da8437047c10d4201823e0802087c11f021d02ce08f80b2812b047c04a422b823e08aa009c11f0025019608f806486fb047c212437b823e35521b0c11f15410d7e08f8d2e869b047c5404349823e28aa1a2c11f14d10cb608f86f8803f047c00f402b823e00aa194c11f07190c0608f869084ab047c1804223823e088a0dfc3b9098a09540df4321860613fc36b431788923492188c37f0d310c2e2d283e7041e175217fc00b00890bee0418dc885ef1adc0694125860a358a08fca0f024a047c50f8a4485eb14cc36642eb8b460a240fa42e1851203da16ec5370d9502e629780b885b70fac1f78300809f13f402742cb8b3e07c2164c157029109de0ab8205053d08fe21e8022846f106c287845309260a6a0e1c4df0ce610cc1e1414b8292070c0a5420389ca080c25b81b2814f10d40534221885a0882104c27713fd024e69781a1046e08fc04980810412369a0b2c18502ca04f215dc1dd01120a6c05480e885670aac05b415d855629e2081c3df048502ce12881ad02ba35f2056c0ad0166125408140c78b3207ca053c0a7018d069e5a88b91089a2e8a05ec1a70179067e13f819f02f90a7e00d8ab0853b32d41b18b0c8537169404483c48437126c10d429981ee35d407a41018202038a14bc295196e32f41e78bda852b0a5447a8bde852b0f441e68cce8523178423941b980be06e403142678b4a1292131c28702e9090e2cb83c48463165c1f183c2843710a40874107820e36a2100cd371b7e360a083c323020e0f120f3c25d0a55079607184b301d1075e1b5831e81c3038408a41d5860a1cda0e4c3051b0906d617a8242808713e4021419b89f20a420b8c0170575056e1838736826f167426641358a661eea090c0f901c503561cf8572817b066c11140b186ee0d4204dc30500821ca204bc3a711d5025627e826681230c143ae404f82d6011e006813e808b0c1400340438b262b42020c0430122013c02381e50082011416e840511fd024604a84cb012a0f340488097008e315c0508c5c812b010c04b80910082008406a82db01420f2c1c881d6812302540238097079a026c2658c5d080a0ec439f8c2906f6024460b409b812a0f3404b81d3008e008404d831101620dec1be80971842028c60e40b1812e30bc61980a3880a01ba04dc1d318ba10141d887350e7e34b43618d1d18520df460b4095812e011c0218041000a02c416d84050eba075c299896880df14dc1bf84ef0c3a1c8c3c2830b12c1011e0218047009e0f340208021000a011416e84050dbe0d640958d8517fd01561a68c248087010c0e4815b0082008402a83cd09ae001409a8005080a18742978c591b0a2df4553817080ab0804021c041004200146c2809505d60f3402a80430042056c00080bd0a5e0484037409580aa001401080411b1e056c00082f7080a04840da8363012a1b7a02ac005004201046c28055004201040ad81d50d760f3404d86e70392001427b8db101461014388835906c60d5414a8641026d028e16480a3052d01560ad8005004201041188055012b36c404a4055800a008402081c91b1e056c17b840501360a6c36f86e70a5e150c02a82e08393079c0e483cd09ae30a2100c15b08420a620f3c005004201040e483cd053614bc6c281c905d6056c49a41d58e7e1c7c04c41c982b60ba20dacaeb01022bda0adc15b008e072421085d903a60104010800518520df462b80a1079606d20e7ca2302e107260ad8047084210146148c170082188c010800509ee0cb41e581c9143906d66d88c5a82b7008402080470842001409acd8f18b9028619884051569011e0208021000a36c40ea840503ce073c02380a102b60f2c1d881350e69056e0108c3100022d140d08159025e0514128813e814310146168c6d12d214bc0508c6a808f079c0ea8405039e17640208021036a056c0ea840512d214bc1e58c2f0dbe011c59b41b5836a30c20e7cc1f18220f2c4b483b10a5e1cfc60e86c3034628440e7817c83ab0104010800504020f2c0ea4201812e30cc04d84ef168e14bc511817118e9079e0208021000a36c40f4804118622d1451181a1026e1ffc0bc828502be28aa0dac1b5168907566d880051b1e31e20adc0051b0a0df2097c375144e05643ac818504c502e62be821b0a21025e0208045804200146c74041808200840228c23186a29ac000815a808b0114020829d06420f3404b81fb06520c3c06f871e812f01140208321053a0f341d887350d8234b4680830f065e025a020c045025e01041e680b905e207920e8c3cd009104be05c812f00820f34010853105f6305c52a801302462bea097c04103f60f3406f873f0e3e26ba05cc0410a6202f204bc00103f604bc04b814d017200d2020c045004200040ea804103a214c41008195144e079a131c2390445080602281d706920d7a020c0450042001410080410a620a7c36b82db080a13bc6a283b5087a111c0588d8307120bfa0eac045009d010629a8cf507a635c406f81f705660b6c20282cb0cd6098c30e81d50c5e18041e480408567001436b420186c2075c0f4c3cb0a150116022820082c32eac29b8b98808b05845a480c9008a07a2147c52f19ad080661a8161851e0acc29a8201019201140b081e917010ace100844b004200146a08d1107662b0404a84050dae0bda147c5310402) (ReplayFast.packedGroup 6 0x6e651d81b88837008422143e7888e14e42778d0f1a8a0cac4a8431988360c620e1c20f07ce070a170c4f91bb1029e1048445014e0b821c6c37f071911be1bd85cc85d705bc01740b381660baa232cd1506451076007806d80da1de417842f386fe0bca192c5390649105e29c840509910d761ae8d09121a1d6a059c0b307e700146c241f38e620872059c5a3051202cc0f9423585d600846c2411f823e35aa029c59f046a014a1f2c21114cd0e860a38931011d0cd619c8334840316841bb837307c60f641008800873b0dfc4b140d781ae15ca18ec4bb08dd032e15380ca821f09b40ec405187ba0c741f2810f083a01441d08352821f0f641ee810f03650c7623483f30366105c69042bb863a0c8c1ce82ba88a70e0c229438b80be12f41c5442b886210ac08c44338002008418f432986a60ca41aa4423801e24120eec5a50112077220ec3d905c504160828423055a1b821e0c57d17350ede25f83b681a30f1c1e0859701a11046007870a8753068c0a241e186d6021c20781e0869b005402242218b4a08840ee434984aa126c1d44221844209cc13f834906990cd619a8254881700040108da8874f0f0c1ee8433074e0c7a1f5cca502f90f0e1b4841085cf0f3c0ff89c285c7117420542c58d661cfa0bbc2cd058a0b9c171817682ab05540ab8222818f083c06340f78b2a197c2e740c58b4603dc06287e08577008427883c307160aec1f583c4878700842788a4a8577126c2188254833306640d2801f058e05ea0bbc18f02ed06e62b98575097611c203ac22306be01d40dc40ff887a03fa038c66b00e1052e0a5857284af002c12b4237804213cc39441c3804213c41e284f903e610740e14209811208dc156820884cf1014305415d8536021c07b80f501d20aec0ae425789e61eba024c3cb009107c60048044838702242d283c304ce175c12b85f10385014e02981f088af0ac4652438184b6007a110c25304b2099a0e6c9930706115a0a5c179147e073406b8381031d047e11a814b004213c408f8ac303e1054e33b81531b1e08842fc44578042354c0eb8993093610c4229c38704a90eee0108d5306d60eec1aa445184be2a92038c52f00e1113e605808718c909ae325826b0c89102e2288254861b13cc6e441f586b61bd418683c9065e0272029c05303e904461678110859707cc20582ca8443170c1104035801e00d21dbc305076d10962ce85fa80db14e40364093859a024a1a3c3cf08490a062d18280854b021c152421d8a660d1a0cec21d03390bce29c82f2880713cc20141ed810a07b2203c00f080d0fbe2d083ee873302141cc439b800a0e6a0ebc01503ad11060068164856f003415b42a989f20aa220ec2a708390fce04383f2872b12fc1ca443f8606352221dc00d008910e60d4806684fb197c13e419b88ca09520c9c47f032502760cd86fd013904de2978a5e821304dc11a8108886f0b84059844487bf0a1c09c83df02f5081e103820b044510d623589250de60a2c47e443388ce0d42212c73b1b81108610c87290042004a15fc07303160afa10cc30718560c0c6138305185208641788c3508422ff40248305185214dc617893b03522cda210c30718560c0c6138305084230a210cc30718560c0c6138305185208642108bfc84330c1461485330606309c1828c2909de1c541e98ddb1a5a1b0c10c8af501b30d7406c896084330c1c6158303184e0f345d98425079226840fb820f0432309468d8c1085db0cc43cb418d85da06341fa442f839a023a177c17b0c8e125c38e406180c20bbc031439189fe0e4213ec27d0c89079600281e4885b0b3c111442591de30aa20ec6391551106e38c872d123d105e015831e88230d9412a440f810e006402240b188ba135426880b085430f8c121410981ee014e15081090296103a028c0511ade014a207cac304450e962cb863907491036101864280bb12f402e8270871b14e41c644038042001a120c4f1029204fc0a3824102790afe52c82be859308b416443d58b46100a0c9c65b03260f52205c2c5028204fc1298348880f140c15b41bf86060cec0078787037e001a201c28903bb07cc0ee81f4875316741e283c308a2102412a42a588d20dac1b2836907ca0f6412a81e1053f12f438141e181d603941528a7a83bb09440be817b1532007a053c1dd03c2206a01ac29f006a029c3104341806a00bc1d483408803039451880e887eb05ec0bc828304f20fd21ffc28d1a990ff62368a8a87e713c423483f3078d0fd60cb822287e713c4234821b07890fbe23383c4818b13c40ee80c487d70f0c228802a87c306cc10d829a87bf02140f98d29003d0b462d18dc501660fea15ec49f057a1774338877b0c1d0a06140864b05a207d205ac1fd05b1000e18380050606000c1f980b487b70a8c1ebc28504450ef62cb83e70bf90cde19b85ba876f1b5c23843b18d5a1bda163c2a1058e088a120c2cd04810ebe08a893b08da0a340254277868a0624114819f04ee088a1d3c39d04a90e961db85d4874730cc2028c2a873f0b6c6d44107810600641f281068737008427b4399850e07d2080c27902010e5e0c3819702e901c62be807112710e462cb83e3020d02b6176825901590e362238d0e820f041c1e1411f83ea07c408482a10445041e08f81068127047c0494241823e090205ec11f0179)) (q (ReplayFast.packedGroup 6 0x39e020811b07a61a7c0c180b902be0fd40bf812d029a052411c823a81732cc45928b2b05e62cba04bc0f9012e0d045ce409781f2027c58c404d967e097c0208091009a24ec0c98d33056a02e469f859501ce025c0328101023a075a073c93b13620a340578b18817326c40bf80b88123024459c40c38a72030a048c22b04be024407381c5023604a45ce8b91034e1b22094c0c31679046e15381610a6a2e52073cb3f00820c14073409184be02440e281291722046c5ce41938a660e02094c24f1679039e04f8dc91631024612f862303d22e7429785df0e2a1b0c073867d0ed62e7c0488b9b07820cc419982ed059614440fc81fb0252107c0c9854e83d30c1402081e9013e07c46e48adf165a2cac01880911651097e0358b3a81f30c144d6404d809a0b52035c06b167103d61ee8467063e103412f406b845601aa05cc7151a5a03d4098406b80d609f40df800f069a13fc1f18da9065e1eb41ac859701f2039438a8b95172619f43b580b8869b09f407c83d30106146406f40f9870203e42534341964e0b5c5d1427d845609f4035c3410a6634cc68b87151a5a13fc0358b4486830d041bf8b42868314cc0078cf50e5a260c1ac8323069a0fc41a0434d8a660d9c5a2434183062c62177c24f038909f613e822b167a06fc00782ef08060e941238359168614bc15a834084fb08ac59e800f0806091c1ac81bf075e2d045a1832904f90d065a0832915bd01362ca839b00990b5616a812b06da045423682c112760a34677850f00950b8628c82d884fb10fc0de8ae084870c1c17d418d831a01920e1c5970386090a138c1bd0699085e228823a83cb008402241d78b2a09f200ac015072106f601081d6835f0e4400a85a10ed213fc150823107c60c8410b865f0c720fac0bd40fb9b92019408080fb03ca09c2090c30719f1008e0908022806f0c1c170401d806e0072088c02107e503761bf82f480df087403783ad07ed00de0d78a5b006e0e2403380dd145a044200ec01d0089057e00584511586057c3b381bd08620d0219ecd05062100b6039800900590c6e0398009005d0bf627f82fc803b0e240d7801c85fb0fa418d406382c62b1c19e83a0803b018c00e8146816f169404480b701610be61be81cd00550166224805881a7034c3d4839285df0dac1aa845908c610ca15dc02108390a962658c9a853f0c1c6f9416f889a1b2207cc37d077600aa072c4ff05f1034604384690e06266c69b838f09a20a7c25a816f01ca0ddc07c80d083e70dfc0f98526836f06dc177429b8042000402c427589fe164c30a846e809b013416a426f889609b417e40b188d20f141e38429082a12d4058421b8556038a0e1c21b078d00f60bf803c82bb0fa41f6837b08a6110a083c4ff0b2e041a013c405004d03ae1e7826e816f022423481c300a20a6c0d9815d01d60a9413a80b706a212d420040ff84ca03fa01ec3590079070e234829b036610a41ee82a5074d031e06381c280a30dac00a80510576264a1d3c45306a10e9603f843e872b106c009438b86be05f204bc28d127626c465281010cbe025a1c0c52f17290d763a681d886870ad45ed40778a660d72030c07700c10afe00682be8597344c6ef428f8a620a3a041c083087d0af615e81fb05950cfe01082b68653060456c431f80562902180c1dd06020f82186c46907c10c06132843d0d0503160ad828901890be62cb877e85d7060c59142d78a6a060a166c237056d0b2e0ff8c9e857b2f4c0fe8be4815302242d2845f01510abe6948224854f0d0c29c816084bf0f641d340eb89a203aa001c07f0005070e0e182a6848f0ca418f4051802a01420a9c59b02a50916010830c8443167c16541e1848a0af2056c25f01590696239824683370b5c1db4105892e04120b7c46903c104be11b812e818f022406341038112088205ac0b5186103f629c853719ad03de1cc83df059a04e2054c28707f60e64054874b01c503ae044845501d60a6a060c087018103ae24a84008183115408140598a66016205dc6170ba5023e05d838a80b30be46a1400392760a346a689b11b92016400184f506be023c08082b1012f0e543224003936224ec1468dc909ea01641af819905620abc324845b00050166005816f0182025c017833f067a016407180eb01fa066a04bc00b02de121a047c4f9034a184c047816f060203dc1af408f958e025c04742dd801603e44d542d38a6e0e7210fc587031d05b60b6842e80230b040088073043e03041754121887a1b22057c0110da20484145843d05a60ecc1c083c9015d0a2e4d0886f0da1083e55e80ea841311ac21a828b041219ea100c37f05b903d60fe8b44818f008c1de81c3018e083c1d240c5818a03d20fac53303e900ae2d08467000200844ee8d8304020da41df802b1b51013609583fd009a26c2239c04118290ebe045812485ab11b4146893b1362115c1d782d50c8d020604083d488e3020c1be420186ca124423382008503168c233808905420a02206c4b710010a0610482810819075e00a836b0652075a0e4c1c908cb00841ea4433824a0cd421944459a1a1ab467d41238a5e048a10fc07506be087a221c4611b0507560ea802106f90c2e0d4817885f30f2423242cf865e2732153c0890616008c06382a71551047e181811e84a71ffc2d681a104a608ec16782f902ed) (ReplayFast.packedGroup 6 0xf241fb8c2681470dfc17a8b0f162208041348261038901be169853709de1cc41bf806f161d013629b84ef1a8a1cc41bf8cb705ea080458581c513620a3449d82b5009a2f6a04ecc2f013a30d41c680fd185613bc39883110846071204ec0fd001e309c61a832509de1cc418881c50e2a1dac169835b07ee07cc6e783c9087a0cbc0518b0f01b2016c04e8cca81b3333c14a87951a55028e2ce8920801f049c0298c25001e049c0298c29024e014c0518537185d028e09380531866003c09380530146044c6178c2909de1c8c05a810703760e8c19787848147049c029800f01b230bc0518c2906860b4c072c0e505b207ec5ef81ef0241039615a8aee81b3049c029800f01ca04046628ccd1976036414f8b1281b313bc6ed80d88203049c0298c2709de1cc416c81fd18520dfc6158c31047e0872072c12700a630bc0938053001e028e61480a3184d003e0938053184a040c0938053020230cc072800f02120b62007c4ef0e46003c02240e5822a0b640fe8c2b01ca30c208ac01909de1c8c022c55b130a10f41e48d83008a0de4167840a8203049c02981030202044e16c81fb17650436091803106c606041e48be10f4613e41614101824e014c080812700a60c1417d8c2a820304046134109824e07ec15e80e517bd04162978ccc8207049c02980f882030c1407fc0411b9103ee2978be281f314bc61740f58a5e321a075c52f162503a62978cba81cf10241a44091843e15d2032c34503120614196836906ca006c048810501c6019411180e9078502ee28080e68123164c1968365003614040ae8091042602ea074c453021a0d7c033408f80e6023c67f40e7801a039a048c1650121039e22080e301230244053c189014d0246048814081c7059c43b40d3888200340bc817b14da0b1c0a0404f82d6013c19d81e700690346095811508da0a3449d856f036d02a604380a8816711942d184f7000a02ca062c287073234a421640c1850e021407440b989fa08140b4813e816f0c8c6d48339078500ae2d0802b01ea0fba058c53112f203aa057c00106f901ae12b806a815b005c10880ad027d01ae0b883e506be05f4035817881530c1c39440a787b60e2a052c17108820f941114097870e0a42048c19902f100d60b5833b006901f600c836906ca0cd41cf406b830a0a0c1114011861223c2001c00300210196269827480c707340de405d836a002a029c253001501460a8800a809b01fc057403b8b3e1da2011c01906ca0da416d833704a9005618385970d41002e076800b00460424005803b00c6002c011803b002a0824026811b0b4a2d0c5a38b49073201ac335822712a501362d2808903e202c201dc03b0046002c029800b004600ec02681c502362d0c59e833d169101365a18b4706022d2201dc00b0832002c0268022802b008c005809100a22cf40c9800b0046169402e8b49168e2d0c1bf8cf500761cb40c8869905ea07145708015050e0fec14f8293055d0146011800b0502014403e806507c207740418b49168e2b84599843d04ca034c58c4091886e014a03ec051081e02da00ac08901820054150823108be1054271842b06e60bf2035c00b0366117c08c84890b4a0224143839907f602a403582330e96081c0718397056501ae2d28089050e0e641fd8d290e96086c112406580160f840ee80e518ee03fc639405d811206bc0534053820601741d4404d8112365410180c480472cfc0058065004601340298417169101360268b3c80bb068c294819f045a06e4111404d809a2cfa029c04100a62d1a026c22b00ca008c020800b00a62d0c035807d009a017203ec041060a2d5c1b78985079a372458d406b968e2d2429a826680bb01040cf81391a6a01740cb817f087a118c1da81130e6a04046968223026208b40fb81ec80bb04e4099805d1b050196005802300820f52031c1a30271008e59d8b3f0456008a026c405168d008e00783030016374c08f804d038a008c08d824f172e099c5cc404d837e003c1388403048e0d645a18b4106522b82011c3030e0e168c1448d85046a206c010823315560ab44ff400b966a2ce4035800b004601341898063030601940e2897b0456090c5928adf073a2caa032c313060e060c032847b19f101961898cf50e5a34cc68b87151a020d9c0c1847b00ca09b40ed8227077228440a480a5029a050a032cbad1732165c09a4063971e2e1c29c824305d50136011822b094e0134005830700ca16741cd8cf904860b84277818300c6376c56f807d16510136115806b009a2e22032c22b0046002c12180d1094e0f4c0c186c316362cc45978b2b021e09b4341851908f610f40e1404d804601ac5c7800b04860b5c5914023967208ac032804d00d6002c01185a102b60e6c005830719f2024427c8097014b2e945c9839d15d1025e38a8cf5126e3404396813506c62b92048c34b048a1462032c193009b07540054023971207545c3853703060d9c59180231715002e59c822b0122097c035804d012e046c0058ba317222e741bf896315ce01940528191007606345d0406580b62e6a005c0410236002c0c180b9014a019413c80fb163102e61e9869f0172057c1fa817f025a05340a3817301f502e6594805b1649002e08d80e702c60ee40c180b90016089c11c8d330696346469f81f704ca05ec14582170499)))) (q (q (ReplayFast.packedGroup 6 0x30cc0378111186901660058c2f185a002c04481d31856010461380550042000404280591851021605c800b011230ac0208c2700c62bd40c080850042000456c8359166e0d4c1aa8111012d02e6076800b019e010461381d305d2015400080d1185e03546148063065a0d1457a835902fe33ec3588771026e30b405c803481ab002c06781d305d201540108005089202ac3558c3081a303b400580cf03a6015401080b3002630d41728c2915ea112c69240cf8016022461540cd804200040aa8223027a07040a2401f88920a6a005c0210002014416480cd027a04fc0ef8145003e06ac00540cd82b20142057c33f00a10296052832b131d00ae00a82f9015e09c401540cb83ee011a03ec35b04960c9c03e40bf8796029a05ec07f001102ee10c89ad1765024e0498174808b24ec0d48030802f005c02240b7802e074205ac01712b502b600b89628157005c4df40a7802e1d6a052c0170c39028e00b8d328143005c67a409f802e347a04ec0170ac1026e00b82b4805b026c016408d802e0f4a024c017009101960328790801300240468006801f003c076409b84b6096418d408d81020862026c17f0099020627982b700a1002e166800a80fb005c6e7407b802e261203cc0170e2901a600b84ee80cb005c6a0405d8e52002a027c095166d013600b8dde807f00fc0058b36807f00fc59b404782b2011a00ec01d0015005e00b804d009e14cc2988cc8809f013400b8357039e0c4a026c04d01560e54028404d81560144025c159046e04bc006813f00ba09440d08144805f0f84171808901ce186c11784248007074c0014023804200140f58d4c802f005c028801702a200fc00b401984520d1400c83db06c10066182801b000e140c6c7827703aa055c2c5824101c2022a00bc02f0032005c0118285051a0a240ea81050096140c05283ae8047075408280230097026c0744023955e0754082802301f603ac0bd817f001a140c196804d06b210f4230846d016e03d41e48cfb058a0eca011c1d5020a05ec04d80e90a060cb4026846100f9005e00c802f002e2abc6a6817b031205f405e8185001a059c0258a6704b603c200bc02f0032005c02780210a0613f4280837d01a20994059802308420192011c00d04f60c1433b802302e602f40b3813b04a2054a027c0b3060a188c6c781d5047a0e8c20986d509ee18f432080d3088205cc034802314ce141c027825d04b60fe414b89d1104627544af89cf084e0782025c0210875005e0178019050a029400b81e4804703542bc4019805e0064025830500461dfc0108dc8804700bc0118d83003201e40be856f01f1008e00c863f02fa01ec01181a901f101ee01780810a5e0b9404f404b8c7a18ec31a804a80f3006401782890c7a18fc03c8d830ade05e43bf817f00420df404e4023805e006454e817b02fa05fc0e081b1016619dc124809c803300640d6807900320c2c59b4019805e023423880810a5e027c0128019184e01ec17f4019804a0064011870709e213ec0a5817304d5008e12383650142360c026838502e6008c06b40a186ca11841a78023038d027e0188c9c811b00bc0ea817f005e023404e83d50512168c031864505620faa04ec02f011a01e4012870716e600bc0688b4d01da2c7c5b6851916ee02fc69883cf019e0d1a046c1c900f200940768b7316de2c7c04f8b6c80f701045b94079806203b2017c079005e01ea03cc09d005e00fa034c27b07ad00fe11b812f00260172017c151013a01e418581a91a9a02cc0bf818b030a029c49d8265001a02ec0b3808d004204fc1f281f704b600bc034853305be32a46018bdd01de07641d8803e811b10443948371011a13cc18380ad07f20a5c3ed80110539027604e805100f102762998c29039e002a046c533196901ee2998b7080b7016c642406f8a62099a032c065194e32ac5ec8cb3195a32c403d8d4b1ac9019614b8065197a32fc5ed8cb90c0607fc1ae406580ca334466c80a1199d01960328c8517c20854588406586620c3c38f86c303b207fc5ef80a117cd012e0be8d830c8e2a74025404d82fa07046c1836b06d233bc0db804b0ade2a5c38e845700ca06c2021c01315e900c60938051001f3094001cc2f000630a42978305001e010c018800f009a166c1cd8410809b003c018859b009a032c613404d87a611c404e80df03f62f6a021c7ab016900c6147800f00620b64190806e80630a3c001800f0086309c05184ef1bb601340658cc1198600c41988937161a078c1ac8b7105ba2f72026c3d30d86032c6648c03009a330c046810e81970c1416c81fb019607f40468c308197032c5f0408d83ee1c543b589390d0215f41988333028614441e4808c819703fc66540a3984e167404ec12705b2027412182bc813b090c16c81fb03ee0eac08680e480870a3c0078043016901be0fe8c308087164c30984f905b207dc06680430552032c0bd404d99920c546634003985e003c04e804d0b36000c3b4837f0a6e13bc1e987150e621b0c3b580a3058230b4134857d032205f449d817904ca0a140e2817f030e34ac0ec82230402153c66781f70c2e1934484404d8b36000c29b86c9087a2694089400381b214dc2778715009a376c3b5806f05b207f402d8c2d07ee07d414b800316ed03662cd83ab0a6e036416c81fb03dd0366364843d078a) (q (ReplayFast.packedGroup 5 0x421d400580020f54018400180160014000833f184d000600580170002006400f809500fa315a00fc01700fa30a200cc00b002e0cc403c8d01015e30a434a8054801701440028c270082014400580ed013607ba005c00b0032014461240198016001461b801718720004612822b012a0d6c61f83191879001600280170016008400c83ab0116007c614802300a1007e00f801907560144010800b000a008c045401f8032001400f8bfc8033002c00c822b185607bc61280151862027c014803e803300140058021006203b400c808b1856008e2c5812e8033002c01880ed002e008c050872d0106002c01880ed000a0084012803f0032037402140198106008400c4025804230bc5a18019857e012a002c0c9000a00ec043800500fe00840288b3f004a012a002c017000a00640768023880e30a200cc005005a005c1158c28800b0284396800504562cdc010822b061635340d482a301b610e402f837903960bd40218073031d0016010800500022d0c00c893b00da31da00cc1a1185d00162aa80870192002c01080050032008c49d803101da009c0d081951b1e1c1c1d180651861009e000804f1681008e0108001004601b45a440238046068415d8c3480471554043807f002e0084000852700da1cc406e808f160100661bf8555010e01fc00b80210002149c134806d0e62064406e893b1602023c5a440178046005c031803d0016008400c82e5002d00660ce8052802f002c0138c25002e008c00c80830056009c0438bfd186a09b404f8bb28057009c0118019002a30c2013c03d00160cfc02940198046006420380508033006401e8017004e30ac6178c35186610141378413032a02c46188c2f007a30cc00b8c350cd6008c010800101c600d461680330afa01c44f28b3703220c740cd8066804f00b40764019801600f400b8c45187e310c612866b001630ec0008051012a30f42be80a301421434351809d06f2002c0008095187a01c40c8802100de009c5ff8b39044e0dd4529810b0199005e011802d01da00640118021005600f40008c2b185e30cc2938723002d00f601080051b1e011c0768023080e30d4190832d068a00f4618405588422bd2023c127005a007600e82e4805b002c0184023804602bc6134023804601040a78057000200b40d2803b012a03cc198808d016a1b0c1e8844f0ea6011c0ec826506c1011e01080ca80772ff40438c2a805b010402b809b029d009602381590059008e0578c27166e008c608800b004a00c2011c04103de00842108af5004a034c617817f06c61112005c00b0076008c59b403b801602240e98c2b0082309c02a80590076) (ReplayFast.packedGroup 4 0x29a007c00900d2376c0058c29185a0cc434a8af4800b002c1ad8c2880032cdc0118c310b2e00140008011195e007c60883fb041607dc1438019001d004600e8002801f0d7c02682628003008c6188015004a003c6138023186200142cb83fb04160a1c00c83990016031c1838c2900562cdc008800102ee0d7c18c80c5053230b40b68262804b02a4002401f841a0fea002c01d003e002c0e28c29000a05bc61a4005800a3042011c00b18520074608801f001e008c0e2816f016630d2011c5a50b4e0a1c1cc83fb003207dc03c8d2d166e008c1128ac50125008e0058c2906fe0aac060843d1ab9003e00e800e803f00746088031001630a42d28009162600cc0108cba803b0c1c014400b804e008c00e830d17fa009c00f8bb3004e008c005801d07c2117418681dd087a099413f827303aa30d40128c33166e01d4017838300c10096004868300d20bdc589401d804e0092005c00b0039008e011802718550006000820e8067000403b402d80020882015c00119f100a60008728800f000400340238046009e000830502a20172011c00100f2340401180691a8a02641828dc91765009600580248047008c613402598220b94018400380063042011c001024900860008410803f000417f40198002348a00bc001022d002600080088017))) (q (q (ReplayFast.packedGroup 3 0x4008829700d62cda008c00b185200e447880a4800b003c618800b185200141e78011160e02dc58583030a06006c03d8b15002e363c61a4017879e111c32782b905ce07dc0168b08802330c400283cf001e002c61480170022062c4d882f11869004600582a51851001661880050022005c618800f000a00441818029160d001600280be801f002c61482ef001e0b440228b36802b0b44022401197b602f4585400f986a30c40058c29088e02ac12780bb03890026181801b000d00060008021184d00061218001166e353418582a303520c1c0058c29001e00dc6188011005200240488aef06f202b2008c3d1000a) (ReplayFast.packedGroup 2 0x400582ef18510016002859901ee00040058c29038a02cc0618c34800300046154005800230ac002800f0012002c614824f18fd00260028c310012005c008804900262c2c00583171851005e0058c2909fa093c02d8c82802301246414005800a0c0c0078029182100160078c31000a012464d4005800a)) (q (ReplayFast.packedGroup 1 0x1c006805100032cdc0078009000a00040058c290006326400a80108007002c6148b37001e0024000800307fe00461f38c34801f003410c80068013) (ReplayFast.packedGroup 0 0x10102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24930 : (runProg 6 (evenMask 217) (s24930,get4 s24930 0) p24930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h54 h57 h68 h69 h75 h85 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24930 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4900,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,Z5942,Z1327,Z1327⟩,⟨(R u35 Z2191 35),(R (R Z7297 u11 11) u75 75),(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3052⟩,⟨⟨(R u65 Z440 65),Z5184,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1505,Z6328,Z1505,Z1505⟩,⟨(R u48 Z2361 48),Z7401,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3262⟩,⟨⟨Z720,Z5396,Z720,Z720⟩,⟨(R u96 Z1658 96),(R (R Z6931 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2557 113),Z3572⟩,⟨⟨(R u54 Z1114 54),Z5738,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2006,(R Z7124 u7 7),Z2006,Z2006⟩,(R u54 Z2852 54),Z3831⟩⟩,⟨⟨⟨(R u68 Z181 68),Z5028,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1357,(R Z6158 u7 7),Z1357,Z1357⟩,⟨(R u48 Z2255 48),(R (R Z7318 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3104⟩,⟨⟨Z491,Z5239,Z491,Z491⟩,⟨(R u96 Z1546 96),(R Z6444 u19 19),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),Z7518,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5505,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1762,(R Z7042 u7 7),Z1762,Z1762⟩,Z2673,Z3644⟩,⟨⟨(R u85 Z1186 85),Z5775,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2065 112),(R Z7156 u7 7),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2936 113),Z3866⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5069,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1412 u75 75),Z6228,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2306,(R (R Z7350 u11 11) u75 75),Z2306,Z2306⟩,Z3150⟩,⟨⟨(R u68 Z605 68),Z5265,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1581 32),Z6632,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R Z7605 u19 19),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3412⟩,⟨⟨(R Z934 u81 81),Z5606,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1865 u99 99),(R (R (R Z7062 u7 7) u11 11) u75 75),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u54 Z2743 54),Z3708⟩,⟨⟨(R u96 Z1229 96),Z5826,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2131,(R (R Z7185 u11 11) u75 75),Z2131,Z2131⟩,Z2985,Z3884⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5140,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),(R (R Z6281 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,(R (R Z7377 u11 11) u75 75),Z2335,Z2335⟩,(R Z3205 u118 118)⟩,⟨⟨Z663,Z5307,Z663,Z663⟩,⟨(R u32 Z1642 32),(R (R (R Z6885 u7 7) u11 11) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),Z7750,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3488⟩,⟨⟨Z1024,Z5692,Z1024,Z1024⟩,⟨(R u54 Z1934 54),(R Z7087 u7 7),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z2808 u51 51),Z3771⟩,⟨⟨Z1284,Z5856,Z1284,Z1284⟩,⟨Z2169,(R Z7221 u19 19),Z2169,Z2169⟩,Z3018,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4916,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1339,Z6060,Z1339,Z1339⟩,⟨Z2218,(R (R Z7303 u11 11) u75 75),Z2218,Z2218⟩,Z3067⟩,⟨⟨(R u65 Z452 65),Z5192,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u85 Z1510 85),Z6342,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2375 112),Z7436,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5414,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨Z1712,(R Z6960 u19 19),Z1712,Z1712⟩,Z2645,Z3615⟩,⟨⟨(R u85 Z1126 85),Z5743,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2019,(R Z7133 u7 7),Z2019,Z2019⟩,(R Z2887 u118 118),Z3848⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5057,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1383 u11 11),(R Z6166 u7 7),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2269 112),(R (R (R Z7324 u11 11) u19 19) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3113⟩,⟨⟨Z504,Z5244,Z504,Z504⟩,⟨(R u96 Z1556 96),Z6508,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),(R Z7580 u19 19),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3339⟩,⟨⟨Z894,Z5537,Z894,Z894⟩,⟨(R u35 (R u3 Z1774 3) 35),(R Z7047 u7 7),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,(R Z2677 u115 115),Z3660⟩,⟨⟨(R u85 Z1190 85),Z5785,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2074 112),(R Z7167 u7 7),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2958,Z3871⟩⟩,⟨⟨⟨Z289,Z5083,Z289,Z289⟩,⟨(R u32 Z1426 32),(R (R Z6250 u11 11) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2313,(R (R Z7355 u11 11) u75 75),Z2313,Z2313⟩,(R Z3156 u117 117)⟩,⟨⟨Z618,Z5280,Z618,Z618⟩,⟨(R u96 Z1601 96),Z6660,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2465 48),(R Z7611 u19 19),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3432⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5634,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7067 u7 7) u11 11) u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u54 Z2750 54),Z3741⟩,⟨⟨(R u96 Z1238 96),Z5833,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z7192,Z2136,Z2136⟩,Z2990,Z4148⟩⟩,⟨⟨⟨Z353,Z5144,Z353,Z353⟩,⟨Z1479,(R (R Z6288 u11 11) u75 75),Z1479,Z1479⟩,⟨Z2339,(R (R Z7382 u11 11) u75 75),Z2339,Z2339⟩,Z3211⟩,⟨⟨(R Z669 u69 69),Z5312,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1646 96),(R Z6895 u7 7),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),Z7829,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3496⟩,⟨⟨Z1030,Z5707,Z1030,Z1030⟩,⟨Z1955,(R Z7092 u7 7),Z1955,Z1955⟩,Z2821,Z3794⟩,⟨⟨Z1296,Z5861,Z1296,Z1296⟩,⟨Z2176,(R Z7226 u19 19),Z2176,Z2176⟩,Z3026,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4933,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1347,(R (R (R Z6108 u7 7) u11 11) u75 75),Z1347,Z1347⟩,⟨(R Z2238 u75 75),(R (R (R Z7307 u11 11) u19 19) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3078⟩,⟨⟨Z472,Z5217,Z472,Z472⟩,⟨(R u32 Z1520 32),(R Z6420 u19 19),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),Z7452,(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z773 u75 75),Z5453,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6965 u19 19),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2649 u50 50) u51 51),Z3619⟩,⟨⟨Z1148,Z5747,Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R Z7145 u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2892 u118 118),Z3855⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5061,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1395,Z6180,Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R (R (R Z7329 u11 11) u19 19) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z508,Z5256,Z508,Z508⟩,⟨(R u96 Z1560 96),Z6556,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),(R Z7585 u19 19),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3378⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5560,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u35 Z1821 35),(R Z7052 u7 7),(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u54 (R u49 Z2686 49) 54),Z3668⟩,⟨⟨Z1199,Z5806,Z1199,Z1199⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7174 u11 11) u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z2968 u50 50) u57 57),Z3876⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5104,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1440 96),(R (R Z6255 u11 11) u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R (R Z7360 u11 11) u75 75),Z2326,Z2326⟩,Z3165⟩,⟨⟨Z634,Z5289,Z634,Z634⟩,⟨(R u96 Z1605 96),Z6672,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),(R Z7620 u19 19),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3437⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5649,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R Z1919 u69 69),(R Z7075 u7 7),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u54 (R Z2757 u50 50) 54),Z3760⟩,⟨⟨(R u96 Z1247 96),Z5840,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2156,Z7201,Z2156,Z2156⟩,Z2995,Z4236⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5152,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1491 u21 21),(R Z6298 u19 19),(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2343,(R (R Z7387 u11 11) u75 75),Z2343,Z2343⟩,Z3234⟩,⟨⟨Z693,Z5365,Z693,Z693⟩,⟨(R u96 Z1650 96),(R (R Z6917 u11 11) u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2508 113),Z3515⟩,⟨⟨Z1037,Z5723,Z1037,Z1037⟩,⟨(R Z1973 u118 118),(R (R Z7099 u7 7) u19 19),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2834 u115 115) u117 117),Z3816⟩,⟨⟨(R Z1304 u81 81),Z5869,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2182,Z7268,Z2182,Z2182⟩,Z3035,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4989,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,(R Z6140 u7 7),Z1353,Z1353⟩,⟨(R u48 Z2243 48),(R (R Z7313 u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3087⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5231,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6436 u19 19),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z7490 u19 19),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5476,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,(R (R (R Z7037 u7 7) u11 11) u75 75),Z1753,Z1753⟩,Z2669,Z3635⟩,⟨⟨(R u85 Z1177 85),Z5766,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2050 48),(R Z7151 u7 7),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 Z2928 113),Z3861⟩⟩,⟨⟨⟨Z247,Z5065,Z247,Z247⟩,⟨Z1408,Z6208,Z1408,Z1408⟩,⟨(R u112 Z2286 112),(R (R Z7345 u11 11) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3141⟩,⟨⟨Z565,Z5261,Z565,Z565⟩,⟨(R u32 Z1576 32),Z6616,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2434 112),(R Z7591 u19 19),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3394⟩,⟨⟨Z927,Z5583,Z927,Z927⟩,⟨(R u68 Z1859 68),(R (R (R Z7057 u7 7) u11 11) u75 75),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u49 Z2698 49),Z3701⟩,⟨⟨(R u32 Z1215 32),Z5816,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R (R Z7180 u11 11) u75 75),Z2113,Z2113⟩,Z2979,Z3880⟩⟩,⟨⟨⟨Z334,Z5125,Z334,Z334⟩,⟨(R u96 Z1450 96),(R (R Z6268 u11 11) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2330,(R (R Z7373 u11 11) u75 75),Z2330,Z2330⟩,(R u54 Z3176 54)⟩,⟨⟨Z651,Z5303,Z651,Z651⟩,⟨(R u32 Z1628 32),Z6700,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2476 112),(R Z7630 u19 19),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3454⟩,⟨⟨(R u68 Z1018 68),Z5679,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1924,(R Z7081 u7 7),Z1924,Z1924⟩,Z2796,Z3764⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5852,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2164,(R Z7216 u19 19),Z2164,Z2164⟩,Z2999,Z4536⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5167,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u85 Z1500 85),Z6320,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2350 48),(R (R Z7395 u11 11) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3250⟩,⟨⟨Z702,Z5381,Z702,Z702⟩,⟨(R u96 Z1654 96),(R (R Z6922 u11 11) u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2550 113),Z3559⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5729,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,(R (R Z7106 u7 7) u19 19),Z1977,Z1977⟩,(R (R Z2839 u115 115) u117 117),Z3821⟩,⟨⟨Z1312,(R Z5883 u7 7),Z1312,Z1312⟩,⟨Z2186,Z7289,Z2186,Z2186⟩,(R Z3047 u115 115),Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4903,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1333,Z5951,Z1333,Z1333⟩,⟨(R u35 Z2200 35),(R (R Z7299 u11 11) u75 75),(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3054⟩,⟨⟨(R u65 Z441 65),Z5185,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1506 85),Z6334,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2362 48),(R Z7413 u19 19),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3264⟩,⟨⟨Z721,Z5404,Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6936,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3589⟩,⟨⟨(R Z1116 u21 21),Z5740,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2007,(R Z7125 u7 7),Z2007,Z2007⟩,(R u54 Z2853 54),Z3832⟩⟩,⟨⟨⟨(R u68 Z182 68),Z5036,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1358,(R Z6160 u7 7),Z1358,Z1358⟩,⟨(R u48 Z2259 48),(R (R Z7319 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3105⟩,⟨⟨Z492,Z5240,Z492,Z492⟩,⟨(R u96 Z1547 96),(R Z6446 u19 19),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),Z7520,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5507,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1763,(R Z7043 u7 7),Z1763,Z1763⟩,Z2674,Z3649⟩,⟨⟨(R u85 Z1187 85),Z5777,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2067 112),(R Z7157 u7 7),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 Z2937 113),Z3868⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5070,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1419 32),(R (R Z6240 u11 11) u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2308,(R (R Z7351 u11 11) u75 75),Z2308,Z2308⟩,(R Z3152 u117 117)⟩,⟨⟨(R u68 Z606 68),Z5266,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1582 32),Z6640,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2458 48),(R Z7606 u19 19),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3417⟩,⟨⟨Z967,Z5624,Z967,Z967⟩,⟨Z1871,(R (R (R Z7064 u7 7) u11 11) u75 75),Z1871,Z1871⟩,(R u54 Z2744 54),Z3710⟩,⟨⟨(R u96 Z1232 96),Z5827,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2133,(R (R Z7186 u11 11) u75 75),Z2133,Z2133⟩,Z2987,Z3885⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5141,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),(R (R Z6282 u11 11) u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2336,(R (R Z7379 u11 11) u75 75),Z2336,Z2336⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z665 u69 69),Z5308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1643 96),(R Z6890 u7 7),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),Z7753,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3489⟩,⟨⟨(R u68 Z1025 68),Z5697,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u54 Z1943 54),(R Z7088 u7 7),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2809 u51 51),Z3773⟩,⟨⟨Z1286,Z5857,Z1286,Z1286⟩,⟨Z2170,(R Z7223 u19 19),Z2170,Z2170⟩,(R (R Z3020 u51 51) u57 57),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4926,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1340,Z6092,Z1340,Z1340⟩,⟨Z2227,(R (R Z7304 u11 11) u75 75),Z2227,Z2227⟩,Z3074⟩,⟨⟨(R Z455 u75 75),Z5197,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1511,Z6344,Z1511,Z1511⟩,⟨(R u112 Z2376 112),Z7447,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z764,Z5416,Z764,Z764⟩,⟨Z1723,(R Z6961 u19 19),Z1723,Z1723⟩,Z2646,Z3616⟩,⟨⟨(R u85 Z1127 85),Z5744,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2024 u99 99),(R Z7134 u7 7),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R Z2888 u118 118),Z3849⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5058,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R Z1385 u11 11) u19 19),(R Z6168 u7 7),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨(R u112 Z2273 112),(R (R (R Z7325 u11 11) u19 19) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3115⟩,⟨⟨Z505,Z5245,Z505,Z505⟩,⟨(R u96 Z1557 96),Z6512,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),(R Z7581 u19 19),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3341⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5540,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u35 (R u3 Z1783 3) 35),(R Z7049 u7 7),(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,(R Z2678 u115 115),Z3661⟩,⟨⟨Z1191,Z5787,Z1191,Z1191⟩,⟨Z2083,(R Z7169 u7 7),Z2083,Z2083⟩,Z2959,Z3873⟩⟩,⟨⟨⟨Z292,Z5091,Z292,Z292⟩,⟨(R u32 Z1430 32),(R (R Z6252 u11 11) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,(R (R Z7356 u11 11) u75 75),Z2314,Z2314⟩,(R Z3157 u117 117)⟩,⟨⟨Z621,Z5284,Z621,Z621⟩,⟨(R u96 Z1602 96),Z6664,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2466 48),(R Z7612 u19 19),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3433⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5635,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7068 u7 7),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u54 Z2754 54),Z3756⟩,⟨⟨(R u96 Z1241 96),Z5836,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,Z7194,Z2144,Z2144⟩,Z2991,Z4172⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z5145,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨Z1482,(R (R Z6290 u11 11) u75 75),Z1482,Z1482⟩,⟨Z2340,(R (R Z7384 u11 11) u75 75),Z2340,Z2340⟩,Z3222⟩,⟨⟨(R Z670 u69 69),Z5334,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1647 96),(R (R Z6901 u11 11) u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),Z7831,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3510⟩,⟨⟨(R u68 Z1031 68),Z5712,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1957,(R Z7094 u7 7),Z1957,Z1957⟩,Z2822,Z3810⟩,⟨⟨Z1299,Z5862,Z1299,Z1299⟩,⟨Z2177,Z7238,Z2177,Z2177⟩,Z3028,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4934,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1348,(R Z6110 u7 7),Z1348,Z1348⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z7309 u11 11) u75 75),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3080⟩,⟨⟨Z475,Z5224,Z475,Z475⟩,⟨(R u32 Z1521 32),(R Z6424 u19 19),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2386 112),Z7483,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z775 u75 75),Z5455,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1749,(R Z6967 u19 19),Z1749,Z1749⟩,(R (R Z2651 u50 50) u51 51),Z3620⟩,⟨⟨(R (R Z1170 u19 19) u21 21),Z5749,(R (R Z1170 u19 19) u21 21),(R (R Z1170 u19 19) u21 21)⟩,⟨(R u48 Z2044 48),(R Z7146 u7 7),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 Z2921 113),Z3858⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5062,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1397,Z6190,Z1397,Z1397⟩,⟨(R u112 Z2280 112),(R (R (R Z7330 u11 11) u19 19) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3131 u57 57)⟩,⟨⟨Z509,Z5258,Z509,Z509⟩,⟨(R u32 Z1573 32),Z6560,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2431 112),(R Z7586 u19 19),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3380⟩,⟨⟨Z920,Z5572,Z920,Z920⟩,⟨(R Z1844 u4 4),(R (R (R Z7053 u7 7) u11 11) u75 75),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u54 (R u49 Z2687 49) 54),Z3670⟩,⟨⟨(R u32 Z1209 32),Z5810,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7175 u11 11) u19 19) u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z2970 u50 50) u57 57),Z3877⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5110,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1444 96),(R (R Z6256 u11 11) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R Z7361 u11 11) u75 75),Z2327,Z2327⟩,(R u54 Z3166 54)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5290,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),Z6692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),(R Z7621 u19 19),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3439⟩,⟨⟨(R Z1015 u4 4),Z5652,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7078 u7 7),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u54 (R Z2759 u50 50) 54),Z3761⟩,⟨⟨Z1254,Z5841,Z1254,Z1254⟩,⟨Z2158,(R Z7202 u19 19),Z2158,Z2158⟩,Z2996,Z4240⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5160,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u85 Z1497 85),Z6306,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2344,(R (R Z7392 u11 11) u75 75),Z2344,Z2344⟩,Z3235⟩,⟨⟨Z694,Z5368,Z694,Z694⟩,⟨(R u96 Z1651 96),(R (R Z6918 u11 11) u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2509 113),Z3528⟩,⟨⟨(R u85 Z1070 85),Z5724,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1974 u118 118),(R (R Z7100 u7 7) u19 19),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z2835 u115 115) u117 117),Z3817⟩,⟨⟨(R Z1305 u81 81),Z5870,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2183,Z7271,Z2183,Z2183⟩,Z3037,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5001,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1354,(R Z6144 u7 7),Z1354,Z1354⟩,⟨(R u48 Z2248 48),(R (R Z7314 u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3088⟩,⟨⟨Z486,Z5233,Z486,Z486⟩,⟨(R u32 Z1532 32),(R Z6438 u19 19),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z7491 u19 19),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3324⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5479,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1759,(R Z7038 u7 7),Z1759,Z1759⟩,Z2670,Z3637⟩,⟨⟨(R u85 Z1178 85),Z5767,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2058 112),(R Z7152 u7 7),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2930 113),Z3862⟩⟩,⟨⟨⟨Z261,Z5066,Z261,Z261⟩,⟨(R Z1409 u75 75),Z6212,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2287 112),(R (R Z7346 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3143⟩,⟨⟨(R Z588 u11 11),Z5262,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1578 32),Z6618,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R Z7593 u19 19),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3395⟩,⟨⟨(R Z930 u81 81),Z5586,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u68 Z1860 68),(R (R (R Z7058 u7 7) u11 11) u75 75),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u54 Z2736 54),Z3703⟩,⟨⟨(R u32 Z1218 32),Z5823,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2116,(R (R Z7181 u11 11) u75 75),Z2116,Z2116⟩,Z2982,Z3881⟩⟩,⟨⟨⟨Z336,Z5127,Z336,Z336⟩,⟨(R u96 Z1451 96),(R (R Z6272 u11 11) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2331,(R (R Z7374 u11 11) u75 75),Z2331,Z2331⟩,Z3181⟩,⟨⟨Z656,Z5304,Z656,Z656⟩,⟨(R u32 Z1629 32),Z6710,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2477 112),Z7730,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3455⟩,⟨⟨Z1019,Z5681,Z1019,Z1019⟩,⟨(R u54 Z1930 54),(R (R Z7082 u7 7) u19 19),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2797,Z3765⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5853,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2165,(R Z7217 u19 19),Z2165,Z2165⟩,Z3005,Z4596⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5173,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u85 Z1501 85),Z6322,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2351 48),(R (R Z7396 u11 11) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3258⟩,⟨⟨Z703,Z5389,Z703,Z703⟩,⟨(R u96 Z1655 96),(R (R Z6924 u11 11) u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2551 113),Z3560⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5730,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u35 Z1978 35),(R Z7118 u7 7),(R u35 Z1978 35),(R u35 Z1978 35)⟩,Z2840,Z3823⟩,⟨⟨Z1315,Z5887,Z1315,Z1315⟩,⟨Z2187,(R (R Z7293 u11 11) u75 75),Z2187,Z2187⟩,(R Z3049 u115 115),Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4904,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1335,(R (R Z6040 u11 11) u75 75),Z1335,Z1335⟩,⟨(R u35 Z2203 35),(R (R Z7300 u11 11) u75 75),(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3055⟩,⟨⟨(R u65 Z449 65),Z5186,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1507 85),Z6338,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2363 48),(R Z7417 u19 19),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z723,Z5407,Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6940,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2574 u118 118),Z3613⟩,⟨⟨(R u85 Z1122 85),Z5741,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2017,(R Z7127 u7 7),Z2017,Z2017⟩,Z2865,Z3842⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5053,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1359,(R Z6162 u7 7),Z1359,Z1359⟩,⟨(R u48 Z2260 48),(R (R (R Z7321 u11 11) u19 19) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3108⟩,⟨⟨Z495,Z5242,Z495,Z495⟩,⟨(R u96 Z1548 96),(R Z6448 u19 19),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),Z7528,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5508,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u35 Z1770 35),(R Z7045 u7 7),(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R Z2675 u115 115),Z3654⟩,⟨⟨(R u85 Z1188 85),Z5778,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2071 112),(R Z7159 u7 7),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 Z2939 113),Z3869⟩⟩,⟨⟨⟨Z287,Z5071,Z287,Z287⟩,⟨(R u32 Z1420 32),(R (R (R Z6242 u11 11) u19 19) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2311,(R (R Z7352 u11 11) u75 75),Z2311,Z2311⟩,(R Z3153 u117 117)⟩,⟨⟨(R u68 Z611 68),Z5267,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1599 96),Z6648,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2461 48),(R Z7608 u19 19),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3418⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5625,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1879,(R (R (R Z7065 u7 7) u11 11) u75 75),Z1879,Z1879⟩,(R u54 Z2748 54),Z3719⟩,⟨⟨(R u96 Z1235 96),Z5830,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2134,(R (R Z7187 u11 11) u75 75),Z2134,Z2134⟩,Z2988,Z3886⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5142,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1466,(R (R Z6283 u11 11) u75 75),Z1466,Z1466⟩,⟨Z2337,(R (R Z7380 u11 11) u75 75),Z2337,Z2337⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z666 u69 69),Z5309,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1644 96),(R Z6893 u7 7),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),Z7768,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3493⟩,⟨⟨(R u68 Z1027 68),Z5704,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1951,(R Z7089 u7 7),Z1951,Z1951⟩,(R Z2810 u51 51),Z3774⟩,⟨⟨Z1292,Z5859,Z1292,Z1292⟩,⟨Z2171,(R Z7224 u19 19),Z2171,Z2171⟩,(R (R Z3021 u51 51) u57 57),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4929,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1342,(R Z6102 u7 7),Z1342,Z1342⟩,⟨(R Z2236 u99 99),(R (R Z7305 u11 11) u75 75),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3075⟩,⟨⟨Z459,Z5203,Z459,Z459⟩,⟨(R u85 Z1512 85),Z6346,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2377 112),Z7449,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z770,Z5417,Z770,Z770⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6963 u19 19),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2647,Z3617⟩,⟨⟨(R u85 Z1129 85),Z5745,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2025 u99 99),(R Z7135 u7 7),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R Z2890 u118 118),Z3852⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5059,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1388,(R (R Z6172 u11 11) u75 75),Z1388,Z1388⟩,⟨(R u112 Z2274 112),(R (R (R Z7326 u11 11) u19 19) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3121⟩,⟨⟨Z506,Z5247,Z506,Z506⟩,⟨(R u96 Z1558 96),Z6538,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),(R Z7582 u19 19),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3372⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5541,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),(R Z7050 u7 7),(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,(R Z2679 u115 115),Z3665⟩,⟨⟨Z1192,Z5788,Z1192,Z1192⟩,⟨Z2084,(R Z7171 u7 7),Z2084,Z2084⟩,Z2962,Z3874⟩⟩,⟨⟨⟨Z293,Z5097,Z293,Z293⟩,⟨(R u32 Z1431 32),(R (R Z6253 u11 11) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2315,(R (R Z7358 u11 11) u75 75),Z2315,Z2315⟩,Z3158⟩,⟨⟨Z622,Z5287,Z622,Z622⟩,⟨(R u96 Z1603 96),Z6668,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2467 48),(R Z7614 u19 19),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3434⟩,⟨⟨Z989,Z5636,Z989,Z989⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7069 u7 7) u19 19),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u54 (R Z2755 u50 50) 54),Z3758⟩,⟨⟨(R u96 Z1242 96),Z5837,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,Z7198,Z2145,Z2145⟩,Z2993,Z4212⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5146,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1485,(R (R Z6292 u11 11) u75 75),Z1485,Z1485⟩,⟨Z2341,(R (R Z7385 u11 11) u75 75),Z2341,Z2341⟩,Z3228⟩,⟨⟨Z671,Z5362,Z671,Z671⟩,⟨(R u96 Z1648 96),Z6902,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),Z7837,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3512⟩,⟨⟨(R u68 Z1034 68),Z5713,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1959,(R (R Z7096 u7 7) u19 19),Z1959,Z1959⟩,Z2823,Z3811⟩,⟨⟨(R Z1301 u81 81),Z5865,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2179,Z7240,Z2179,Z2179⟩,Z3031,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4935,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1350,(R (R Z6118 u7 7) u19 19),Z1350,Z1350⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z7310 u11 11) u75 75),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3081⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5227,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),(R Z6426 u19 19),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),Z7485,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3318⟩,⟨⟨Z777,Z5459,Z777,Z777⟩,⟨Z1750,(R Z6969 u19 19),Z1750,Z1750⟩,Z2667,Z3632⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z5752,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨(R u48 Z2047 48),(R Z7148 u7 7),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2924 113),Z3859⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5063,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1401,Z6192,Z1401,Z1401⟩,⟨(R u112 Z2281 112),(R (R (R Z7331 u11 11) u19 19) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3132⟩,⟨⟨Z510,Z5259,Z510,Z510⟩,⟨(R u32 Z1574 32),Z6564,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2432 112),(R Z7589 u19 19),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3392⟩,⟨⟨Z922,Z5573,Z922,Z922⟩,⟨(R u68 Z1857 68),(R (R (R Z7054 u7 7) u11 11) u75 75),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u49 Z2692 49),Z3697⟩,⟨⟨(R u32 Z1210 32),Z5813,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7177 u11 11) u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z2971 u50 50) u57 57),Z3878⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5116,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1445 96),(R (R Z6262 u11 11) u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R (R Z7370 u11 11) u75 75),Z2328,Z2328⟩,(R u54 Z3167 54)⟩,⟨⟨Z645,Z5293,Z645,Z645⟩,⟨(R u96 Z1607 96),Z6696,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),(R Z7628 u19 19),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3447⟩,⟨⟨Z1016,Z5658,Z1016,Z1016⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7079 u7 7),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2787,Z3762⟩,⟨⟨Z1255,Z5842,Z1255,Z1255⟩,⟨Z2159,Z7205,Z2159,Z2159⟩,Z2997,Z4248⟩⟩,⟨⟨⟨(R u68 Z385 68),Z5163,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1498,Z6310,Z1498,Z1498⟩,⟨Z2345,(R (R Z7393 u11 11) u75 75),Z2345,Z2345⟩,Z3236⟩,⟨⟨Z695,Z5369,Z695,Z695⟩,⟨(R u96 Z1652 96),(R (R (R Z6919 u11 11) u19 19) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2518 113),Z3536⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5727,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1975 u118 118),(R (R Z7101 u7 7) u19 19),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z2836 u115 115) u117 117),Z3818⟩,⟨⟨(R Z1306 u81 81),Z5871,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2184,Z7277,Z2184,Z2184⟩,Z3044,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z5007,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1355,(R Z6148 u7 7),Z1355,Z1355⟩,⟨(R u48 Z2249 48),(R (R Z7316 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3101⟩,⟨⟨Z488,Z5236,Z488,Z488⟩,⟨(R u32 Z1533 32),(R Z6440 u19 19),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),(R Z7497 u19 19),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5480,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1760,(R Z7039 u7 7),Z1760,Z1760⟩,Z2671,Z3639⟩,⟨⟨Z1181,Z5770,Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z7154 u7 7),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2933 113),Z3863⟩⟩,⟨⟨⟨Z262,Z5067,Z262,Z262⟩,⟨(R Z1410 u75 75),Z6218,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2295,(R (R Z7347 u11 11) u75 75),Z2295,Z2295⟩,Z3144⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5263,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1579 32),Z6624,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2436 112),(R Z7594 u19 19),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3397⟩,⟨⟨(R Z932 u81 81),Z5597,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u68 Z1863 68),(R (R (R Z7060 u7 7) u11 11) u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u54 Z2737 54),Z3704⟩,⟨⟨(R u32 Z1219 32),Z5824,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2122,(R (R Z7182 u11 11) u75 75),Z2122,Z2122⟩,Z2983,Z3882⟩⟩,⟨⟨⟨Z346,Z5137,Z346,Z346⟩,⟨(R u96 Z1452 96),(R (R Z6278 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2332,(R (R Z7375 u11 11) u75 75),Z2332,Z2332⟩,Z3190⟩,⟨⟨Z657,Z5305,Z657,Z657⟩,⟨(R u32 Z1631 32),Z6712,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2478 112),Z7744,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3456⟩,⟨⟨Z1022,Z5684,Z1022,Z1022⟩,⟨Z1931,(R Z7084 u7 7),Z1931,Z1931⟩,Z2801,Z3767⟩,⟨⟨Z1281,Z5854,Z1281,Z1281⟩,⟨Z2167,(R Z7219 u19 19),Z2167,Z2167⟩,Z3006,Z4604⟩⟩,⟨⟨⟨Z403,Z5178,Z403,Z403⟩,⟨Z1502,Z6324,Z1502,Z1502⟩,⟨(R u48 Z2352 48),(R (R Z7397 u11 11) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3260⟩,⟨⟨Z704,Z5391,Z704,Z704⟩,⟨(R u96 Z1656 96),(R (R Z6925 u11 11) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2552 113),Z3561⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5731,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u35 Z1988 35),(R Z7120 u7 7),(R u35 Z1988 35),(R u35 Z1988 35)⟩,(R u54 Z2841 54),Z3829⟩,⟨⟨Z1316,Z5895,Z1316,Z1316⟩,⟨Z2188,(R (R (R Z7294 u11 11) u19 19) u75 75),Z2188,Z2188⟩,(R Z3050 u115 115),Z4874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4910,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1337,Z6042,Z1337,Z1337⟩,⟨(R Z2212 u11 11),(R (R Z7301 u11 11) u75 75),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3056⟩,⟨⟨(R u65 Z450 65),Z5189,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1509 85),Z6340,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2364 48),(R Z7419 u19 19),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z747 u11 11),Z5413,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6946 u19 19),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,Z3614⟩,⟨⟨(R u85 Z1124 85),Z5742,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2018,(R Z7129 u7 7),Z2018,Z2018⟩,Z2873,Z3847⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5056,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1360,(R Z6164 u7 7),Z1360,Z1360⟩,⟨(R u48 Z2261 48),(R (R (R Z7322 u11 11) u19 19) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3109⟩,⟨⟨Z501,Z5243,Z501,Z501⟩,⟨(R u96 Z1549 96),Z6502,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2409 48),(R Z7578 u19 19),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3337⟩,⟨⟨Z883,Z5514,Z883,Z883⟩,⟨(R u35 (R u3 Z1772 3) 35),(R Z7046 u7 7),(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,(R Z2676 u115 115),Z3656⟩,⟨⟨(R u85 Z1189 85),Z5784,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2073 112),(R Z7160 u7 7),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2946,Z3870⟩⟩,⟨⟨⟨Z288,Z5072,Z288,Z288⟩,⟨(R u32 Z1425 32),(R (R (R Z6244 u11 11) u19 19) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2312,(R (R Z7354 u11 11) u75 75),Z2312,Z2312⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z614 u75 75),Z5272,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1600 96),Z6652,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),(R Z7609 u19 19),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3420⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5633,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1892 u33 33),(R (R (R Z7066 u7 7) u11 11) u75 75),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u54 Z2749 54),Z3724⟩,⟨⟨(R u96 Z1236 96),Z5831,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2135,(R Z7189 u19 19),Z2135,Z2135⟩,Z2989,Z4124⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5143,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1476,(R (R Z6284 u11 11) u75 75),Z1476,Z1476⟩,⟨Z2338,(R (R Z7381 u11 11) u75 75),Z2338,Z2338⟩,(R Z3210 u118 118)⟩,⟨⟨(R Z668 u69 69),Z5310,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),(R Z6894 u7 7),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),Z7812,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3495⟩,⟨⟨(R u68 Z1029 68),Z5706,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1954,(R Z7091 u7 7),Z1954,Z1954⟩,(R Z2813 u51 51),Z3793⟩,⟨⟨Z1293,Z5860,Z1293,Z1293⟩,⟨Z2172,(R Z7225 u19 19),Z2172,Z2172⟩,(R (R Z3025 u51 51) u57 57),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4932,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1343,(R (R (R Z6106 u7 7) u11 11) u75 75),Z1343,Z1343⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R Z7306 u11 11) u75 75),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3077⟩,⟨⟨Z471,Z5211,Z471,Z471⟩,⟨Z1515,(R Z6418 u19 19),Z1515,Z1515⟩,⟨(R u112 Z2378 112),Z7451,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z772 u75 75),Z5436,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6964 u19 19),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2648,Z3618⟩,⟨⟨(R Z1147 u118 118),Z5746,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2028 u99 99),(R Z7136 u7 7),(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z2891,Z3854⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5060,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1390,Z6174,Z1390,Z1390⟩,⟨(R u112 Z2275 112),(R (R (R Z7328 u11 11) u19 19) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3127 u57 57)⟩,⟨⟨Z507,Z5253,Z507,Z507⟩,⟨(R u96 Z1559 96),Z6548,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),(R Z7584 u19 19),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3375⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5558,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R Z7051 u7 7),Z1818,Z1818⟩,(R u54 (R u49 Z2682 49) 54),Z3666⟩,⟨⟨Z1193,Z5801,Z1193,Z1193⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7173 u11 11) u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2965,Z3875⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5103,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1432 32),(R (R Z6254 u11 11) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2319,(R (R Z7359 u11 11) u75 75),Z2319,Z2319⟩,(R u54 Z3163 54)⟩,⟨⟨Z628,Z5288,Z628,Z628⟩,⟨(R u96 Z1604 96),Z6670,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),(R Z7615 u19 19),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3436⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5637,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1899,(R Z7072 u7 7),Z1899,Z1899⟩,(R u54 (R Z2756 u50 50) 54),Z3759⟩,⟨⟨(R u96 Z1245 96),Z5838,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,Z7199,Z2146,Z2146⟩,Z2994,Z4224⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5147,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R Z1488 u21 21),Z6294,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2342,(R (R Z7386 u11 11) u75 75),Z2342,Z2342⟩,Z3233⟩,⟨⟨Z676,Z5363,Z676,Z676⟩,⟨(R u96 Z1649 96),(R Z6904 u19 19),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3514⟩,⟨⟨(R u68 Z1035 68),Z5720,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1971 u118 118),(R (R Z7097 u7 7) u19 19),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2833,Z3814⟩,⟨⟨(R Z1302 u81 81),Z5868,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2180,Z7253,Z2180,Z2180⟩,Z3032,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4984,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1351,(R (R Z6120 u7 7) u19 19),Z1351,Z1351⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z7312 u11 11) u75 75),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3082⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5230,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),(R Z6428 u19 19),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),Z7487,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3320⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5466,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,Z6988,Z1751,Z1751⟩,Z2668,Z3633⟩,⟨⟨(R u85 Z1175 85),Z5760,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2048 48),(R Z7150 u7 7),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 Z2927 113),Z3860⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5064,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R Z1407 u75 75),Z6196,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2285 112),(R (R Z7343 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3134⟩,⟨⟨Z511,Z5260,Z511,Z511⟩,⟨(R u32 Z1575 32),Z6604,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2433 112),(R Z7590 u19 19),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3393⟩,⟨⟨Z926,Z5574,Z926,Z926⟩,⟨Z1858,(R (R (R (R Z7055 u7 7) u11 11) u19 19) u75 75),Z1858,Z1858⟩,(R u49 Z2693 49),Z3699⟩,⟨⟨(R u32 Z1212 32),Z5815,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R (R Z7178 u11 11) u75 75),Z2110,Z2110⟩,Z2978,Z3879⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5122,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1446 96),(R (R Z6264 u11 11) u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2329,(R (R Z7371 u11 11) u75 75),Z2329,Z2329⟩,(R u54 Z3175 54)⟩,⟨⟨Z650,Z5298,Z650,Z650⟩,⟨(R u96 Z1608 96),Z6698,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),(R Z7629 u19 19),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3452⟩,⟨⟨Z1017,Z5671,Z1017,Z1017⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7080 u7 7),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z2795,Z3763⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5849,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2162,Z7212,Z2162,Z2162⟩,Z2998,Z4512⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5164,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1499,Z6318,Z1499,Z1499⟩,⟨(R u48 Z2349 48),(R (R Z7394 u11 11) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3248⟩,⟨⟨Z697,Z5370,Z697,Z697⟩,⟨(R u96 Z1653 96),(R (R Z6921 u11 11) u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z3553⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5728,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1976 u118 118),(R (R Z7104 u7 7) u19 19),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2838 u115 115),Z3820⟩,⟨⟨Z1307,Z5872,Z1307,Z1307⟩,⟨Z2185,Z7287,Z2185,Z2185⟩,(R Z3046 u115 115),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z5027,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1356,(R Z6156 u7 7),Z1356,Z1356⟩,⟨(R u48 Z2254 48),(R (R Z7317 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3103⟩,⟨⟨Z489,Z5238,Z489,Z489⟩,⟨(R u32 Z1535 32),(R Z6442 u19 19),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R Z7498 u19 19),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5482,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1761,(R (R Z7040 u7 7) u19 19),Z1761,Z1761⟩,Z2672,Z3641⟩,⟨⟨(R u85 Z1185 85),Z5772,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2064 112),(R Z7155 u7 7),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2934 113),Z3864⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5068,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1411 u75 75),Z6224,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2305,(R (R Z7349 u11 11) u75 75),Z2305,Z2305⟩,Z3147⟩,⟨⟨(R Z591 u4 4),Z5264,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1580 32),Z6626,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),(R Z7595 u19 19),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3399⟩,⟨⟨(R Z933 u81 81),Z5603,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u68 Z1864 68),(R (R (R Z7061 u7 7) u11 11) u75 75),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u54 Z2742 54),Z3706⟩,⟨⟨(R u32 Z1221 32),Z5825,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2130,(R (R Z7184 u11 11) u75 75),Z2130,Z2130⟩,Z2984,Z3883⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5139,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),(R (R Z6280 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,(R (R Z7376 u11 11) u75 75),Z2334,Z2334⟩,Z3191⟩,⟨⟨Z660,Z5306,Z660,Z660⟩,⟨(R u32 Z1636 32),(R Z6884 u7 7),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2479 112),Z7748,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3460⟩,⟨⟨(R u68 Z1023 68),Z5687,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u54 Z1932 54),(R Z7085 u7 7),(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2807,Z3769⟩,⟨⟨Z1283,Z5855,Z1283,Z1283⟩,⟨Z2168,(R Z7220 u19 19),Z2168,Z2168⟩,Z3009,Z4620⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5183,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1503 85),Z6326,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2360 48),(R Z7398 u19 19),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3261⟩,⟨⟨Z715,Z5395,Z715,Z715⟩,⟨(R u96 Z1657 96),(R (R Z6929 u11 11) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2556 113),Z3564⟩,⟨⟨Z1095,Z5733,Z1095,Z1095⟩,⟨(R u35 Z1989 35),(R Z7121 u7 7),(R u35 Z1989 35),(R u35 Z1989 35)⟩,(R u54 Z2843 54),Z3830⟩,⟨⟨Z1317,Z5926,Z1317,Z1317⟩,⟨Z2189,(R (R Z7296 u11 11) u75 75),Z2189,Z2189⟩,(R Z3051 u115 115),Z4875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24930 ok24930)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36316 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 6420241635954756255760) (lf 111061009776666) (lf 1138821)) (node (lf 89464347826477860678565896) (lf 918829989817319470) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8043708269824413548682) (lf 1157518572789252118) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143362735) (lf 945837291111350284) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 5301854223) (lf 9150296715071022415900) (lf 9224416963235979001894) (lf 5301854223)) (node (lf 105015105872015) (lf 8043744288718243676218) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530437) (lf 945847192018108454) (lf 119311307530437) (lf 119311307530437)) (node (lf 3219847) (lf 5682272792713718054926) (lf 3219847) (lf 3219847))) (node (node (lf 118208171548823) (lf 7527091324072197799966) (lf 137452107808836) (lf 118208171548823)) (node (lf 12685107355) (lf 1117009264277127252) (lf 12685107355) (lf 12685107355)) (node (lf 138003676356819) (lf 1157554860163170378) (lf 138003676356819) (lf 138003676356819)) (node (lf 3359023) (lf 8559964871516177481748) (lf 3359023) (lf 3359023))) (node (node (lf 34636696870927) (lf 981877086199955496) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840344261) (lf 91270269943820) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 6051207670890045292552) (lf 15906709733) (lf 15906709733)) (node (lf 3457393) (lf 8560054944608236683286) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319503) (lf 8043618164838932889616) (lf 7748380198661611896868) (lf 319503)) (node (lf 32438747504683) (lf 981880384734838830) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306960629963) (lf 747686059164614682) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121147479) (lf 10334978060) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837191354310794) (lf 7600842270470639566876) (lf 8560181056392919564330) (lf 927837191354310794)) (node (lf 12483739828) (lf 9150512912042392404040) (lf 12483739828) (lf 12483739828)) (node (lf 47834326425623) (lf 891806195512819754) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408145) (lf 7305604285601620901902) (lf 3408145) (lf 3408145))) (node (node (lf 119307280490633) (lf 927828393113272350) (lf 1062958371630317638) (lf 119307280490633)) (node (lf 8389107741) (lf 136347764326512) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1157562557281550418) (lf 8389369941) (lf 8389369941)) (node (lf 3293509) (lf 7748398204264028389396) (lf 3293509) (lf 3293509))) (node (node (lf 8191210140627843104918) (lf 819749698637578284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5839069255) (lf 1318924) (lf 5839069255) (lf 5839069255)) (node (lf 66528037642281) (lf 7453223270889304653832) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391869) (lf 7748524306153106620438) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110510650499205) (lf 5829873772398985314328) (lf 8707809048879858073636) (lf 110510650499205)) (node (lf 1417261) (lf 837769594705231926) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 141297579900954) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056315) (lf 1071950177184858124) (lf 2056315) (lf 2056315))) (node (node (lf 10738606216) (lf 8043681221830785957916) (lf 8707908131370195288106) (lf 10738606216)) (node (lf 65424633159703) (lf 927853680941187148) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 891820489163980868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277083) (lf 9224119712466432475150) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 7895990182247599030312) (lf 8781713139655863271498) (lf 120407194837147)) (node (lf 12819292335) (lf 747686057956655112) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1126030759531855982) (lf 6375989279) (lf 6375989279)) (node (lf 3162451) (lf 115458653700116) (lf 3162451) (lf 3162451))) (node (node (lf 160532187676709) (lf 8043708252224643252268) (lf 160532187676709) (lf 160532187676709)) (node (lf 48933166964745) (lf 765700456868823054) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 107761266884616) (lf 15906726091) (lf 15906726091)) (node (lf 981902379597906006) (lf 115458787917846) (lf 981902379597906006) (lf 981902379597906006)))) (node (node (node (lf 11476885643) (lf 8043618169236979400728) (lf 93469628776486) (lf 11476885643)) (node (lf 1433647) (lf 1116992771602710582) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1157554857613033508) (lf 7583965201) (lf 7583965201)) (node (lf 138004414546106) (lf 1071967769371164684) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 117110136348821) (lf 85770229383196) (lf 891820486278299716) (lf 117110136348821)) (node (lf 12416639157) (lf 963883577471844430) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 1157540566243360838) (lf 14564270233) (lf 14564270233)) (node (lf 3162407) (lf 8560235084195285319694) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569877) (lf 9150485872852442087464) (lf 14093828178) (lf 51131384569877)) (node (lf 2105533) (lf 1071945231127920648) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1125974681820692488) (lf 1827033) (lf 1827033)) (node (lf 3514795) (lf 8560027923010472411158) (lf 3514795) (lf 3514795))) (node (node (lf 3154452519) (lf 7896026214343152943150) (lf 3154452519) (lf 3154452519)) (node (lf 128107668906121) (lf 10805690382) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639378441399271468) (lf 9224317867551502254088) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 7600761199080276983824) (lf 90170288537626) (lf 7600761199080276983824) (lf 7600761199080276983824))))) (node (node (node (node (lf 10000343173) (lf 7600833256674315042832) (lf 115459056353306) (lf 10000343173)) (node (lf 101716168335497) (lf 8043708253324154880046) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 1157540563022135318) (lf 1679437) (lf 1679437)) (node (lf 131407344681134) (lf 882787994900283404) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 113809185431691) (lf 7895963154052764991516) (lf 130853024677926) (lf 113809185431691)) (node (lf 1071952929991475342) (lf 981886980865081402) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 117112149942421) (lf 1062940782329954342) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 7231799294908138962958) (lf 3416479) (lf 3416479))) (node (node (lf 117658348617879) (lf 8043618172535514284062) (lf 8781560015069509140550) (lf 117658348617879)) (node (lf 16845889723) (lf 981902374833176662) (lf 16845889723) (lf 16845889723)) (node (lf 120410684874907) (lf 17248632906) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359035) (lf 7305604288900155785236) (lf 3359035) (lf 3359035))) (node (node (lf 52228882882575) (lf 1116985074887098408) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907571875973) (lf 107762944606220) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 7305586267904576503816) (lf 15906676901) (lf 15906676901)) (node (lf 3252619) (lf 765694407944257558) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581671) (lf 9150485859658302554128) (lf 9224119724561060380708) (lf 581671)) (node (lf 102816082665643) (lf 1116988373421981742) (lf 102816082665643) (lf 102816082665643)) (node (lf 129757137707210) (lf 1157532866709061658) (lf 129757137707210) (lf 129757137707210)) (node (lf 66528440148023) (lf 1062939679260966924) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44531361898509) (lf 6862999529118679597084) (lf 891806192627138602) (lf 44531361898509)) (node (lf 1482805) (lf 963880278936961096) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 945849391041364010) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522833) (lf 84671925010446) (lf 3522833) (lf 3522833))) (node (node (lf 7969822190145161560200) (lf 9150566932148176764958) (lf 9224444002425929318470) (lf 7969822190145161560200)) (node (lf 12685058221) (lf 93469293944874) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 17248878696) (lf 14832853205) (lf 14832853205)) (node (lf 3424585) (lf 8707745989688981749780) (lf 3424585) (lf 3424585))) (node (node (lf 270367) (lf 837764097012875308) (lf 270367) (lf 270367)) (node (lf 127008023060679) (lf 137449758998540) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551554600) (lf 7453232278088559411208) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506557) (lf 891795197510860822) (lf 3506557) (lf 3506557)))) (node (node (node (lf 92919001391241) (lf 7822122132363240767512) (lf 9224317882944665042980) (lf 92919001391241)) (node (lf 59927477723173) (lf 8043699250522946633782) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 765702107411333156) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389615707) (lf 945863679390810124) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801155093) (lf 918820093407363100) (lf 129753781469226) (lf 46732801155093)) (node (lf 12819292327) (lf 963882477960216652) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 945863684692525124) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 7748398200965493506062) (lf 3391773) (lf 3391773))) (node (node (lf 120407194820747) (lf 7379517376979811090472) (lf 1071967769908330570) (lf 120407194820747)) (node (lf 516153) (lf 882794046778015752) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 17249026170) (lf 14967070927) (lf 14967070927)) (node (lf 3539285) (lf 130851816718356) (lf 3539285) (lf 3539285))) (node (node (lf 99517145063557) (lf 8043744281021662281772) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 891801246435426318) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 8707754990291166740488) (lf 16040943787) (lf 16040943787)) (node (lf 136352529105016) (lf 1044917584841736214) (lf 136352529105016) (lf 136352529105016)))) (node (node (node (lf 24740957921293) (lf 954846692342661144) (lf 107763280150566) (lf 24740957921293)) (node (lf 61026049810471) (lf 900822187572265018) (lf 61026049810471) (lf 61026049810471)) (node (lf 1522266157846528083) (lf 17248321572) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 14020102025498287898684) (lf 1071972167417741324) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 954862087519273109) (lf 8043537107742221467678) (lf 8781560013969997512772) (lf 954862087519273109)) (node (lf 12416622761) (lf 981897975981359182) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195803) (lf 1071965573770756166) (lf 67626341195803) (lf 67626341195803)) (node (lf 3408169) (lf 8707908115977032499214) (lf 3408169) (lf 3408169))) (node (node (lf 85837127663781805736230924) (lf 918826691282436136) (lf 9224435013918372233320) (lf 85837127663781805736230924)) (node (lf 1153025970829459616) (lf 88519813808136) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 2105565) (lf 6124958618387998687240) (lf 2105565) (lf 2105565)) (node (lf 3195245) (lf 9224110709665224228886) (lf 3195245) (lf 3195245))) (node (node (lf 127005875314855) (lf 7600896323561772761134) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296242312) (lf 1125988427059118094) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307833233580) (lf 129751499767816) (lf 130307833233580) (lf 130307833233580)) (node (lf 6346391609265000529936) (lf 7305676349792728727578) (lf 6346391609265000529936) (lf 6346391609265000529936))))) (node (node (node (node (lf 13221666949) (lf 7527055287578597376016) (lf 9224434971037418749978) (lf 13221666949)) (node (lf 128105521160357) (lf 927837189206294574) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 1071945232067444758) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856913457) (lf 1044917583901540364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96217938911371) (lf 6420241642551826022428) (lf 7453367404769078444074) (lf 96217938911371)) (node (lf 3288719377) (lf 1116994970223247418) (lf 3288719377) (lf 3288719377)) (node (lf 8117540287063797563540) (lf 11141390374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3547567) (lf 8707538820807587446798) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 837756400565698590) (lf 8560235114981610897478) (lf 13745439023113)) (node (lf 138001260044443) (lf 117656200806486) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 1157552661676752978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440961) (lf 6272640663966070390804) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614550798350) (lf 7527055302971760164908) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8412670172896167502018) (lf 111061479538700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 8707538817509052563464) (lf 15638257863) (lf 15638257863)) (node (lf 3424633) (lf 7748515298953851863062) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4899151881) (lf 918813497277120528) (lf 7748524313849688014884) (lf 4899151881)) (node (lf 102816082649227) (lf 918833288486420532) (lf 102816082649227) (lf 102816082649227)) (node (lf 52232104534087) (lf 1157536165243994138) (lf 52232104534087) (lf 52232104534087)) (node (lf 13798732086666477617206) (lf 1062940778772611084) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 44531361882121) (lf 7379535384781250838556) (lf 8707773023381373927466) (lf 44531361882121)) (node (lf 11363464596172608667668) (lf 981894677446475848) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 122609976631447) (lf 1071950180607967274) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293461) (lf 8560027918612425900046) (lf 3293461) (lf 3293461))) (node (node (lf 50031738724379) (lf 86869875228702) (lf 8560235117180634153034) (lf 50031738724379)) (node (lf 4228341791) (lf 141296371073032) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 1157555961956515948) (lf 14832803997) (lf 14832803997)) (node (lf 3162443) (lf 8707754996888236507156) (lf 3162443) (lf 3162443))) (node (node (lf 1319071) (lf 7600977387255553949740) (lf 1319071) (lf 1319071)) (node (lf 1035941177416278210) (lf 725162012908371982) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136904835670185) (lf 9224119709167897591816) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473791) (lf 8707773012386257649686) (lf 3473791) (lf 3473791)))) (node (node (node (lf 756688309946753156) (lf 8043492068447412797464) (lf 130852890460196) (lf 756688309946753156)) (node (lf 90673421238059478307602444) (lf 927841587252805686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071978770998018190) (lf 891802896977936420) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523833403) (lf 1044943972181000204) (lf 8523833403) (lf 8523833403))) (node (node (lf 86321931657349) (lf 927827293601644572) (lf 11409473578) (lf 86321931657349)) (node (lf 855785096552431766) (lf 981896877409255500) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384981) (lf 1157555959272161348) (lf 14564384981) (lf 14564384981)) (node (lf 3408159) (lf 93468018163726) (lf 3408159) (lf 3408159))) (node (node (lf 981871590655615114) (lf 7379535391378320605224) (lf 8707908153360427843666) (lf 981871590655615114)) (node (lf 466993) (lf 909815644542287880) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 738665108095467528) (lf 14966972575) (lf 14966972575)) (node (lf 3293535) (lf 7305604289999667413014) (lf 3293535) (lf 3293535))) (node (node (lf 125906229502117) (lf 1116987273641852972) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 945844441963970574) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 8560199052099731406856) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 6346364587667236257808) (lf 1062931983351250966) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 1206988891270283277) (lf 6346391615862070296604) (lf 108862791794726) (lf 1206988891270283277)) (node (lf 61026049777679) (lf 918836586081779770) (lf 61026049777679) (lf 61026049777679)) (node (lf 119860996235458) (lf 765703206922960934) (lf 119860996235458) (lf 119860996235458)) (node (lf 115457138711704186097745982) (lf 15570108428) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1237015) (lf 7527046288075924013086) (lf 8781596042767016542276) (lf 1237015)) (node (lf 16711622825) (lf 1117005965339525198) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 108862456643654) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522857) (lf 129751902421006) (lf 3522857) (lf 3522857))) (node (node (lf 846764701413228692) (lf 9150512894450206359592) (lf 130857722298476) (lf 846764701413228692)) (node (lf 1728707) (lf 88520215609356) (lf 1728707) (lf 1728707)) (node (lf 1153043565163249824) (lf 7748272096877392019464) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3162479) (lf 8707610882799672016918) (lf 3162479) (lf 3162479))) (node (node (lf 126456052383911) (lf 837765196658720814) (lf 126456052383911) (lf 126456052383911)) (node (lf 181424653697099) (lf 909815645347594260) (lf 181424653697099) (lf 181424653697099)) (node (lf 1957999) (lf 137448081276936) (lf 1957999) (lf 1957999)) (node (lf 8043492064049366286352) (lf 7305793443383040573466) (lf 8043492064049366286352) (lf 8043492064049366286352))))) (node (node (node (node (lf 188425) (lf 783705508455759888) (lf 137449289236506) (lf 188425)) (node (lf 1044928033423917192) (lf 9150548926545760272430) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 141297311465494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007735) (lf 82471291109388) (lf 1007735) (lf 1007735))) (node (node (lf 783713206245908618) (lf 8043555121041219354652) (lf 8781532978078582079530) (lf 783713206245908618)) (node (lf 3288670225) (lf 918844282663174216) (lf 3288670225) (lf 3288670225)) (node (lf 990910679573102740) (lf 1125991177113255974) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260685) (lf 9224047654872394416142) (lf 3260685) (lf 3260685))) (node (node (lf 84628054252200188107194376) (lf 8043699237328807100446) (lf 1044943973120802886) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 119855089844314) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 17248698450) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 91269397528596) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 783720900679024684) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 127554154201100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 9224047651573859532808) (lf 15503777959) (lf 15503777959)) (node (lf 3539321) (lf 107762206408726) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926016521) (lf 963849493550907408) (lf 108862657576996) (lf 40134926016521)) (node (lf 1053944579064430763) (lf 1116991672091082804) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 61029271330887) (lf 1157554856941944858) (lf 61029271330887) (lf 61029271330887)) (node (lf 13872528070709319761976) (lf 1125991174495322124) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 82209907429036952849072136) (lf 9150422815860589019164) (lf 8560235099588448108586) (lf 82209907429036952849072136)) (node (lf 12685058197) (lf 1117002667073142856) (lf 12685058197) (lf 12685058197)) (node (lf 8191327264458147414166) (lf 93469293854762) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424537) (lf 9224110705267177717774) (lf 3424537) (lf 3424537))) (node (node (lf 1270064576834273307) (lf 774711502401011752) (lf 945866980341727306) (lf 1270064576834273307)) (node (lf 8523341855) (lf 725164211529007112) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 1157562559026380908) (lf 8523604059) (lf 8523604059)) (node (lf 3293515) (lf 111060607123476) (lf 3293515) (lf 3293515))) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 738678859104550926) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129196200) (lf 765686711362863112) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 981894683016511560) (lf 9224281846451064619030) (lf 981894683016511560) (lf 981894683016511560)))) (node (node (node (lf 900812294652559497) (lf 7600842268271616311320) (lf 137449960325156) (lf 900812294652559497)) (node (lf 1062952877763674276) (lf 963870384137617462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7583965261) (lf 945846092506480676) (lf 7583965261) (lf 7583965261)) (node (lf 16846241978) (lf 108859570569228) (lf 16846241978) (lf 16846241978))) (node (node (lf 117108257235077) (lf 981870488190664732) (lf 8560181070686570725444) (lf 117108257235077)) (node (lf 3825639449) (lf 1117004866096398412) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 141300398473284) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 107761669537806) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 837761898123837480) (lf 9224416987425234813010) (lf 1286173)) (node (lf 1564833) (lf 1044923633363648520) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 945830694041518088) (lf 761945) (lf 761945)) (node (lf 3408225) (lf 6125057705276382412822) (lf 3408225) (lf 3408225))) (node (node (lf 1026919682362613892) (lf 94566456721452) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125705) (lf 1062938032275816462) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 8560235080896750436360) (lf 62129722466349) (lf 62129722466349)) (node (lf 6198808649475800924176) (lf 10067296278) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 3154255887) (lf 7600770212876601507868) (lf 8781596026274342125606) (lf 3154255887)) (node (lf 96218744414351) (lf 8043708259921224646714) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 891803996489564198) (lf 48933972254741) (lf 48933972254741)) (node (lf 1056889) (lf 966668) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 783713204097630238) (lf 129755526299716) (lf 3691192343)) (node (lf 67624193450011) (lf 1117005965742243918) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439131) (lf 945866983227408458) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309867) (lf 137448483930126) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 9150548923247225389096) (lf 15972876398) (lf 1302559)) (node (lf 178125984563269) (lf 88521021014028) (lf 178125984563269) (lf 178125984563269)) (node (lf 1925351) (lf 639585921796259848) (lf 1925351) (lf 1925351)) (node (lf 3342703) (lf 7231889371298733047830) (lf 3342703) (lf 3342703))) (node (node (lf 57727112241189) (lf 900815591442022446) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455051) (lf 1071945231933227028) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826438094895) (lf 945833992576417804) (lf 69826438094895) (lf 69826438094895)) (node (lf 6420223621556246741008) (lf 8707755000186771390490) (lf 6420223621556246741008) (lf 6420223621556246741008)))))) (node (node (node (node (node (lf 1597573) (lf 6862963493724590800912) (lf 8560235090792355086362) (lf 1597573)) (node (lf 101716168335525) (lf 918829989951537198) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634004080183119200394) (lf 891801246972297238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 9932275724) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 43433863667727) (lf 711654511353249820) (lf 129753513033766) (lf 43433863667727)) (node (lf 131403384938639) (lf 963872582355566650) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 1157540564095877158) (lf 119311307530389) (lf 119311307530389)) (node (lf 3252619) (lf 6051207674188580175886) (lf 3252619) (lf 3252619))) (node (node (lf 118209782161559) (lf 8043600158137004769310) (lf 7748542346939895201862) (lf 118209782161559)) (node (lf 16845873339) (lf 116556689277012) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066907) (lf 1071967770646528074) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 8781325800401094754324) (lf 3391797) (lf 3391797))) (node (node (lf 52228882915343) (lf 1116985074618597416) (lf 52228882915343) (lf 52228882915343)) (node (lf 112713432342661) (lf 141298384551948) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 6124994647185017716744) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 8707628897198181531670) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581647) (lf 7527172381168909221904) (lf 8707610890496253411364) (lf 581647)) (node (lf 163830319906859) (lf 1116988373153480750) (lf 163830319906859) (lf 163830319906859)) (node (lf 1062970472097464516) (lf 1157516374034399258) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147447) (lf 747687700647411724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 8043564128240474112028) (lf 8707755008982864412714) (lf 1187857)) (node (lf 1491124) (lf 927851482857455688) (lf 1491124) (lf 1491124)) (node (lf 65426781003799) (lf 1157533967294447658) (lf 65426781003799) (lf 65426781003799)) (node (lf 3440913) (lf 7748326143371455447054) (lf 3440913) (lf 3440913))) (node (node (lf 6789122479188201341064) (lf 954849990877544478) (lf 9224434995226674561094) (lf 6789122479188201341064)) (node (lf 12685107381) (lf 136347898544240) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1157554862176436328) (lf 6241820701) (lf 6241820701)) (node (lf 3342661) (lf 93468420816916) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627843104910) (lf 7527109346167288709164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468220762757857351) (lf 2105356) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 90169080578056) (lf 62129453998121) (lf 62129453998121)) (node (lf 3416479) (lf 8707754997987748134934) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001325701) (lf 6346382606463792283672) (lf 8781596025174830497828) (lf 92919001325701)) (node (lf 24741897609229) (lf 900819988549009462) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439694991) (lf 1157562553523453978) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523849851) (lf 11408850956) (lf 8523849851) (lf 8523849851))) (node (node (lf 1220629) (lf 9150485866255372320796) (lf 127554758180906) (lf 1220629)) (node (lf 11437260579666835849238) (lf 927853681746493516) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401685) (lf 1157533969039278148) (lf 5973401685) (lf 5973401685)) (node (lf 3293467) (lf 7231889366900686536718) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558603) (lf 783718701655769128) (lf 129755928952906) (lf 102814874558603)) (node (lf 12819292319) (lf 1157516372826439688) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 1157562559160598638) (lf 8523603999) (lf 8523603999)) (node (lf 3391829) (lf 127553281785876) (lf 3391829) (lf 3391829))) (node (node (lf 99517413531813) (lf 927836088755142700) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 1157518572252381198) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 882780301674709000) (lf 15906726059) (lf 15906726059)) (node (lf 117660831432790) (lf 8707908120375079010326) (lf 117660831432790) (lf 117660831432790)))) (node (node (node (lf 13624369291) (lf 8043699234030272217112) (lf 765703204037279782) (lf 13624369291)) (node (lf 61026184060971) (lf 100064014860342) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728595) (lf 1071946882073083940) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227553852) (lf 111058593857548) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 117110136283269) (lf 85770363600924) (lf 9224263857341322543172) (lf 117110136283269)) (node (lf 12416639145) (lf 9150548944137946316878) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1044943976006484038) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 8707809036785230168078) (lf 3211559) (lf 3211559))) (node (node (lf 85835946946058649289785356) (lf 900812292772921384) (lf 137453047332946) (lf 85835946946058649289785356)) (node (lf 1515681) (lf 1157555955245629448) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 5534662808028219293704) (lf 2105567) (lf 2105567)) (node (lf 3539297) (lf 8707601875600417259542) (lf 3539297) (lf 3539297))) (node (node (lf 1324087980348211239) (lf 819750797209681966) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044953874296258756) (lf 17248141326) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 127552476479496) (lf 130307900154029) (lf 130307900154029)) (node (lf 8043483056850111528976) (lf 7305658335394219212826) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 11074084997) (lf 8043555114444149587984) (lf 127553684439066) (lf 11074084997)) (node (lf 128105521160359) (lf 927837188266770478) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162635) (lf 1044923634303172630) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407076245678) (lf 891795194289242124) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 96217938927759) (lf 8043537106642709839900) (lf 11141038118) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 9150566947541339553850) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 1157554857747251238) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 7305586271203111387150) (lf 3449251) (lf 3449251))) (node (node (lf 117659959230615) (lf 837756399626174494) (lf 111063962566726) (lf 117659959230615)) (node (lf 12550758555) (lf 981902374967394390) (lf 12550758555) (lf 12550758555)) (node (lf 138003407855771) (lf 111061479899210) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 8559982885914686996500) (lf 3350935) (lf 3350935))) (node (node (lf 86440483642843358226989070) (lf 1116985075021316136) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 125908377247941) (lf 141300398063628) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 7453160220494521352200) (lf 15369543845) (lf 15369543845)) (node (lf 3342711) (lf 9224137731262988501014) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1122313) (lf 900799098767605776) (lf 7305676355290286866468) (lf 1122313)) (node (lf 96218878664843) (lf 1116988373556199470) (lf 96218878664843) (lf 96218878664843)) (node (lf 129757137707204) (lf 891801247240732698) (lf 129757137707204) (lf 129757137707204)) (node (lf 8523800663) (lf 11006148620) (lf 8523800663) (lf 8523800663))) (node (node (lf 26939175854089) (lf 6863008536317934354460) (lf 9224263843047671382058) (lf 26939175854089)) (node (lf 11363464596172608667668) (lf 9150548940839411433544) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119311441748119) (lf 1157540564364312618) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178773) (lf 6125057700878335901710) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 981871588507598878) (lf 13288521798) (lf 1269787)) (node (lf 12685058205) (lf 141302814277665) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 141302814392424) (lf 14832853197) (lf 14832853197)) (node (lf 3457353) (lf 7453376399873705295892) (lf 3457353) (lf 3457353))) (node (node (lf 270365) (lf 837764097147093036) (lf 270365) (lf 270365)) (node (lf 127008023109831) (lf 141304022384652) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598065704) (lf 8707610875103090622472) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3539325) (lf 9224263832052555104278) (lf 3539325) (lf 3539325)))) (node (node (node (lf 110511187435657) (lf 8043483061248158040088) (lf 127554355527716) (lf 110511187435657)) (node (lf 59926403915789) (lf 918834387998048310) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998051014) (lf 1157518573728776228) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615675) (lf 1062957271447273484) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 918820094346887196) (lf 1062942978467528746) (lf 46732801187861)) (node (lf 12819292311) (lf 963882478765523020) (lf 12819292311) (lf 12819292311)) (node (lf 5973385241) (lf 1157540566109143108) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 8560054940210190172174) (lf 3440925) (lf 3440925))) (node (node (lf 120409073901723) (lf 819747498674798632) (lf 13556957258) (lf 120409073901723)) (node (lf 516145) (lf 1157532865501102088) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 137449758998646) (lf 14967070879) (lf 14967070879)) (node (lf 3359063) (lf 9933078548) (lf 3359063) (lf 3359063))) (node (node (lf 125906229469349) (lf 963864885774172204) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 1157533965415399438) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250187) (lf 8781541966586139164680) (lf 16846250187) (lf 16846250187)) (node (lf 13087260796) (lf 9224416954439885979670) (lf 13087260796) (lf 13087260796)))) (node (node (node (lf 42333143965709) (lf 83571340345368) (lf 882796794349125670) (lf 42333143965709)) (node (lf 61027123585067) (lf 9150485882748046737466) (lf 61027123585067) (lf 61027123585067)) (node (lf 120410953392339) (lf 141298250989604) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243729007) (lf 14093533196) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 954862087250813060) (lf 9150341752166807830558) (lf 111063828348996) (lf 954862087250813060)) (node (lf 12416622745) (lf 9150566958536455831630) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694859) (lf 1157555959406379078) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424553) (lf 127552879132686) (lf 3424553) (lf 3424553))) (node (node (lf 103914386186389) (lf 918826691416653864) (lf 15570223208) (lf 103914386186389)) (node (lf 1614019) (lf 141296371941384) (lf 1614019) (lf 1614019)) (node (lf 1810593) (lf 6272532570977943535624) (lf 1810593) (lf 1810593)) (node (lf 3244397) (lf 6272640665065582018582) (lf 3244397) (lf 3244397))) (node (node (lf 127005875364007) (lf 8043618181331607306286) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1157562552718147598) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 1062924286769856520) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 6862900443329807499280) (lf 7748398207562563272730) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 13221798021) (lf 7600842263873569800208) (lf 130852219371546) (lf 13221798021)) (node (lf 128104447385737) (lf 954858786031042606) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 10805755926) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991998988336) (lf 1062931982679457804) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113810124955787) (lf 6862963500321660567580) (lf 7748515309948968140842) (lf 113810124955787)) (node (lf 7583703087) (lf 102263038017594) (lf 7583703087) (lf 7583703087)) (node (lf 990910679573217428) (lf 17248337958) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3383707) (lf 8781325797102559870990) (lf 3383707) (lf 3383707))) (node (node (lf 31337759285257) (lf 7600959365160463040542) (lf 8781596043866528170054) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 1117010363788755030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1062964971585765458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473729) (lf 7231871355800711905300) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614550765582) (lf 7600842279266732589100) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7822338331541218279556) (lf 141300800765964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 8781325793804024987656) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 8560172038198548529174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899282953) (lf 8043708236831480463376) (lf 8560181053094384680996) (lf 4899282953)) (node (lf 129205167055019) (lf 927840487741177908) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 945844442769276954) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259417144) (lf 1071947978161569804) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 44533509398537) (lf 7527109337371195686940) (lf 8781559999676346351658) (lf 44533509398537)) (node (lf 12416622757) (lf 9150566955237920948296) (lf 12416622757) (lf 12416622757)) (node (lf 118211661586583) (lf 1157555957527330858) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326229) (lf 8781388847497343172622) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 1116979577463177246) (lf 8707809069770579001418) (lf 50031738740763)) (node (lf 8523341883) (lf 725157614459142152) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 17248911468) (lf 14832738461) (lf 14832738461)) (node (lf 3195211) (lf 8781541973183208931348) (lf 3195211) (lf 3195211))) (node (node (lf 1319069) (lf 7822338316140471222316) (lf 1319069) (lf 1319069)) (node (lf 1035945575462789314) (lf 1157507577135939598) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425608) (lf 7748398197666958622728) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506559) (lf 8781559988681230073878) (lf 3506559) (lf 3506559)))) (node (node (node (lf 900803498022609028) (lf 6715371531134182948888) (lf 1071946879187402788) (lf 900803498022609028)) (node (lf 130303739125925) (lf 954863185017077814) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 1157533966891794468) (lf 5436465225) (lf 5436465225)) (node (lf 69827243499579) (lf 1062958370958917644) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99516339658901) (lf 7896161312436369653788) (lf 137450362978346) (lf 99516339658901)) (node (lf 3825655861) (lf 1117004865827897420) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 13154656324) (lf 14564384969) (lf 14564384969)) (node (lf 3490079) (lf 765690009897746446) (lf 3490079) (lf 3490079))) (node (node (lf 981886983952629915) (lf 8043618178033072422952) (lf 8781695129655400267858) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 1157536164036034568) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 747672307484426248) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 7748326147769501958166) (lf 3318163) (lf 3318163))) (node (node (lf 810742502202318980) (lf 94566322405420) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128106595147973) (lf 1157540562485264398) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 111059801817096) (lf 1941613) (lf 1941613)) (node (lf 6420151563962208682000) (lf 9224434968838395494422) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 1207006484530069517) (lf 6715326497336932417564) (lf 111061815083046) (lf 1207006484530069517)) (node (lf 61027123585039) (lf 918836586887086138) (lf 61027123585039) (lf 61027123585039)) (node (lf 119861130453186) (lf 1157518573862993958) (lf 119861130453186) (lf 119861130453186)) (node (lf 2105473) (lf 15838576652) (lf 2105473) (lf 2105473))) (node (node (lf 2080579607) (lf 7379481342685233922078) (lf 115461874925636) (lf 2080579607)) (node (lf 1531963) (lf 113258020077646) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 141300532691014) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162411) (lf 130851414065166) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084564) (lf 927833890671411240) (lf 15838658668) (lf 990879889489084564)) (node (lf 1613893) (lf 141296773742604) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 8559928836122088685576) (lf 1892581) (lf 1892581)) (node (lf 3211631) (lf 91269531746326) (lf 3211631) (lf 3211631))) (node (node (lf 126456052433063) (lf 7600959373956556062766) (lf 126456052433063) (lf 126456052433063)) (node (lf 181425459003467) (lf 945844442366623764) (lf 181425459003467) (lf 181425459003467)) (node (lf 69826572574799) (lf 1125974681821560840) (lf 69826572574799) (lf 69826572574799)) (node (lf 711647913478176784) (lf 107762474844186) (lf 711647913478176784) (lf 711647913478176784))))) (node (node (node (node (lf 319497) (lf 819734305474789392) (lf 6272640672762163413028) (lf 319497)) (node (lf 1044936279962468488) (lf 963865986091106350) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114897932) (lf 1125988427595989014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974931) (lf 1125982378402168844) (lf 974931) (lf 974931))) (node (node (lf 927828394321764490) (lf 774704906270769180) (lf 107763548586026) (lf 927828394321764490)) (node (lf 7583703081) (lf 918844283602698312) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 1157562554328760358) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 6125012664882062114830) (lf 3293453) (lf 3293453))) (node (node (lf 84122774184073) (lf 918821193724297246) (lf 9224416980828165046342) (lf 84122774184073)) (node (lf 8389107765) (lf 119855224062042) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 115459526410322) (lf 6241869909) (lf 6241869909)) (node (lf 3178821) (lf 747678909923115028) (lf 3178821) (lf 3178821))) (node (node (lf 122606218043535) (lf 783720901484331052) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 141302814277644) (lf 1630279) (lf 1630279)) (node (lf 1071984270166769830) (lf 7305604282303086018568) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3187075) (lf 882787998256103446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 79173293834256) (lf 111061680865316) (lf 40134926082057)) (node (lf 1053937981860438154) (lf 98964503232564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 61028197523471) (lf 1157555956453589018) (lf 61028197523471) (lf 61028197523471)) (node (lf 140754200363224) (lf 891806189405683724) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 82209907429036952849055752) (lf 837755300919853084) (lf 8707809052178392956970) (lf 82209907429036952849055752)) (node (lf 12148056213) (lf 1117002667207360584) (lf 12148056213) (lf 12148056213)) (node (lf 999917878962176150) (lf 141298653642794) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3473689) (lf 6272640660667535507470) (lf 3473689) (lf 3473689))) (node (node (lf 1270064576834289691) (lf 7379481348182792060968) (lf 8707908148962381332554) (lf 1270064576834289691)) (node (lf 12819325111) (lf 1157509775756574728) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 17248927854) (lf 6376087583) (lf 6376087583)) (node (lf 3342667) (lf 8560235087493820203028) (lf 3342667) (lf 3342667))) (node (node (lf 29140078370853) (lf 918828890305691692) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 1157515273717448718) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020815994978472) (lf 7305793433487435923464) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 109964250038344) (lf 8560235088593331830806) (lf 109964250038344) (lf 109964250038344)))) (node (node (node (lf 10403045515) (lf 783709906502271000) (lf 1125990074984349732) (lf 10403045515)) (node (lf 129753983303844) (lf 981884782781349942) (lf 129753983303844) (lf 129753983303844)) (node (lf 5436448785) (lf 1157540563961659428) (lf 5436448785) (lf 5436448785)) (node (lf 16846110906) (lf 1126008766681628684) (lf 16846110906) (lf 16846110906))) (node (node (lf 117110136316053) (lf 9150566931048665137180) (lf 8707755023276515573828) (lf 117110136316053)) (node (lf 8120639541) (lf 1117004866230616140) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 1157562556342026308) (lf 16711885013) (lf 16711885013)) (node (lf 3260709) (lf 7748524301755060109326) (lf 3260709) (lf 3260709))) (node (node (lf 15944730714125) (lf 7600959370658021179432) (lf 129756465823826) (lf 15944730714125)) (node (lf 2105535) (lf 1157552656710696968) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 1071931485486940168) (lf 729169) (lf 729169)) (node (lf 3440993) (lf 7231862349700968775702) (lf 3440993) (lf 3440993))) (node (node (lf 1026919682631049348) (lf 7600869301964008489006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147913) (lf 1157554856136638478) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 8707809033486695284744) (lf 68726792233005) (lf 68726792233005)) (node (lf 6420169578360718196752) (lf 137449020801046) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 25840603766799) (lf 7822131141761518780444) (lf 115459861659686) (lf 25840603766799)) (node (lf 131403384971431) (lf 927843785336537146) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762089264516544363790356) (lf 1157533967026012198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1056881) (lf 16778215436) (lf 1056881) (lf 1056881))) (node (node (lf 47832447000599) (lf 783713205037154334) (lf 9224434994127162933316) (lf 47832447000599)) (node (lf 67623924883483) (lf 113258154393678) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139083) (lf 1157540566511796298) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326251) (lf 6272568606372032331796) (lf 3326251) (lf 3326251))) (node (node (lf 17044242358287) (lf 963862687690440744) (lf 137454926381166) (lf 17044242358287)) (node (lf 178126521434181) (lf 141297579147276) (lf 178126521434181) (lf 178126521434181)) (node (lf 1892547) (lf 9224011622776840503304) (lf 1892547) (lf 1892547)) (node (lf 3375473) (lf 7305676347593705472022) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241161) (lf 7822338317239982850094) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221707) (lf 1157555956050935828) (lf 120410282221707) (lf 120410282221707)) (node (lf 1648386740367253582) (lf 9529573388) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 7527028265980833103888) (lf 8781541976481743814682) (lf 7527028265980833103888) (lf 7527028265980833103888)))))) (node (node (node (node (node (lf 1597579) (lf 7379472327789397770256) (lf 8707809043382299934746) (lf 1597579)) (node (lf 92919941079177) (lf 7822347324439237607470) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058123378647646346) (lf 1157533965952270358) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407344877742) (lf 738672804676943884) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87420906365067) (lf 711654511487467548) (lf 1062940779444273190) (lf 87420906365067)) (node (lf 855780147877691534) (lf 963872583160873018) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785989) (lf 1044926383820439590) (lf 121510330785989) (lf 121510330785989)) (node (lf 3318163) (lf 6124994650483552600078) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 819742002056183838) (lf 8560199086184591867974) (lf 118209782210711)) (node (lf 12819325099) (lf 981902374027870294) (lf 12819325099) (lf 12819325099)) (node (lf 138003676356811) (lf 1157555959674814538) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424565) (lf 82473304375316) (lf 3424565) (lf 3424565))) (node (node (lf 52231030431771) (lf 92367299149864) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377215173) (lf 93469293232140) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 6272568599774962565128) (lf 15638241445) (lf 15638241445)) (node (lf 3506545) (lf 8781415873493153955862) (lf 3506545) (lf 3506545)))) (node (node (node (lf 319511) (lf 7600959357463881646096) (lf 91270471270436) (lf 319511)) (node (lf 163831125213227) (lf 95665834033198) (lf 163831125213227) (lf 163831125213227)) (node (lf 120960038027460) (lf 765700457674129434) (lf 120960038027460) (lf 120960038027460)) (node (lf 69827109511255) (lf 891802890870751244) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9346855575561) (lf 783712104586002460) (lf 8781541985277836836906) (lf 9346855575561)) (node (lf 1523892) (lf 954873079682203720) (lf 1523892) (lf 1523892)) (node (lf 65426780905495) (lf 909820594022334506) (lf 65426780905495) (lf 65426780905495)) (node (lf 3457297) (lf 8559982882616152113166) (lf 3457297) (lf 3457297))) (node (node (lf 7969822190145161576596) (lf 8043744273325080887326) (lf 130855172161606) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 8456732784) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1071984265468428392) (lf 8389369933) (lf 8389369933)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439))) (node (node (lf 8191210140627843072142) (lf 7600896322462261133356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118211393167559) (lf 10805493772) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 738665113598590984) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441021) (lf 8781541974282720559126) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187370117) (lf 6862891440528599253016) (lf 115459727441956) (lf 110511187370117)) (node (lf 59926403964965) (lf 9150485880549023481910) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 747687708901818404) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827377979483) (lf 93466407550988) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 7600977378459460927516) (lf 1044928579958013994) (lf 29139004497941)) (node (lf 12416639143) (lf 954875278705459276) (lf 12416639143) (lf 12416639143)) (node (lf 8120901719) (lf 909834887673495620) (lf 8120901719) (lf 8120901719)) (node (lf 3326235) (lf 7305676343195658960910) (lf 3326235) (lf 3326235))) (node (node (lf 120407060603019) (lf 9150368779262130241576) (lf 1062960570653573194) (lf 120407060603019)) (node (lf 12819226783) (lf 765700456466169864) (lf 12819226783) (lf 12819226783)) (node (lf 105785658223678075989245982) (lf 1319030) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424597) (lf 129752305074196) (lf 3424597) (lf 3424597))) (node (node (lf 95119098552453) (lf 927836089560449068) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 882794047180668942) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 7453376393276635529224) (lf 16846282987) (lf 16846282987)) (node (lf 119859854688346) (lf 8781695096670051434518) (lf 119859854688346) (lf 119859854688346)))) (node (node (node (lf 13624500363) (lf 918817895323631640) (lf 9224137740059081523238) (lf 13624500363)) (node (lf 34637770743847) (lf 7896107285733515526202) (lf 34637770743847) (lf 34637770743847)) (node (lf 50033618231379) (lf 1157555957124677668) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227422780) (lf 1044950569250865164) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 810733705035423876) (lf 1116978477951549468) (lf 7748542345840383574084) (lf 810733705035423876)) (node (lf 12416639129) (lf 963883578277150798) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905947) (lf 1157552660871446598) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 8781596013080202592270) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663781805736280084) (lf 900812292907139112) (lf 129757942218856) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 10805641224) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 5682236760618164142088) (lf 1826977) (lf 1826977)) (node (lf 3211625) (lf 90170020102166) (lf 3211625) (lf 3211625))) (node (node (lf 100617059377319) (lf 9150404811357684154414) (lf 100617059377319) (lf 100617059377319)) (node (lf 972888033719779464) (lf 88520216461326) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 1044909888260341768) (lf 130307497500845) (lf 130307497500845)) (node (lf 702640715162943504) (lf 8707610884998695272474) (lf 702640715162943504) (lf 702640715162943504))))) (node (node (node (node (lf 13221568645) (lf 774698309201002512) (lf 129752707727386) (lf 13221568645)) (node (lf 128104447402121) (lf 9150512897748741242926) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 1157552657650221078) (lf 59928551710789) (lf 59928551710789)) (node (lf 1076488969238724782) (lf 909809593067159564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 113810124972175) (lf 9150341751067296202780) (lf 137450094542886) (lf 113810124972175)) (node (lf 1071961176664227982) (lf 981886981670387770) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 1071947981584711718) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 7453160223793056235534) (lf 3482023) (lf 3482023))) (node (node (lf 117659959279767) (lf 9150422816960100646942) (lf 909835984299442246) (lf 117659959279767)) (node (lf 16845856939) (lf 1117010363386036310) (lf 16845856939) (lf 16845856939)) (node (lf 138003407790235) (lf 141300801126474) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375425) (lf 8781343814799604269076) (lf 3375425) (lf 3375425))) (node (node (lf 86441664234464075638292494) (lf 92367433465896) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111747289221) (lf 108862456250380) (lf 117111747289221) (lf 117111747289221)) (node (lf 1062977070777794724) (lf 7748308125674411048968) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375481) (lf 7305793441184017317910) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1677860873) (lf 7600977371862391160848) (lf 93469494558756) (lf 1677860873)) (node (lf 102815948431499) (lf 95665968349230) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 1157533966220705818) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 765703198936973324) (lf 8523800631) (lf 8523800631))) (node (node (lf 44531361898505) (lf 7379517370382741323804) (lf 7748542331546732412970) (lf 44531361898505)) (node (lf 1387141674337476644) (lf 963880279742267464) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 119311441649815) (lf 1157552658992398378) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227925) (lf 7453223274187839537166) (lf 3227925) (lf 3227925))) (node (node (lf 32437673631771) (lf 981871588641816606) (lf 137452242026566) (lf 32437673631771)) (node (lf 4228341815) (lf 2105377) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 1126027460996972648) (lf 14832853149) (lf 14832853149)) (node (lf 3490121) (lf 7748524305053594992660) (lf 3490121) (lf 3490121))) (node (node (lf 270361) (lf 7527172396562072010796) (lf 270361) (lf 270361)) (node (lf 8486466157489772093634) (lf 725160913396727822) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608430249) (lf 91268592222216) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359103) (lf 7748542320551616135190) (lf 3359103) (lf 3359103)))) (node (node (node (lf 110512261177481) (lf 6862900447727854010392) (lf 129753378816036) (lf 110512261177481)) (node (lf 59927477723149) (lf 7896134305132256542774) (lf 59927477723149) (lf 59927477723149)) (node (lf 999912930287337614) (lf 882795697723179044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727731871803) (lf 909835981346619404) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1243022086335823893) (lf 8043708243428550230044) (lf 130853293113386) (lf 1243022086335823893)) (node (lf 12282290327) (lf 981896876469731404) (lf 12282290327) (lf 12282290327)) (node (lf 8120901705) (lf 1157552660737228868) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 8707628892800135020558) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868939) (lf 9150404808059149271080) (lf 137452510462026) (lf 120409073868939)) (node (lf 499769) (lf 891801246032773128) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 141304022384758) (lf 14967038159) (lf 14967038159)) (node (lf 3359067) (lf 137448886583316) (lf 3359067) (lf 3359067))) (node (node (lf 125905424130181) (lf 963864886579478572) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485877768) (lf 909815644944941070) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 108860778528776) (lf 16846250155) (lf 16846250155)) (node (lf 5756068777307456864272) (lf 8781713111068560949270) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 42334217707533) (lf 1116976278928293912) (lf 9224254833649393369126) (lf 42334217707533)) (node (lf 61026049810447) (lf 7600977394952135344186) (lf 61026049810447) (lf 61026049810447)) (node (lf 981902380739748034) (lf 1125990077601628196) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827243663455) (lf 1062977062656868364) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 954862087519248516) (lf 6420241643651337650206) (lf 8560235113882099269700) (lf 954862087519248516)) (node (lf 16711622837) (lf 981897976786665550) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 13288874054) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457321) (lf 1044913186795225102) (lf 3457321) (lf 3457321))) (node (node (lf 121508719730843) (lf 7896134297435675148328) (lf 137454523727976) (lf 121508719730843)) (node (lf 1630403) (lf 1125988426656464904) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 7231763262812585050120) (lf 2105561) (lf 2105561)) (node (lf 3309933) (lf 7231871356900223533078) (lf 3309933) (lf 3309933))) (node (node (lf 100067236446375) (lf 837765195719196718) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081294923) (lf 765700457271476244) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307833036972) (lf 1071931486024613896) (lf 130307833036972) (lf 130307833036972)) (node (lf 7379409277394614468624) (lf 8707628899397204787226) (lf 7379409277394614468624) (lf 7379409277394614468624))))) (node (node (node (node (lf 882795696851320965) (lf 8043564121643404345360) (lf 1071941381629263898) (lf 882795696851320965)) (node (lf 828755251310133384) (lf 8043744282121173909550) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458639373) (lf 17248206870) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991730552880) (lf 1071939182068416524) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198697611) (lf 7379472334386467536924) (lf 8560172049193664806954) (lf 113811198697611)) (node (lf 3288702993) (lf 1116994970625966138) (lf 3288702993) (lf 3288702993)) (node (lf 972894631594852500) (lf 91270270599206) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178765) (lf 82472901722126) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210772) (lf 9150485867354883948574) (lf 115462009143366) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 117656200904790) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 1157554860700041298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506497) (lf 8560036929110215540756) (lf 3506497) (lf 3506497))) (node (node (lf 87421577519247) (lf 7822203208151649861676) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 115459526115340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 82472499068936) (lf 16040911047) (lf 16040911047)) (node (lf 3473785) (lf 8707745990788493377558) (lf 3473785) (lf 3473785)))) (node (node (node (lf 22541666230281) (lf 927820696531877904) (lf 8707755005684329529380) (lf 22541666230281)) (node (lf 129204361715851) (lf 954862085505450036) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 1157540563290570778) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259286072) (lf 11140382732) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 82208726765350394861289480) (lf 8043618171436002656284) (lf 111062083518506) (lf 82208726765350394861289480)) (node (lf 12416622741) (lf 109959485194312) (lf 12416622741) (lf 12416622741)) (node (lf 122609976533143) (lf 11409825834) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375385) (lf 90169483231246) (lf 3375385) (lf 3375385))) (node (node (lf 1270046982769180699) (lf 86869875327006) (lf 8781596046065551425610) (lf 1270046982769180699)) (node (lf 4228309023) (lf 1157506477221642248) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 141303082827884) (lf 6376087639) (lf 6376087639)) (node (lf 3244363) (lf 108861583835156) (lf 3244363) (lf 3244363))) (node (node (lf 1319065) (lf 8043699245025388494892) (lf 1319065) (lf 1319065)) (node (lf 1035945575865442498) (lf 725164211931660302) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 8560054936911655288840) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 981891931620196380) (lf 111060741341206) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 900812294115631236) (lf 6420241640352802766872) (lf 9224443983734231646244) (lf 900812294115631236)) (node (lf 130304812884133) (lf 8043744286519220420662) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 909817295487451172) (lf 7583965263) (lf 7583965263)) (node (lf 138004481663163) (lf 1071965570347876364) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 117108525703317) (lf 8043735265026314502172) (lf 7453376426261984362564) (lf 117108525703317)) (node (lf 3825655833) (lf 112158508449868) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 17248583748) (lf 16711885015) (lf 16711885015)) (node (lf 3178789) (lf 9224137726864941989902) (lf 3178789) (lf 3178789))) (node (node (lf 981886983818403978) (lf 837761897184313384) (lf 127557442535506) (lf 981886983818403978)) (node (lf 1564861) (lf 945844441561317384) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 891787497707765768) (lf 778329) (lf 778329)) (node (lf 3342687) (lf 8707556839604143472662) (lf 3342687) (lf 3342687))) (node (node (lf 1026919682631073957) (lf 94566456623148) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 110514274869385) (lf 1044923633766301710) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 909801899438981128) (lf 68727060930637) (lf 68727060930637)) (node (lf 7526956208386795044880) (lf 130851950936086) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 1207006484530167821) (lf 6862900449926877265948) (lf 909818392113397798) (lf 1207006484530167821)) (node (lf 91277957943850287122137102) (lf 918836587021303866) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 882796797234806822) (lf 1744981) (lf 1744981)) (node (lf 1056895) (lf 129750291808268) (lf 1056895) (lf 1056895))) (node (node (lf 30238650343447) (lf 7600842271570151194654) (lf 945863681806843972) (lf 30238650343447)) (node (lf 33539064422427) (lf 113258154295374) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439179) (lf 1126008769299300422) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195179) (lf 9224443971639603740686) (lf 3195179) (lf 3195179))) (node (node (lf 990895282853224602) (lf 954855487496159272) (lf 137454792163436) (lf 990895282853224602)) (node (lf 46734412161093) (lf 141297176444940) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 8781289765007005958152) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 747680009434742806) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 900815590502498350) (lf 1384489) (lf 1384489)) (node (lf 181425459019851) (lf 1157552657516003348) (lf 181425459019851) (lf 181425459019851)) (node (lf 69826572574767) (lf 675618010907656204) (lf 69826572574767) (lf 69826572574767)) (node (lf 711647914417700880) (lf 7748524308352129875994) (lf 711647914417700880) (lf 711647914417700880))))) (node (node (node (node (lf 581641) (lf 7527109330774125920272) (lf 7231871364596804927524) (lf 581641)) (node (lf 1044936279962452104) (lf 963865986225324078) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793849541) (lf 1157562553255018518) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007699) (lf 891797393312530444) (lf 1007699) (lf 1007699))) (node (node (lf 927837190414786698) (lf 6862972507520915324956) (lf 7453376411968333201450) (lf 927837190414786698)) (node (lf 7583703057) (lf 7896134315027861192776) (lf 7583703057) (lf 7583703057)) (node (lf 52232641470535) (lf 882798996258062378) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326221) (lf 6272586617472006963214) (lf 3326221) (lf 3326221))) (node (node (lf 119307280507017) (lf 8043708244528061857822) (lf 8781713137456840015942) (lf 119307280507017)) (node (lf 4094009373) (lf 1117012562812010586) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 141301337997394) (lf 8389369947) (lf 8389369947)) (node (lf 3195205) (lf 9224119715764967358484) (lf 3195205) (lf 3195205))) (node (node (lf 7010483411371519295630) (lf 783720901618548780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 47834058006599) (lf 141303082745868) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 84671522357256) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 9224254824853300346902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 84122371432581) (lf 1116971880881782800) (lf 909817292601770020) (lf 84122371432581)) (node (lf 1053944578930204810) (lf 8043618185729653817398) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 122609439695047) (lf 10805788698) (lf 122609439695047) (lf 122609439695047)) (node (lf 140754200232120) (lf 945849385739436044) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10738606222) (lf 837755301054070812) (lf 8781596028473365381162) (lf 10738606222)) (node (lf 846777897163456660) (lf 109959619510344) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 972895731106496662) (lf 1125993376136511530) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3490073) (lf 91268994875406) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769739) (lf 7527055300772736909352) (lf 8781695125257353756746) (lf 87421711769739)) (node (lf 12819325103) (lf 738678858701897736) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 130852689199214) (lf 8523604055) (lf 8523604055)) (node (lf 3391821) (lf 8707809040083765051412) (lf 3391821) (lf 3391821))) (node (node (lf 160531650773029) (lf 918828890439909420) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259987013) (lf 747686058359308302) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 7748515291257270468616) (lf 16040960235) (lf 16040960235)) (node (lf 112163273293900) (lf 8707809041183276679190) (lf 112163273293900) (lf 112163273293900)))) (node (node (node (lf 11476787339) (lf 7527091320773662916632) (lf 7231889380094826070054) (lf 11476787339)) (node (lf 129754989961386) (lf 1116992771199991862) (lf 129754989961386) (lf 129754989961386)) (node (lf 7583965257) (lf 1044925284308811812) (lf 7583965257) (lf 7583965257)) (node (lf 138004414546106) (lf 945866977925742604) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 99516339626117) (lf 981870488995971100) (lf 8781541999571487998020) (lf 99516339626117)) (node (lf 8120639529) (lf 112158642765900) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 1157536168196784198) (lf 14564368537) (lf 14564368537)) (node (lf 3309861) (lf 108861181181966) (lf 3309861) (lf 3309861))) (node (node (lf 33537051025421) (lf 7896107275837910876200) (lf 130855977467986) (lf 33537051025421)) (node (lf 1548473) (lf 1062938031873163272) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 9126903816) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473761) (lf 7453223278585886048278) (lf 3473761) (lf 3473761))) (node (node (lf 1368103) (lf 810743598894448686) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 1071945231530573838) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441600868396) (lf 8781596009781667708936) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 6862891436130552741904) (lf 1125982378402955286) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 43432789811215) (lf 8043492070646436053020) (lf 127554489745446) (lf 43432789811215)) (node (lf 105015105904783) (lf 927843786141843514) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544200349672429731860) (lf 909818394999078950) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2105593) (lf 5682263785514463297550) (lf 2105593) (lf 2105593))) (node (node (lf 3691241495) (lf 810734802801426462) (lf 130855037943876) (lf 3691241495)) (node (lf 11585104751533025091610) (lf 1117009263874408532) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003542139035) (lf 1157552661139882058) (lf 138003542139035) (lf 138003542139035)) (node (lf 3391789) (lf 7305586274501646270484) (lf 3391789) (lf 3391789))) (node (node (lf 34636696870935) (lf 981877085260431400) (lf 1126030756914577518) (lf 34636696870935)) (node (lf 178126521466949) (lf 90170758299660) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925315) (lf 6124985639985762959368) (lf 1925315) (lf 1925315)) (node (lf 3408241) (lf 7453250300183650320406) (lf 3408241) (lf 3408241))) (node (node (lf 57727112224777) (lf 918829989012013102) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439435) (lf 17248190484) (lf 120410416439435) (lf 120410416439435)) (node (lf 1648379043718479918) (lf 675621309442588684) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 8043537100045640073232) (lf 108861986488346) (lf 8043537100045640073232) (lf 8043537100045640073232)))))) (node (node (node (node (node (lf 13020250244) (lf 7527046280379342618640) (lf 8781596019677272358938) (lf 13020250244)) (node (lf 128104447402149) (lf 7896134300734210031662) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478159274122) (lf 909815645481811990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 765694402843820044) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 96216999387275) (lf 6862945485923151052828) (lf 9224434977634488516646) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 963872583295090746) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 1157552658723962918) (lf 121510330785941) (lf 121510330785941)) (node (lf 3350935) (lf 6272568603073497448462) (lf 3350935) (lf 3350935))) (node (node (lf 100066162573463) (lf 7379535385880762466334) (lf 8707773038774536716358) (lf 100066162573463)) (node (lf 12819325083) (lf 9150566962934502342742) (lf 12819325083) (lf 12819325083)) (node (lf 138003407855819) (lf 13557309514) (lf 138003407855819) (lf 138003407855819)) (node (lf 3359031) (lf 675621315885056020) (lf 3359031) (lf 3359031))) (node (node (lf 34636696838159) (lf 92367433367592) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111478853765) (lf 141298653020172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 7231799291609604079624) (lf 15906676933) (lf 15906676933)) (node (lf 3539313) (lf 93468555034646) (lf 3539313) (lf 3539313)))) (node (node (node (lf 581655) (lf 7896107262643771342864) (lf 747687706016137252) (lf 581655)) (node (lf 163831125229611) (lf 95665968250926) (lf 163831125229611) (lf 163831125229611)) (node (lf 129756131049668) (lf 1157518573057687578) (lf 129756131049668) (lf 129756131049668)) (node (lf 69827109511223) (lf 945846087204503564) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 26939175854093) (lf 783712105525526556) (lf 108863060230186) (lf 26939175854093)) (node (lf 1523894) (lf 8043744296414825070664) (lf 1523894) (lf 1523894)) (node (lf 103366625961301253300994070) (lf 1157536166317735978) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3490065) (lf 8781343811501069385742) (lf 3490065) (lf 3490065))) (node (node (lf 7969822190145161576584) (lf 981871587702292510) (lf 1071965570885075014) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 136347898577016) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 1157555961688080488) (lf 8389369885) (lf 8389369885)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 17247944716) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068098088) (lf 6272640657369000624136) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473789) (lf 108861718052886) (lf 3473789) (lf 3473789)))) (node (node (node (lf 110512261111941) (lf 7526974227183351070744) (lf 945846089620799524) (lf 110512261111941)) (node (lf 59926403964941) (lf 900819989488533558) (lf 59926403964941) (lf 59926403964941)) (node (lf 122609439662223) (lf 1157516374705487908) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827377979451) (lf 891820483057057804) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 8043699236229295472668) (lf 8781713122063677227050) (lf 46731190542357)) (node (lf 12416639127) (lf 954875279510765644) (lf 12416639127) (lf 12416639127)) (node (lf 5973385289) (lf 1157536168062566468) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 7453250295785603809294) (lf 3375389) (lf 3375389))) (node (node (lf 102815008776331) (lf 783718702595293224) (lf 130855440597066) (lf 102815008776331)) (node (lf 516157) (lf 1157518571849728008) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 2105462) (lf 14967070935) (lf 14967070935)) (node (lf 3473749) (lf 9224434967738883866644) (lf 3473749) (lf 3473749))) (node (node (lf 125905692598437) (lf 927836089694666796) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745221) (lf 1157532865903755278) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 7748524298456525225992) (lf 16040943819) (lf 16040943819)) (node (lf 13087260784) (lf 127553416003606) (lf 13087260784) (lf 13087260784)))) (node (node (node (lf 909820593553129611) (lf 927825094578389016) (lf 8707745999584586399782) (lf 909820593553129611)) (node (lf 25841409253391) (lf 8043681238323460374586) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107603027) (lf 11007172644) (lf 6107603027) (lf 6107603027)) (node (lf 114852675792889672121417788) (lf 1062964968028782604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 954848893111279748) (lf 85770363699228) (lf 8560199085085080240196) (lf 954848893111279748)) (node (lf 16711622839) (lf 963883578411368526) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1157554859894734918) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 115458251046926) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 918826690477129768) (lf 1062977063327989864) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 17248092168) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 6051171642093026263048) (lf 1810649) (lf 1810649)) (node (lf 3178861) (lf 738672810179985430) (lf 3178861) (lf 3178861))) (node (node (lf 127005338443943) (lf 819750798149206062) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044953874296258696) (lf 141296774594574) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307833233612) (lf 9224416946743304585224) (lf 130307833233612) (lf 130307833233612)) (node (lf 6198817656675055681552) (lf 91269800181786) (lf 6198817656675055681552) (lf 6198817656675055681552))))) (node (node (node (node (lf 11074183301) (lf 7379481334988652527632) (lf 1062934182374506522) (lf 11074183301)) (node (lf 101716168319113) (lf 927837189072076846) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 1157554856673509398) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 945838390622994444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113811198713999) (lf 756690507761254428) (lf 7305793452179133595690) (lf 113811198713999)) (node (lf 3288719405) (lf 981886981804605498) (lf 3288719405) (lf 3288719405)) (node (lf 990910679573217476) (lf 1157555957258895398) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3514795) (lf 8559964868217642598414) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 837756400431480862) (lf 9224281872839343685702) (lf 1253401)) (node (lf 16845856923) (lf 117656066588758) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675210) (lf 1157562556744679498) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408193) (lf 6125057704176870785044) (lf 3408193) (lf 3408193))) (node (node (lf 86441664369572614550798358) (lf 6862972516317008347180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840311429) (lf 141300532297740) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 8559964864919107715080) (lf 16040927463) (lf 16040927463)) (node (lf 3408249) (lf 7453367393773962166294) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4899086345) (lf 8043699229632225706000) (lf 107763145932836) (lf 4899086345)) (node (lf 129205167038635) (lf 819754096684089396) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523139655) (lf 909815645750247450) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826975031351) (lf 882796790993436684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175837705) (lf 819740902544556060) (lf 8560199070791429079082) (lf 26939175837705)) (node (lf 1387141674337476628) (lf 963880279876485192) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 122609976631495) (lf 1157554858015686698) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277077) (lf 7748371179367729233934) (lf 3277077) (lf 3277077))) (node (node (lf 50029859676187) (lf 86869741010974) (lf 1126008766682021958) (lf 50029859676187)) (node (lf 4228341807) (lf 88519812939784) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 1157562558757945448) (lf 14832804045) (lf 14832804045)) (node (lf 3539273) (lf 8560181044298291658772) (lf 3539273) (lf 3539273))) (node (node (lf 270353) (lf 900814490990870572) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 1157506477624295438) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 128108474212521) (lf 747672312853348360) (lf 128108474212521) (lf 128108474212521)) (node (lf 3383707) (lf 8560199059796312801302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261243017) (lf 7526983234382605828120) (lf 1062939679932645412) (lf 110512261243017)) (node (lf 90671650296583557193433100) (lf 9150512902146787754038) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978770998050958) (lf 1157532867380150308) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523833435) (lf 945864778902454284) (lf 8523833435) (lf 8523833435))) (node (node (lf 1243039680132513813) (lf 927827292662120476) (lf 1071950177722286122) (lf 1243039680132513813)) (node (lf 105015642742935) (lf 981896877275037772) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 1157554859760517188) (lf 8120901657) (lf 8120901657)) (node (lf 3359007) (lf 8781415869095107444750) (lf 3359007) (lf 3359007))) (node (node (lf 837756402579759242) (lf 819747499614322728) (lf 1126010965705277514) (lf 837756402579759242)) (node (lf 499745) (lf 1157533965012746248) (lf 499745) (lf 499745)) (node (lf 14967038111) (lf 675614712372756488) (lf 14967038111) (lf 14967038111)) (node (lf 3162463) (lf 6272586621870053474326) (lf 3162463) (lf 3162463))) (node (node (lf 99517413499013) (lf 981879285088993324) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 1157536164438687758) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 7748542312855034740744) (lf 15772246187) (lf 15772246187)) (node (lf 6198790635077291409424) (lf 129752439291926) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 42334217805837) (lf 83571340443672) (lf 8781541983078813581350) (lf 42334217805837)) (node (lf 34637770711055) (lf 8043699252721969889338) (lf 34637770711055) (lf 34637770711055)) (node (lf 117661972979906) (lf 1157562554194542628) (lf 117661972979906) (lf 117661972979906)) (node (lf 115457138711704186634616894) (lf 1071984262045827084) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7822230220957885309060) (lf 6862963501421172195358) (lf 8707809066472044118084) (lf 7822230220957885309060)) (node (lf 12416524441) (lf 981897976920883278) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 17248600134) (lf 67626072694811) (lf 67626072694811)) (node (lf 3506473) (lf 9224416950041839468558) (lf 3506473) (lf 3506473))) (node (node (lf 121508719730837) (lf 927833889731887144) (lf 1126027458379694184) (lf 121508719730837)) (node (lf 1663171) (lf 1157562552315494408) (lf 1663171) (lf 1663171)) (node (lf 1777825) (lf 7305550239107557474312) (lf 1777825) (lf 1777825)) (node (lf 3342701) (lf 7453232285785140805654) (lf 3342701) (lf 3342701))) (node (node (lf 126455515512999) (lf 837765196524503086) (lf 126455515512999) (lf 126455515512999)) (node (lf 1486237360290627659) (lf 891801246838079508) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 130307430383788) (lf 9127772168) (lf 130307430383788) (lf 130307430383788)) (node (lf 7526983229984559317008) (lf 93468823470106) (lf 7526983229984559317008) (lf 7526983229984559317008))))) (node (node (node (node (lf 122889) (lf 783705507516235792) (lf 10335731738) (lf 122889)) (node (lf 1044936279962468516) (lf 963865985285799982) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 88520753332246) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279994892218925104) (lf 10066509836) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198828687) (lf 7527046286976412385308) (lf 8707746001783609655338) (lf 113811198828687)) (node (lf 7583703085) (lf 102263038115898) (lf 7583703085) (lf 7583703085)) (node (lf 990909030104334484) (lf 141298385207334) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 675618017350172686) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252200188107210760) (lf 7600977379558972555294) (lf 127556637229126) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 1117012562409291866) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 1157555960211685458) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522881) (lf 8781397857995132813332) (lf 3522881) (lf 3522881))) (node (node (lf 122606218076303) (lf 8043564137036567134252) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 141301337702412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 675614718815289352) (lf 16040911015) (lf 16040911015)) (node (lf 3506553) (lf 8781532967083465801750) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40133852274697) (lf 954842294296150032) (lf 8781541981979301953572) (lf 40133852274697)) (node (lf 837765199746654346) (lf 98964503134260) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 61028197556239) (lf 1157552657918656538) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955258445145505848) (lf 91267384262668) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849072140) (lf 837755300114546716) (lf 909820591136653354) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 109959619412040) (lf 12685058213) (lf 12685058213)) (node (lf 999917878962176198) (lf 17248370730) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3408153) (lf 738668412133474318) (lf 3408153) (lf 3408153))) (node (node (lf 1270064574955225115) (lf 7527046293573482151976) (lf 115462277578826) (lf 1270064574955225115)) (node (lf 4228243487) (lf 1157507576733286408) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 1126029660020228204) (lf 6376087631) (lf 6376087631)) (node (lf 3260747) (lf 8781559987581718446100) (lf 3260747) (lf 3260747))) (node (node (lf 1319057) (lf 918828889500385324) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1157509776159227918) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 93467615510536) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 107214598553654) (lf 909809596020375574) (lf 107214598553654) (lf 107214598553654)))) (node (node (node (lf 900812294652502148) (lf 7527046284777389129752) (lf 11006820388) (lf 900812294652502148)) (node (lf 103365704237220) (lf 963870383332311094) (lf 103365704237220) (lf 103365704237220)) (node (lf 5436465169) (lf 1157536165915082788) (lf 5436465169) (lf 5436465169)) (node (lf 16846242010) (lf 13288128524) (lf 16846242010) (lf 16846242010))) (node (node (lf 99516071190661) (lf 954848891365916700) (lf 7748524331441874059332) (lf 99516071190661)) (node (lf 8120639543) (lf 112158642667596) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 107762945015876) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 8560172033800502018062) (lf 3195173) (lf 3195173))) (node (node (lf 981886983952621706) (lf 9150422822457658785832) (lf 1044950570190569554) (lf 981886983952621706)) (node (lf 1564857) (lf 1157540562082611208) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 909801896485683208) (lf 778321) (lf 778321)) (node (lf 3375457) (lf 84672461881366) (lf 3375457) (lf 3375457))) (node (node (lf 1026915284316102788) (lf 1116987273910353964) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906183) (lf 1157552657113350158) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 9224281838754483224584) (lf 68727060930605) (lf 68727060930605)) (node (lf 5829873768000938803216) (lf 9224443976037650251798) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 1171471) (lf 7526983236581629083676) (lf 9224281855247157641254) (lf 1171471)) (node (lf 105015105904807) (lf 7896134307331279798330) (lf 105015105904807) (lf 105015105904807)) (node (lf 46734814781461) (lf 1157532867514368038) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056893) (lf 15972810764) (lf 1056893) (lf 1056893))) (node (node (lf 47830836387863) (lf 8043564129339985739806) (lf 127556503011396) (lf 47830836387863)) (node (lf 34638576050203) (lf 1117005965608026190) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003542139091) (lf 1157562556476244038) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244331) (lf 9530425358) (lf 3244331) (lf 3244331))) (node (node (lf 990895282853224596) (lf 963862686750916648) (lf 1126029657402949740) (lf 990895282853224596)) (node (lf 1459212463857270853) (lf 141297310679052) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1876163) (lf 78074452492296) (lf 1876163) (lf 1876163)) (node (lf 3309935) (lf 9224119716864478986262) (lf 3309935) (lf 3309935))) (node (node (lf 22542605918217) (lf 9150485876150976970798) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1157554856539291668) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856700463) (lf 693632409685573644) (lf 62129856700463) (lf 62129856700463)) (node (lf 6346436645261274316816) (lf 8560181047596826542106) (lf 6346436645261274316816) (lf 6346436645261274316816))))) (node (node (node (node (lf 188431) (lf 7600896307069098344464) (lf 7453232293481722200100) (lf 188431)) (node (lf 1400875) (lf 981880383795314734) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 738678859909857306) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523817079) (lf 945840589646282764) (lf 8523817079) (lf 8523817079))) (node (node (lf 927837191354318991) (lf 7527055294175667142684) (lf 7748524317148222898218) (lf 927837191354318991)) (node (lf 12550856885) (lf 927851481917931592) (lf 12550856885) (lf 12550856885)) (node (lf 65426781003847) (lf 1157532867782803498) (lf 65426781003847) (lf 65426781003847)) (node (lf 3375377) (lf 7231817309306648477710) (lf 3375377) (lf 3375377))) (node (node (lf 101715094446217) (lf 927828392173748254) (lf 129755660517446) (lf 101715094446217)) (node (lf 8389107757) (lf 119855224160346) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 1126015366369067090) (lf 6241869853) (lf 6241869853)) (node (lf 3227973) (lf 7453250299084138692628) (lf 3227973) (lf 3227973))) (node (node (lf 8191075032088930599054) (lf 7896026213243641315372) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 141303216979980) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 6125057697579801018376) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375485) (lf 7453376400973216923670) (lf 3375485) (lf 3375485)))) (node (node (node (lf 92918464454789) (lf 79173293932560) (lf 9224281854147646013476) (lf 92918464454789)) (node (lf 1053944579064422538) (lf 837769593765707830) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 17248239642) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153058409375531192) (lf 1044928579017981964) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 87970662170760) (lf 7527172387765978988572) (lf 115460130095146) (lf 87970662170760)) (node (lf 1499191) (lf 8043708269816829296716) (lf 1499191) (lf 1499191)) (node (lf 999917878962077846) (lf 1157562554597195818) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3162395) (lf 747675611388231694) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 7600842277067709333544) (lf 127556905664586) (lf 102815008792731)) (node (lf 12819325087) (lf 1157515273314795528) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 141303217045614) (lf 6376054815) (lf 6376054815)) (node (lf 3490125) (lf 8781596016378737475604) (lf 3490125) (lf 3490125))) (node (node (lf 160532187643941) (lf 7896134299634698403884) (lf 160532187643941) (lf 160532187643941)) (node (lf 40136939708425) (lf 1157516373229092878) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 8707745983091911983112) (lf 16846266603) (lf 16846266603)) (node (lf 981897981551394894) (lf 8781596017478249103382) (lf 981897981551394894) (lf 981897981551394894)))) (node (node (node (lf 13624270987) (lf 819738703521300504) (lf 8707628905994274553894) (lf 13624270987)) (node (lf 129754989961380) (lf 100064014762038) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436416017) (lf 1157552658589745188) (lf 5436416017) (lf 5436416017)) (node (lf 138004414546106) (lf 1044946171204288524) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 117108525670533) (lf 981870489130188828) (lf 108864805060676) (lf 117108525670533)) (node (lf 8120639513) (lf 8043744299713359953998) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 945864784204152902) (lf 16711885001) (lf 16711885001)) (node (lf 3326245) (lf 111060204470286) (lf 3326245) (lf 3326245))) (node (node (lf 51129237069837) (lf 900812291967615016) (lf 9224444009022999085138) (lf 51129237069837)) (node (lf 1548449) (lf 1157554855733985288) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 74774709633032) (lf 1827037) (lf 1827037)) (node (lf 3490145) (lf 7748371183765775745046) (lf 3490145) (lf 3490145))) (node (node (lf 30239724216359) (lf 7600878309163263246382) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 1157555955648282638) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639371844329504812) (lf 115457848393736) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 7379400270195359711248) (lf 7748371185964799000602) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 43433863553039) (lf 711654510547943452) (lf 1044926380934758438) (lf 43433863553039)) (node (lf 131403384971407) (lf 927843786276061242) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544200349672429617172) (lf 1157536166049300518) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3187075) (lf 81373390077966) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 6863008537417445982238) (lf 13154304068) (lf 100615985504407)) (node (lf 12685107371) (lf 116556689178708) (lf 12685107371) (lf 12685107371)) (node (lf 122610245066955) (lf 1062960573539254346) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506477) (lf 7453160227091591118868) (lf 3506477) (lf 3506477))) (node (node (lf 52228882915351) (lf 9150566937645734903848) (lf 16778215542) (lf 52228882915351)) (node (lf 117111747322053) (lf 141298250317836) (lf 117111747322053) (lf 117111747322053)) (node (lf 128658297356482) (lf 7748299118475156291592) (lf 128658297356482) (lf 128658297356482)) (node (lf 3441009) (lf 7748398205363540017174) (lf 3441009) (lf 3441009))) (node (node (lf 89464347826477860678582280) (lf 9150503890549486485550) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058124478226456770) (lf 747686058896179222) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1648386740299874350) (lf 909808493555515404) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 9150341744470226436112) (lf 891797396534116378) (lf 9150341744470226436112) (lf 9150341744470226436112)))))))
set_option maxRecDepth 524288 in
private def p36316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c00352758c3a345a939c5730aea180c69d52718b86179a937c52d028a05d2936c33f028e068a28dc51f0a6a146a935c1c3042949a633c84c50a6a1572933c36d0769146e28d8168a47f158c91f526586b6158c0d141438286001a931c2eb0545498638182b0a4bf06cc193833b06d149760d98174a4b70bac17282a2a4b3162c0ec525786fe0f925c5cb8917160da292ac37f0a5e1092929c5ad0b5e15fa928c70f06a5493e1a082a6a49b183c2fe48f3a49a01fc03e88f2a49b244c03d89f2a497085410e859303e549261b583968e1b1c341a9524786860cfc153524583860872921c471097149061b68006a47f113422885c70c0948f63488762a4771a2c3c8451b8aba1b243d1875888cb146c29a8464a4730ba417182a2883706cc20d4465898611942ae847b0eb248de3d187428ebf1a3c3af855c8e7f06cc29881748dff0c7c128441b8a6605d2128c5250bb6094420d86ff0ec21cfa386c70d0f5b1ebc3d652358f461c0a627cc4f189a0da2919c583072d48c613b823ea45f16642bf522d861248ae16482a6a4530ca40e18b7d96fe2df41b452278652070c12b5225864a0a92636cc6d18de0da2911c1b5240215b41b4522186fe123a90fc16905621b2c3c98704a43b17342bf521b8b2615fa90cc5810afd485e1948368a42b16242c58422824706d409152138b7e15fa908cc7118e60da2907c0e5241646f28f6c5c523f91a0634091eca41b10241f9520b89ba4802904c2bb01c9481e1f891b3044948162c3857ea40706d42708126a40306d409351ff867a0c4a0cec1b1067e06728fec5950afd47ee17082d0a3f30dbc2e78406a3ef17348fb47098f5e1c228f9c37123e547de186823ea3eb17142bf43ad86da0eb2389c67b0c2a0d4c3c087830e25177633b867b0bb947ce2448470a3e31bcc3b3c79b0ecd47be8d983f2a3db1bd411151eb95f617d457951e984d209c45e151e7945a289c2ea8a0292af15a4003800d085525561b380bc92a319f44ab89510b3e25528f1c00d0ada158c244846f01ce046c25f46f78cfa1bda37dc2270d0f1a1c37d46558caa00a48f1859519dd4796003800b04ad478e01486550b8a196418682f30cae138c0ee835b0c0618142168261050a11142248cdd194647861fa91dfa366089a8eec5630a0e1134259810ca3b7163c2d951d9876e0ef41e18cd916d600341ca51d7801e001a8eac371077a0f0c66c8b6b14bb003400347358cfa168c2d28a5c8def168c2d28b0c8dc71e2439a46558caa1b8c32b46838dee06f434186d88dbf1a1c36f46e38dc61d063a08d18a3a707048e8c6d50de51d0630d8d468d7f16446a3849f19dd1aae8d38740819f056c09c80cf0d7e1e6c35551cf82b604e2071c0e3000d47360368b9ca397094c2f451c987a616ca8e3c2690445471620f85e68dc719542838659061a1b8a8e1cd3f086633ca8e0c15b019d46fe0648bfca37b003c07651bb8ada15a40078013093146e6003822d03b5461e010802917951b563cd86d494531e6c34a46e39a761b8c2b982f309c628a42f382f3230e32da8d6c5a119f9461e2718409230e1be4342873907e634228cec62f145546463148af8945307741ad8287196e0d8413491871a121be4342873907e634cc12e899a943746c41fa499ba33a266a371c35b03ba0a1c179837109c615a42bf8d3b14361b8c2c285830846464451491ad196d28a61b08259194e34045148c56a36f10341f991b5a3520de28d6d187235a46ce37c91b18ea61ce28c8c36104b2327c6678c4f145309a48c846e394361b8c5148c0ea35b09a41b883f307ea10348d64a2989c6162c65b91870df21a1439c8d091a66335420683f28dc732dc1b88269230e1bd434086e303c6009401482bf19de28a460a51af84962e1a50dc1dd06b60a1c2c485811436303e63481f91a51286e1b281dd042e351c4c18cb704d2461c4a386f50c4e1a0437181e2930719f44c589830bea251232ac5bf0b96173432a865b1a1215a42b1851109c607741ad82870afa15e42ba867d143632bc6988269235a0fd439887330cfe1a0438d86e30ee617f415382bf03c6006c012802903ea2d7c6078ce70b6a12cc691846f0766168c23a83d506f6333a8d6c1dd06ca0d6c216843319ce0ed469a84b3181e0b4416089e30be6279a50dca1b196d46ae1f9837d23531cc48d3c79b0e35286e68481dd06b60a1c69d85690ac614442718a1b054d28a62b6856306ce0d94259846f07660ed4085810d089e024c003804501b204a250dc269234e1a043b986e30afa15e42ba81dd0cfa0d941ad82bf03c600a40fa85b505a2286c11186f90d0a1ce41f983f5082210b45c784b30769286e2be85790cfa091c5c784b3076a10b42ff85fd0c1e175c6958a1b0c4a28a28d3c6f50e66088c1f9919d8bb2176c5125191848a26444cdc99b0baa266232ac5cd0b96195468482f3187e32dc69d81dd06b60a1c13491870df21a1439c80250052469c8ce8cef232230528d3ca1f144217cc1fa51a5849610448d1c15b00e94686206837c8e4f1e74393519f8f121bda8cec4ed1a31466e61d8d0509da345a8ccccef1a12465e2198d3aa32b091c20889b4a3272bbc2fa8ae8a32315f48c7c4b308e5463601280291809462e3ce86e2a31309ec302518784d2089a8c2ccad04d2349a8c1c36503ca085a8c0c3a507c5) (ReplayFast.packedGroup 6 0x51442f82a1148e00ac01b92a7103505163db8a5f0cfa29841508a470b3e13345288a630ce60d844d081450186036c517831b05b618e43c7825f0d1206e493049a194be294453189a12537175c6994a538426075a3dbca5f0cfa29841508a470b3e1edc529929100220512948d2331a51294e5318a5314be0a845238a510ad24a6c2ea8375199d0a865288a5f14c60a84525894f8baa34ca457c5f71a610a8652885692522297c33e8a61115e253c2d082dd054200ac5288a630ce615b42b4836706ca294c26485210c721e3c3448743254e206c01a885f0252030c23f929586e610aa457ca51115e34ca948c37f085522be52885690856298c95c82a1005619f453086730ada15a41b3836506c20dcc1bf8a5309921484457859d0c721e3c344874308fe030c094885f018e4a52457ca6314be0a8401585d7134229442b6836506c20f9c10d859903e634a43078d3b04f60972150cb6714be19f453092910b42253c026804710360a845258a5f14c6175452887b70ad20d9c1b08b9d00d601b445789a102ea296c12e42a194be19f453092910b42253c026881b008e29443db856906ce0d84215842906fe2e8c15089a100d222bc95ec1752577018c0035221a44205a295cca5f14c6175c4d08a510cfa29841b082dd05b6253c51781c304bd4a465b38a6314be4a442ea8a4b14a215a421583df1a514ab62648638a52319f45308a5116be4aec69183db07be297c94892ad0efe1a2c3758ce72572133c42f804f129e00a40ff52bb85ba0b7c4a7804f10bd4ae65288b5f1a460f7c52f9291255a1dfc34587910cfa298495bc6730c714ab65288a5f0ce615a430b8459253710ac525529185360a744a7804d103548862b6856901861262528d29b14a216046944a51a52219f4530856d0ad2179c52892ad099213345299221148d4ace14e8616a55f13c467d52ada536174c33e8a6114be298c3398367255a22bc2938321255619a41a882dd05be1e844a7885f0d121df430b845d08c2291c40d804f01814ab695680c32536174c33e8a6114be19cc95786390f1e1e443cb86890d161a3c3d0877f0d7a4acc42f81ad023200ac953881b256b0a742308616a567298c33980d501a6294c517852125630c6c33452af85be0b6c42f80d3145d4ab62b4836706c24a5494d85d30cfa298452f8a630ce615b41b383650a4e0c8433492ab0f420d4416e82df0d12253c42f877d0252185c027845d148d4aae19085270c7219a43c792a98f461e82953c36701814a961be92a38e464a8636f81c0a53f1b7494ec7530e412946948929b0f6e15fc69485931926351c93e8a50a537297c33e8a610b3e291c2d0894f0b3a4a442e987b70ce615b41b2836106b60a9c151929b0ae6161c2c483e9042e0af4015804d008e013c0f980c31036001c42f81af053a118411882df099e046435c868b0d461dfc05c861300ee17c4145529b86ca17a40e1821d008e001c1169226a5331e4c3d242a18cfa298452f859f148e16844a7804f0542489c0758144a52b05dc4575293808e001a948c1450aea174c33e8a6114c619cc06192910372003c9498a2f03b60c6c16d85e30562292c38285250d161e94334529385764a462e19292a51f04c43268c42995f0af41514a518c323522520ccaf173a090c630460b8ad2162400985e90bde170421246098c1615e4304414586c215a41b38177115e1edc2b18ba317fa056c61f8a4125264a640a2800719de016c0318be3089a342421a8a5094830d842b4836702ee22bc5d18bfd02b630fc482c30b054d0a863db856906ce0d941b082a1120a01840038a4117fa05dc4579299057a4a6a520ccef0ada2902482c2a119de2e8c3db856d0ad20d9c1b08c3f02ea22bc0ad8bfd120a499402e8007148300240088b6719aa0f941df8a46920b30fc5d1856906c20d9c0ba88af02b62ff49488905020e04b408d8a4101824a3c40d805d00d2026411489a0a52330fc3db856306ce0d941b0835b182a0684482817b17c601740038009252a488c42f42a197461edc2b4836706c2051461f8175115e0a84003805d17c6499405e8905103604b4034807b1482268411489e68543051461f8ba30ad20d841b38175115e056c5fe80010012004494a80c1251e217c40d80d700d601a452589a1084a110404e8229054105163db856906ce0d941b0814517fa05dc4579291000e4a6415e929325370c2c15052998ada0d9c1b291bb0016294c09480c710bd4a4e65b8ba306c24a4c634529197460d9c1b0929100c2016c2cc80bd251e07c440d820500d2095c4d041458256297c53187b7165a19cc1b080c3028a22bc293832102ca1b3434787a90cd2174c2eb89a104be097494bc00f14b701840034145828a034494a885e828b298c3db835b000e050c948806100b60514520859914b607cc326828b1a92171432e529597460d9c1b283610012003c5b380c1251e31a440d8035129e08549258279196e4a4e12b824313414a46649835b00c2016c65b8be3050a099c4f3528f97c60d9c5b380bf014a206a946c30f054d4a2e67b84331a854a2602d8156a4f716f42f35273a4e649ec69d52878b8a1962942c30f029d4a0e2ca9266a4ff06540a8527ba4fe49ea940c5a1126d49fe2bc85970b2a179c645802919cd49f632b850b0ca949ee30185bd1a6549e62599266a4ef)) (q (ReplayFast.packedGroup 6 0xfc4398867f0d2a01d2961c42f0862157295fc475257e0dac96152bfa58a17b40dd856d06ca0d8496585770b1216041f192bf19aa34a41ba85a112ca087400482571746103c68492cd80ca001a95fd2bf19a94b2e0dd85e724f617042b1844b0ada33bc66a8d3b1a120dd42198aa307c60f94964c273258f00a464952c5837611d42b6835b0f8e4b0c66a8375156e0f8c1f2858104e649ec9388c931a7632dc1438269144d4b0e2c3801107314b0625f846ea57f19f42b6837306ea0f8c55d449d852e0c7c33487a10f4a1a2434587590efa1d142ae861308fa10e424e83a2a56f0d9c0f9810701224ada95cc36724ce042404992b7827a499294fc3670762014c04480bc9a2b046c0854a7590be0f2453a4ad799ce345424f8d34937b26f456b8b24a5370d8412f89bd15354a56032825ca4c34a7c1bd5235818220ea90fc5a5130d479e66c840d1a1946262d0896498c300e45ad4bfb8cfa2c9c592856d07d22af42cf803716b52fde33e8b270c522c525a5c55d0c7248ec3ad4ad78bb2276254dcb2506ce0d84060825f107e276403685d9173929d61df8ce4946319f42dc8b2310d6261c55b85a500762d6a4dec5d50bb627523d1c67d0ada0d9410a83e50b2616ca157c31b055e18e438187a30f1d232e1ef839490630df43ded29f037d09ce33e8593041a16d20ddc1bb04e617bc3de8add15ae15a41b3836104be26f42eb8a41146220c447e8a75119528c613985ef15ae2b741b0825f137a175c52081bb0f7a0d9c05e896b80ba001a0ddca9b04e617bc56e8ad70cfa15a41b383610376097c4de85d7173a2d7c0048177119601a4418803f008216e2348c6910d5121960628bfc837700ac1b28273037625ac10a80010bde2b7456b856906ce0d8412f80c1137a20c42eb8a41173a01a405288cb17b605d413c8237027e02620ddc02b04e617bc56e8ad70ada0d9c1b2836104be03044de88310bae00d46308b9d10ca06ec0348129146203744654a9b84e617bc1b0825f15352b6e01a8b5a953709cc2f787bd0cfa2b6c56e8ad70ad20d9c1b28361137a175c691859f0b422a6c4b5821d009a011c41888fd1196290453aca5b02e91bae0d5921e84e706e42f7867d15b62b7456b856d0ad20d9c1b2836104e616742cf85a1153625ac3198831035e1bac12e81c314620c6c53a817711962d2c1f3821b025216644328a61018a2fec3078bf696970b6c015804f10ca133c0628119056248d435b4a758cfa2b6c16d8add06362b5c2d0896b0b3e2a6c2f780c305621c0c34486b714ea00ac027886515a3133c08c4a758b3a15b41b283e704361664699860f1a7629862e491888dd72b5c2f786eb15b918ce1b3804d018109ce2f78add15ae18cc518827303861bae94d89bc8dd30c4432a42739a52161433e85b50b1e2b6c4b582dd0b72280c3198a3103720aec56e83610ad20d9c0bb88cb0642149c0d5856d06ca29844188273005600d4094886484e72b5c230829b15ba19cc1ad82010dd21bac344868b0f421a8c388877f0cd202e41a9861500ee09cc14691e694c32b5c14d867d15b619cc1b380c10056012c10088650dda133c52fc68d0f2a18e2501c5850cfa164c10385b48c672b7433e8adb05b60c6c0dc8673055a1c0c38286890d161e3c3d286390c6615644d0c6190cc917be2f785ed0cfa2b6c56b8a5f038607444b585e70b4215e42da8d288bdf17bc2f687bd0cfa2b6c56b83671746297c12985890bce49ec0ec85bf0b8235244d08a03040a03045b38831014a49dc5f14a039a7632dc1ad8287192609a45014a5f8bda09041b0825718d249c42c085871a5233542cf85a114a30de4525d29f0379291e36487a30d6d28be34687809343190456e85690ac60d841ad83130a2a29d43268ad08bdf26842f6c5ef0aea17b24d0c5d30cfa2b6c56e8ad70ce615b42b4836706ca0d844d0800b039e07140078a3112d604a40bb82db0b42219446584cf2555268633e8adb15ae15b41b0825724e216042c38d290b3e168454d896b008e0fa2491c36104bd23f62eb8069173916ee33e85b5009e16ca2dcc5bb0ae616e242fcb4f16960ef45ad47f58c720f3c3ca87830e551f0e078814501ea217c061856306ce0d6c3fa88fd0f86069247ec3b7018619f41b28361126224cc491859f019234cc5b38d2911fa16042dd821305791f0e1ad856301e20d9c0d0805b028a030c07d87c306ca0d8415182bd1342001a3e1c56d0ac60db41b884b90f8526860e7800b0c162d7a42fc56306ce0d6c22e845f08a624c441d8af5011a06923fac56d0ad2126416a856306ce0d6c4d0885f034a24c414e80bd0fe9217e2b6856909320dac1b3885f12620a4c14e88fb0fea021c003800d0181217e2b6856909320dcc33e856306ce0d6c0d0805b10be0f3c395868d0f2a4adc5918293053a28ac045883c93430dcc2b1836706b628bc4d081a4945f19f433989311266167c1e786170e521e4c3bf49a186e60b5433e86730ac60d9c1ad81a100b6217c1e787290e561a2c346877f0f2a185c31c8b2290bf0dac1b2859d1342167c2d2885f130d26862ce836b0cfa0d9459185a31316217e0038013001a087240dc3650f6f085c10d82a18016001a0a2c67d14c2051442f82df14be0a84523859f099a11745288a630ce615a469986390baa1e54525868d0e561edc94a83ce8f6f) (q (ReplayFast.packedGroup 6 0x1ae43c986a2907313c458d482b8b0a16ca346c26d191d15662b4836706c210941fd805f00c60fe458d80bd02ea499457a883b11c624c403e812f176d132e3cb84658ec21af216cc3bd19b2127c66542af8526185a155c7bb01aa0ef40c8d185190d035663d8ca304d233aa069c191018619f4339856d0ad20d9406983e50ab216742c085b30b72132c2bc857b0b1e164c3d182530bce49ac0dc800f254e109434682af16462c0441e8a3908ba0a7418d86170efa1a2438182ab05b221b406a88e508ca001a157c56d07ca163c2c9868d06b60a1c67784cd055e27743dd83bf16862d8c1348b468f77327c668826918ed0abe2ce867305b60aba346c35b050e27e465b8c9304d234ea2accd290ad2034c2b683e5069e19f455d87bb06ca24cc10e800f0b122d9c2ac85e7254e20ac2128ba3014a2f8c342c05f000d15662b680d307ca158c2de85c10896466455143c1884a17b2069c67d0ada158c1b3836506d600442c380d307ce0e541cb841f091203042ac8b23157620f441b898b04360f043468b4f0d0a2d8c2de85970e4a113430146858cfa158c2f8868508962be2346c67d0ad2158c1e18b8f19c233740528bcb000e016c2888c2d09da2c721e0c67d164615b41f38abb06ce030441e829d035e117406186730ad2158c6728b5b1a222e6c30b83c1014a00dc3be878117ae21b4344868d01b60354364875d000e28e4472805b0636149c0b285110aba139458e48378b4631822acc58700220dac2b680d307ce0e5420f856306ca1564226844b0b7a1c9410d89331a511c962cb82830c0915661b3836b0b0e00442b680d307ce03041cb84890ac60d942ac85bd0c06165c25b821b126633945ad8d111a56127c5578839007225ea2acc0d30ada0f9c2c3801106d60e542ac841f23311c8668486bf886633ba342c3c308662d4a2f7cce519fa10cc693455995462bd42cf8d2881a7161c008836b0cfa15b42b1836506b6034c1ca92330b6616e420f84890af2163c2c9844b042a12dc8e5828719de156469d85ef0bee2adc1ce8b108bdf2b9c35f8d188ab327e4508839d1439034e2c3801106d6064433e856d0ad2158c0698b0124ae12240dd85e724f616fc2e0844b0a1e2be458e83ed19ba343c67d8d0509de10ec6189277179d034e2ce81910ce615b41b386850bde495c0608aff106e118414e86170efa1dfc344868b0f421e44069434d82064802069c6730e3628d42ac8669069a0c8431c88d7099e034a2acc6730ab2149c31c88d705be034e06988688e370b6c95885590c711a162c38361081217b4938825714064b1c67744c3864205a224ec2db0c710d3e53a885f19860f0c666419188ea4afc0c8834f093a15b41f2836516ce335467783bf156e130c33f8965043a16043d1467f8cfa07d42d085b91a51130e3dd800f0986001a24ec34f0992064495f840908ea15b40048adb07c62cb46948cd519de24cc1de87bb000e127463484c3857615a41b080ed0986106a24ecab703ea00242908475018619cc1bc871b0e4219fc34287250dba06fc0de82a9093a03ac230804910552b6e2c092c919dd24ce499859f243d24ce8c48ab68f930d94922477b8b422b6a265c67d0b0216cc2bc85e8869f06441a784ca8eaf155c3ab44cba57e132c004867d0f9211d42b484250d9f15a41b38361257a039a349c55d0ab71ae43c9875a899719f4436856d06ce0f9455d80c1107a00dc5b344c380c6109225cc68d0d49119633e856d07ca2aec03184b9185230b41df8b3a869f19f495f8191069e23941908b2d0f92148423a80c30ce615a433487a90d1e1b340b2842508ca035c00384b9825619f41b383fb00be2c74932812f1265119633e856d19aa33bc076800907ca2d9c1df8aba869f19f43e4856906ce0d840688007084a018c0ba419188ea19f41b3836b0022161c1cb834f032206b40d7886d107a012c06041918cfa0d3c008836b08ea161c1cb92bf083e1484061856d0ac60d9c1b2836108ca15542ad84c309962c4c43691e302561dec25c9201009611c4003883d25a249bc0a6805b1266239454a844d06620c840b28af90d8e01f434986cf03211dee33e8b230ce615b41b380f10236040c08080c107ce0514499883d0b3a0cd43bd51e3869e19f423284c31626132c436855b0aaa2c8c008836b08ea161c1cb92bf083e1484339856d0ad2158c1b3836102ea239419092430a22145432086670f421a243be91e301820f9c41e859d2565490e33e856d0ac62c74921867d164619cc2b6836701e2046c081810101820f9c0a28933107a167419a812f0ef70a7430b818f0ef6155e3d786ce88cb19f41a78b23257e107c008837306d614843398563258a1194965855c88cb4afc1b583730022107c1a792c30ad20d9c1b08557259e05d423252cf8cfa158c9678b1d25a224cc2a08af924ee1132968c149000d4b3e33e85630a6e14ec57c8933089a024c00344658a42030c33e86730ad2158c2328b1d0a221454231864108f6199c94cd2990e89119623a80c30cfa19cc2b1836706b6119429d8b131266068408080e6a59711542308af9107a11340448006a58b148406187590d121d0c23f52c38cfa0d84190831911ca2a540a1841a869f4afc20f8373081214840618673099211fc3a187450d121a2c3ac87a50cd20d3c190831f0ce633bc6848ba32586) (ReplayFast.packedGroup 6 0x149c3e3867d164615a41b08375085610a41b9837f0b162bfc264847f018e21ac0278957252a075a1bac0a9001606ec1c28375015206ec00587c706ca0d841ad8b8b173a10344de8b93259a097222dc22d0cb10e163e3836706c201ac037883b13aa02f44b5825c86eb02a412780a70d120dd41c2800b0cfa2c8c5d1855910d6133c5928321014e1a243d085270ce6199412783850152002c01581ab0cfa2c8c2ac886b05be045c35e868f0f2e186431a43758376002c3d08b250642149c3e3867d164619cc1b08aff099219a44de825d08b60dd42c5839888b71d0c36485270356130c20b847e86eb1f1c1b2836106b6031c435804b000e20ec032806b172610345c5424f8152002c05386890f422c9419085270f8e19cc2b48ab7049e2bfc33485d3083210ac0dd837519a910662c583968697174c2b4836100c2018c12e82ad88520a564de81ba849f06e405386890e062c94190867d16460d2c14a824f146e0b6c15642958152002c3e3867d16460d9c49985b91736056c02a8c3724ee02f2127c34b018602a400581b9014e1a243d086fd0396070c102821313aa093c3e3856d0ad212641ca84191035093e592832106ce02f441d8069052a2e0c1278b73043e21a220ccb250642149c33985690ac60d841ad805d00b6017c21485d30bd2199c2df8515062623921a5c1b9014e1a243818b25064219f459182b1146e0aec5fe4251814601a412889d485630b6c15842518016070c02a40a9814e1a240b48aff06ce030441d87a10d922c9419085270ce615b41b286650cd2174c12880c3025221ac0628a37069602a41f4837f037601ac4de8b31038600d44c3434b86ce0d942b680c3025221ac0628a37018220ec55b8a31015a070c03489d484a319041b380c110762c941908527035615a42b184c302ca01ac09581bb08560dfc55b818d0912144c68c84ef163506361b380c1107615b41b28129166a00dc435416986ce030441d87a10e861b2459283210a4e06ac33e8b230ce615a426486690ba602ac261847f00d60dcc21581ba815715b41b383650186031c05540ad86ce030441d8b250642149c0d5856d06ca05a459880c3006e02ae094886a8153280c1b380c11076029c344873d0d922c941908527035615a42b180a906e60dfc0dd806b08b6059c5c18419025619541f58bab0a2a20e2054c58506ce030441d80a70d121e843648b250642149c33e86730ada15a41f285910b6a02a4034806b13aa06ec0e1842b146e174c95840a983564882053cb25064206ac33e8b230ada15a41b386b7014e28dc054886b099e0b7c08b81150056030c06380c115fe20ec01a8037130e2adc05581b9038627540348499052a0dcc1bf81bb08b60942055c36506c20af2054cc150f1e19f4591867306ce02ac58884c5015220ec06086eb0236012402589870b720b745cd8bf50c6e056c0c640a98cfa2c8c0558b11098a029c51b878f0eb21b445928527035619cc1a58a3506920b7416b8987028a155407f811b126214fc2ae8193015a02a45984a358f1e029c51b867d164602ac58884c506961c3c5928321035619cc1a986350c52051407f893106620a7c549455586ce0d942b68129005619f459184c50eb21a84592852703561f1c339804f00862adc22f855d24d202e429f8b1b00ee24c4968926486971f1c2b6836706ca0d4414c82950522261c4ea8a27244e08ac1a584e98252010c003434b8cfa2c8c339811b069618e2055c0a7146e1e3c3878b25064206ac33e8b230ce60d9c08081031262051416b833506a602ac08d80db01822bfc41d84c905320a5431c898713aa0d2e2ce87c88157029c51b86d1035619f4591856d06ce0d9409480ab069620ec02480bd0dd616e403b8bf51736056c0c5434b8f8e0a6414a8291130e27545138043244e08ac00340ab8096013c41d8299130d029e38786d10d6e2c9419081ab0cfa2c8c339836705b629d443584e90aaa13142668b11156e305408081031262051419a8353032601dc05e883b015615b41b2834b0532029c4c38193009e24c40809200815719f459184e9099a2adc2628b110aaa1adc53a886b05b61c3c3688b25064206ac3398b770202040c4988145066a0d4c0c982990156261c0278b3089d313a45d146eb8092012c49944e986ce0d9433e8b230d6e29d4435856d09d2030c09282db164a19cc3c786350e1e1b4419081ab02b606345888101020624c40a2833503160d4c03b80a70dd506363ac86d1164a149c0d5867d164619cc1b38629028a03fc498853f0aba063403b80a90dd702f441d44e98cfa2c8c16d86730f1e18e435b8a7510d61d642748bfc8ab31f1c0dd839500d6012c41d44e98dd630542ce867d16460b6c59282a90642149c0d581590f8e19cc2b4856306ce0d9408d80c1107601ac0dd8adb156e24cc22f821d0aba06e400791bd000e0ac42ac870509121a2c36587a502ca199409584e914692b6e2b683e900220dfc07646eb8b3a19f459182db164a0c84293836516ea2ddc375811b03722cc410e81fd130d29d616d81ab099e031408a46ed8d761e0c376471186a6045c3888a398f261ae24b2c56d0ad20d941b08964946b19042898b1a92cb126415e8aff237e28da472ca930c9a2c6a46bc5830b6521b6224860890d30d6c03b8267050a289a42fd23f0c1120f60d681190176)))) (q (q (ReplayFast.packedGroup 6 0x238c0bb81750f8e15b45b38ba3014a2f8c02d80b1000e004400783e904ae16bc93840b18ad20d841b380a711c605d402d81770f8e475c12f40af83762754056c5ed137a4732053c367015e030441d80a7037601ac5d140ab8bda26f45ce40a7815615a421280ad0852174c33e8b2306b60d841b280a701e202bc911886b05be133c1b380c110760564592867316ce4aac5d18111006e00d42ce806917fa2adc4c389d524aa1f2407740af83562c942938321005602bc57f80b10562059c0b4886b0cfa2c8c26782df031a031451b80c301561f1c2b685690ac60d9c1b2836109320af4006858b04a206ec1ca806b07aa0e1441d927b017a112c0038af500b630c46168433187509465928527064200ac0578aff016205a4435867d1646133c16f818d018615b42b480c5146e0d941b08499001a0af40d582b102ce02ac05387c706ce0dfc2148ab704a2174c3e1883b053e02f4549800700ae016c02e80870386309c513822113a90ac6366868f0f521b24344878f005602bc57f816910d62c9429383210cfa2c8c26782df0ce6268431a42ad986210445bd418d835615620b4c0b10156029c0788b250642149c0d5867d164619cc2b6856906ce0d941b0812501b6030c51b81650d961b34345868f0e0a1ea415886690372174c12f82ac816302ac05380f10ada15a42b1836706ca0d6c09581a1126204bc58d8511031a21ac0928489174633546848425081e06ea057c0ab014e03c459283210a4e19f459186730ada15a42b1836706ca0d6c26480b102560684498812f16361454288864108c619943d2868b0e8a11f406180c7015d02c633e8b2309922c9405580a701e20c8429381ab0ce615b42b4836706ca1adc43581250186059436586cd0d161a3c3a287a908fe19a41b984250376105c5d140ab814e03c459283210a4e19f4591856d06ce0d94055812b02d200ac0588aff0d6e21ac26181248d6f13240d582df018e156608c8a4702c9130e0b480ab00c61f1c229c009000d02c60b480ab01622c6c28480630ada15a424787c714b905a6055812b02d2114c57f41698cfa2c8c1ad836106ca029c078922310d60b7c2678367018220ec59283210a4e06ac339856d018e05a40b286890d961adc3c7868b023218e43a280370b3a11fc55b837307d1114e05580630f8e001c1ad836106ca029c078922310d60d9c060883b015602c458d85090a1a114c55b803716de18745ab44538ada15a41c3848e8163029c078856d0ac60d9c1ad80b10a6e14ec29a8af512622c440d28441097d0dd600684988163138c055806302b2055427180ab00c604ac05380f102b21f1c2b685690ac60d9c1b2835b02a206941ba8125016221ac06280c7146e2bfc14f814501f62c44261840508a6107c24c453f84ae17a2261c56d0ad2158c2bc85c1097e110420083b1000e0e1c21543758156018c185812b164a0c8429381ab0f8e15a41b080c302ca1b3434787a906ea09744ea8007001e004421580a888a702ac03187c70ad2101421580ad000d034e2e980d28163029c078856d06ce0d940928b75016221aa057c12510d502ae05580af1635104e2e58656816319f459182df099e2c941908527035619cc1b381650d921a2435b87590232157401580b1246902be1ad8563014e03c41b381a1126204bc61f40ab987e0d6c2b180a701e20d9c0d089310f8e0d840bf812d1526104c57f845310d6031c057864106260194055800688a7104c57f835b0ac6029c0788367034224c40968a9302fe15b41b283612402049400480c3049e02bc03286410625104e05380f106ce15b41b2818d10d604941ad8563014e03c41b381a112620634435817b01b2093c02f8be2849f1f1c003418d86b6158c05380f106ce0684498856d01ee2c44059c46b097502be59283210a4e06ac33e8b230ce60d9c26486650f421e943d486890d161a3c35b87590e8a1b342ae847f0986104c0dd83f715ea115c229883b156e0304319804b0056261c43582dd023102ae1ad8563014e03c41b381a1126205fc0be856d06ca02bc0c68aff01660494055886b001a2592059c67d1646132405380f1164a0c8429381ab0ce60d9c1b2836106b6030c00480c1244605a441d886b0d120b7c35b870f0eb204641a980b30ab906361ad856301e20d9c0d089310ada15a40c680d9002221ac07b8b1108d6123a0c6c35b0ac603c41b381a1126215b42b48365024a21ac07b8b1108d6124a057c0a701e215b42b4836706ca003c0058013024a21ac07b8b1101562bfc2358490815719f4591836706ca029c078856d024a21ac16f80c110762c9419081ab0ce605a4055868916ea2cd438780af06a502b6008800d07060e3455b8aff01560632054c36104ae06ec2f689bd1481029e59283210a4e19cc05386890f42093c29f80a9014e1a2436487c70ad20d941b0835b04be10ac21489d50ab21b445be8245170e01944ab8169015a2bfc1bf8ab68da315641b080a904be27542b4853f08521f1c1b38069048e092c41d8c4b018201944ab455986c202a412f89d50ad214fc21487c706ce2e74520806900ca20ec4ab80c08a7f02a41b081bb0a7e097c4ea89bd0aab01bc5ce453f814e1a243d08375964a0c842938673049d02a605386890f422c9419085270ce602a4127c5d30cd102a612780a90016029c3448743164a) (ReplayFast.packedGroup 6 0xd9c0b080bf107e19f436787450b061cbc2c981870f1e16ca0c3c6cf06b60d9c0b080bf107e158c228886905162bec38287450b06061c3e580070456018411a81a30bd224d403e88e48f1f0d9c0b080bf107e1b3c3a287050b0619f439785930b6a16740538461053a2c9c339856d06c217c442f8a610c2a079412b878114c627643c182d701521e5492b92ad16051cbe382836702c202fc41f87450b0619f41b2880d042a163c2da46cf830e0d9c0b080bf107e1f2c2b6856306b61b3c1f38a03101a163c42f82850b92180c966844c8d9f0d9c0b080bf107e19f459380a7157a167c44287050b160d9c0b080bf107e19f450186ce8e0b0d9c0b080bf107e19f42b683e50d522af41a78a030b0a1b3e8ed880c830f0d9c0b080bf107e061c008800f0d5315b41f2867d0ad21d142dc87a30b0210ac0ffca9b15b9061e1b38161017e20fc2b6856906ca0d84094817710de239c0c38013099606265ba8b35014a2eba05dc4cf08c20a740d7859f006e02ec1e786a90e321cba0c3c36706ca15b4094886f0ad20f9424c8abd160600dc0638b3482c319f459380a7005607fc2cf85a1157a263444d804f009a21bc41f81ad05be133c23086cf017620f435386a90d4a1d8438c87830e2a1d8c35d81170ac60d6c1b380f1034a24d406186730ad20d845b98177030e0624473835302c21572367c0a70cfa2c9c0ff859f157a16844c6804d107e013c43780470ada16741f1889b00560d9c2b483610d9e081440685f10e0a030c0bb88e700d203144ec81c314751c1605384610cfa2c9c43784cf05be06b43e5867302321af43b087850c261bbc473870500d6276456e81c306fe03ac5fe46ef86ce15a41b081750696001a367c0a70cfa2c9c0ff859f157a16844c6804d107e1184027886f099e0b7c0d680470ada16741f1889b00561f2c1b385690ac60d8426581190d721e4c35180b917fa1bbc00380e70d9e05d4226813d0f1e2bea377c7cb06ce15a41b0837f15ba01ac03688e713b205d452d825689970d9c2b4836506c2030c0bb82bd11ce031451d41ff8cfa2c9c26587c70996226c69483df11be255441f81af00561bbc3b086a7017202ec3e187870e321bc43c087830f2a19f4593867303fe2634027886f099e18e23e1c0a70ce615a430a86170f86174c3fa8cc283ff07d433e856906c207fc10081dd037220342c785b50b0210ac12f8add00da2762377c955107e132c69488df113600ac33e8b27014e19cc37787850c2a17c440681dd041a263416e81fe91bf029c1b38461117b02f441f489b814e0a6c14e898d009a20fa265c4cb1a511f0e2b185f10876114457d44cb8f86132c437811b0cfa2c9c55e84cd014e1174339836506c216e4106821300920af441f8a3b053a0b6c40685f10c2a297c3c0480d8ac60d6c45e44cb8f8603c433e8b27157a13340158673035a0b7c26581168f870d9c2b1835b034a24d444d886f0f86203460647c3913621bc55e802b0cfa16e410987c30012255402947c38cfa2c9c16f80a70ce615b42b4836506c20af451d87c317fa0dcc06488de9137158c1ad8367034a24d40d480a7157a117401587cb0cfa19cc2b68365024a002444d85b9041a084c024883f053a001c47180b90d4e1d843c288e51263174c95a48e59776248c4ec8bdb04962dca471c56306b601f403d8afb145a113403282849137158c1ad8367034a24d43e58bd719ca30340bd8c37000e018c44d480d8ada158c40648df89322c0a45ec451051a21a2453c28d1459226e67e844d086a2bea434cafb014e28b42fb8868910b2f5c5ad886b814a2e6a434cafb145a182403f8bde90731e1441bc7610d4d02de14e8461016d203607b84bf16291fd620b842b15b91f962768b1e8f8f0b7416f898d009e21ba3e1c45d0b3e13343fa47a181f6298a06bc0d7000d1e3e03e89348e8b029c2b68365043a0f9c4c68743906e2af239ec24518bd1c3e2598108815702ac0dd4705814e175c03488e68e070db400683d5072903ee5fb80fb16291bf60d682df099e0454265c4cb0c711b363d487610d991bae2c883e88da319f4364c5910b691ade1ea805681f703ec60c468f8b9e15fa345c2d1032a0a32344c5730af216642c885950bd2323c643860f1915094612888df117a04cc442425184a224440978a8e8cbb30ec3078c368c6b2e6c61b815b17e915661b6918e898704cc621447f8ad2158c28a83858b7e1962077c1bb0bda26f407742b1814e19f454a85a112b10946098812d1259059e0b388a6849f326c6118c73031b0bec11241698b2a180a0b3ca2d14424a3c4f841418262310a077c361173a0974057c0af0fca01bc40640af80d601b444d40a786c215a41b380a711c605dc057800902ea2c943e3800702860d2c9378a931a662c6c3268d49016316fc32e40af974602bc1b380c1107615a41b080a711c605d40bb87c70ada2d9c0528be300b602c44358037156e03bc008842508560f942e08441080e050404d40ef86ce15a41b080a711c605d402d824e8163029c47183610ad20d9c0bb87c7016102be1b380c1107615a41b080a711c605d40bb87c716ce2e8c0528be3015e016c4c3803510d602c60688006815f2e8c0578ab706ce030441d856906c2029c471817502ee1f1c5b38037014a21ac5f180d124ed02be1b380c1107602bc1b08569014e)) (q (ReplayFast.packedGroup 6 0x1f2c1b3856906ca0d840b1898d043616640c382bb000e03045cd805b107e05d44738adb0d9d061e5ad804b0f960d9c2b6836517ea04a44378111181a0b340038107012207ca0b1c1610b16004c33e8b27014e0d9c0fa81d902c621bc3bd80c1107d058e1b3856d06ca0aec09441618cfa2c9c0538365043a26342d08d28828f090c4ec40ff8cfa16441e988d681f7292c1bd404b80962f8a05dc2570781012e0b083670ada0d9405d814707b602fc41f80fb024e012c08080ff14c62fdc5b580a5174d012e02581610176051c1ed83d306ce0d9405f883f0ad20d6c49a807b00fa28b457d8163042a0a34368843f0b02108c0ff4163926a02ec0b08367028e0f6c05f883f00fa2bec1d283650ada03ec093813f859a043207dc36702c202ec0a383db017e20fc025856d0ac60d941ad886f04022d9c01a898d042a04fc0d284bb126a03ec03d8a6303ca28b209fc04b06ca058405d814707b621bc1b380bf107e0f4c5b38035131a08540ee80a50cfa2c9c26782df030e030c0d7856306b603c4166811514c6041c35a86b903461ebc3c9812b0e0e1b2c1618347065a058c54b813f11cd080633e8b2710de133c16f804b02c202ec0a383db07a6061c06180a706ce02fc41f8461053a06bc2c8859d073619cc2b1835b08c6080407884b324f2045458a81090d6a1af40d187af0ec21d2c3c284a70c2a14d42f88b1f0a12113a100c36702c202ec0a383db017e20fc2b1836506b6069449a807b00fa28b457d83a5162a03dc07d8b3714c600d416881e51319061e1b3856d0ad20d941b082bd0252126451d886f030e2ff20a3c0bb0096058433e8b27014e15b42b4836506c2051c15e8d29147616844c6821d07aa013c5fe849910de061e0648b02828f02ec02581610cfa2c9c05383670ac60d941ad8d290b42263410e804d009e20fc4378147034a24d403d807d145a2bec8c183a50f41051e053804b06ca0874023816107aa013441f80c31136237c015867d164e013c43784cf05be20f43778673035e046435e87610f0a184c2f882170b321f2c1b3856306b6001c16681f3020e0a2c03081a2817702ec053867d164e2af42cf8d29014e2af422e867d164e13340b0839b0b3e0f3439687610f2e012c339836506c2051c15e849d1475051e33e81610b2216cc2c085b9014e2af422e8b27099a0e6c2cf83cd0e5a1d843c28715028e2d9c2b1835b06ce069449a81a9009619f459380a70ce60d94106892305a22764531829705ae0cd430b8353049a09245bf41498ada158c25d414782c216443e58b670012046c94f800681770d9c01580bf107e02945d1404b82c219f459380a706ce012c05f883f040202ec55e81870b3e051a05dc2010176052400d8bbe8293005c100414790d62f5a05dc7cb0176003c0038201014e0d9c02580bf107e11840d780c302c219f459386730ac60d6c1a583a5162a131411a81a3027a051c0a488e7152e2c7c18b8be3014a146a11aca03046a08041b3804b017e20fc33e8b27014e24d40868be3014a01ec51681e5131a16845cd434b82c216641a5823506ce012c05f883f0f962bec1da8101126a01f45f1434b8f9602ec0078235000e08041b3804b017e20fc0b0856306b621bc01b8035157a26341a58599040e2fec39783a510d2079408392b70e091cbe1b380bf0ac60d6c08492b90e0b068c07380e500c21bb61bf87c901dd0d2e1b3804b017e20fc0d780bb018608d4078867d164e133c16f81150d721e4c35186bd0ec21e141008035131a00dc55e800f014e118414e81610ce60d941ad821b0b3a0f4c30b86150dde17c405b828d145a09c45c1423584020d9c02580bf107e02ec00781610f9615b42b1836506b6049c0d2886f126a00dc01a8abd131a08d41d28afb10d201f45d980f514c6079415d8285000e08c41524235962a03dc60a420180962d9a0c4c5c30de1012e05d80c3037219f459380a700560d2c44d8189009a012c4c6886f0b420b7410081ad099e1bb408c4189869605841ea88df113600ac05d800f018619f459380a70ce60d6c41f81af031216844c6804f040a21bc64982df099e046441e8be30d7a1bbc3b08785046a184a378c58923951bbe3e585690ba61bbc21588e70d9f01ac56e4189907e06bc1a588df113600ac05d80c3037219f459380a70ce606242f886150f021e1c3c187190d761bc4100898d009e21bc16f8ad084030b74100418982c20d2c1ed8bd70176003c3e583670ac60d6c0c482050b3207bc028828b02360694606893502f64a5c61b41899a4e2f5c1ad8189190d0d2e01580bb001e05841cd867d164e029c339835b157a11742cf84cd079a1cb43b08785030e2f5c4aa883f00aa0a741028615190e08d62f8818984e2229a0c3c67d030d02ee1b380bb1179061e2c8882a8177058433e8b27014e0d9c2b6856906c202ec0bb88e7030e0f541ed8499160634a45fe8ba3019616840348a3b131a070c4ec418786c215a41b380bb001605dc473802b014e11840518161073619f459387cb0ce62af402a859f099a084c31a83cd0e5a001c3b0834b0f0a4ad205dc36706ca15b4094886f03720584053856906c205dc0c488e7018e03145818a3b0932162c05d806900d6276456e81c306fe2634368874281770dcc33e8b27014e0d941ad8b31017600d455e898d06fe48a405541618e0a) (q (ReplayFast.packedGroup 6 0x14541b3805d24ca0d840ba80bd0c6a2fac62186b9045608b435486b5103e04b43f046b9975615e42b985690bd210a469c84110a691ad6354807b114204bc50446a99242247c2fa88f48c6b018431a86a789e230fa352c645158518d65748aed15de17d43238a09046229e230bc5790c2b19640a686568b5b309c65385690ac632fc28a84f10cd62bba2adcacf159a175c4da453583762b0428dc5f31362175c56144e78af2158c22c85950899132e1de84c993e6129e55185f5153d12762cc828688f723cc412445986b61824301859705090f362fe83f123621dda1e5c9e5233a28621e0c2cb054e0cfc08343b58a5615c21cbc67b0c290b5e0d98176852f08a412e424d86d20acc12b41ff8642199a0c8c00d0b06232a055c10305ca02aa0b0c5870729051e2c38398824f157c214410189a615342b840d18aba1d5c0c940cb81962064149883a81970a741488a26815b0b7c267855d0ab60452055c4d70249012e1b083650ad215b41b387cb0096051c055805d015a034424c8bfd160605dc47380cb14760a8415e40d1809602b4055805d0f96114a056c1470cfa2c9c1b3856d0ad20d84060883f035e049c07880d110de0b7c26780ad0f261ae408a80c3093205dc0ff40d18ada051c08083e90b3a012c1b380c1107e02ac02e867d164e1f2c05386730ad20d9409480d71476001c16d80d101b2239c58184c9174618e4035879115ba1e4c215877f12610406025812706ce030441f80ab00ba051c33e8b270f96029c2b68365157a167c0b0886f0252001c00786a91a5201742dc82150b2209e41d981010131058633e8b27099a049c0788367018220fc0d782df015a00dc3c986b9022d049e1b380c1107e051c33e8b270ce615b41b2812710de0b7c2678bfb0b3a02b43c987910c7102b61b380c1107e051c5fd859d014e118414e81af009601dc33985690d461dfc05c80b7256a00d42e9898d08562b74056929b038a1bba055c361049a02ac005825713b231a4062cba3048632da055c569028e02ac212804b00be0582055c04b049a1f2c1b3856906c22b74062825d13b202ac054806f0016239c93b8174818b029c56e8459049a19f4593836106b6174c2f682570b12179c93d85790b82031441f8297009a084c1028abd050e167c0c88a2c8587349c1348c86852f051c33e8b27014e26342da85a105850316126802b009601dc33e8b27014e19cc1b3856906c206bc14e80b90d4e1a943b087830f0a1aec95a859f0b422af44c6804f244e21bc51d82df099e046406180c502ee239a126c1470cfa2c9c05383670ada0d84060883f049a2b74056825d04ae0a5c2c483e90bce2af42e0859f058733f4666840f173502b656e80ad13b10a5e2ce824d15ba0d9c060883f035e051c0258077014e19cc1b0835b0ba617b42c092b504ae179c93d8785140617043b082870d4e28b405b87bb081e329c63f82691a0909361b380c1028e012c3e5856d0ad20d841ad84250856017c2e0824d088202740b482870b320ec41f48581140614fa126c5d3014e0d9c060883f08c20a740d78147009601dc33e8b270ce615b41ad83e50d522af42c4859f069e16cc95a8a030b1e1e141438761145a1a9c3dd80d5077e02e20a3c04b00ee1f2c053867d0ce60d9c2b6856906ca0d840a3859d01fe09340b0805b00ba017c0ba88e703560a5c060883f053a11841a585d3256a1e143b086a7017202dc0358add05862ff4094886f006e031c55e925716050b0e2b4804b049a058402d836106ce05d4473867d0f96051c02e805f052e030441f80a7035601dc339859d0696174c95a87850ec21a9c05b806913b201ac56e80ff0b0615b416182d70b6a495c91380ec869715a41b0825d085203ba16bc0a706ce012c126816106c215a433e87cb028e017402f8297018220fc230829d00b605d447381ab01fe1674593856306b6164c2c785ad050e112c4c68a2d15f60b742fb8b9f1876323c659815d04ca1c4a161c04b049a058402f805d028e03fc2c187cb0cfa15b42b1835b157a0e5c2d984890b26163c25b828708962c545168afb073a035214bc58307be16e41ca85b3042610a42bc853e849b0d9c2b6856906ca0d840068013002205dc15e812911ce28ec432886e82c31f2c00341478cfa2c9c3e580a70ada05840a38d290b3e168455e898d25260f9a124c013000d08d60088006828f058402580770cfa2c9c05383670ada15a41b0805b00ba05d447381ab028e167c2d08abd131a0f9c026802b1136013c41f886f08c20b7c26780b90d4a1e0c35d8119018e03142658b0314760dfc0e180ee828f15a4025836106ce016c0ba88e700ba00045cd8cad0c6a08d424480ed0576317c12b8146846b012c02f8cfd00b630dc2b485631a2214443f2416387260e5c2c3842882c30dcc025867d164e1f2c053867306ce15a42b183610736058c55e845d0b3e13341e58b2b0e521cac3c987830eb61d1c0b080071736016c02f8c3702ea33f4473863502be056c2ae84e7163e1444231848908f62c0a0b0c00d00260582100c279047d02c623f80b083ff2c0c06388e682c70f541b2867d164e029c0b185a1131a086c025816100261f2c1b3856d0ad20d8400380c100b601740ba88e703fe04a45fe886f018e031458186ed147507fe1b282bb241e061e16682a282c7012c1ea81610026) (ReplayFast.packedGroup 6 0x10dc21a8c8f0b3233aa261c64709851a262b185970b32112a048c68900be02440588d088d1302440588635196e15e42b983670ad20d841ad8bcf00c60fe41fe80bd16e605d45db85e70cae09745ed8beb062603bc123824f85f61d1432289a8816310b431a8cb7000215ec2bc85730ad2158c1f580af00b6022404980950d4a112c2cc83a7016217a4214874b072a195463b8b8319161a242078247136d02c631a8cb707d615e42b98361048209742f3840907e21ce43a986f9044a088c17980b1049d1a9631a8cb70af215cc2cb86a50bd21d2c32a86590cae2e0c64582f309c61d5e20882470ddd1d2e1f5856906c20d9c0ba834b0852158c1ad83130a2a1e3c3ab874b055a20744598a7111fa29ca156c3eb055a13c439447578f1e0fac2b4842904421e0450086470ead1e3e1f585690ac614543c782ad0e5213c43a2478f87d615a42b1851508521ddc3ab478187d60ab417d87288d4b18d465b83eb0af215cc1b0824104ba179c20483f10e721d4c37c822505e602c461f82fb1a9102be2b184e7089d024604886a5015d1ad667e8d0d0c1e029c30f89d08d4b017c684469593d619144f740af812218d465b85790ae60d9c2b4836106b611641458bdf179e018c05e8b7302ea1a542f48bdb048e02bc352865707f603bc28d89b68d4b2edc1b0835b17d60c4c17d898f135617e44d240af815e266c2fc85f513851a560318bb706ce49942b4836102ea18d42bc857306b609742f383fb0cae2fac18982510cd62f9a054c3bd06f1024631a8cb70af215cc2b483eb0d2a17a435a805b08521e0404886550cb2195c17984e3015206ec1f987390ea61be411282270aaa17e42fa8ac08aab2e7c1238d30815315a41b0836702ea15cc2bc85e90c6a32dc1ad86a70152098414391e10b3210cc5c7841119cd02a62b985790bd21a9c1f58635196e1a94054855523c2266c2f98b9d00de22922aac5f90bea47ac46785db0aa902a62b985790bd215a4214863500020d9c1a589bd015203046458783840a075a352c2250df21d4c39c83f50d4a17cc2fc89988d4f2e7c2088d308d4b029c4de88af133902463c0856906c20d9c02d81750ae615e42f483eb085218d465b856306b60c4c28a87830f1e1cac3528141010e024435346a58ae615e42f483eb0ad210a40dd86a50d711e3e0dd8acd14de2afc2f987068f070fac2b485630a2a0d841b381750e520ab417d84f114f22a2445a8a8f134e17cc0378b9e8f03016c2b985790bd218d465b85970c12098404380910d4e195432c86571706322c17984e308221dee8f782268d4f0fac2b4836106ce05d41a584290ac60d6c18985150d4e1d5c3bb877b0c8a194c539477b959a231c56788fd105d1dde4d1865313691d5e1f585690ac614542148bab188634e48ca8247134604cc47846a787d615a42b1851506c20d9c0ba87290d4e0ab417d84f10e972a2445a8a8d11fa2082156c2ad18711a9e1f585690ac614543538745934e191c4e747299756104469c46b58d2a0fac31a8cb706b6139c1458bdf0ae615e42f48bdb07d615a435a842916e609a4123841113211a561208635196e15e42b9836104ba179c2048be30d2a196432b82f309c61bbe8f782248d2b016c2b985790c6a0d8412e85e708121bbc1208cb706b61a5413082870446166437c87530e720fcc1f88c3f09e24a2a34ac56900b6158c1b0863506b60c4c1b381750ae615e412e85e708121bbc1208cb70e861ce439887530f361be434a82250e52068404f80a300e62dec17d8baa8e870fac2b485630a2a0fcc1f8872b02830504397c5f90bee029a0a0c1670be627b4452865302811cae61d84f11a851ca61b0863506b60c4c65b8223044a0a9c166824f849e09a4383cc3b05f6350a377c2410c6a32dc1f585790ae60d84273860900b6098412e82230bce1be420487530e720fcc2718657187e13c46a446ed902220b404187ee8c6b15e431a86cf861a1962365cc8f040a2d8a35ac5690ae615e42f484290ac62dcc5e78bbf17b6165c2cc8411089e2f7c5e584330a6918d61b3805d00c2499405e80650af215cc2b485630a2a18d42ca844d0c1208ac11885e908521ad436787050ad20d841b381750d961bb437784f1101620bc03787e28d9f017403080650c6a158c2ca844d0c1208ac2b985790bd21ad42b48429046214541b392650d9e1c1668786191a191b3e2b4836106ce05d436586ed0dde13c436789c1119a01bc55f46ef99ee34e421a8411157e231409789168ddb310c6168c39086a10440dd8abf0ca629b2367c43500fa339c20889188d972eac30c8ba68d6b15a421485630a2a2dcc5e78bb717d62f6c27884110ab518d6032856900c2158c28a836700ba49941b08175017a113c31a8c311a1e2f3c68286b50462094435dc66b1a191ad635a86bb18fe09c440b88130be6206235dc59919ba343421d866b10691ad635a807d00fe23e42f988fa8c6b01942b480610ac614541b3805d24ca02f41ad86350d7610dc21a8c3b1a8633ac2788599051a1af635e87f10106205235ec07d00fe23da35dc35b17be2edc5f5843309e22f2c2cc828d17ce19ac05385f7144118d6032856300ba113c2b480610a2a0d9c932836102ea02f431a8c3b173e2f7c6a184f115da23345778833123a191c034807b14f227041148a088c6b01942b480610ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x141c30d8bd28bfb15e432c82f30cfa10cc2fe8bdb0c1e029c30f8af0917b1a542bc8659061e1954649462d8c5a1cd2457c30f0ca9229e3cd867d0d02191c4a88a910b4a29a2340c67d0d01077e0ef85f5130a19144be44a19a3a128460c48a592ee1bdc554489b8ac615b425f8beb17be2f5c5f38bcb176619ac252882e8f3719f405389330f36168c55d48858c4e25e437b8aaa90df001c151836506c207b40e4924b10d7002415e48698c3a338240fc67d103d21962d085a313ed217e6728029190d20fe51189430b4a27d241ec57b0a1211ca41dc195021920be33e80a7162616844bd482b8cfa15b42b18a910c4e189451f8a83059a12fa40fca191282168450b481d8e5e29ec2fa8a7e902f02442bd83670212001c04d803d807a030240ac80d0fcb186430e8d1c8e6b19f43f2873514861684522480d9a9a186c690480b856234ba401cc9b0feb186464b47e58cfa252c4a6859f12911f2e2ca858f0cb91f1e30c8be68f87284450787bb8c8e19148f047a192de25c42cf895a8f3719f4499898a8f2b19ac2ff43cb8cfa0f2a3c9c67d141a282c2cf89f28f2319f44998af88f1f158c2b684bf1a86353467b928b183a1294314cae70bea2b821e5c3cb0c52189c31289e08c5319f41e581450c5228723c0c19501411dce3ce87728e87167c4bc47399612191c58546a5812215ec1b3856906ca0d841ad82a5054e0b440ca86a5000d1aee2bd849b093e11cc67d46a5829e05de06e81768d2b185c6a44681964226142d28ab48cbb02442bd856d07c629741f346178c32351a2fec5790ae6179c2f484090482481a273c6530c9a012a24ec2471735106e328864b00950ac630c8d2a82cf130c577864715d902c62b485630a2a0d841ad83130162059c6878c3105f6106c67e82b10d2a093a158cd0506b60a1c0f386bb0561106e682835b0b260a1c2fe8d0c82cf02c41b0835b062615e42b9849d02ce179c2f484090836090411186f90ea61ce41f883f30e861cac2788287086616646164167893a02c42b485630a2a0d841ad831302ce16442cc8287049e1e443358d351a56310430782fb09cd059e24e80b10ad2158c28a836106b60c4c22581670c2e130a31acd310866339a30bc6192385059e1b0835b06261c1c17d8c39185a10cc0b3865d0b260a1c62085fd8cd6093a24ec0b106c20d6c18985790ae617f469c85e70bd2102420d824104461be43a9873907e21d0c24e928a8bfb02c46a1836106b60c4c2fe82270df21d4c39c86170b22166469782870c1e27b230bc56308964a2c53e8a7b0baa0fc22fec0b11a86310c2b485630a2a19f41b3835b0bfa16442cc8d2f050e35343078a1f014e288c09986250c4e23e450b89e3020a06822fecd430cfa15b42b1835b08964a2c0b3860f1a5e164c1438d4d141a284450486250c4e04cc50389df11ea041425f41678bfa0f3457987730bb61a02058cd090ad2158c28a86170be20d841ad83130162089c37c87530e72059c27889eb07e62a2454686010812175493946178b2a33dc2cb85558052326a273c4f11511130e53c8a7f0c8a29f2110c4f1151e05d63218a8c82cf186462040b185f630fa048c5790ae60d9c2b4856306c20d6c31a8cb7012201dc273828b02ce196432b861724da02c41fe83fb017a05d42f3825d01de1e3c2738d3a8163059c30b8655012202c463f8599004633720b3c0b10442059a127c04b144219344f8422180c61c120b3c0910c6a32dc273856300ee130c2b985790bd21e040b384510b320d6c14583f907fa0d8412741678ad20d841b3817500ee02f41ad831324ca0a2c35283fb0aaa09b40a081670d52204c45089e9044201a45d545558ad20d841b3817518761c1c2aa889311de04bc4d346a58ad20d841b3817500ee02f41ad831324ca0a2c07786a50f1f09b435486b91416283c40988fd11411ae62f9881700fa23e2354c9990be6264a352c56906c20d9c0ba8707173e15544d1889300d6200a261c09100ee18d42bc857306c2130c05783f90d49130e35c83610c6a0d6c1898367012201dc93284e7051632dc2b481750f1e059c3c881410d52283c50484c313d11e466a187070d2905060b381410be6287a3c7c63509ce02443c78cb68f0318d4048807700cd1ae631a85790ae615a42b183610a2a0fec352c5e704b9139e0488635196e165c03b84e70ae615e422c83f90bce180403183fd0cae0d8412e835b049f0c4c1b380bd0ad205d4077824f00420d2e5c182471915093e1b3807724ca093c1338991132e23b44c7899b026630e2127cc9b049e308a058c09100ee18d465b85790ae60d6c1f580b109ce0a2c3c0861706961e442f486a50f26155413686b91422283c3228a088f271e544e347918c6a024403b83eb09ce32dc2bc857306c2090412e85e708121e4c3c883f08f2718d4048807707d6139c21b8d3a8697024403b83670f0202f430b835b0c6a0fac273828b016232dc2bc857306c249bc0a687930bd20d2c35287950aaa1ae4110826d13d108861108647141d1e561f58569085226c44e189930bea1a9a352c3eb0ad215cc2bc85e90852024403b835b0c6a139c1458cb7086e1a94353855504ce26423c9c3eb09c618d4048807709ce32dc2bc857306c2090412e85e708120fcc3c8c7390ea61be4111878f84da34ea3c0c09100ee18d41f580668d4b) (ReplayFast.packedGroup 6 0x19f43d0481b903632ea4a4c6271a9918a633e862912a1251667b897d1a99209e4138c9692772b8457285d7137d24c66728d2b093e344248acc7b0876323a471c1fb03f22d8c1508c64915f158c050807708a202442bd8579080e0b645088a0f141219146a4486586c20d6c32a831285b30b644bd8cea8f97158c2b485130cfa282c5068a09127e25642d08d2e853715e414d8c971a3a1f2c41fc8af0cb11a263448865128a167c49d47cb8c3a353237bc5690ac62b9c57289330c8e144c1858a76853715b42b184b7014201dc1ad829b050a1bdc346883f0cfa287430f8a188d1b1a34133827119651a363468c728def02842b68563096e163c3e586bb0dee20fe010882798f6127c641481b9956127c65146f78c02217a35dc0910af6206a300c67d0dee2592251c36104ad0a6e0508077012215e41ad871305360a3411f830b09450b6621b843b19b90a6e14d85790ada158c25b80910af6163c16c86010d76209c11e82a5039e001a413c57306ca08a414f81db03aa002c10d46bb814201dc1b382a706164994086460185b21804389829b0ada158c25b836506b60b4435d47138af21b3a35dc8e30af21bc404882a70ad2158c18582290a2647e435d899f14ae296452a85d712b234e235dc5630ad2144c48a871312b22c2a16cc57905361bc40508077012215ec2b48563047e47dc304830b089a144c202824908550a6e2b68563096e028403b80910af219f42b4836506b60b64146858f0c02085c14d823d061a0c2c28991f90f961aec41386f710bd209e2b185690a2624c44a48aa68e27158c2b485130cfa24543138959160d0a6e1b280a100ee0d6c16c828d0b1e085c30085f10ada158c25b867d04524a1c3e5895505361c4c4138c7b19ca33dc629879b03f218944a886471311209e1b282170cfa0e7424f8d211a22320c62d88a703f2167c4b8471386ca085c37b86191a5d0a6e1b282170cfa0a6c413849f18f633943898c52904f0d9410b867d1a22320c62d87138f3607e441f429b8cfa2a745578aa9155a2aac4ae8a65104e11542d082dd05360ccc18c81af0e251aee35d8c7b19ca33dc629879b12b207e4312897e8d771aec4bec49f1a41245664d82c118390b660488579047608fc8fb830b05b2163c25148a58ac601dc2288d4319d634143a184351265128e67785630ad2144c2b684b7101a00a4251474399d6127c68b42d98ae60d941b380a100ee49942b185690a2615b425b857906c2166c10b86090f9611344aa825f238a217c48a86f705b233ba37bc67d114a1bdc3a149158cfa20a43cd862512623522414c91513ee01ec414497b886a34124bcc0910af6001a4bbc1bb0bea2a624b7c109007b00f404c4965914a2aac2d0895c92c308fc0f582a692a72a2c2d0895292b70fa400484988d4b165404885790ad2158c1ad8513061608fc352828c92b325649578c3492b313bc2758c30929b19f40538b1d0b4226024a5c0a71632191c5444949988634842768d0e814302842bc86cf0d29238630e8d108f231e6c2fa88e10f21077e3cd81df0e6921a64348cf69283183c57449358c9e190c576492fa33634c45768ae90bae2702470c5f50c8a1a0449788e1025e30da46fc8df186e34442778a15161617d4582493395ca2b9c3228ade92632abc553864515591ce639c84e7150e1914542491f89da2b7a251c4a3191d221669f8d0d1a3a10cc27588848d7719f435d849f1a2230d43cd84f10c4a23f63c88ab30b4625fa47cc043025123be18585148d4f17540dd42959a1a340433582948ab715a42b185151a62341439586a70ab5239e67b88e58c3233ca46bc4f107e9232e2d28af0910b464c50447398e722a0241fc62512c100f61b3803c8f2319f45588b170b4a25f2344c67d107d18b60fc81bc8c53168453544a39906308c335849f09de2c2a250c4a1094633ca250c8d7094117f657c8a0d094f17d4578413b8c52281a050c69502762f0c65d80a10c3632aa050c0a10af217f42cc8ca31976165c6598593195a195c2838689194e1974465843303d6079c3168790814317f465d85991946165c6598593195a15e432b8659012215b42b1850d0296142c3448cab096e028424f81eb094d17f62bc865906ca0d841ad88af242104ee34a88bd0b26165c2cc813b0bf920be33e80a71626167c55744a7812219f405081e7105e129c2f98817949a189c57144a78cfa2c343138a56827716642b68563094e12dc2cb85930cfa197469d813b102e23940f581e70f361cd4317888491cb166443782cd03d2237c471c8d7094733842518c0491bf1e6c40f85f51149235e24f84a5181121be2bd809110dd205e2c981798c36344209dc5790cb2195c2cb8599061e129c2bd8d3b0b2619742b185690a2215cc1b08d2b19e604ec1fb85e723b234d43078ab51532176c12e89ae827715e432c830f1882129c2cc8cf305e6195c271856d0ac612dc4658261044e1be43a986c30276009c0bc88171831129e2bc8659061e16642cb85930cae138c17985630a0e112c32e84a7119609840f581e7119e18b43cd48cf99fa17bc8f048cb8af6024400383670ac60d941ad80a1013a068416682a303da072401f924a894f158c2bc86570a0e112c271865905e602446868d2b238634fc67991d5094e47822fec5790cae158c5f38bd717be11445e585fd179e)) (q (ReplayFast.packedGroup 6 0x1dc228867d141a0a6c339836506b61c4c40d82d10946281c078829f020622bc4ed885908d61bf40648a04816302841c1838d0d1a158c03b845106b60a141b080b10dd20c4c25180a100422452277cca3087632ca251ca11141e27a43238c9b08b300a467b40b181420e0c1c6868d053615e416c80b10cb2195c93e82f309c631cc8f08c7e816302841c682d907061a342b1807708a202c465985ad19750e36057858f10bd02be2ce835b0706028403b8285053602442bd856d0ad202bc2ca868d071902be057859d06b60e0c0508077050a32ec64b826712c902be2ce835b0706028403b8285053602442bd85790ada15a405784590d1a166c1c6c6890752001c237838712b502be1ad8383014201dc14280af071a16541d3868d0d110e36374829b0b3a0d6c1c180a100ee0a14048857b0ada15a42b1836109de20f428484bf08e2197434487f3071a04140a8800701be0b5a1c6c29b0b3a19743cd80910af615e4284840508e20e0c2b982a30e6a189c3ff897909460e342f48957069d1ffe33e8ab90c8a2aca277c59d06b60e0c0508077050a0d9c1b092650626197434487f312aa13ba3f9ccbf04ce326a277c6890cfa229c3f9859f0b4613ba3f9c8a70f3619f43ff88288947073c251460199d6183c6734383870616642b180a100ee165c228859310de18046958cf31a7e10ec3d046018706166405085930c02008c672460187060a6c43785990ac6028403b859708a202442bd85790ae60d9c2b683650f361e8416c84030f9649943f981eb05460a9c39a82290c5e17a430084bf020e255c06b81288fe70d9c05080770af215ec048829b070616642b1859708a21e8416c87cb24ca1a244aa807f01061fcc3f685a30fcd21be2cc85930cb91ffe31485a10c8e258a3d0c7a10ffe16942d08a9e8fff19f457885a315410e0e1c18d468f971424203471393be19f4508862714191ba614d85790d77141c32b43838e260e0c29fc6191935036600380d9021113be475807b0ffd0e0e01080a085371aec3e5886f01420a6c2cc859509de1a3403b835b051a1644048857b0af215cc2b6856906c21ba46958689107e10dc6868403000e0e0c1f4842b001614fa41fc67d127e28342d08a0a8dd31f2c43780a1053616642ca84ef0d1a1ba403b835b051a19f440d883f0c4228aa41fc67d0c4a17cc511481b8cfa28443128a0c8f97028414d85990b2a13bc346807706b60a342c883a70d12008464344ef89de1aee14d85910b321aea3dbc0a715f216844b944ef90de13bc0488579014201dc14d859906b61654146823f0b2215a42b187130616144c8fc86a504e21f2c21b8cfd1a1e3434335895912991a966438c97190631fc64d84eb0cd62532277c0910af2028403b829b0b320d6c2ca828d047e08ec2c8857b0ae60d941d3881b0122028403b829b0b320d6c2ca828d0b2213bc35282710d121c4c40546a5990e325c3cd866b23ee326a277c0910af2028403b829b0b320d6c2ca828d047e1ba42c8867d1a7e345c693879b0c4a1c4c18586a51a8630ec27788fc8dd30a6c2cc8591012215ec1b287b701420a6c2cc85950dd21a3403b835b051a164441f83a90d1205e60bc8d2a907f028403b859906b6165414685910af2287440f8c871a4e34ac335883f1a5d1ba60508077053616641ad8595051a1644048857b0af215cc1b2823b047e1ba440dc217038607148dc46e98dd210b40488579014201dc14d859906b6165414685910af6206c1d4886f0e5e10dc3448cfd080e1a9614d85990e261a92437c29b0b2a34ea40dc6e9014201dc14d859906b61654146881b0e5e285c2f98a1c90371ba40508077053616641ad8595051a1644693881f01060a6c2ca8d17012215e405080770b320d6c146823f06ce15a42b187130616350c2899265187613bc49246e981220a6c2cc85910af60d943db80910af2028403b829b0b320d6c2ca828d047e164440d886f0752238c4658c871a5609c4508866b0dd234ba465c4c90cfa232c3cd48e38b3216542c880910af6323c69388e30f4121be33e896d15c22b8c09d85a11a4d206e05080770b320d6c2ca828d0b220e9c1d58601190e349c6958271143a19ac3898d2e8537028403b856d0ac60d6c14d85930b2e12dc497828b10de24c440d874304da24ec21d8cf3079607a44b2c65d0d1124ee050829b0b2e21bc3a1892f103609b42c9893106b601dc145856308a215e42b9867d0ada0d845058a0d0f26183c2d083e715ae24fc102853e90df028414d85970ac601dc2b684b706b624bc145893b03d221ba49dc0910af215ec2b180a100ee165c228896505b2100c2c989610c0224ec00349658b2e164c33e8ae115ce2b8c09d8d3f1a4e189c2d08a4d03d225b240cc81900fa23ea465c7a111961e4a4b0cce50876349a4a0c67d14ee2b845738ae315ca25b42d086471a5d205e40b8ae68e871d0c69f40438086087249dc56d07060f8a497c29b012215e44b087130ada158c14d84b7014201dc2cb84510b2602442bc85730ad20c2c28991f905b225944b882290bd224bc49d8931128a2b5c4ac894092771bdc49d8d3892e315b42b184b712ba28445078a090c8a25124b2c5630ad2144c2b684b70cfa09844ae894512b22bac5748aef0c4a17d469f495d82761bdc6a148e191c234ba344c67d0d11232e2fa88ca8f43) (q (ReplayFast.packedGroup 6 0x24433e856d0b02107c2d9827307c9127e2b181c908a215b425b83670ad20d6c287849f0d161c4c6a686e9015e018418582cd034a055a24fc5690ac6143c2b684b71a7e22945ef413b894a07241ad828d0ac611442b4813b06de019420385ad047d04ee25281c906b60a342b184510ada12dc24f8d43128a1c4c09d449f893e0e32252c04301220d9c02e84a5056309e4347820103de0ac410680c1013112963f2855485630d9c2b1835b0561127e2b485630a1e0724225856d096e197424f843309860c2c4ac853e893f343424f8cfa871b07241c68d4280870e7402188e685630c2c16681a084030174100422f80c20286185823e808712942e7806506de08bc15881c901220d9c2b6856306b60e746a68d431a5e326c378857f0e8611445f584030f9610ec05081a3094e12fc1668043054d1bc6158822f073a326c0e48d43094a158c37b845117d610ec37846f78b9e01941b780910e8615fa021c09106ca07cc0f881070462010c00344a7815e19f43d087b903ca04ec3c98625094d1bc62b68563096e19f46a68d2f128a02bc571813b15c216840f2896c8dd3158c2258d0f25161ce2252c2b1045e1ba40e48563089615b41ce8d4d1a1e1bc494584e9054e0b3425f8c1d0f1e129450381e512811bc6117839d1a9a1bc415886e90392158c225856d096e1bdc389894512ba1ce405781e50616250239cc5630ad214442b684b71a1e34844a2891f18851bde2b68563096e0724225805d04f247dc687894525162572378c22f03920e746a146e999360e762e686ce815f02bc33e8816845f0e7437b86f10b9e01941178371039202441b3856d0ac60d941ad857f0e86114420187cb03461ba425f82cd000e07c40838043839a010a374c56306b60d9c0d180a106e211bc1c5813f0dd21efc21d8be7178e1ce433583bd155d1ba66958c0d0cd6129437447bf8ac60d6c1b381a30f7219ac5f38c41183233640bd83bd12251ee633e80a715f2167c5514743812209e411f81ef06161bf2378c5cf056215b41b28c87192e19ac053860f19161bc410b879b07c6161c8e246f7856208bc0e485630896324c1b8864106ce15b42b4836106b613a415282a7059a12fc239846f0a2a018437b81a5029e038416b473997ce12945d9471385b210cc5e746fd81220d9c2b1836506b609e4347823b000e0b340e381a1043a00fc04c46f781220d9c13c809d03de001c01f80c089d30dc404883670ada15a42b1836506b60c2c28a847108e612fc166868f03e207cc15181a30462038c27481068dd315b40538ae708762f5c417860f07c602848e28bda8c5f15a42b186410a1e15b425b882718fe10cc499422f8dd2173c117868b0c5d08be2b485630c82173c28785c30ada12dc0e48d170e8634c4682873909d608bc5828b090bae2722374c56d0ac612dc048836706ca0e34317868b06de019437484a1059a042c0f880070546035c47c46e981220e34317868b06de15fc032856d0ac612dc32081c90dd208fc13c82a708a2079416686f70876226a374c06506de19040e485690ac60d84185851323f2101422880a104f2237c11d81c70bca097a347c27903e51a2e2b68563096e072404883670896197425082cd03e6043413c890524c919762b485630c82143c499873908660c2c68689590cd62c2a317c2b1192516b61858512856316b415885750d9e3522300c66b1a8d16b601488e48a7f24d457744ef86de1a3a261c4c309ce059a1c6c1c924e90ac60e4838d0b9e17342e184ef0a7e0c2c6a481c90ac6112c69d82b11a56343469a84330c1e15ee0538a7b0c8e2bca158c66b0562029c3078d32871b0e341b883828a7f0e341b880910afe072432a85c3005213ba1cec1c91a750e362b48563071a15f42e685cf0a1e0e740bbc06106ce15a41b0830b054a05540bb8006873b07241c685cd0b860e74277cceb19e6339467b86010cd6029a1cec5690ac60e342e785cd0a1e170c2b684b7039220344ac839d0e72252c3a189310c1e2b5a1cec38d0b9e07242e6880d12b2158c22585690a1e15b425b8233110a0e7424f8d18873b257450a872f1a750e360ee856d07060dac1f1800506de07242b4856306ca0d6c367850f071a0c2c0ab823f0d160a9a1c6c5690ac60dbc287838d19d633cc67b866b12b21f121c6c5690ac60dbc287844b0ada12dc40689590f721efc1ce87c0870702442bf429b8cae326a0e4cd47012217243678a610a7e02442e4860504fe461a050c56d07020f8a048c0a1012215ec1b28361117a164c0f4800705460724435821c8193328c65683bd193d02c6490807b106902be33e80af23220512057c6250c5e293a050c0af0b32158c05080770b2e11442c983830af221bc05886590cae1ba417984e305b21e846568d2704da233a058c0af10de0e0c1ad80a100ee165c14585990ac611442c980b10d12349c4b08d2b1a5e19ac50840b1815e165c2c98383014202c4656826d1a4d02c6057829b10de16642b180a100ee165c2288383012215ec2bc836706c20d6c3cd87a105b2020c277872f0f961c1c69f9265062620ac4a885a3120d02be057829b0af202c42c88c8724fa202a058c0af07060a6c0508077012215ec2bc8563071a114405887cb0192128e28586568193158c050807708a20d6c142868d05b203246868d4d0f8632ea064c5630142) (ReplayFast.packedGroup 6 0x1bee656842d0b820fdc32b8d2f1a5619ac3ca8a2d14421de432686fa92ef15b41f181e10d110a6e04881ef0ada0f8c4de85c118ee321c63d86890f360ef44bb85f507ee2ac43408645053527062c4857e937f2d8c69381fb191d26f62e0804306c210244d7c5ed0bce162412b49ab93562d6c0fc8b42935707dc0fe8c86934b02442de86048e2734a40dc84090bda02441b081f5181e07f46498b6703de2694389827904ad1c4e04881ef037210242f6836506c20d6c3898d09087e0a2c114822b248200244d3c2bd054926960fa80910372303c64981ef081226944d387131a1126a62de8602934f17b41ad85c10dd2100c115828a934b10244d28d0900be170420149a583721c4e3898ba28da316043684713881217b41b0840f04ae33542c392708cd30c8429387a90cd10d460d787150e2612e451c80b906a204624d0c17324ba0cac075499f8a620c9c92e499b8a5214524ccc0130729265e1a281a29327013c1778128931f2f145e38570931b142c238498b8182026a4c3c01b1b8d260600d8dbc92ff006c0128d8892fb10cc1f8497b981a302c1b449798d3a1cea4b9c10712e3135c094496d881a0df44b2c3f312c711d4271847092c30aec152495d8b1e15fa4adc50b08e525661b8927692af16541d84951972e2e541b4494d88221034717494b856e1fca4a2c593040e07ba386c70d0ce11f2e1e487ca92831b8c1f9493b82b201d249ac24700e52296452873a926715cc1d8492f8d0e1de231fc3df0c7d247e259891e924b0df423a847092430984113491f876611cc1eb88ea922b11c423784a911d5244e0f285b8920f07943c048fd85ce181a47cc6d9233e0892477c48708e11d6e1db875a91d713dc280857091c7183c2d448df802e3a22465c6070b7122f60818056915f1a7439148a7a36a0fc2452c6870445226e00683d5249122162c883d3076121be13682228c7f003431f483d8b2220f2434c01d1b05217e21983a28da71b4c1a9483d87a60eca417c5b70b660bc4415c4d50c0d20a68e88222904f0dac2c1857e9037046c40bc00900ad20368d483f09007138c1f947ff840a074a3f9c30305491f9617982248f9710341bc47c5814a01ca3e0c2450f451d6e3ad83b08f7f10343d7c47706f91e8e0fe81bc8f3b08940e0875185e61d423c7c69b0df11e2614181ee8f0307cc0f8826103ea1a0c1114775859a07ca3b5c2f30ecb0b341534763844607d413081ee8ec30c9412e475d8236039a3adc42d07e11d6618782a48eab0f54029475388220fc23a8c2a905491d2e51787148d73087c3a5424d865209322fcc5f90d71058e1b58162815b06b405642ab80860aaa38dc6790e351d3e1b592908193010c064474d80c61f2a35bc00d0d6d07fe33b81fe8e8719e495840d580860352157c67b055d034e069804a8e5b0ba490b46398cf218e231bc6790c6d05960d581648cdf19d433746718cea19c205ac1af0169198e33b8662823306b408c4115835a045208bc1ad022d199633b86648cd319dc33446678cee199a309c67b0c251c2e3b0872c8da71d8436946c58e161b12359c70b0d651a76385869c8de31d4c37846c38ea61b0a358c7530d611a6e3a9869a8e731ebc3a646c18eea1b02357c7750d5d1c663c4876a8d2f1e2434b47178f3a1d922aec7630ab91c563ae855c8e271d6c2ae47018eb215722a2c7550a891bde3a785448de31d442a243538e2a0d4a374c0910c05063e0d4818e831706a40c540b9835e02e20c9c1a903251066009841882c30dac0b04297864a0a5a0a3c36b028d02de0d780b68d1719ec95a45bb812216ea32ec1b124d918fe1b592328c7b1cbc8f540c1836e030205fc1b7017d0e561b58394817b06dc05e4173836605ca0b8c1b302e1100e1b78402834b06c40d241a1836206821c9c36b07250e661b5839888df0dc4237446d86e211b21c8c36b07210ece1b683b2875f0db41d743b186da0ec2238c37108e111ce1b8847287ff0dbc1ff440786de101a094c1b5025104960da812488030dbc200440586de101231dc5c1238918be33e863e8c0f19f431e45ad8cfa18ea0cfc1b1033d068e0d881a283230dac0c840ab836a02aa29fc06523f113a60218ca2894f165c53044a5885a181a24fc3530aba48f438b43cb86a61c6438b438d8b2a11249334367832a4a220e4c05b0f0105de1b8856d0ad2158c1b2836109320af423888ef0549010e1ce80428277280c048867d0b6a09cc3d1404380860e34501813b06e2024433e856d0ac60d941b081770aea173c2da82730f4613a415282a7057a0b3424492c082ef04ec2b181c902ee11441b88043012215a42bf85810b060d9c032842b08050d9e021813b02ee0e34501837106ce15b42b4856306ca0d841ad84e9054e0a9416682bd097e069423780e108e61454030814e82ef010c1c6809104f207bc106868f00ba280c09d83710cfa15b42b182cd000e12fc0bb846f0aea16cc1c387a2871b0e3467740af815e1cbc1e5438d8052200a158c7af0e0104ee1ce813a82ef02441b382b0827721a41c6813b0b9e127c0bb438d80ba07242b1813b0b9e112c048867d008615d42da85b302ee09e4319809c82ef158c2b4813b0b9e143c0e4844b0afa05dc1c686e9005218ba09dc0430276280c2b181c9094a11442b48361093e0dbc0328403080e144c185823d04be)))) (q (q (ReplayFast.packedGroup 6 0xa463f404f81220aac1b585870afe0a6c02785bf0e09013e4d280cb1a4e010c15585630536112c048804f17be0b6413180d303de1a3441f40d3934a2e7c14d82d9008632cc2b1844b06c226f46a187c30d1a081463282570486271432189c6809f034c00089a50196349c675804319660aac2c385630536112c33e86730ad20d8403b805b173e497461d82c30056058426481f5009a013c22e86cb0caa21946a1872b0e0e14540b388b515162a344308821086210bc293815b099e0d42264ccb3012219f42b4856303de323c32a88650e561c1c28a8953151111761b0825708ba10242f641618b0e0a6c02189a50122058420484c9191e07bc10281f508b91326659867d0ad2158c32a88650e561c1c28a8a891516167c533445d973e32cc1b08c6504ae090c0de85e90dba16fc8d8845c85872694065805b0086349c67585630536112c048856d06ca0d6c1f38b6301820f0c04f81a105861dd410d445d8e560fca161cd27196602440f78c8f137e1954432895f0e0e18a2157ca2f0f61098e5ef8d2719d615b41f38b63017e0f0c41280a5173d034e4d280cb1a4e0aac1b585630536112c2b6836501a62f7c16c8007001a004c1f3821d0f41034e15589a50ac60a6c225809d06d6297406040cb85560dac14d89a50ac6112c2b680d309920f9c00680cb086e1cbc2198bcb000e13a414d8043134a15a42b1836106b6016c61682632516145418984f105f627aa131c4e90b0e1bea065c2ab0b0e0dac04892130195053610281ee81970abc155856d134a158c14d844b01a613241f3800d06d6010c33e8263195a32fc065814d0f6d032e65f84c90122158c1ad804d009e053406580770d1a02c40f982cd0349032e065863d00560d841ad8bc3013a133402d832f062620720a6c63d06c20d6c2fa86450af605345744263855e09a44d285630536112c31e856d01a613241f380910cfa098c0f782c31936190c3db426384da098c13589a50ac60a6c225863d0056010c026804f08ba190c266c67d0ce615a41b080a715f220d443381af08c202e416f84cf0d4620dc51c835302320c8406182d711a11176134802b06c2273c64d85f5040a2eac12b8c6f0486271a157c2ab0ada26942b1829b0896034c26483e7001a0dac02185d30cfa19cc5088a0b141e2834157883f0c220134027881310b206bc16f83cf08ba13344f4831906660f2c3d58662899b32fc1b5836106b60bcc189822702861be445091b1175601ac1f8445d941e28441b0835b0c8e19144f48a09029b0c4c0a68006879f161c02186fb196d0abe4d285630536112c155858700860aba069c2ab0b0e0a6c4d285630896010c1db89770866034c3c982af995a1f0c37d8d2e81a725dc21982ab06e626942b1829b0896010c0488621195a0b0c0f780d3137a2752069c043195a098c1358b2b0c7a174c33e86730ada0d9422e85f5055e2be43c287870efa1dfc266870b255248ec1e7871b005628cc06987c90252271c433831f05be0f2a4eacd2f014e19ac6954621934a158c14d844b0c7a25dc21983b70556010c31083c30f7217d44de8643139f0d8465f8b6f04d2326c1028bab04ae31bc12189c2937b161c1b58091242525de1db82ab0b0e0dac4d285630536112c0488ce512ee1ee49098cf70cd633ca4bbc4e90e5e0e0c2cf80a7144a1bec3218cf6927b467c11346fb8b7e179c2f48409048226f411143838e5e19f451185f314550aae4d285630536112c2b683e3070613241558cfd19ba0ef466342ab870615b41f189a50ac60a6c22584c90df625dc21982ab127a3332155c56d07c626942b1829b08960e0c264834f00861884155879292ef15b41f189a50ac60a6c22583830992330c49ec40f12791bee2b683e3134a158c14d844b0706132437d87790b7e25da4dec6f923620fcc4d7c4e30cad25de1c189a50ac60a6c2258569084a25dc4cec5890bcd1de667b8cdb077a34ba37dc56d07c626942b1829b08960e0c26480c90ad21de437d899d0f8610940dd85f313f926762b683e3134a158c14d844b0706339431084c9069e010c155c99d05551bee2b683e3134a158c14d844b07061324064834f008610cc1de87c305861bec4cec20501751de62b683e31986333421987930f72190c31e4383853626946688d0519d6349c1de838306f21c7c37183f309c616ac6a1864f8b7e195a2d5c6490c9e012a1c1c40f173d02ee2b4836101750a6e02189a501220d8431d85ab05360e0c2c482570bda10244bb8d2718ca1de40fc81f503de323a4bbc3610086095c2b683e30992032449e897704861aa647386a9133925de1b2836106b6317c62783bd18a524f61b2836106b62e6c5c783bd1715239e39789c30bea271a3bcc043196633446758d2718ca2e7c12183bd14a11bee04881ef05551886344872f0f411326264872f13ea17cc4fc45ab8c76170402180910cfa15b41b085810b6617a42da83e50426095a14dc42d0c7617040218361137a0a6c0fa83830b12095c2f683f70cae239c4058cd5077a0de438e87270e2e0e8c2d586211a8d0e0e1b785c1070518ee2c3863a853726f44d28043012207bc14d877912ee32b416186fb127925de2b683e30d121e6c15585f512bd0a6e04881ef134a0a6c3bccceb0052323a14dc0430b8226943bc809103de0a6c4bb8cad05861bea3bcc361135d) (ReplayFast.packedGroup 6 0x10b404a8409048210bc064836b0492095a0bcc161076e024433e85810b650586048867d06c205e42c3860101fe16cc02183df099a17a412b8a0302c20b0a2fec409048210ba127c7951a5505e612781791a510f3e0468cfd007a0984120822317361be420791b107e105e62fe803d012219f42b6835b0b0216d42d981f502f204ec1f28287042616f493d85e9081209041e78a51188e00a462943cf8276330c0148c7682f3184420485fd19aa19f404885810b6a0f3c50181f5011a184c12085e90b7e0de438f919f0dc635246848179196d184e01e82610c26088c310c379234e1bca309ca511895184633e80910b0216d401e85fd079e079450185ed0482024465b878118d117f604685690b8618042c085fc8c03093c69445fd884a179a2bdc0912409155621691e08a830dc44e0424f8c2e093c6a444c9812226a2127c47f0b3a093a22acc01059a4772127c5bf0cae196404685690ac611542df865709c61964179803d04c202441b889c118d20e742bf8cb70b0e089c8f08cd50df21bcc216929d0daa1ba412786bf1a7511fe0468d0888bb196432b8455861e1442218c5bd0afd10be45283f0879f00f4048835b050e0a142de84490c050e0e0468569084a267405d42af8b0e0d842f6899904ad093e1bc84090e2617b412081bc83bf170c2bf4179807a098411182270482139c90685ec82ef0abc309414998ca31ac3ca8c6e8283010404d40a1a5460de201ec03d011b1704027cd470c32186c6a486bb1a3100f64d28d3b009e0db401e85c3012215fc2c38569084a17b42c08189134a158c1b0808d01420184116805d24ba196423f844f0282130c6a440a186ca02440f7821d014202440f7836d0afe158c0a486fd089d05261b6809125260ec2046c1490e5e00f40c4804f06da170c048857f0b02161c4d2856d0ad2158c212808d089e08bc64982710caa2fac5e7898f176e2dcc28a84f1081e2afa046c05d011a028402e91f70ad2158c28a84731029023602e8365042e15a42b1835b049e0234060809902ee068408284b318d214444d5865713061a940bc81df0f36252439a417780ba0282046c05d049e028404883b100ba0d9410b836d0ad2158c1b0925d000e002415e8c930caa0a8c0bb851502f202ac1c1808d00b10e0e2b68569093211743c8843119b5093e02e836d0ada0fa41d2838301390526027836d007a170c048857f0b0e16040c489a50292017411d8241049e10b404e83b101820e0e0208006849f0d9410b8d290d1220fc1db83a5103e31a468483830daa093c3168c7687071dc42ff862b1a8d093e36a91a7037a0de40fc840f170505261b282170ac6113c0a48c571776317c21b883e82930524127883f1a51093e12781f918fe10dc5df424f99fa10dc5eb4149928e250c2f9893e807b155405d803d009e0db404885890afe05162df8d4881a71a0c11240bf837a1b7426486d8807b00f406940b1a3620fca01ec6010c82155402789a506c20d6c1278313007a02c44ac80bf0176002c06040bf8c820d6c1b0824f0626013c4d28555007a02c44ac805b0132052c23891bb017502c61ad80910ac6113c93c81a5017e0a7c0f9814512aa02c45df8be705822eca05fc56306b60694048836505460b440f783b10f8e02c402680be816302c440c8a1081631cbc058403d8c820d6c1b0824f062600f414f85690ac6143c2aa804f06da02441c1805b000e05241d9856d0ad2109405d83cf0bd90526027836d00b6001c2b485630a1e0d840a481050132054416b800901810fb602080c08707013c4d285d3012215b42b1844f24ce12ec1c1804b014e19cc1668103020a10bc42d88fb1442277450881ad099e150428e874308aa02be9548700807b15a432085630a1e0d6c1b0824f0626029c2aa804f06da2694048856d03e60a8c05784bb007a113c217857b1442284421285fd03761b444a383ed235900f60ca805b24ee00f408340af8c820d6c1b0824f06260a8c048804f03e615541b689a50ad202bc02d8007084a02ec0e785ec815f15a432085630a1e113c21780af144234342758d1c849f0a9c127809103de155415285fd8ad2109491385ec849f32dc320804f134a02442b4856306ca0d6c16887f504d2093c28a850f24f212cc227805b032a25bc4ac45a594361be21c1c3830cfa17f22bdc3830cfa158c227842f14191556027836d0b0e02442bf84cd8b7e1a52264d1b1233e0fd4273822488bb19f43cd85f515fa25d42d28aa48863346423b8bfc885f0d941b0835b23d2059c90841418e5e05021e7c1c500161b441f443518132113a14dc56306b6027404f805b020a0682027c04f01a7269469d40cb84861b540de404f809e1604048867d0b660a6c4d285630896010c1b080d307be032c50182570d520d442748c5304862e3a1a8ccb7003a2cc41218b3e8197013c2c080910cfa16cc14d80d307be032c0b0c02901ab00745a140cb934a013c2c080910cfa16cc065829b01a60f7c1a88563089603541e7816086a310cc161cc7b00362d3a155c43708662f2a131c04306ca0d841ad816104c600a4908426382ce1f0c2aa416784da09a45df416189d203543e18cf681a719f404885810b6a16cc021856d07ca084c05d40cb809e0a6c02183610196095c14d804f0196315c0218ca7134a158c22586a904862e4a065ccdd1406)) (q (ReplayFast.packedGroup 6 0x23430585690b06108c02581f50122025c20683c3076210b463480c507df06f41e7c3f123621b721e1c1bb0ac6112c29a851b0d121aec3464097812e03221c5c61707850e263dd8d388193032469442dd8cfa2b642eb89b881930b743058569242a162c01e8d3b071234cc66a860f019210340538cb7079e2b521c4cd3b0c1615a416e92150096162c102803d1a6633545b3860f081a0f2454c42dd9a5231a430b8d3b007a19f41b08d331a92183c1ce80a704b203140a489d080970234331804b1a76183c3518d29081a025e2c18cd4809734ec1f7804b0cc617d4046860f07120e2c305867d0ac618b41c08ac3140225a456c844f074a025c16e8acb12361894262853d067218dc3c687ad0c2e19ba1c0c60b007a15a41c084228c5b19f42dc8d3b011a18b4331c3ef07122bcc1c5808d0cc6182c01e83610d4a2b5435386810822097c62b824b13a51a9e33e8b210096182c01e858d23ce16e431283a5161d1a064c2867d1642012c2c1868107aa0e945878b9b0c4a31ac0fe8b6a8d03160c3408b9a8d4b182c01e856908510fbe1c4838b011a198c69d860b007a19f42b486a508461a8c2c685b907de029c3538ad315820e9456486251a8d0fbe1db85d70baa182c2b4803d084606ec2fa842f0c8635242ba865709c60fbc39891a7073a0de464f46a58c16342435280a707120234331857518d2190c6a486570cb2138c179839d196e09142d282248d4b160c0468d3b0c5b183c69443898716023469d8091085a18b436583890d4a0e041d843898d9618b42c186a3085a0e2c046866301221b441d8838107120f5437d8d290aee00f4003892300ba1afc0c48411136d1bee01e89670bb6248c49c46d19a761a8c21b8be28d9718b42c18d3b0d4610b41c5808d0cc6024402585f3130a0ec41c083d515aa10445cd86bf96fe07f459846bb848a26da316c60b0ad200f421186a3011a34ec35d86a5014e182c2b4803d084619f466a840d0c591aee02585f315aa1a9e2068cd48d4b17cc35346a38c1634221c5c60b1a761c841c5468d8086329c21984e88d13315c2198c528717198c1b0803d0086096430585630896023469d856907162714579860f0bb22b0c21185830d110e2e3318361007a010c12c860b0ac6112c0468d3b0ad20e2c2ed853508460e042c187a10d1318ac656438b8aea0e2c32c82f30cae138c3318361007a010c12c860b0ac6112c0468d3b0ad2239c4e1860f0baa14d42118583119e32b21c5c60b0e0a34ec35f866306c200f402182590c16158c225808d1a7615a434488e70c7a176c29a8423071e0e041c587a10e9d1a263318361007a010c12c860b0ac6112c0468689049e32fc4e289c30baa10ba344c0430b56106c8f08cb68aab09842aa4663807a34cc3058d090b0a34ec6948663081a162c66a46638c1e029c3058569242a19f4316c14915a5168633e8ad512d2168456c462b807a1cf469146299a6a091463546138e32177a308c0a70baa012a305c7410aea1aec34a46018c8a24422fec0650479168e032823e8b3f0e0c6a4457b84c20b0a0bccd09011a00f42b4856319de15ec0bc844b1a76183c2198429158115ee684808d099b10445d14179808632dc6778563099a11340148c930c2e05e439244cd8122182430182610b8a352420d85ab0ef5117693e85690ac61172261c429072911fe687803d0e510e0e048836d23e90d3e3468bde855f024490e424f807a0d941b0835b1a7231b41228cbe831329040c48c4b048e2dfa0c4c245235d05e62e28d4882c3002c3c141498c3e351a064c21f06b60a1c66a8c931a76103413489fc811b34cc01ec47f011a00f42de8383019200f42de836d0af502ee64986551a9102360b0834f031205e41b2803d094e093a01ec0c9029210b41b68161076e00f413080910176161c26182af081215fc2df808d196e10bc1f8873b0d0e089c20d8c6f04862eaa046c0bb007a03241b68149011a158c2278095049113268ef83f0898702ec2c380c901220db40ef40bb819202ec0c48149011a158c227803d04f205e41a7816106ca093e10b824f076e1e6c1e7c64307870e746a4434f82f234a20a2c2cd020d02ee01e80c9029202342b1844f012a0db4003814501750b0e32b865909c60bcc8f041458192052421681790016182c0e28145058632b41e78ccc858703240a4842d02c20edc01e82610f36093c3dd8c9f07922d1a127c3b70cfa1a042d1859f131105160a28382829305841db80910761032602180c90aea161c1c140c9807a098406484e902921bec67b414991ca032616184cd0992465c01e8261019205242f485fd0bcd052606482c3007a0d6c02184cd09920a2c0bc8161076e09841b0857d0b7e052412085e304460abc37c834f0ef246c41fa84e309860c4c02d91e4829316fc06482c3099a13240bc8161011a00f413085690bda102421783f10e661cec3b98687044e109430082430292004c0eb82050786349c1278d2e87870edc1e187b916de2d8c3358b6a8c0305e40b083b717362eac32887b8829316fc264803d04c20522064c2c3099a1324021817902c20edc01e82610cfa0d840648cad055e0f0c2048b470f421ee46598205079a095c2cf85e915ee16fc3218cbe899b02342b1844b089a16f439242c3808605e40b0803d04c20d841ad8287050a16f4264927b0bd2) (q (ReplayFast.packedGroup 6 0x18ac6888d2f126213ac4e440b1808609840e481791a1209cc656862b1a5e093c11186f90b5602c2139c1c901260774021804b012219f42b4856306ca16d42d98215008e2564432851504e50ab60e481790ad2158c28788e104e7010c1b0803d04b2024c0ee8d090096024433e86730ad20d942da85b3055608542dd83df084602ec0c4880710ae26d40dd89a3137226ec4db81af08ae0a7426782df0a6e14741998319093d072604981c90b8a11720e4c273012619540ee80430ac60d6c225828703924632155c04b012219f41b285b50b66013410a4273812634242b1844d079e04ec0b38249805213a20b3c04303ba0d6c142803d02ce00a45058a0f19ce175c1a7413b9a120aac16c8bde81df016c02580910cfa15b42da85b304260f9406ac36b0491024e0218d090122158c1b2836106b60354216844b089a024c2e287250c0a15ec908409381260d2c33e809100960b742da81f501aa10b4684803d1936280c637872907dd024e1a5804b012219f416e85b30b6a158c06a844d089610b40218d09007a0d843208093140604ec141863304b20dac077805b000e02641c38011032a32dc1b08043007a09642b6856304e60bcc0a5920708e212fc25089cd129e272a139c36106ca269a077c03d0ad210a43208d090ac60d841ad83130a2a49740778777055a1d12049c04b012219f416e85b30b6a158c06a844d0086342401e856d06ca0d841ad921104e6084c31983e506d6004c003825d0126025402d86b886970b74021803d06ca0d841ad8381069648421c0c043007a280c0c442dd81aa05e464381790ac6112c2268091050607cc672836506c20d6c1668380849f00f46918d0908222e6a06ac17901aa321c127838905ba0e2a1e7c5c50dd10e2e01e81791a46010c684856906c2108c666840d04ba26c216ec389049e00f40bc8d23008615a41b082dd04b227144e185d5085226c21c4c17919ca34242f784350c120a0c5eb42dd8096010c01e836100260b7412e878285bb004c025803d0ada15a41f384c2849f00f40bc8d230086127465640d5849e31ec33e8091009616d4684835b06ca0d84021921104e6084c06a4273807a322c02580910cfa16cc1db85b503ea0d946238215048a0f7c1c58c76849f012c048867d0b6a010c50182730c121ba42e282610506079465b80430712093c30c82dc8713010c1b0803d04b234241e7803d085e270c4e389c50baa0e221e7cd0901221e046298435177509ce0218361007a280c12c804b012219f42da8d0908aa0f3c31a82730d12091448386a884e7012c1398ceb003a2d8a1e7c04b012219f450184551a12010c1b0803d04b216d40fa840b1a62319412289c3138a06f42ea83ce88173424025827308aa00f42058b5f003a339a205c04b02760dcc501867d012216d40fa804308161b6426284a718a51316501804b04e6024433e85b503ea007459f84a7848a06f2205c361007a09648cf86e307e20fd4208840b09c6129c17984e70cb6093c4738222894f089c112828f0c7a091437f4455808632da1c0c02712f50d3e21785d514150b7601e862882cf087c0b3834e85872a3409688dc853701840ab404b80961a8a0e6c2d1195d072e27882fb23c1025e16e8ad2809715d4048804b0c0610b43028261012e0b0c32c830f0aea195c048804b0c06182c2b4856306ca0d841ad86550a220e74908872503462f0c00f8454819304bc4784097807a025c2668d32812f182c01e8569085206ec1b0809704be03246a481cb1a46317c5cd824b0c8626ea0e5c03d06c2097c3058569085215d4048804b0c0610b433e85831a6631a466a8ba304960fc44db89b90e621b548d381bd06f20edc33f40c9807a0d8404b825f0c1615a4214804b0cfa0d941ad859d039a072c69c8c6d1756032412584a7136e26e410b9280839b167401e836104be0d942d089bb042e129c0c441cb8c1600f42b484290c8606ea04bc60b007a15a4214858b0b0a02ec0dd80971a52352432185a0838f1d9c39840c98aea0244025860504c2180c216803d1a7232fc5d580c5848e10ba04bc585012e34a205dc36506c20d6c0e58411171610340e540978b1615d4048804b0c0610b401e8d3319aa10341f88731234e1f2c1bc8b67077a08146778c93089200845f1404b8aea012c06481c70176025c030830b0479025e351803d0c16031404b8381009603240e385af0b16156c2b485630a2a3524694808d0b563354307840d1599072e01e8ccf081e2e72062c39d01770324025856d012e16bc2c583e9040a073430585630396113c062864101760a562bb9276818b182c04b8381009603240e3856d0b5e162c0e581cd0aee0fa4026820506b60a1c65b80070ac6113c01e805b0126156c35c80c483970324025856d012e16bc2c583e9040a0d6c143804d07c6072c0489267052a0a6c15142958ada025c02585af0192162c1f1809107d208141ad81cb039a15dc1b284c5000e146c14a88148a3715d430a44c5809603240e6860b0aee0f0e0338006852b49e416882a2819300f414a8189012e012c2d780c90c1600f414a83811a6634ec1b0803d04b219f41e184cd0d69032601e809700960d942d780c904390e2e2068a50852b025c02583650b5e087401e804301930f542c640c5807a0a5468740978c16342469d80c90b0a0d8401e838b04b2) (ReplayFast.packedGroup 6 0x1ede2b587b707be10aa3dbc1b706be06d402c821304bd1eb60d881b3121a04bc45c4093836206cc04947a1836206cc0da8845025e213208ac0b702b604523cdc8db025a24a23c9c12d0a4e24aa3c8c1b1036606d4428812d109505d60d881b304a21e4432281748f2306c40d986530c8e025a322c1b103661914049c093121d1e3618082a48f13090c0de41af835606bc038478585d6036c3c1c4dd02511dfe13c81ee8efb14b492e4105820a153c0d0453d8b9e14f213fc5c904fe08fa3bdd283093a255a3bcd1d304491dde15b82a48eeb1c5c36b477187aa0eca3a7c30b12c11d16000927e8e87002c4b547418a1211ca39ec2a505c20a9a375c56124ce1bac1d7435b849a11cc1ad847088330dac20c46db848647040e086af0db51b162c883d30d891cd602c80530016085a397c61b17491cb630d8be48e57186c6a247298ad6209c2bf858108551c860db81b101351c6e2b781b7036a014402c800d07c51c4e0db81b10882026a387cd1f0c32346a385c61919291c1e0fb8a508e0b192c2f046ff98560efc59c46fd836206d438746c782ca063c2ab86c68df715bc2b2856b131e11dc5e846e986421992368c56f0aca166425f46cb80522e32362c5830b6d1afe14f810687930f241de8b4c8d770c0c32c46b985ca07c235ac2e905c207c2359c30101751aa602d819506ce053c353c52d05ad1a961ed83b0858331f41608c068d470a8c19182a68d2b16044ae468d86ba0b840ec81d30b120972260c29d08c20e5a25ec4c10ac212f2344c36d06de1534226468186d60db42b783e28cff134c25b467d85c6079410d46738cfa0a9c0cec19d067e068c25886728cfb0d0c20d81a30ce7152c239466f89b213441d946638b32145c28a8549095e499a32ec55f089d095612a80ba8cab0ab4933463d80be110420146358b320d94933863389a60fa2316c5970f1118ae20883f28c53171c2228402859f0b3c0f946178d661c8a30ac1f106820b8401e45358016184417582e50a6a0762308c0bd00a10b9e2c9820705ce07c2305c5890bd517f604780bc8be7094c21545ef8b9e0d0419d85a2893b151c24e45db8c1e177a2ecc40f06f116ee2a78996815f02bc33245af881e16ae406837c8b43173c205823b067a02ea299c53305ad167e29882d68afb076c17481d6841f002c10781d88af711cc23884d1097d15c6362873a8adb002c102855a8ad3165c14181f28ac714bc05f455b83ae0ca40ec453d80ca100a29bc161040a14d62b981f08a37002c3ff4049809204a2274c3bf06f1139e10481ec899b16640f944c58a92153423944c38a0e11ca253c23f064a08ea250c20d03dd1276269818888ff10dc1fa445d8b3207bc22a823e88b310741e880be88ab08ec19d82e307dd108e11f83ef0475106e1a181050a9e0692205c5cf0bf90fbe19280ba879f07bc0f68579067608fa1c5c1b7036a002c1c54145836206d40a243b5836206cc185814e871708140284389836e06c41c14387801e06cc0da9208870709e404c4381876e01621bdc2c110a50da60d981b501cd0d962cc83b086c315e42b985e886b713441a7c54d017d0d2e283840485bb0cfc2a5814b03410b6626a862e8167134405942d386524892157c32d05a64942156c09f013a153c082834300b60682155c23f04760c9412f427384e601ac037880484e7225403687de84c7153c32e4259848e24d43c78222849f141c238424d8a5614bc23842498b7e486201ec03d242d088601e891e839300f448a41bb807a23aa0c4c03d0769040601e810082f300f41264167807a1cb20a4c03d24bd02fe01e8570817700f41b4404f807a07bc0f982e306d100f601e86950b96013a04bc2c31255024e09788ba811b1ef41bd404b8882101a021c5d7158d00f6046804306da00f433e83610126012c04b80bf164202ec2ec825d13ad02fe04b808d0096024c021836d007a19f41b085d50bb6274405d825c812f012c30b847e81230ce4338404b8ad200f42148d09011a0244049867d15a62b642eb80970d2a02fc02580430706052469d85f30bea10ba0a4c67d15a602441ad8cb30c1e17d465689ff14060a1a04bc093011a00f433e856906c210a412f809681270524049413b8a860ce424f40ff918e24640968a6e81df268c44b812d11e103260648896817f010c1b680bb80960aba058c07d00f610ba053c28310d9024e0218569007a0234048842301fe029c30b804b1a52167c3078d3a812318440dd40478026075a021c1790086072440540438086024c0e484588087342404981c90162011c077804b012219f412485690ac614542da82130086219405d82fb044102ee00d8b3a8163072404981dd008634242b1835b089a0a14304813b02ce098c659404780860d8401e82590126077402581791a12024433e856906ca01dc02380b10b6a16cc155821500560f7c21180bb0312264440381bb136e0a4c2fa8461072e20e405c40b1808e010c0bc8cad0c5602c421686090bdd02c60bc81c91a5e010c6568d090836093c90340478392024c0bc8d09008e202c025803d012219f42da802903ea339c2748c5319ee091405f404781260774021835b050e072402581791a12024433e85690ac60d9421686030afa02c428782ad10ca016c00382730b6a16cc023821484e7158c2b684b700860d8401e8259195a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5a016c1b10366045412880ad022a00b40498131036206d40d981331082133c0db87d70cf200dc2e981a70ca614e4441851d0632199c3d4875f08c221fa049c0ad022a00b43d082df099e19e40db81a7036602d429d812f0fba22dc14e8461012604b404b4093805a0454049802d022a02d409781b30f4206dc3ee8035110e00ac09d8893116e118414e853b015a0b7c2678679006e174c1b181a70a3a19d42ae81190b3a0f2c10e831b038622a209dc02d022a04b40db81b3005a045405a812f0fba22dc230829d0f4204ec0494119815a045401687a1099e06dc0d980b5025e1f7445b84610cf214ec0d3855d0d2200dc2e986750b3a0b7c08c8887053a060419b83350172227431b802b0cf904ee05684cf034e19e416f8115036206cc18f813b04a104b628e8092823300d414c8097812e157407fc691017102d60db81b10fd605d408a802d036206cc12886450a7221d428f80ad0f42133c33c80370ba6069c3af87a903fe024a056c115005a02b409881b1025e1f0c48640ad805a04543e181b103661eb40998880805b04540db81b3015a22d43f1849f0059025e0bd81830d26045a048c4cf05be1c42016c119036602b40db87e3012200b404b80b8805b06d40d9884b036e00b43f14097836602b445a8097063219dc0d8887d066206d4425856f06c6069c41b812d06a5024632d81b103660454128817d016a02b404b852111aa149407f887d036e1f8c3da80370ade15942b5835900ee05ec03d807d1836228c466809108a20a2c22786fd081608ac20f8491175202942298668812302b40d981b110fa045412880b5023222d401b85d30be202440bb867082fb025c0be80b5836206cc08a8097015a02d445a417d836602b445a83190cee06c443e8331036a212c01b85d30ade0d8c0d386670f560f2c096c2df0c0e193208cc1b3015a22d40db87e30d2a045205ac64704a102b608a80370ba606dc0d880ad0f2204b43f885530dfe05f41a482f90f76193426780970f2607fc3d287a7147212e41968119022e056c00f80b4865b0454056812d036206dc3f887910aa61bfc0be80370ba60be43c9809703fe1e9c517832f11ee0cb4481802b006a23a433e859d0d1619c237fc1b1022a02b409687b88aa706dc0d88115015a04b43f8849f853a19c20bec115015a1e440be84cf0f8619320bec1b1022a02b4096879102fa0b5416f89030f7a19320bec1b1022a02b418b81a707961eac37f817d0f26127a0bec115015a04b40d88317006e174c2a9809702fa199a37fc1b703620454056812d0fe21a562308670815b06dc41080ad053a2a22056c097151219dc34a81b7104206d443081b11212045401b85d30ade0d8c0d380ad0c9a18bc3e3859d0d161e1c1e582d50f7a18da34ac321151919d6230874b0d1519c60d881b311b204b4493466996da2da43358b608c9b04543268a8a812f04540d881b3012d19360d881b30f3518de08a81b1036628f447f812f115518060d881b50211175e2c78826822b06c408a45d5836e06c448e883300f628222d8c5bd0b1e1812232c5bd0d290d1e1ac82850b2e0a2a199c70905f90b0e1308098830b1bfc383417f886e09b4217417d82fa1934323892c82fb180448440b784c206dc0d8842d016d00de0d88037022b06cc0a98c3c816f027c03f8bb4806f05f40d980b7006e04cc0db81b102621f5c43f8461053a19ec0da88410ade0d8c44182510a3a0c64199817f099e04520bfc1b1036a06cc420856f034e127c16a82df10e623f4440417d816e06cc0d8853904a104563038880806f06dc0d880370fd604540bac4611215045605b87a10f861eb426781a7036206cc01b88750a3e045412885390ebe1ea43cb87b305be05d40bf817d0be219c41a38665012505fe30f863682fb06c401b80b70f4206cc43a87c30f5a133c08a851f034e094429c890b0ebe05d4049865b0cd2183c6a04115836200dc33b890e806f04540db81b3016e04bc3ee88b708c206c412886750a761e840ba81a70126196c28e8d371a82175c2ea860f112622cc69680370f5a0b7c2678b4a806f06dc0d987dd0f6e2db401b8035116216c44434115836e06cc05b812f0fba22dc230829d0362094433a81150a761e840ba856f06c6069c2f886710f621ecc51783970b3a024c28e875f099e18bc3d64115836606c419c8250816f1c3405b8a888123150c04840b7836a1c3443087c315161f240d988b5036e20840d88909034e0b0c056c29d099e0b7c19080ad030a060c0bf8353106e119408a40ad8642149c230829d099e0b7c24f855d030205f434880b702b602b23e4c70d036224240d9867705851f1e0d88909066a1ef451e47c38ade0d8c30347bb83620cb43de89028e1b06c4386812d0f221eec16a82df120624a43dec56f11f91eee0d881b30f760ccc12847bb8e1a04b40db81b10fe21eec14e89268f771c3409681a70f760c5c1e587ab0e1a0c5c096817503621e4c332892a8f7706c43dcc67b124d1e662e5857e8e1b06cc46e81b1036621f4198879106321ee446d82df099e196c33b81b3036e1f8c0d8887d02ea069c69b82510a861e6446c829d0c1e1c323ccc1b30cee06dc3f181a711b20a741e587990c711ee63c8856f06c6196c31781751a6e06cc0db87e3036223642ea85d701fe22643db8b6d006e00d446085b11115) (ReplayFast.packedGroup 6 0x2c474c1b7036a014a3f6c49908e10f261e48b59077e338a23dc8f308f6203c04187ec88f706dc0d8847a8cfb15940db81b10132026c141844a891b06dc0da867c8917122c24680be892714bc24948e785660a8a0f4c1e905452396153833d0782225408d924a91c70fcc37186ac91c3103c8d5412589ae049246ec01307de076a317c47308e213442a684be85b318bc16c88db89b611ba26bc4d709ba11ba45bc4dd116d2366269918086871614529419f8686042c0cf48d586de4aea435c00b10d504f609e81a286670ccc3cf48d186760b42467c58b03ad050e0a1899e919b1a5c35648c78b322082070c29f08e611c4070815302aa016c20d48c186560b5a338c32b0b3d0d36172834c8ba70b8433885d323ed1ffe3ff82228e7f039439f80ea91770bcc15248b98b2215fa1a6c4d7069922de06d8124916b0b2416681a091670b1427348b18b9e01941829230915f004c92c4497859207b21a7c497069d226603285cf0475024e44c809291570b1444e82a291531dcc3ca48a5854e47ec15248a3a0d23c6423b907a913b0b1c1758106897b12f425d84d307612266289852b0a79225e0a78343054d154604c8551013908fe12f85c3047d225616681ec91270c2c030823691170d0405d435b8af20d6c202434f89a20d3a443c52909a2151c05f43998732492224ec40f07e50e661cc849d08e1220e2a480be8ac749241ca84d10ac52206133826d20f121fe30d8e4490fb187473d48758b021e62439c0dd0a6517f62cc85fc8f330dbc3cc435380be0d4a1e7c5cb079d18562c2861490db0dc490e46718b9a19c23aac00d0ea919160318644893f164424f43b58b220ed2433c36f259901362cc804c865b00fc345429985320174196445585321152099c593026521961b6845290c348042b3925c90b7170c100485380160762428c05d0479115602e84548c2b000c30a483380be110441945fd82ee0f6c10680090bf91efe1b786848adb110493342f98ada0e2c10282f88c8b172c3df45f78552191217cc2f9017516a62fb85a88c2b164c30a484d8b2608343bf46338c36405a2fec1ef0bfa0152026c449071a013431983b09097099c772484587b20eba420c40f1c6120fe288802c906f103c12186ee906b103c70946378c6e06f20f0c1bd03c2088a3adc7230e761d6a419c3b106a6499a412c61b20ad20861c5882086a705f422083530c7920862b6814d040a07c40ec83410d6a02ea40fc44902ed1d6e206875a8c2b251410381d90c2a075a40ec0171b09206635a803c902b00640128da8865b09e419644cf8b8e133a406d1610c32458a405c47709da46aa33cc4ed081a46aa048c6790121201619381708fff47c42ef47f5881e399a3f8c7dd0d251fae12282228c2f103c30b47638ec61e223f1d0c90b02430a3efcef10b023baa3bac77511c51f7620687c28f9709b411347c9888e02fa3e3c6dd0f874a748d8875b8eb60de23dfc50d08091eee12587ba8f7b00646b347bb882e056c3c9837c8ad3184c1be43cd886e0f32099c133076901361c68449050615a431682ad009a0ec23dcc0191ae505be0b780e88f6f10448d2897907e51ed619f81a08d1b1a342c1858722c91eae3d585890b02412a3d9d1a901511ec67e785811f8d1eb6841858120f91eae826858522c91ea67a285811e851e8689f858122851e6e1de90ae8c2f470430b837c8f2f091c1124793915e01d23c8c5811ce11e1e12592a08aa315440d0477ba1e6160c8aa475fa0161604806474da2aa16048ad474b882e092c03a471383f21e22388c24723451c3623b8f228e0f11dc7a246ff882e02a2374c01d004e361a359c01d004e3652355c21b03a51a960138f588d2b09143bc4693848a1b7437c876303791a3687c858121ed11562ba857304f21a3c3bf845504011a2e0f781f305c6087233ec05300a20edc0fa8a508c6f18dc2ef4675a22e160488f4671861a08f2091c12300a1184e309871e8cd3456430c915688d30df43558468868b0d140d0466789da1efc20689410e3d194e16281f28247048c09284e100a914962a4899a826705dc10681f102661492326c575060a0a9c1a0823e8c8f0bac26b92008c8b07d40df46378e321b622e9c341007906b60d68ee68b470cec2d145a18ae616822d1c33d09991686254866f08dd0d3e1a784068abb157c2b084988aa715d432b453985ca049228ec46f0a3a11ca29ac1b503660392292c3a50b71147629484988a3312a41eb81748a2f0a2c0f744d589da0fca267c43f080e1dec201449f87ae12b41d944978a5214bc202449589b616b222ec4ab08dd107e18682a4879f141c14d835b86b6101a1e5c529017d0ed61ed83b287130c2c1524383892e159c24a4353893a101a1a5d2012406135c1d6434981ca482c07643378e321c7a0d6c4771cfd02460d68090866b0cec35942218b22088218ac2050a690abe18a82ae866301942d0432d88ba133218fc2e30d190be613b83ce85bf149c37440b38a8e02ca14dc5cb06950a6602e838884ff091c111425180ba0e0a115c30b053507fe1b8874c820b0d0c082418180ba09fa0bec05f0e2505ee2cc926682ef164435241758b320eca09dc061076904ce26a88fc825b173c2d1411989c2264a08ac58b133102d61b6922e815b1ad41514097854e0c8c15e40938a32157c28b40378526)) (q (ReplayFast.packedGroup 6 0x3254475c02117c922fe0a28565036206cc2b588bf0a22143c942805b11d523ce30d8b9491d73244010834691971cbc5ca48bf91761bf467648bb8052208e0a28c9084e706dc0d98273117e208c03489ac914315942b5806110ce145243cc5cd046219620e2c56f036e06d40e283e490b3164c413473586c606dc0da8734907f018c0a748318dfa33c2404c0010aca06c40d9856b005a053c28845a5979a2f043ab8bd8818b104413380c480fb06dc0d885a500fa202403787e901062002404c1b7036206cc3ed80830fad01f60d881b300da01f403588708b4b1f8403585a48fc306dc0d9880900de1f82409c565036206cc2b5800506e2143c0a847298c1e1ffa367c0191689061602d8150806b1b3c01a818507161c2e00c8b648ddf2da4368c61b16a91b3e01a81451825132e2cb84ca8d972ec400c8b32838716640e14035806a1af6648802919d9189e0108c7c8bf30c3c285802c8be700645a645e786b222922f2c02118f116960d881b3114201ec43c443b8d962e0201ac35f006a09721bdc36d23d9044666b861b199100d60c2843b079200d41b68363036e06c41ac81b5070e070c2c885951a4a0a1c6468bf91a7a00845ee809f01320e9c1d5800100a604245b0821b05a2304408881fb06f50f262b2835f0ad60d641e4443b806a0db40c2835f0bca169421d45e5806a0db40c2835f004232342d2c5950b4917562ca84ca8b4b0974265c5bd138111fe0db81b10892026a21dc1b703620d641438bdd039f016c04c403586da06142b2835f0ad60d6421d803500b609740e789c10b7e0f2618985150059073e0e7818504820e1c21d803500b606dc0d883590be20a1c04f835f04ba0f242c4800106c606d42bc83a707562294168805308e611bc17982a309c611d42f382a9081211fc3778815180d11fe5f68c25019e2e120e7c185048210ec01a805b036e06c41ac85f1050e027c1af825d079210b40e7847b9972186c65441cf8aca15ac288802d05e6089437c91b11826009463e81cf07e90f261b6856503620d7c2b58359036a1bf40848511075600b40e18312806b00d41e4443b806a0d642f88287036e06c404c83c9977a00945d882c18dfa0d1a0e1c5bf138100d616085650be201dc2278359050e06c40da86fd020e00d415281c304be0f24187802118fa32042758c98879300840e7cc7d190213b461041c38aca15ac288830f0a1d00d61e48185048206dc0da81cf0386014401a82230df246c414f8021005a31f4271847e85830d642b285f1079201dc22782870ade0d8c0d881b505a20b0442c88f51422277c07a8c170c4e181c50643c986c60d7c1ac83c884e306c40da83a9021100d62b285f100ee113c1ac828706c60d7c6528b45242210dc138803485830d8c1ac82d1036e06c421b85f91a160b044f343c984da09c49084035836e06d442c8813006a24fa12fc1b703621af42ea422d8b4a088a0f3d19f117608920e2c051041a0f8a0c2c35f04ad038e2b2856b045a018441f4093838a11ec032836f06e615ac2f98565036e06c41af81b501c6024c0f3802d0a7e08a41e481090132097c2f2843b08a206140ef443b8756077a1e4c1b7036202641e48bbd004a2ec21e4c021003e2ffa0f3c1c508f60fdc04980650e4223ca0c2c3630b2a163c10b871a8127038c0e2847b0b9e0dbc1b9856b0be615bc0db81b106be094412f85e501262ee40ef80b5030a164c2cb8c5107c61c6c62e8c630876079c265409386e615ac0e285f306be038c23d836f04be17942e78409012606160db81b104a215940ef80b50b2e1142049c35f06de019412f85cf0aca101c09d86cf028a024c0ef80b50b261b4438d846f03ea20c40f440e3838a11ec2e7836f06e615ac2f98241081206dc0d8835f01c6097c2f28729030a094446581b7036209440ef80b50b260f24528837903fa1c7c34b88ea830b06142e7870b025615942b586cf0a251c2e283801b0e163262475cb990f8a2f52394c47b01c60fdc0e2847b00ca06dc0d888eb04a21ca459948eb836e06c45a0802101362cca394c3730e5218d40118b4c8e53173c1b785930e51232e00b8bb8830b0904465813b030a005c5da4185836e06c40be8251030920c61548475106106166108b39030a307a465c13b1671178e5e4801f180511ee1b9856b0849038e0e2802d045a08a41b9856b0be609041af825f0bca14fc0d88373081206dc04c8867002a13bc2f1802d03620dcc4338015036e02641b780e308e211ea2f1c56f0bc60dcc21681b30ad606d40748475091e11cc24d83ab07922e845b283770e3a1c7c393869707461f145e445e38aca16442c7845088f70dcc43380150ade0d8c0d9856b036a123c074829f249607b41fcc909068f1cb45e841c586e606c40d9835f0ad60d6412e84250bc607141fb83f9005a054448141c5836e06c4483800101360d7c12b81c511d609742f1856b06e610942b7890b11fe0d1c465859907d20f2423d8be0919715bc1b188ca9217241c00081b70362026c4758909177a006c5994909802e00845a049078ad60dcc212836f06be09742f18359000e23541fd802d1207195c18948ff86de270223dc1b7036211ea465c59107ca232a475c56b06e623ac21248f7888a0a1a475c56f06e60d7c12b838b001606dc0da88eb00a2084c1f1817d11e732440108be091d7) (q (ReplayFast.packedGroup 6 0xd640a2853d031e229203fc35902fa01fa0c7c12d0362000c15380f10ade15940db81b504a2079413d84510a3a0e9402c801f0d95051617981b10366053c61e82f3036206cc0a785650ad600b428a80f1028a0bec00f8be902fa009c67a414581e205140be8185803e2f020a2c0f1025f009c65040fd805a15940d881b30ad6144c41f850e81f303c40d881b501f203f442741138df21db438282248223090c11140f18006304a071c2f30ef102360fa83b7011903262c081de816306c40d980b0818f06c40d9805b029d02c6284806302a1029600185e680ff10fc146403b891211ba019c1b7036209441b1835900060b44018c30d054d000e2b2856b000604ec0188823004200a401d807f061a00cc0168b33169a1c8422086fd0a2100ee4118021006200ec1db8003000201744748b3280ff01fc41180290dfa0294418407f80fe1c3a03ec5650ad60dbc1b885108067000c18682a500760edc1b1835f10d623a2018c03b028a06dc0da802b006200cc017801d00361f3c63c81b1036a041c37e836d00760edc0a28003027615941b181b70ad6085410d85910b0a0ec490e8513005a0a7c8dc84ef0afe000411985c906a100ee05886fd00760d1c058836d0006017403e8006816f1cbc4a8403b802e00ea058c145007622ec00d8c78807700ec45d8cec814b186467a403b86c60d7c37e803b000201f416086ef10ca002c4d3814500060c3403f8021190101fe30d861d1a9501f600081b1036a042437e836d000606dc2b5872101320e941d58ba102fa2024114823304e615fc1c78424807706d40d881090dfa0db4001813b0aca06dc2b58867000e144402e80e3005a0c34118803b11d21d541d2842504be2f8201dc6fd0ddd000e01d8145000610ea01dc0030dfa232a001c07d0ade15940db81b10ad60d640da803b0212051403f800301320a1c23f84b706e211c42298375000d000e03e802d028a01fc0d881b5020e0a7c08480030ade15941b181b70ad6000447480510a6a085c1ed83df07f1020e0d881b3030901fe03f8b4116d200a45a686fd0da101fe00d8c908077032401d8b33028a006c5de403b8192000c063803500fa03c41b181b70362069c0d9835f06b206d40a28285042a00ec5949211168a31240fb80a50ffa1f643e787e70ff21fdc28f831d025e14ec147826f0d8e063c08986d28077000c1b180c9028a08541ac8285016e01fc063803500fa00b417981b7036a020c6228b3d0052099c0528c510ff21f4c01d81fb07a6203a041c1b7036206cc12182250df21bcc34d86d501062d04133880111da224403580b08107090c2b281b7036206d405282710f8a1e8c3f487d10fee020c13384090fc2321401d844d07a609ca064c07f00060d8c0db81b5001a23a402883df028a085a05bc0c7179a0514313407f8006031c01a807d005a0bcc0db856b06b210940a2828500fe02dc03d842d070e03246528c7d16a2044462a40c9881e03221c3c1b7193a31d45a48c4d0223099c13840c986c608540db80c9188a2cf46248267014a2042064c363036e0d7c1ac80c524222d140fb80a50ff503161219206816f0d8c10a856b084a00d45998bb9177a2f045e68bc5048607dc207893680ff0d640a282850ad6031c2128003006a01f401682f3036e06c40d9807f17722f045e68bc5048620dc207848d100e264406492070002054405b407f836a06c4063810900fa0d640a282850ad6109400180350aca06cc03d842d0d12113422786fd074a23a439a8001001211940a88c9100fe30bc5f88cc519f233fc62a84770f7501fe2b5856f0922044423d840f018a099c689870713f5000e0a283fb018e00d403e802d05e615bc0db81b10ad60d640da8003020e002c47480510426042415f83b711b21a040fa83e3000e0a7c37e81db242a01fc03b8067050a0c3c12fc25f00f6341c5d484eb172901fe46581b703622f8404f82611922078c37386e5253a467c03f8227194901fe2ec811080070fec2b781b1036601f403f815100060e6c1c385650ad606d408483f98fda12da03fc0c7006a01f40168363036206d40008107053e076c0e985850435000e063803500fa0d8c1e483f90006086c2a981d4800701f40168359018e0f241fd803505e615940db81b10ad616140ed800100060ff421282870132113c03f86fd0b220924465807b179a2f442d284ed176917965f7815b17190ff62c791f487f7031c01a80130b16076c1fcc07d005a06c40da86be818f0fe403e802d06b20d7c03180c683f707dc0fd8c5c87f301f4016835906be06c40d98151018f104c189407d836e06c41ac8145117e01f402f809911ee026a03ec14500fa1bf403f802900fa051437e807f00462ef203fc5e5179101f61ac8145050a15bc2b28363036e06cc1af856b036a01f430084b707f21d5400580090922095c648807f19522f444a88bf318b2099c121899510aa031c44843f9828a0fe2138c0a50486200203fc61b11d501f61ac8145050a01f41a388bf06be09742e082570b120e1c0a2856f0aca0d8c0db81b1036615ac1ac81b50212235425b851311fe0dec13888e90e5632a44a88b55186622045f980a502b61f6a03ec8f506b2051414288bf06de001c1fd83fd00fa186c5e8407d91e601ee0db81b1036601f4376807b132201a444f407b80f601fc48b48f5828a) (ReplayFast.packedGroup 6 0x23602d81971315020e172812880ff000c00683d509660ebc1d9857300fe49242ac824d0902220a03fc573074e0e52023c58b008d01f62c3843080f700343df406f886a0fc2001c0f1004e000c676406d8b220922001c1b5000606dc3aa870b01e100d62c88826806710cc46b402d886e0fc2001c003005a334c049856b085615cc03685e8800700cc01681b1036600d4031815107ee02c4001856f0aca06dc04d806f0976499a037c0f1004e007c5e4406d806600b42b5806b8b8210aa01ac0f1006600d40be818e806b00b42b5842b006a086c07885f319a600b4049856f036e06d4034800b07c6014a01ac21b006a314435e80f1006601b40fa806f0df22e340358ca10486063467a85f300fe1c6a037ccd3005a102407881b7036a4a7400c837907022d32036ccd3171a03c40168409036e06d435e806b19421e2412186dd14a21a6c00c83b700ea2d3402980090bc901ae00181b7036209442f1406980160d0a01ac08d01e100ce2b58425005b03c401681a7005a073c016807b01e206dc0da81df178a00cc01a807d171203cc034806d00d601bc3e8406d836e06cc0da8069108601b43e6407d805a01f45c4402d83be01ec016864501e2020c5da817d011b009c6154083810601ec016808d0002017c05280b7018a15bc2b5848e818b03c4001856f0aca06c40d981b501ce2eb40ad884910f603dc25d88d2816f06cc0da84750df6039c5d640a58b96000c2b281b7036a141c26183ff014a11441d280530d950296283843f0c5d0236078807b005a0a6c0468bd102fa009c66f408d805a02340be872c811b03c40138cec810700b407881df16e205f4114407f8b2621d2016c02d00fe2de4041807f06c60d7c1ac80b700f615bc2b584991319020e03d85f900f615bc0d881b30ad606d424780e700024a1203fc0fd00f603c403f8033006a01a4079807d80fa07ea034c1b3036a01a4423407f81e201ec016801f036206cc5da807f01060184188814e810703c401a8bc1004a00645de8b33071601a45dc80f3048607ea034c1b7036a215c03487d480ff03c40d881b3036a21dc079884680fb06dc0d881b300fa21dc03487ee80fb06dc0d881b300de01b43eb402d80f603c41b181b706be0d640da8025003207dc0198035010601fc179802d17022cbc1c58b7d054a0aa415e800906d201440298475011900b60198cb505e606c40d9840f01de04ac016807d01e200640138243048e02940628b4d167a070c5ae40c58716319a041c1b7006a03c400c8025036a32945c88b5118fa0e2c62a824303f603cc119407f80f607dc019803501e2009403f8b8118e2103c1338243048e31140418c8880ff06dc03d81f7006603c400c856f036215ac03f8099013619f4130842d018a103c5c28b2f23c2138c2768b9508e2219424c40c584c203c400c81b7036206d407c84c9168a0fc439891a706f20edc02c81e5120203cc42e407f80f607dc019803501e2006403f838b165e2d142078267048e2d74041c5bf0c1501fe03d81f7006600d4078801900fe2cbc5a28b3d081e090c133407f800201ec0fb8033036e06d4028805303ea08341db81c5009a2e8420783790e3a1c7c3918717233e1b8c36f807f1892318c62e83f10b52089a03fc789196901ee03f807b170a03c40db81b1003e2dc41288025170101ee062807b0792334c07881b70362020c128812d004a3082096c0c500f60f2466980830aca15ac28a80fd025a06dc0d8825101e2000c1b18359004a03e464c84f105a22922096c0c51a0d03f62078d06810703c4041840f0289020e07881450aca15ac28a80f1036206d404181df176a13c448c80f310c5020e07e80f080f70314669807f0aca0d6409d8cbd006a3294207812d01062f04145844f00f5020e09d8cb1194a06dc0d8805b01061c84271842d07e61ccc04c877304c21e5465c412d818a04b402d847f0cfa1af2096c07f027604b2062c07f03ee05f406280f1036e06c4128812e8463017c31440c5818a07da063c0090f7d03160be86bc80ff031410f807f036e06c411883c9198a077c0638bc4846708cc3e841fb836e06c40d988f110e201ac3f441cf81e205f40138cc0818b01fc0fd823103be341c10f83c9006a103c133826f07e2073c39d80c50d0e2482137c1b7036210b41378083013e138c13091df093909be12180f117720064599838b004a2ef2133c0f1036206d442b80f311e1073e0db81b3105a26c403488c4818b087c1e48813036e06c421680c5240e091c0e78565089a113c5dc85d517b1097e12188f90f1108ce0d981b5108601ac42b423181e2007c5f0807f036e06c402f82c302fa017c0db81b1044e1bd43b9821b19ea1af404d8099050610b4674879519e107ee03f80f103be2dc40fd8229804e2e3210dc02701e107ee10f81b7036205f41e48b91018f016c041809b0132138c2aa407f85e601fc06381f797c2077e00f80f0834f007c5e241858b7a47f20a2c01f179904b60c280f080ff0bcc016807f000222842b2856b01e2145402f818501e230f417d80fd803e2fa203fc2f301fa0dc40d881b3029e051403f8453025a30f407882fb00322db2096c6cf01e101fe2b2856b005a06c40d9814f0a2a14f409681a700fe1af20d3c1b101e206dc128818f803e2f820a2c5650ad60bcc01681b1036603f40a785150006)))) (q (q (ReplayFast.packedGroup 6 0x202c32646b98df21b7433787aa8d6b15cc344c40f0f8e1e2233ec5750ae619f43d680210fbe20cc01486748cfb1a242ba8573003e009c33e43df83ea09841ef45819bc616046f4464d8c9a1d7a350c7911ce51a263d88681859a18fa33ec7df106619d2326c57500c219340b5466f84861e72323c72312d918fe2b9833480930bbc024421585c6085231cc0bf054517ae2de85810bd517262e482a28c6f10dc13691e08387091c3ff40ad815a070a314c4110e21189e3f982a30c2b0b1405b42c78a3e02dc15a82c70545182e2028421884202ea300c01d0052367a221c4430175159617d85648bf30f4425483b28be7186c89545ef803237ba2f1c56702c517562f180250ba9178e2f18e850036358a2f1c021003e178a2f3c7b91d1d179617786b88bc7005c6c145d5803e00646b445538ae6499c25e85470aa5153e21b854e870f186c87f437f870e03b2093c52b024e14521a3cdf904863aba10ac1e504290b561a3837f05a90956294866f04a910d621a82a48ba70b2c47240a5888202920b2c32102c91066006841886730c1c44b418f8b16063a0c9c339032517261749244805f117c01741b58b0606d22d4c00b118d169617f87768a87002c41044a18892255a1a3c4d9068d0efe2c984a086a30b34085423586d608d219fc3bf077a0d4212cc41704b1064e2a1819282cb0b7c2938164834703cc239414b8a960cfc0a581a28b470cf401e456f8a56151c05d444d8a4211320e2c5490389140e2878503017510661ee841909ba014a1bac73b0d0e1cc436a82450f3908f62a384bf0ace14520cbc031032e107a0b5c06106160dd411e414f859a016c0ca88ab029e0a9c18380b6829f05ac180814e870f0e1c237456b801225620b3c05f02cd15963e5826d11521bd209cc18d05f604e22b1c2eb116d11b6079846c8abf0c2c1f143df8b3207ba049c21307be024a2adc59105e1155608d853a868b026c1a2809c8a9f09b4437892f249914f67828f9908ee3f0229dc00100a50a3614690be80f30cac439402f805e0a4403c80b88a6b0b3419a45338e3e1b8c4be44e989d2258219ac335054506c60d8827080d7018c27f855f03fe01ac20041f383e61ad419145258b0609c228fc2b90fe5144e02f81788a2312cc041846e8a1f11cc23884fb895e13be24280ba89d700442c584e9857610d621a82a289bf13d405d44db8956047408544cf8236041a261c4d308dd0b5e1a78367064e0b5a260c55b04b9052623d82bb096e0a941518149069112de15d8186893f186c6af44918c3237c2247c37107f9123630e861b22fd122e880861d21e511fe3bb80b688f70b144734465856600f2211c20d0845012e02f804a88bb11cc22cc46f24ce1524294866f0175114609d8360889b199494c847c888f137c303443d8b060ed431f870302ee1344297854d017506262c28189243510ee1b688b8886b0cec0ed81d905c60402218c61b2195109625a843d075d108e2c981ef06d60f7c0068055000e021e04380bc883b103c4534125824a137429c92628817105c12385e0880f0c341f1c2a507c60a9a0dac83d110a0f4c2a681b487f7120c22e41518a1210740318489090202ec0a881578a9e1d020a8c15702a20c9c29943f9882e13a21fbc0c106390fbe21b840f07e10f8e170840b0bde00f21e7c29f0cb107c62cc81f0836b00440da92488797103441a43c989c62492050c417049602821d5c1f9037d06c628481b108e50e9e25980b0873313e4477438f891226321c5c9a101cd0e1e32380e6836315d42848063036102c60588472870311cc0d8c1b108e10dd6152873d00790da6030928d032e0e221b1c2e3016d0d7e184866085170d54145435b8e060f544994359890a11c2178c58323921b14178882b10790d46260883904e50b6e16d863885ab0f9422386ea822f152c0d140f581ea0b5408b434f8e8a49da1a3c52f017509ce230827286870d1c1a190a3049638ea1a3d0351c4a091c8154343848a090c729433583e61ad4153832386460cf405b4331849610443078636863b1124156838c8377004c2cc81ef03e222bc467834103750c462ba8579105d0b0e0fe87750f810b062c785810b6d0a6e95486a0851f49840e0419f833e068a0b2c6cd02c90a36386909a82731be43618138850b3ca43838f3c84f742c4207909684e70a7405c427180221224001426f84861d8a133c5490dd509560bd85490175001600291ec8467120405d40838212043426e80828453065408442218b2249e42ac84b301f2127c2a481f709f202ea10dc54b0a9e11ca104c11b021107ee10480b6836f15340db41f788de149423941df86e209220e7c3db00a907262e588328007000c23741c589f602ea0e1c2a70546168c19180b68007000c1cc41bb800620620dbc0030ac506d6001848a8367000c44541b180060d3a0d3c00306b5065e00185d2831f000c46e4189800618520bec0030f9105e600183ce82cf000c267414580060cd209dc00304a904be0018422825b000c198410180060fba07ec00308b1013e001804e807b000c01e40f98006088207bc003039103ce00181ba81e3000c0c440ef80060402062c00302f102fe00181668177000c05f40b7800602ea058c0030ae6499c2a4846f0b420f2a052c00300be0ebc44384068127004c4578585249216e426d82ed0c0d) (ReplayFast.packedGroup 6 0x402c1de8fef0f6a3f9c2cb90130866107471047b5877a07e47108243081e29423d8c243081e079a3b8cffd065a16643b88fe68ef307f41984771865a14e47f085951fde402c8098683048638823aec0231d3514e619685931fce16443ba42ed8c0e23f417682a284a31a3c060810504a10cb6319875d0a720cb22aac243038114e629a87b0865b3ff43ae832d0a6a40247ab805300323672029c3350bf20dac00681b707aa001c29c83650aaa014a3b1c4fb01ed1ad612592a4865b18cc19645338a6602a2196d0090d6a405a167c25104f201743bf832d000d013e2e1827900ba0b3c253804e8d6b1ad43ca475f89ee23ba35ac7710d6a1d8c35a90010eba14d43da8fe11fe61d7c3bc854b0f73009c7aa47b59fc23fcc7f787f120191ad63ae86b50b7e065c186841f245a21e40f780bf04711ad67f9875d0d6a14d47fe87b1804e3d5a35ac75d20020dc42df857f1fc23fbc059840f0d691dc680b879520123f847f99001073a1dc23bcc0271e9d1dc60ef87788ebf3fe42a58fe88d0707e434191c68ebb1d7c7f343ed8f621d720dbc0e7036e1dc42d084af0ade0fb23aec011091247cc237823d095612c428a824d0a5a0e4c3ae83e68f63039c24491f3049a11bc257851480fb0dac03e475fa02e186c3af41b7801a1dc41ea81b707611d7e3ba900908b21d7a3d6d1d1238d1eae00d8d9c8f530dac2c3921282c70f740b147a3881e1f0a3cec24103811e5630c90188f270084751479180423a82113c751044d0d7e079835e8ef33fbc806854b881a0dd4122896503cd0ece2a583b28eef21b418686cb11491dd60148ffc81c70a8c15382a901c51d8e2c6886c8ebf00947ab474d8d0e471a2ddc1070b76042a275c4eb12c11d161ea84b48e6b0c1409e472f8016084c0bb8555039d0b8e171881a896b206c25a82e385c6085a25ac8650012345426784b500ad13a600784e88a6f081429b85a303d91cb602e81968e57252c05b454b8a960ec2394c17d075d116625984590ab11c862ae899a85cb0a8c152833b05a20b8c17288168c3f03cc28745a78bf6187c2d343dd87ba02ea38dc2430ef1021e0fd800d000e02dc0f682eb010d137626e84d900a5152e254817c88d7067c08441bd8822091c0de86dd01a61a6c8d8807502620fca232c63f0afd0f46927846487531c2c220805f08d61002143c33d050d039e008848900760e4c1ea801107a2122425784b307260e941d4850f017614b407344c389b2130a1acc4f506b10eb6041854b0ab1068e24284fb0346140c0fb83ac87a312041e885a107211c2e385863c8e2300344ac403f807e0302387c48109bd1c36025870b8af215b209cc15b02711c1e3078e508bc712a427d84df08e114362868e6704864102286c2470c06389a269c05f09be02ec096c24d080104061f1923905fe0c14080812c884b003426984d10bc50d4e00683d5072609340b140a58b96017c025844110660d4c05285470a1a15cc212889b0df51c168d18f2c8dfb1be434d91a28df703041a246ef84d21ca2376c59103bd0fb61ac80ba813749dc02d83ed013514ae31e852b009510962208425075e12b405d46eb890a13dc23846e7817603cc25884728c8f1cec32342558b3211bc12a847286ab16441aa83b2834f018c28481a68697007c00c8d6a81cf03b41a580e68c43005c6cc41d78982075a309c4170c41171e20b85c68c07092c1228e3c8b8f184c1bc44df89fe137a21fc43f0b2a171c30146d38c363d2a368c79306f10a1614290f908ee456a310c62104fd0f5e30d90d086970bac1a5435587ae02ea065c0cb0de508fe1a0833b06aa08fc11b46cf840602da293c40d0bc1079e1be92a50e3e0aa40f340398df21bcc34d929d0daa01cc1bc80390379124e0e092a50dba11d48d8880308e102be0d58527015d0e56924849307291b362ba86588d9715d4363c3090cb10c8e30d90f284fb09f401e832310a11b1610d87b48d7f186c73146bd85fe0ca411c46b98c3239621b1d239016d074e1b181d28d430914069468d8d42386228dc245105207021e5c6711cf10a5e70483cb1c19053631f82c50ae6053414b82b703650a5e28d8297054905260078148816702cc2bbc61b1cf102ce0598e6a8aab022405e40b38aaa15dc0598e7908e212a434646a18c32386a346c0f30ce102ce0598e788cfb12bc25480ba816715542bb83a7016615d432b86708ceb386400c8d5e8ce3186473d457781621552170c2a5054e22941708355057908ce27f84f5046611ba0b7c2b9090e05ba2aac5551cae1a040138e168aab38d40148e56827b0bfc05b40e580ca0e02042c2a705460bcc15481bf127a1b6202bc11b0aaa015c042821706ae0ba409e80e4854315dc1504645876e1282043c001010e01422c0c3030cb501e6000830f0eb21914286807902a9038623882a7054a055407086708287018c0bc40eb800215dc15d80eb054a050c07241a9835206ac09b445584de1f7c22a80210f59115613787df0d02007c3d8426f8b021eb422a87e30cfa1e843d5868d0d42103c35c867504de4a748d88379073e0fc2137c5730dba1be413746b9881e15cc35ac6b50c9b1f0c0fa86f903de098408845818cfa1e843468573005219d4350840f0b021f8c3e186b88b0319f43d0868d00361604350840f005219d401287b1074e1d3402e88650f52)) (q (ReplayFast.packedGroup 6 0x1644124864104d219e412191c7004a1be4379831b0d364a743b384170c261d2c2f0837d2346131c0aec15d089919e672e802501f238322ebd0ad213a03e40128f7c893f439486a80f90fc10c6e899910701f23ec20dac7df0636127c014801b004a175c7d381b51f31175e1638dcd036a37022d0c0251b760b1c7c6449f806a085c2d084ed0fce009470b84ed0fce0b1c00d849e8b43006c0128fb51ba60b1e08d83c1058d0c6e014831b0cf21f7c35b85a10b8a175c3f745a18fbe19e418d87ed0d6e00d410b84ed0fd21fbc442842d0c360fd42d0801b0e7609143a68dec8fdf186c00d8dc28fdb01b43f4c7b50d6f03f435b881f0b8a175c86f46b7806a085c276821f070e10f40c8840907e61cec30d86870d6e449a3f0c0251f1e10f47cf431b8cf200d410b87df00520c6c3c7c01b1ba50c6e18d878f087a43aa3c7d0d506d6160c0c883fd1c9a1024884824323461e3c8e34679806a085c3ef87e1005213b43f387e908ee19e430d8e5700da39d23f4c4ed1c061f9e24e87310e761b54343866e8fc300a401a82170fc21afa3f1c03522151f86885806d1e7211dc3dd91428fbf03f439683d68fb744542928f348197032c08847d9803635c23e8cec51d9203e4743479588d23b9a3c1c36921721d6415487948dd70dac52e40fd804200d407e82170b62141477345b18a160c3c32d446b85960d042d88fb0878744441bd915286373cac21e8f26833f00342c386eb0006045e24086e681fb00a400d80fc81071564259850108de11ac041878306ae045a07ec0211aee03f418d8021025614e40cf87d081fb0e7418d80fd001a0dc40958035078503f6010831b02563b7407e87d1804a3a5207ec559096613dc280846f01fa12623e3c58704e11f1688482211f651ebe11087771b22361c2a58d848f5b372c1108d9287a737141108d8a834716441e980f70902068a2d0c01b1bd502c624480f6800b00142d080b10009067e2ac84b302360824280819e8f571eac1bd4209896608223d5c5a1016302c425780ba8f27019c4324791806a14f23aec5870e0514f630d914a887707e48a844058b8a175a1c8c58707210f661bd913c863714143d64231804237e20e2c6bf1cb9059e18d844c80db0db403640798f4210ec89f40398222393a01ac413007200d43ae84051fbd00e60e28079038a144c01c8035038a101c7f58e1f0b9608c412181670fa2401c3419002846300a47fa41c5880a071401c8035082600947a941c58052101401c80350f26141c2ac8790806b101429e8fe1006a01e40148035038a14f403d80a50f89071601a81c500f30dbc03c9276838b14f47108029006a14f43e38243038a1eac1ec824320161c4c34186dd253a1f64118816708121ebc7f847d98c3640523d5c36f00be114c3d543d99e123c2c0b386831e1907162e587d11ff900d60148405038a14f42e58ffd087e0f640108df71d4e090c34180351d490f6629e83d8838b10140e247d786d23dea0e2c1c50a7a00840128e808f8f14f43ec47c58036366a202c063080907160e2853d0f8e018c3e247c78a7a10143e2c02100363592202c36f00f2001a1ecc0210fad071629e81c500c61f120e2c53d06de1f1c00387db00f20dbc22983d908ee1e440e2840906fa1c7c391919f0dbe00843378df6838b172c20284030a9203f40e247db8a7a01e43ecc4071fdd1f1e1b7800700f21f1a3ebc4071d390f660108e7c81e30f6407847d18b2220ca3aec039208a14f601c882486470c8c87a44ad86120a9a1a3c50723e500e60148407007103f6256811d08d500e61a380fd039200e4282c02108d3186c77b40fd868e00e42c8846901fa10fc282801b093e090c341861b1bd9141600d861b1bc903f600d8db6814b172c02585050a56110431e80a501fa0eba234c3470b2210fc01c85cb06de1f4402f863d088214ac025840909c6141405d83d9075e126c05284ad0faa0f5c01284691f2e1d74704446988c611a4229853c8fa30d1c21f87d100720d1c2c887d58c3645aa3e8c0211da21f441218dfa8fa31a0c77947c9803635ba3dac01b1b991e2609880748cff19fc02c46b79cb242a412191c6868f17cc01cc7b508261f242ca85910072017c03283470f9900e62ca85cb080e00e43c4863d068f0d1c35b478983f20dbc20487d11cd242f43c482430dba1a6c8d18f3f08a61f4e00d8ddc8fa30d1c3e887d30d06090c00d8d588fa7006c6d947d18b96012c282852b088202ec1ec83af095a1f3c01286830486383a3e7c0251efd0d1e01083471d9100e62c8859506de39948a990b90486471c01c84090c7a1f360108ee080731be434d91a31e76114c11a8dd9007243b23e4c41322291ed6209911503921eb60108ee6868f0d1c34147959cca1dc612187ad0381104e28384128ebb090c34146b780423b92319c5130a73008476e42178c660604804412580fe226c09286b72472085a0c0d01703021e520cbc5392015060619685390ee2065c0c046bda45a02da0c0c6bd0b2e1ed418681810eb91af63e4859b0af200c420f922d03d60b1435e80b68f9316647f341978ee2065c02e87c48f8f008474f47c580423aa23dac5970b2a3f8a3b8c7711fc20cb42bc85730f6a3fbc0148ff31fce48b400e8d9d001a000c2408e210486038c16280f30cbe0c0c05b47b58ee23f8429c832d2002) (q (ReplayFast.packedGroup 6 0x1cb4791422d8e5a429a113c07903f202140dac0fd00721cb485f4079800a00e401580fd0e5a01e40da911704d200ac0ee8227045a3c0400d8d8f1c22127c2638f93082204942c38fc2845b384424f80b11f25089e0158e710ab213dc27184b304d2090c116842d075e130c37341b581fa00ac01c80050e5a01e413491111f7606d479d801b1bb239942638409081e1044876875d22a106d6888826903ba399408886f9253a006c6ec8745096a43b41db85d880f342e47c090a10966156423784e308ea006c71f8db500fe238484a4005807203f401a8079044e1cb41328005042e016c00d85b11f5a440c6e788650369001600d828f006a1f8c002832b1cc2165422c8e0c86571c4c36e86c305ae12cc7da4005869e3ecc77f832b0ebe00121a7c459096615642ca846f09ee3cdc24186e685af11cc23784e308ea473c3a886da851f00e401a913684cb42b484e8f7d2166165422c422780f200d407e872d216a07e4042c269010a0afc0f186e10dca1b548cf8227037d01e601c8035005603f47d7910522621cb422c84b3215e15e423784750036397c6e8824300fe439c0f3841700f103ee30d8dee8073009401c406d9ca239b40598e6f06da061201cc02901fa1cb401c806d07ae17cc07d81358c363f6207dc0fd006a0f6407d857704861c4c0b386830db2186c00d80e32362467c1fa83f3022210b4204826106b60fdc6f640fb80561f52068c573113501b601c836901fa1f8c01a802b227e006c35f82430d06374c1ea84a1228d00e61c3806d07560ff401c834f0aed00e61d58039006a1afa061c0b306f500e601a802b08ee030c07e824305ae00e410b8759036a0aa47d98645051d00e6121847700ee056c3dd86db05520a8c15282bf05e600e40fc871301f61b5c36e83b7078a0f1c8c5869b0d8612840f181af2346473c09a8d0304ca105427280d080731e8401c43fd87561f8c1a78e5687b3138c2768217061e0d9a1d5c36910fe11dc061802b01fa00d4207837d23561c8c27686df042e1d640da82a907563e021b4c035216901b60368386869f103c0b387e7253a0712036c01b0f220d3c2bb80fd06d2016c03690a710ca36da1b4c035042e13b43f383d6869f1e4470180fd006a0d3c10b805b036a01b477d434f89da1f9c791432b9b1621947cf42d78d0644fa01cc3d9220900ae01c8369007216c401540dfa4ee037c1a742c1869e14c416b41e187b60782015c02b058200e407e805b04690b06015832b05810f4e0128d8c865703f401c805b0dd6160c1b5875907fa06d4154801b063600946a7431b8ee200946c942c1803600ac07e803900b61bac6db402b80560b043f78980858300ac00d82c08137065404d42c1858200e407e8db700b601b46ae42c1806a374a0e2c46706f90646179871a80db090c187840f058100ae0148191007203f402d806d10ca0b1c01580251c1500ae02d8865061e00ac86b909f081e0c6a015c759058e016c43282a90056168420781c504861f9c23392a4838b00947bd406d832200e407e81c500da03f401c81b5004a383a036c0fd007206d403680251c1101b607e8039036a00d41958477004a382c0bb806d085a0a5c2d5432b81fa00e40da80251bf907160da81c5065600947c8432b836a0c3c02d840f0f9e0c6e12182c18fce059c271869b127605520e2c1c5036a1d6415480251f1a3de440f87711f2d07160da87590552103c0e28477254a0094121824b1f0601b43eb41c5804a3bf477d881f0ee23c0a0c8c03501fa00e40148190836b0c3c3ac805b032a1aa419592848323016c0c88865221506463ac82a9251a06440e282a9036a207c03682c1215a1dc489a42c185820c6c3b890e88637090c23b92a50ee2105c8a042c1a12242c423b84170d6906d615490d52206427423b82430ee24a941479109004a102420b83b7220e11ac2f580bf0581064678f8f2b1bfe207c3b88f36807303f4396802900720c6c01a81a3036a085c3da81a30b06123c1e99125032210240d18269085e395c263c2430dfa0442217c1a30fb50f4e0d190a6863700a418d43b384861e24112431b806a085c0da803906360ecc2c1836b07fa1f4c00d8dc71b663564442806d04d2090c2168ddb082210ba1d9c58306d610f40c8909f0812393c1218e4f07fa444c8e380250df23e8434d82c70e090c6e881843d07a5059e37c86dd0cdd00e60148167076600e401a84c70635143600d8dc0898f006c2c886ed03ba00943d743b3807206d4124c01b1bbd059e3da8039863606d407e803902ce207c0bb83db076a10b40f0872d049107862c881e0849316441b6909321e239241218269085e104412490ee82cf437c01cc0fd0e5a0c6c07e80390b220f6c1da816703c30ecc25484f705da195c2ba85b282cf05dc2168591006a085c0da816700da14340f0873b0eb61fd41f841678b22190471e806d081e107485d87c30eb6180c36e876d0b5e1a740e08527098e46940b34039863606d401c858f222a077c1a190a703c2191c24f8e5283c31b7c34381e080730c6c0128039214e127c72b4039806a085c0da909f22263e8413482c71e5a393c01c840f04861bf224fc7b112c61f9a18dc035036a0c6c1e9c01b004a0f4c6e7431b81fa1cb40da803501fa175c24f831b103e442a18dc035042e06d43f1831b226a00943e2431b86da) (ReplayFast.packedGroup 6 0xb406f859108b21752061c0c320c9037e1b6800b0e5e001a016c59d005a0b0409980f901be049474180171b01049606f81330249037e09983eb034603e416a82d705f20a3c06f42f985aa04cc07c846307360e7440e87d085af1bb407c8fce85ab04cc1f581a305ae0b54099839d06950b5e376801f1de10b561478019003e35b2160c59d005a1bb41f581a301f216441608f6d1ee23d643bb854b1ed50b0616a83eb0b3a00b40d1859101f21bb416090830a9641a2160c77705810b5600f8eaa8583007c75d40af864202ba150c48109dd0a3e2cc87f084ef12cc1d6426f896e174a077c0ef0b59099e1e882a484cb09dc09e414d8b120532116c48109f502b62cc80ac845717043054221a45a189a0f8c4d905a906d62a3826682e70a8417c416b86e2001a072c5cf01c900160dc800480db1864842402d805a01b40da40dd920a05ac1a0822e80db166429a831d00da007c30c8eec80db18647e4402d80da00b406e40c38c32418a016c3eb02e6030c01641cb83e2072c105c6191d6d072e00f81978c323d9a0b9c591066a14641608254805b0fac1108173032e00b40f281cb02660a3a0e5c61902660992016c59107d608841b8801f04560d94216865d0cc611c423a81cb1f1609bc7ce80c91fa610348d091a90059072e46b8731234e072c8d0820a8457164400f83eb04420dc41db83db0c4213c40e591b7041718647e880c91f11072e30c8f9a82e7164419a8255083612bc28c8173017613e41158ed50c323b4a0b9c01f04aa12bc1f58221039605cc0f2ce990c323a5a0e5c44f06c905ce12a8591066a106c257851907d608841db80bb09f208ac7038f851ef210dc20e406d80da05cc0dad0810c3241fa0c2d0290c32409a0b9c06d01bb0fac1108f73003e03720b4d06d0c3241aa036c3eb0b3214d40b9819700da05a47b0801f1d6105a62cc853504aa07c40b4842d039609840f28255095e0fac22741698b320cd41648255095e12a41d880bb049a06141768168830b087c1b881b5030907c675c801f1ed106d616b85ec830b166410f83eb0ba2494c28b406d87d605cc0cb85990a6a0e6c11681b50be20c740c2842d11ae1cec1ba8687031a090c036418582e60fac0cb81b50b3214d411683710762082c1ea81f106361fc422a8184863b3f2c00f8eee863716640f887f11dd2007c7e1420b8b3206d41d8817307d6065c1168255095214d418d807d0a1e082c27182fb063a007c2f3431d9c221d5c7e1431b845a095425483e883e33b5c00f8f92836b05cc1f58197045a087c0da83650cba198c238859904aa12a429a81f100a61e4c24c41b582e60fac0cb822d04aa12bc254821f07d607c41ea81b501760c4616b824d0bd907c62cc853503e10b5e1698256845b166419a8255095208b4160c2ed02d20e9448981e5874a1664188860482d31664304816903ca15d42da422d84aa12bc1f5844f04590afe0698243016508b62cc839b02ee14d41168fdb003e0a3e00c8d7a84df3f5c00f8ef4845b14d417d84f1045a18dc30c8e9704cb00646bc422d845a3a4c00c8d74845b0fac00f80170f59089e30c905884333d9c00c8da483e307c430c820b9f9600646f341f19f9200646f241e3895206f628184f90a1d06d62c685d1016905ce2cc833505920b1412a841b095e12a405d84f9028a02dc0b68152824b007c3de410f9b2e005c74b40ef8c0e23f410581f081bf237c6c340dd9d82186475f40c3907a2214257844e816309fc7b14085800a411203cc4dd01120eba038c4c307cd00e639e82bc800b0094002402b81be0b02002c029000a01e401c802b01fa01c404280dd01de02c40618e14816307e407e802b0b62037401a821703ba127c3898243037a1b64069801b233e0bcc08882a504c20aa408780b10635043e2e2859508921832058cf971f9a02c409240ef9f8a12841c6837b09861d8c7c9854b04dd03763968f86810b01c422c859501fa12cc2378117010a39dc24f90fc810b12cc237811708ea11642ca85590e5a426472084e311c101c67d3808501ba395c0fc85b1006a085c07e849f0e26090c0de81670dae038c069801b0d361b0c8c582bf05e6078c152826105523734038875f07f61b9a038c243021e056c16b86db00e204140818475014611c4156809909ee03bc29d410f9e4a067c79840dd8056445a042c22d01f900e603c803901fa00d4042836d021e085c93b81730eb20c3c02d819506ce4a1427e80dd1181043e07e800500f206d40428039021e05ce7df84490aa60dea087c039005605cc73581f9005603f401c81dd0e26090c0b386d70db2034c34d86b10036038c8c5919f05e60afc0f182a504c20aa410c8323021e3d043a283f71bb9043e0ad8071019a028c087831d0eaa377210cc7e7081e0eca0b9d15307861654732816708aa1f743bd40858072445203cc03500f2085c2d8803500f2085c01c802b036a09a43ac928d05520afc3c181f903c61b8436a81be80f301e40fc808502e5045e2ac84f7022d05ce1138079000a03f4116828f04ca05cc3968e4282e7006c07e828f0e5a04ac0ad81731f0d04962c3812482e703f439681f900560774259855908de138c27b8475092a05cc470832b043236e444688890c4a223a195c07f21350a3e3968e430e5a3e1c39684b3074e1564237827109c611d4470909a84cb))))) (q (q (q (ReplayFast.packedGroup 6 0x407482a70d8a0a1c04c40e9869a041407482b505a20d0404c40c38156030c0e6816d82da124217cc61900323ee20b6c01904ed055602d84f9060205b40aa41cd8b22117433e82d509ee1d7c176865b0b020c2412d81cd2472195c2ba86c884b7164430a83348187030c05581b79eca00646d140c3815600b40618513036e04ca113c3c305c107fe30c8dd68213166408440c3818602ac0ff82271c2e127c7da42278156030c0ff80191ba6127c6ae41ff9f3200646e041b7805a110431a40c39f0e02ac00c8db6815702ac06181b703fe012c00282270c32096c12183390f62103c23a849308e20aa427182a505e620da12dc0251c35089e00282f88097012c01640c38156030c0db825b05f2089c1218311082e152c0f3861908ea11bc23884a909be0ce60128fb8862318640128fd285f318640128f8a84b700140ffc0251ec906de055813102b318640128f9c8263001481740c3815619c40028e2a815700b406183b503c204cc02cc3db02ee0ed42c8802d066a08341df85fd01560162061c02d018604c4025c05f0b82012a098c0c3025a41cc061812d026241a40ac849f20490566061812d20c104c60618e35025b16641888156818700b4061804d01db41cc2898132809b00b42cc804d02ae017c22084f50259030e1b683eb009a03b4229813105f2103c0db864703fe1a74343807502b2096c8d181810b620ce445282f3044a030a12dcf110a963c3a098c3eb078e06042d8816881db0fac026802d00b60604076825b09420edc1e382f9081e0de438f929d0d2e467c1e781ff011e468c3688131044a3c421e7d05f02ce408a1e3d05d20ce40747178f13075b18a434d816684b70fac0c0842704b641a417c840f036e191c34e81ff234626dc78a860f1e2d07fe123824b203506de82f849f20450136016836d0b320cd40268157058a0b2405b83ad09ee1602076c3eb0b1a07fc83482f9210604cc016805b00021d7c07681570af20f3c15382f30cae138c3ab906081db147c3af925d01da06dc39f42f99c5a38c42a58e2283ff00b42cc80b5009a055c3af85d083cb00b402e86eb0b9e18f4295842a809700b422081ff009502660608098834b00b416a8591088215b425784d281a30044068404b809613fc26f86fb095221120abc67d08b9043e2e088328213103c34483df098d023e20791b5093901660478058805b00b40ab8233034a043c25983a70ab2042423784e909ea0f1a087c1e5063a007c08780211ee50796209802c821f00b40d2841307b2043c17c81e4821f069401683d90826007c08740f1875e13fc078441d8bca4802016c02d083a3b7a1fdc3fb0c32452a1fdc3fb229d1076010841d005a452a20ec41d005a41cc0d2842f929611ec35e42338bc608cc239441d805a0fea1fbc61920ed0eae17d87ca834b0eac1fb831c82af19cc92381570a1215640d243ab80420eac1fb813288371424031838087570fdc2cc85350756007c7ec43ab8b3214d41d543f788260fda1fdc61922990fde1fb83fb005a12cc12a901f00423ab21fdc02d1dbe0fdc2598255005a0fec010907487f70fdc259825507f5105681f861920790ff630c85b122990fee01683fb0c32008483b43fb805a001483943f7805a3b7c016801f1f690fce436830d0d990fa622385b4878b3d740028f6e8377166419a81bb05921b3a0a9c153054d052627483c5029a05221ecc14d0b51054e20d815283a7252c27482bb0b121b2c20f825d03a50f0e1c7833b05a20d74189438f85461a8c15e835706250c6e239872108dd0b5e829861920a906de08f85630546234415240d18ebe0e3c24491f308de0dfc1c584a90efa0d749004083891203440db402d87860b5c01684b312b6020a016c02d06363a521e8c58b04e100b6012802c83a70aec00781d30545020e33984b3074e020c2ac810908de13a427b83c789ae12621e2c4e9057625840078575074e0a8c19d82d106ba496c18f800f0576037439f42c1858243fa1e1c2d7005a001418d8eb487670aa43ce42d786363bdc18d82d6875b16342e8857e841312cc2ac810908de135c4cd851d041206d21d5c01f04ed0e36012827686d3089c82b4355a1a60d3e30c90d0869718648b9431b804200b216ac5670ac212a41aa41b3803236e206dc0191bd500b606d8599066a0b14164834b005a252c36781b303dd00b61a580db04aa12a401685bf01e6195a029c3cf044100b61a580db0b320d3c22c839d005a0b541b4801f0636014c76c85991d6a1fc476843699d2a3f547b28f87048a153a18dc01f063500b606d859908b200b4775801f1f8d0d9e00c8dc286b7169405b434f81b60d2c2e2834f0606197c27b87aa869f166419a82c5059202da1a5c0db0b32116418e832b803e0c8613b8fd8863b0b5c77b431b803235da087c277021d0be600c8d7905af186477c42d58b321164778801f1f9d0b0630c910084ef18647ed423f8c323d3206dc13301b608fc041906881b704cc1b68277047e12cc2bc84a30ce6042426b846f06e60fac28e80d901b6107c033427788b208fe7b9801f1d79068e259846f0ab2266c1f6807f04ed0186185838900c203bc45280e1056e1a9c19c4133a116049630c908c81f30c7c16840ef8616241411f88a4810712cc1d3807f12b609c4041402d805a03e42c28591040e146407785b481f3) (ReplayFast.packedGroup 6 0x2b601c84b3005a110438680f10e15020e0d181b51335011601c84b3005a0db493b8229023a011439440619336066c1044059832a016c06c8510809b00b43968413009a0164002903b00c21e3a02cc0390966104c026825520e50136026805900c2020c01c84b308de11d423984e311c2006c6ae4083807212cc237847508e6138c12a88e11c6901660268059010600e400284b308de11d423984e311c238aa041c039096609548128079893e38d202cc059000a40b202cc03909660954830404d807212cc237811704aa013402c850d00c300b401c84b308de045c1d3836d0016001c274807880b300e4259825508de045c834404d826241a2025c94d108100e602580391fb1012e016804b0e5a09dc01cc039005a012c02e816b0026156c02682cf0e5a0162025c0390096162c0098435056e06ec02680c30096020c0308276810700e42c580130006120430f40618072012c2c58013000610d415b81bb0902143c0798059804a04ca025c04d007208cc03083670072012c0f180d0809700e402c804b015a140427b80bb090203da02cc03900c200b4026859904aa17e4257850f045a15bc33a821909c601647ec81b301b60dd43154061807208cc03083fd00c2013401c82330106012c40a83c48107013401c82330b3217e428780f305f207fa030c08300c216c41c640d188de12040de40618106018402681b70095020e0308083015716c4099408380c2012c0418f728097012c11340838096018401c82330302020c02682e1060602ac064c25706c102b6238822d08e502ae00c8d9f1afa354c6d583ad1b4d020e02580390bf20b840de850f01e60f0a030c04d0072166412a85f9095e143c05d84f702d901660a3839100020e9437d404d805a00e4119835307aa1214240817d045a0eba025c02d007208cc13882350106039c8f9858700b603440934039805a012c2c882d508ba12bc026805d01d2016401c81450b0a018419c40398096164422e867d095e01640268039015a02ac061405980960694055805901920b4c83a40c98096069406f804d005a016402e80ef03020db42c880c9015603a407c8105004a3d9c7838e1902d23f42082d0271c6e3c6c0b4908481f33e6c012906a81d30db40258591009a00b402e845d0cfa12bc16a848711de0e6422982ed0a5a1bec05680e9074a0a8c15385b3056a0c142ba827d01821542026c04b009a02ac2c880f905aa0564061c34d025901360268105068a077407c80c30059041607c804b034a02ac1b380f9015604b401680f9009a005402581a512b2060405583410cea08642f781091f1103e6026802d0096164422e867d05aa037c1ed805903c20bb411382e102aa0c1c1b185b8809b012c016859108ba19f425782d5009a0a1c22481cd066a0b2420e816f04b50136025802d0b22117433e88ef09c606940a480ab06da05dc1ed805908a6002440f842d01120b940e782a903ea013407c90b7207a398c3b8914881f30fd439886d5037e03e2026d0631c6e409c83a868920d5012e0558105009a041402581e5028202ac126814502590936016872d059e04ca082c02d009601740b581e502821cb4055800b020a0932169c0251f6d09361a68132809702ac1af804b009b009400d8d96809701340a483b5049a0c44180804a849b0ea402680ab06be04b42cc847b04aa0cd416484a9095e02dc15b82d3017618d4152824d0bda10b4179837f06ce19d42078fd9240e091c06d43b5809a0d7c055842f02590ea61af80ab06810d7e02680ab07b20d7a061c0c3044d0dfe6dc80191f110d9e6ea80191f6d0136055804d06bf422c1a6c0251fb10d16055800501f104260848f0686830d9c7cd412d9eea00646d740f9804a3d9a026c12d009902ae1a080ab01f2006c6ca40f9804a0d02055c34103ba02ac07c838c84a31cb40994145805a0db43a18599028a09421a0c345068205b21a2c341015610bc7b980191b590d0605583d901f204ca19cc6fb074a0bb42d943118e820c0625784a9005a1104269404b805a11cc237831b09ea0ea4025842a81f300b4005816b03a603e4180846f00f3147426180788603002c2b98435056615e44a584a902af0d7c05b40f9805a002c1b6894b0e86055c27b865b061203e415182d1856602da0acc58508f6081c30385b4828b166423d8335028a0b2423f412589e20bec3ab40ab81560b440ac80ab03ca0504092802d0cfa00e439684af06020c4405683f6862301641fb430183ca0604016872d06da1644064805d060202b430c8f77003236c2180c59106da114c02c81850c3238e478e908702d3469434e875a82b302ac016872d02b202ac0f281410cfa05a401cc02d06160e241cc8155007105a618080ab03ca050401684af0e5a05a4056c02d00ba09e405688b501310c0605581e502820494016872d00b205640b44141805a01740b5872d08e611bc22e85290af203740fb8515075e086c0a081b4824b02ac09282d18c3200b439680251fb50496055802d0e5a0b44167812485a3041430c802d0e5a42320f2c02d00ba11042e7853f0096037427f834503ca0302167c02d0b3209e43454105805a0db42cc80ad0efe0b3c0ab82c903f6055408240c3802a2562055c0ab01860e340dbc005036d0a1e0168399090e23bc37d852d00020dfa0e6c02d0732121c477852d06fe)) (q (ReplayFast.packedGroup 6 0x72485686031c7a1e8c36e81c105520882044c04f0086016407480490b32072489b828f0645013e0218049014e0402021c043009203a40568431009201740278059008643e401c8e728087013c024805900ba03a42cc81c9015a02249168335058a088405b84270552147c1c1828d21361034562804325490226024804f00b2017430d828f21fd017607480490b32072429e40598116012407480ad217e012404580e900ba16640e48059020a02340448ddb0a6a00647de4089848a03a402485990392016405386930f021a6c0858dd91ab23774208808900e6011421680a304c20ab40bd410b81d201242cc81c900b21a4c8d882450f0245540fe87c10d421b64179919f0fd609840608655085a0fd4271865a820b023404580e90092029c2cc81c9226644d405690ad00b244e46e7805d2262183c16181fd0f820edc36b83650e2e1dcc21685a6811b4114045c0e9009202b40278599014e072402c805d0a6a022c30d808d219e43147228db90ef2432a046c0e9009216640e48535011602346f580191fa1023633a80e9009216640e4810501120cb4216808c8117186c1b3405d8b320bc2027c049014e013c8284049809209e402e91f701d10126096810b217e042c88a802702163f04074922d021601243b2818705e60c0c154808b0e3600746ac412d821604e42cb812c8283457430791548273042c88a404d886601340b3412d8a6a009c7e0410b825a17ca045c2cd03f602dc0f682eb1156042c0cd808b0cfd04b609683d68263061c2fb8894825b209430d812d0eca061c17982a90e3639e2096c0271fb1045e20685328213176c0e3897c820b104434991b109a90406027904280fb165c03e40f9864e0d2201fc03f0f7d0126024903081e7017413c80f30af2164c100823b094e0c1405b82c509ce17240f640f380ba09e43478653059202dc17f82a5065208da078c243027103a6246880c81bb0fa42db403f8b2e017c2228283013a00fc0f7404f81ce17c402780d1805a40e205fc30b0ec902362cc817b011a12f2058c4f1093a15c48e7406b809e0054035872d00463aca04bc52507d901ae16b804f802a013c39680f3002a013c396806b0061013e02780f3009e012400a80970ce603c416688ab054e1a8c18280b6812f2414035c2cd01e1013e05883eb012e012400a804f00d602fc0c080330e62469c0138f5b003a3604702840f015203a44268f60817f005405f80e8809f0054027813081630344058841500920054072810107c6052c0e5889511560992058c01501621052027c05d009d02fe13c80dd120a0e244498579059202fc3bf4097802a025c39680f1002a0c34396876501e5025e04b80f1012e012400a80f301df1a041388187059a0a9c48286a3033a041204bc01500ba1bac300801500ba013c04b40db86e21a12058c5cf00ca22c40588279045e129c2a880c1116602da058c8b104f20b3444c86391129012600a80db016200c402480271ebd012616680488163036c00a80270e5a02c430d902700423ada058c30d0eca3d92027c0b110b609e40278735112a0ba40f440b1859a09e43478579055501260429020802b414400a902c806b164c29a4015802a008c75a4015802a039c084803501d203bc04b8049004e3d6a024c0271c0a103c4be87310e76469c34380a91ec20efc2c981df04c202c201ac01508660fac073839b022e03e401a81310b6206040148e23081e25f4398873714521b041638f0f0c52408c32784e3239e0bcc1c24035859a00d415384db0d460bcc024922d03f6225413084c923c2103c20684e30c9e38a2024c2cd0d460a9c1f5812d0626491c19e83c1092e04fc02484b10896027a08bc109205d005681d8117002a03ca08bc01501ce144c04bc06b004e065a035c0271ed1018e284847108e6134425f854d00d5005600a903a806b15ac0ca82cd1156025c0c34015802a039c0a080630ce600d40a28116806b00d40a3c2cd030e22ac35184cf0579045e0118eb880c7018c0d381790a6a045c0a2c0230415050600a80e70a2604c41b8805f08a604740a04015802a00746d04035806a008c755401581ce042400a86010a6a0b340c381a70ce604fc455810709561e14094824f0259050628982cd01b100561b8805f000e144c08e8015025a1802098c029030904b61668187054e1a8c15a826f062504761b88509005611c208bc0292051042608480292049042607c80e7010e009c7b2408786d6061c16686810d4609c415e8357010d041645582bc81f300746d140f7829e0b340ca883b115625ca079c023004e3a0a078c02300523aaa077c01d004e3602074c0290d49039e412904481b7036c30c861b2091036e82d861d208d03661c782a681a340ec81280d1006a4162068c61920ad02ee284847108e61344031848502a202ea061c5c100be110c21084028177110c20040ad8b9a0a6204ac02d1c920a3c7334089809a1a4a041c02d1bbd00e62078599007101fe121840f02fd018681285892105016600683d5005a0db40ba83650a9a109400384bb012a022426681030ea901368d88752808b183c0e140398c9a1a22016c02d007212cc237804508821c2c05681f1075d011601c84b308de00b41b6804500b2011401c84590b2212cc2378473009a020a022c039096611cc2378529009a00b403f804500c1) (q (ReplayFast.packedGroup 6 0x5ac005896b0a71023e278808e816302c40168029214d02c6016877502d6002c01680c70052437c79a8e57016244b40b68633221505b6016800b018e3cd472b80b1225a252c0128fa702aa05d40b6911e82eb191c0b7c69d0c5102c617d80b122161efc29c416d8b120b4421a416b8052006c0168dcc82d300a40924163805225fa0aac2cb09590526238855d0259051e18d802d028e08f423841478aba266c096413d9be218646f74125805a048689686192255047e12384110ddd03ae0058213098201a2000c00102f1026e1b684a10892026a063c96105760a8c19d8121018e1d3c08f813c818f04840aa84e90b12074c01683710052051c85380211dba031c229856b01d63ff408d8125004a3eaa092d10b024a447a090c155005a0dc4007812112d604e2090c1d302aa13a44b082bb05460cec0ee800f0b0a0c7c090831306e249dc0a44121864a1aaa046c1210ace02320acc5c108350216014808482a3054439f411f801e0d7408f873e82ab074c074415190c20d220a5d29d2362052a0a7c27f0d0e191a0a5c40f07921272093c0210fb102160108eda807700ec002808504e2162c01681271b46007481c4127a3e614043af8489068e00440b1409784d2212a042c03b000a13ac41280848077052407482710b0e049c2c18011012e00ec1b592768293008418e4097824e03a4244846f08e2151c008809709f2058a093c0e903620d64244847100220e2c26b84de807700ec244802d0022052425591f3024e0f9c1c94149805a47cc11e803a828f1ae472d41458c3a45b202bc05705c6133a09cc021027104fe1218e6a827300a43e4404b86e6012a057c677015d04c611f8f4a825b00b42bd411d88f60d6a089c35704dd042e016862e80b3009c02c4105862a0192068c06b206d00c60dc8030807300e403240578002015a05fc2470225021e0438eb4816b0c3c32c409584fe47c4205408d89060e2a043c06500424092032c0311d6a0194011803101a101960738031812a01940828065063a04b403280310b2e14d474a4031812a0dc4032812d0ce600c410f8087017e3a52043c031025a02540438065005a141c12785cb016a18bc1ff84751bea04747444031812a019409680870ce604fc0a481450272007401881311d0e051c6b5403182720234018810b059a1b7c3238e90826316fc098408d9d0e00d404641499d1a04d476341459d1204d4761413f8a0e101c05a8e86827300b47628e8b026b0b34018413180a600c2043c065063a019409680950b6219cc0438e94825b02540328027022f00b476e41058b620c72077c1f5057d035e19e8265062502fe16681871156041c35182bd00ce035a05ac5350af2195a053c65105f90196011809500ca165c29a802d003e3e9a03fc105054501960538117016a019404a802d224e00b4854807f1cb1029e08b80ef00ca0254016801f017e029c21b9126817f00b405f8fa8814f025409f83eb005a19cc0c088d70e621b547d482cd1156029c098411781de025408b801f005a052a08bc0ef012a00b4097801f01de02540168117017e04d208bc065003e03bc05a8095005a19cc09a82cd11560a9c13281310dba46c430c83ef1cb503be05a809500ca00b408b801f01de429424f8e5481df03bc29a87650af20bcc09c8117010103be0168fa6816b025400f80b5029203bc0a2802d1f520b340c382a70552064472c40ef805a03bc7d440b5803e02d404a802d025a052e0a582cd030e0a9c15482f30c3242ac38d8e5a829700b409a412d816a0254016812d012a02d400f802d01de04d20a4c02d21c104fe016912e825f186489440b5812a00b42d88673003e02d486e80871f4902d603280950b6219cc00f8117016a04bc153833505e615e409cc9af0c6d04be01682cd1f4d02d60168f7b010e423a040c02d214d019604a802d027e007c032812f22190196016808100ca069c29a8fa880cb02040328145005a44bc7d48fff030e0bec72c82a90e3502060168081034e14d409a4081805a04e405a8081059a0a9c35182f306260cf424b813103ea1b6412f919f1cb639541d58e1c816b04e405a4145805a42a209fc095005a104c885411d848610240f3410b8062107c1f9830d0b9a07ac0854065805a01947d44081805a3e947d586731ea20bec2b28081023904e60168065026b18647d54087810e0b34340813f1156041c13884ab025104be30c910e825b1864871411d84da19ac47d8911051647fa05ac02d0169045e01885cd00a5042e1d982388203165c29a40658b9e157c16683e3030e040403282e903d9019605f80651162040409740b58c3242aa04ac095016a008c7734105854e0aa4179869482030b3413282eb0b7502d604a802308d102b630d861d1be5025604a8794814f09941534095812a166429a80a7003e3f02053c01f026902562f99114811b3b2c76781171d99022e1fc83370815022600e8d6280c718648904045882e09b4022405d8f0e191a02cc01f003235ba024c4f101e1010e08e8062807301240748599039202b402180590b7e02d489b87a9208a42fc01c90f280b303a402185bf009202b42cc87a9016a01741c3882507ae00e601c80b2809f103c059404380b203a40248599039202b4021804f011242ec89990ef00720252044c04300b2013c0748049015a022484980ad0b32) (ReplayFast.packedGroup 6 0x21604280930b35047e082907104a2027208bcdad0082043e016801d20e104368388105805a0102081c413026503f612385da81f710cc45340f7829a03da056c47b059a061c29b82a68137098c1534089886a11ec0448161040a22542d18266811311ec10280f70576026a033c795007b000418e400786120c0c36740018002019407d400181f6001c0a1803d000e03f40168089040a03dc00086110ac6093a003c007022e009c74a400781fa04342a1857901ee02b41b8800b000e0814082861100ce256c28581030a6e1982086c02d1dba00746bb403d8ce600f2056c0fd0b9a02b40168135011103f60168edd004e1a0474a408980b2022474540a5929613a40a680bc807b48b423d8681030e1d9425b82cd007a14dc05240fb9d7a009407e40f7840a214a079c03f00c9039623d8450814b041c086897105d60292065c0f700c9031e289818900c902f623d800f05760542018c1b90062144c01c40ad815a116c0b040ad820a05ca04ec0231d79026e05e8122812f162423d813b02c1020e079806480f7165c03d8025008101ee03d80df01cd01ee2cb8041a116186c83d403b84960422010c61b2115006e07280c70042031c072801b015a00ec002861d0c36010421f844102ee01ec121917d0d0645ba020c61b0c3a001403d8167253a46c48a7840f038a127201dc0c701ca006c05680c701ca00b401d844102ee025c1218083021e0ec41db805f0f7e059c020929d013a0de413084170876032a04bc02d1cd500ee06380e50076090c041802d02ce1e8c89b4083800a00b42c885950cd21a0c8ae403b81ca00141e5401b818e039400d80ad0076001408f403b8076008203dc00510f900ee1ea84a1000a21f4121843d0c3a00140a2868322f5006e06380e500360014016848b013600b421e803b0f9a025c0fc80cb046100ee016803b001a10f4002836d004a01ec93b8217024e020c07d91591e7601248984127805a04fa041c1f9000a1a0c06982fb22bd006e063801b0105047e016848a8137026c01040fb805a392421e8e64804300140168020815b006c002802d0159026e01680050942026c1ea848a813700b4002809b0076122a04dc02d087e006c6e7802d087e00140128d591afe37840248217013605b2072c0c7004a00b407340ad815a377a010c0e500423be2072c0210c3a3b9a070c6a3054e043441d81990625037e00280e88187017c06184f50455031e0638025000a00a481c40c78052048205ad1a3119a4702052c2ef03a902162df854080b7162407081550e55009607d805b004a162407085bf12961b1c05b404f85660c7c151402580b6013c203802507ae02d4012c11f018e1b4c08f80fb010a037c072800b014a031c0128383009e077430d838722f245ac8b9847704d2183c3df82891425047e07d80250016013c01087bf1dcd021608f8025009e021407dc0fb02f50296072804f00b6009406381dd0b161e64052809302a6166a052c04f00b604e4052850500b6013c09c80a5004a049a09cc04f002604e2072c16f001603940a0804e82df03ec072c04f087e0094072808580160212072c025009e10fc072414180420dbc3428468809f016c1ce804e816b009485f404f816a013c0a080df023d03ae2c280ea828303ec05ac04f02f6037c0c8404f804a05c40128141016a031c027816f02fa186c36990170cce45ca0bec0fb00160a54282416f816a013c2c58386809f02d42c58573004a031c0bd804f06463d040be828520120614735816f0eb505f6804915b23421c7c34b86291cd5013e00580c7004a162c1c1805b0eb20a540e88323084e013c0be8021035905f64d98e6b048e0084771417b804a09220b8c3d7217d050629e9136816b02d40a0817c81f7006c07d41418016076c3b082a48213104408440b5816a14f40a080b502fa186c063811f02f61b4c80b91730cce43fa0a0c0b502fa002c08f836d24ee141208fc0290be502d60cb80b502fa0adc01280c702e2047c79090ad217642e471e8feb217a10440ad860f0052427c0bd84271191047e06380b5056e05c40cb802502fa0aa489b8025018e047c0c28e6b02f605fc213818102b6103c30b88c902820a1208fcf3d1e763cfc08f8e00832f016c1bd8191804a06160149114816b009489b8025217e02d40128e6b22aa456c08f915c816b016c2e280b482fb006c07d817c82ff400c802811f200d05f60be805b06f6009400d817e830343b48778e4921e2047c849417f9b66376c6e78dd91ab2047c6ee417d804a03920bdc703113614bc21441398f7e04e20b6c01b07a502161b78685010905ae325879682a7002c2c583d500f60e5405e841881cb00a44c340e18566083a058c585056608440ec405b81d200960638025016205a4187898d0a16256c070859f00b6054a067c2ed1056236a058c2b70f190096067839d0162004c2c580cf082600a421a82a9000611d401680c71ffa429c79a8e572216470400d80250d5a37347d38697033e18a488f40cf805202c4009858b086a0aa40018475005a031c06780e502d63ff48968f351cae442c88f91c109e2104447140cf805202c4009858b086a0aa40018475005a031c7fe90a7225a3cd472b82fb019e00842788edd0f7e442a072c0e50005055e240815681cb1c3c072416b8b16094c2e185e8816300b401480b106e2)))) (q (q (ReplayFast.packedGroup 6 0x115c05c829b05bd01de00e8417048e0eec1dc83bd00ee1dbc3c5840b0bbe1774290808f0d321a6c35786c10df209fc3cb829305ee0bd4226866502b61e7c3d292a9026e06a401180270aae48ec51c8193014218c416d80910199028615780f50199023e8d1815d00e901de123869d0d0e24d48d1807504fe0a440af847d004603fc3a4406180ba006c02080610012009c7e7406180020174034812b0012021401a82cd0d460a9c0289169021a0c4c06b83bd05b2044c1e08497100a3d1c08c815b115a188c4614051859a14d42cb80c500a201aa000c0770df201840508009004600040a58513228901de03080a100ee023c02e80090152090c062904e81531dac112406180ee023c02e809700ba007420b80a100ee023c00480ad0df24a740a580a9015601846ea40ad8ed61e5a050c069014200746f940a180ba01a40048077011e45dc04bc0850a6a0b34056859700fe0052047c069011e009c7ee408f80ee01740958009004e3f44011803d0a263edc24f81751ece0294783407780ba002400d807720e6127c8429027048e05d43238f1b0d0e1f944b0407780ba006c050813280bb00a40429061020a0dcc0048085011e017486080a1216209ec04b807708660404863405d820a0174050c51300e7008c000405d810a01f40478105005202140c382a9018a01cc050805d0f3503163b2830302aa11ec05b408f806a023a04bc009010a009c7c1408f810a01f60138f8680e701ac080901a80d301a4042834e80d301a4004834a80d30bec2318247082e1e5c37c86f30d0e1a6c94e8767035e01cc03a91a30dfe0fe41bc837d0bba177c22f8523077611d414e846f08e211f424d84e30e921d1c91b8691145e1c0413983970872060c336854480130324004810b003604cc0718069003a04f2004c0c90216006c09980e300ca00242e0805f0702031c024c0270641002603e80e3010a00540048619019239ec085801b02660fec24f82c10f8e009c19082cd0189002603e80e3010a0054064810b003604cc032800905821f1c31d813107f6023c73c8049042e1c4406586b2811f03248bf4009819245fc03e80e3010a0054064810b003604cc0328e79093e0fec2e0815900be405c1c0801d09c6023c09e80f1001204c203ec0c90216006c09983710b7a01f404b8597099615fc160803f01660fec24f8368811b02340fb410d86ae0d74189873c818b032404282a3054e036419a8307018a0d8204bc4cb00c901a62c4809700d20814140849682170324082c08506a9040e10d82dd025903960728187059a065444e86a3016d0396183922a81c7032409240db897202e2040c085010101c60168070819316fc1b880c91382036c06480e1804a010206dd22d01c9032606d80c9010a00b400d802920550326064804081b70324002804081a7042c2a4844a8193034c2df808500a61a8c06440d386e216fc0298464818702140618132818f023c2558513010a038416681330a2605a2061c01b06a902ae8b383f91bc9028e6ab81791ac1027614080b6811f13fc061408d805a08f4085408784360682042c079005201e404180050249020e03c8025010e1cb41b4406380c6448a03cc079023e04741648305054d01ee72987071ca901e6041811e80ab01542c282070b26037202ac58500a901de3d983f080ab080c2c9805480d3002c044400980120232027c39b009d01862e580c680b70d7412e857c80b30094002806a802f01dc0118059002e362202ac2e70b69013e0b1802710d1013600e8d5280830104010c061009a4224010806920f90086016907100aa00b4838804f20d20ef4030811f20c202ac7f38021204a008c00e8ebd1b5a002c71a87bf20e6023c2ec908d0e3e1a5c274805b1e3218a48414061805a41c40279069004240940269089023e41842b9857500c2161483e83bd0046007475e8dad001638d406d8613082e41cc13084a5114d013e020804f021e36b2034c48f0265013e020802d20e2013c7f387110139013e027907302060102027c041004240941e88f190b16013c8418013023e418421a8003055211d4091404f80424094009858b06d60134844811f0b7a270403d8133009e000c4a581568043015c08f9061004204cc83d802d20e200746d6802700463dcc75e819f0a2641a403c907280af420c0829071004241ec09985b11fce015c081907280af047c830804d211204cc2e282450a9641a420280271ee600746d6800d00d212c402b865f08e20bcc24280d307ba038c0fa88bc80af138c27b805680d30134844811f20c2152c834840508de11cc24284e30a02015e0dc86eb07ba015c78c87b71c69014612180e2809b0104019c02d20e2007471a8dad026600cc834811f20c20144812849f082641ca019c02d20e20144812811f020601a48399061004e3dcc71a8243006642340cf804d210500ce01991b3031901a60998fe70b62010202ac0271ee50146099805120e60084209907a80a3045c042906900a2103c71a4051820a41c4219800b010a41a409983f10e661cc43938a29234e02a483e821300d2090471a80730146014402a84e1076e217c1bb8027093611d47b9846d0236228a042c10d003a36b41cd80130b1604cc2f8811f20c213ac78c802120f6104c21a85b1000641cc1548fe708ea021484181239c6a02d612384110169) (ReplayFast.packedGroup 6 0x2404280bb0b621742006c003005a00342dc4021805a000c00582c50b26005c00fc57500a6048200cc0c1013d005e06780030b6600b4006401580aa000a006c4c307c9002e0138080800700b400180210036008c006800b0026162c001802d002a00f409080c50112005a00ac00d002a002a006c02d0006445c0068021003600cc00f801903ea00840018009010a00b41a181210826395c01486f30ece176c208910a8053089411182f304c219642bc81ee803f00240168003223d0066004802d0006447c001800d005a048420990391cae0cc4885400d800600b4892400b8042000c004802d001600f400690d921b643748708e47048e18642a790e308264352006c02d0042000c005803d0012006472a807b1ca6396413686191cb6104c0068e4c803300b40019125005a00a40058065000600f40108009003200bc062801f1f4500be004802d00c50066136802d008a053c88c91050c32104c88d400b80520084001802d001643748938e55025e0024016911d0a2616c48848ffb093e05d40688f33018a0292005c003005a437c01780290042000c01680310016006428981208033000c016910a80170024016814b081e1be43b6800b223603f4891400b893e00240168037206a002c0628dc900323e8a01bc5b1081e127c01682470c8e1e5c2ed869d05e640cc7fb862912c23cba018c009005a394c72d85131c9a152c712800b018a355400c8e0a805f000c3208124805300840018027805a006c011c03320dd0086042802d0006429a006c40d0799000e001800d00e5000e014800d00ca008c00183d10581000e01182c1005200340428065002600242c5805b00061204044812900220b341a8810701360352008c321003204f2006c085005200840068015004e0dc400892770f7e0fb2013c049059a039406c40158026002c3df858b0026000c242800900e210a408a400d80520054217806b001a15cc2ba863f0d9a1aec16282f3013a03bc0f7400d80520084217800900d6005401382c5005e003410e822100a60aa42bc81ef04c2146c739855523a20442017c029002a0084217806b004e000c110829f0cb61404150402780120a9c15182f3055201fc38d8e728043008c87f86190052008400a8023006e01ac0178009006243ec01380971f3900c60188047001200ec0138f948077009c7048f8f00763e4a017c6e900120b340c382a705520bcc34a802e808f0b3415382f3030e0aa4004869521f6014472540378052008c0058037018a440201bc0230dd100be00e8dbe80170024042800b040a05340eb40298082006c00a4021a2f2008c00a802100d6002430c801b22f6015c73b8051004e3f52010d0fd0012004c2c583d1000611d48bc861922e23d248bd84350b62104c1549013228e02d473b4015810a00a40178015006e433401280210b16004c004808506aa104c21a82b7245a1b3c0238241219242d40848e42806f008c042909a805f00a40048085219a4324721803b216a104c1aa4029810a430a011c023005239c2011c02f0052017400e8023004e00f4030803707d6144c02f804b0d1a0fac04b8d5f0c32028a025c05d003603b201bc01b077a0024033803720e6012c07d406786e6383414b80fa806f025c01b8d51018a04f2030c01b1c66356c04b8e1480bb02147214037859a01fa017c029001239ca014c37300120214000802b005200bc032806b006e085c072805d2276127c860405d80560dcc00480850086431c13d85332161010e0158009093e009c7d84037801200b42898043006e4042017c02900560004004802f00ba404406287b880bb002401bc619201d00be2d8802b00120d2c0049174805300a40158001001200bc01b85b1210d00de015800900d900be00480851fda006c7f2402b800202140178fef005642d40a18354805700bc20b803708ea0df438f86e3010a00047f7805d06e201bc033802b00f9017604284e30a12127485a4037805e0004042834f010a434c4c68fee805f105c000824700ba00bc03a869b0eda102c29086f904fe1e5c1978319017e0ccc332402f80ba11d420b800108c606ac291802f0116025420587690eda1dbc3b9869b253a1a1c49a83790f2e0a441dd83b9062e0cbc0138023005202e41cf83a10d3e12e42ab82b10e12062c13a847109c600dc05385fa806f19ec2fa86f10e2900be2918247082e01840b282df08f21e9c00e84b9005e0de42e3871f00461a5c1398934805f0b7c3d38a2f09721e7c39c8557082e007412383b9077a02bc0178259126a1a6c51486f90eda1cc40118027073e0e843cb85df0ea60cbc01b84f3031617d437b402f848e00bc37980230ece09cc2ef402f805e09fa030c247082e01a449a80610bbe1dbc343816a80d31a6c37c816a80c319dc29181ab082e0a74230806107f20de41dd864b0f2e1bd43438773004e008c1cf83a101720cfc34f84b90c92190c2ab87150bfe1514135818a80c31c7c8cf816a80bb091c20b837d0ad21c7c34b919f0e3224d403a879708160a74230864b05be1e9c25c8023003a02e2000c06900ba01841238417003a00041be85690e3e1a5c38c893500ea102c14e846105be008c06d87a6800301740008061003a105c123806908c611d4238846f09c6126c03b86130da20de42e382930e3a1c7c39386970e320e8c49a840b0046)) (q (ReplayFast.packedGroup 4 0x42cb85350b62012400185b10249000e00085970a6a000c07980650506001c0468608800f00042e280030e4a0192001c003058a0b2400085970a6a0024152818f0016003401e803f0c5a001c0a3400d801200042cb853504420caa005c0f7017a003c07c400980060b2416282b7016d000e0008597066900060018001054e0a8c004859303e5002600580c300b20102000c00b001201ac0428001003600141aa400180020102004c0030b0a002400980b1086a0adc05b800100060024049800b0596013a004c001004a000c004808520d203ac0058009003a01340158daa8003000c01a800d054a040c16482c5002a019405b878d044200b40678011002e0004106821500321314225805f01310006032800b0166007c10b80010581007e2ba800300be0e0401384de801b021414f8011002e0034366835480230b14001801500ca0b2401a8593005a160c2118022801b0b141648015016e033c15c829f001601ac00b86cd0582000c01a81490016004400685b907c202cc26f8042802308340084017858a000c2c980dd041a005a005c01f0006002c2c98334803f000c0058593005a0b14010820d003e0372013c4c30b710086001800b058a005403282c9006a164c01680210b06008e42c80dd042a030401180870aa2006402f80d28047) (q (ReplayFast.packedGroup 1 0x421780e8800f0384002c00101cd000e00d8003000201e406f808280070f5c85f8001800600040128085205a000400281050007006c000c0410006) (ReplayFast.packedGroup 0 0x601040028001007100160dc8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36316 : (runProg 6 (evenMask 217) (s36316,get4 s36316 0) p36316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h58 h70 h73 h88 h89 h104 h120 h122 h123 h126 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36316 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4799,(R (R Z7465 u58 58) u122 122),(R u65 Z20 65)⟩,⟨Z1015,(R Z5557 u126 126),Z1015,Z1015⟩,⟨Z1919,Z6248,Z1919,Z1919⟩,⟨Z2832,(R Z6910 u70 70),Z2832,Z2832⟩⟩,⟨⟨(R u3 Z318 3),Z5070,Z7622,(R u3 Z318 3)⟩,⟨Z1191,Z5738,Z1191,Z1191⟩,⟨Z2164,Z6422,Z2164,Z2164⟩,⟨Z3320,Z7053,Z3320,Z3320⟩⟩,⟨⟨Z545,Z5249,(R (R Z7767 u58 58) u122 122),Z545⟩,⟨(R u89 Z1498 89),(R Z5851 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2333,Z6612,Z2333,Z2333⟩,⟨Z3536,Z7182,Z3536,Z3536⟩⟩,⟨⟨Z738,(R Z5411 u127 127),Z738,Z738⟩,⟨Z1750,(R Z6050 u70 70),Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6765,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3829,Z7337,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4854,Z7494,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1044,(R Z5580 u127 127),Z1044,Z1044⟩,⟨Z1958,Z6298,Z1958,Z1958⟩,⟨(R u57 Z3002 57),(R (R (R Z6943 u58 58) u70 70) u122 122),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z352 u67 67),Z5107,Z7654,(R Z352 u67 67)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5765,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2204,Z6458,Z2204,Z2204⟩,⟨Z3393,Z7073,Z3393,Z3393⟩⟩,⟨⟨Z606,(R Z5291 u127 127),(R Z7789 u123 123),Z606⟩,⟨(R u32 Z1535 32),(R (R Z5869 u120 120) u126 126),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6652,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3639,Z7231,Z3639,Z3639⟩⟩,⟨⟨Z773,(R Z5453 u127 127),Z773,Z773⟩,⟨(R u3 Z1774 3),(R (R (R Z6090 u58 58) u70 70) u122 122),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2646,Z6798,Z2646,Z2646⟩,⟨Z3874,Z7363,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z180,Z4904,Z7547,Z180⟩,⟨Z1095,(R Z5662 u127 127),Z1095,Z1095⟩,⟨Z2016,(R Z6344 u123 123),Z2016,Z2016⟩,⟨Z3105,(R Z6978 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z5152,Z7673,(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1380,(R Z5792 u120 120),Z1380,Z1380⟩,⟨(R Z2241 u123 123),Z6534,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3446,Z7106,Z3446,Z3446⟩⟩,⟨⟨Z648,Z5334,Z7808,Z648⟩,⟨(R u96 Z1603 96),Z5978,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),Z6698,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3697,(R (R Z7275 u58 58) u122 122),Z3697,Z3697⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5483,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1827,Z6122,Z1827,Z1827⟩,⟨(R u113 Z2713 113),(R (R Z6845 u58 58) u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4676,(R (R Z7380 u58 58) u122 122),Z4676,Z4676⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5007,(R (R Z7575 u58 58) u122 122),(R u65 Z237 65)⟩,⟨Z1148,(R Z5706 u127 127),Z1148,Z1148⟩,⟨(R u48 Z2050 48),Z6384,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z7012 u70 70),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z504,(R (R Z5188 u120 120) u126 126),(R Z7739 u123 123),Z504⟩,⟨(R u96 Z1440 96),(R Z5824 u120 120),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),Z6576,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3498,Z7152,Z3498,Z3498⟩⟩,⟨⟨Z690,Z5379,(R (R (R Z7830 u58 58) u122 122) u123 123),Z690⟩,⟨(R u96 Z1651 96),Z6014,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z6730 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3763,Z7314,Z3763,Z3763⟩⟩,⟨⟨(R u3 Z942 3),Z5526,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1864,(R (R Z6158 u58 58) u122 122),Z1864,Z1864⟩,⟨(R (R Z2759 u50 50) u53 53),Z6868,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z4760,(R (R Z7408 u58 58) u122 122),Z4760,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4805,(R (R Z7471 u58 58) u122 122),(R u65 Z63 65)⟩,⟨Z1023,Z5561,Z1023,Z1023⟩,⟨Z1924,Z6268,Z1924,Z1924⟩,⟨(R (R Z2837 u120 120) u127 127),(R Z6922 u70 70),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z330,Z5082,(R (R Z7627 u58 58) u122 122),Z330⟩,⟨(R Z1197 u88 88),(R Z5743 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2171,Z6430,Z2171,Z2171⟩,⟨Z3331,Z7058,Z3331,Z3331⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5263,Z7772,(R (R Z560 u67 67) u73 73)⟩,⟨(R u89 Z1505 89),(R Z5855 u126 126),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2339,(R (R Z6620 u58 58) u122 122),Z2339,Z2339⟩,⟨Z3589,Z7193,Z3589,Z3589⟩⟩,⟨⟨Z742,(R Z5415 u126 126),Z742,Z742⟩,⟨Z1754,(R Z6062 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6770,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3854,(R Z7341 u123 123),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4865,Z7500,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1070,(R Z5584 u126 126),Z1070,Z1070⟩,⟨(R (R Z1974 u70 70) u104 104),Z6312,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z3009,(R Z6954 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z357,Z5116,(R Z7658 u123 123),Z357⟩,⟨Z1307,(R Z5775 u120 120),Z1307,Z1307⟩,⟨Z2217,Z6466,Z2217,Z2217⟩,⟨Z3399,(R (R Z7079 u58 58) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z617,Z5304,Z7793,Z617⟩,⟨(R u96 Z1556 96),Z5907,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R (R Z6664 u58 58) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3654,Z7252,Z3654,Z3654⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5462 u126 126),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1799,(R Z6098 u70 70),Z1799,Z1799⟩,⟨(R (R Z2651 u50 50) u51 51),Z6810,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3878,(R Z7368 u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z184,Z4914,Z7551,Z184⟩,⟨Z1113,Z5675,Z1113,Z1113⟩,⟨Z2022,Z6354,Z2022,Z2022⟩,⟨(R u57 Z3111 57),(R Z6994 u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z475,(R Z5161 u120 120),(R (R Z7679 u58 58) u122 122),Z475⟩,⟨(R u89 Z1397 89),(R Z5803 u120 120),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2254 48),Z6542,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3452,Z7111,Z3452,Z3452⟩⟩,⟨⟨Z659,Z5353,(R Z7813 u123 123),Z659⟩,⟨(R u32 Z1628 32),Z5990,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R (R Z6708 u58 58) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3715,(R (R Z7287 u58 58) u122 122),Z3715,Z3715⟩⟩,⟨⟨Z923,Z5494,Z923,Z923⟩,⟨Z1834,Z6134,Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6851,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z4728 u127 127),(R Z7386 u123 123),(R Z4728 u127 127),(R Z4728 u127 127)⟩⟩⟩,⟨⟨⟨Z261,(R Z5041 u127 127),(R (R Z7594 u58 58) u122 122),Z261⟩,⟨Z1161,(R Z5713 u120 120),Z1161,Z1161⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6392 u58 58) u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3184 u58 58),(R Z7018 u70 70),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z508 u73 73),Z5203,Z7744,(R Z508 u73 73)⟩,⟨(R u96 Z1450 96),(R Z5828 u120 120),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2311,Z6586,Z2311,Z2311⟩,⟨Z3509,Z7158,Z3509,Z3509⟩⟩,⟨⟨Z697,(R Z5388 u126 126),Z7836,Z697⟩,⟨(R u96 (R Z1658 u88 88) 96),(R Z6022 u123 123),(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u112 Z2479 112),Z6735,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3811,Z7319,Z3811,Z3811⟩⟩,⟨⟨Z971,Z5534,Z971,Z971⟩,⟨(R Z1870 u104 104),Z6166,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6875 u58 58) u122 122),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,⟨Z4769,Z7425,Z4769,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4817,Z7482,(R u65 Z70 65)⟩,⟨Z1030,(R Z5565 u127 127),Z1030,Z1030⟩,⟨Z1934,Z6278,Z1934,Z1934⟩,⟨Z2847,(R Z6926 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z340,Z5088,Z7644,Z340⟩,⟨(R u32 Z1209 32),(R Z5747 u120 120),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2184,(R (R Z6438 u58 58) u122 122),Z2184,Z2184⟩,⟨Z3339,Z7063,Z3339,Z3339⟩⟩,⟨⟨Z567,(R Z5267 u127 127),Z7776,Z567⟩,⟨Z1512,(R (R Z5859 u120 120) u127 127),Z1512,Z1512⟩,⟨Z2343,Z6632,Z2343,Z2343⟩,⟨Z3616,Z7215,Z3616,Z3616⟩⟩,⟨⟨Z748,Z5422,Z748,Z748⟩,⟨Z1759,(R Z6070 u70 70),Z1759,Z1759⟩,⟨(R u113 Z2604 113),Z6774,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3860,Z7355,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),(R Z4875 u127 127),Z7532,(R u3 Z150 3)⟩,⟨Z1082,(R Z5624 u127 127),Z1082,Z1082⟩,⟨Z1988,Z6320,Z1988,Z1988⟩,⟨(R Z3024 u51 51),(R Z6966 u70 70),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z366,Z5138,Z7662,Z366⟩,⟨(R Z1333 u58 58),(R Z5779 u120 120),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2228,Z6478,Z2228,Z2228⟩,⟨Z3418,Z7089,Z3418,Z3418⟩⟩,⟨⟨Z628,(R (R Z5309 u120 120) u127 127),Z7797,Z628⟩,⟨(R u32 Z1575 32),(R Z5956 u70 70),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z6676,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3661,Z7260,Z3661,Z3661⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5473,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1814 u67 67),Z6106,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2674,Z6817,Z2674,Z2674⟩,⟨Z3884,Z7372,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4932,(R (R Z7561 u58 58) u122 122),(R Z188 u67 67)⟩,⟨Z1121,(R Z5686 u127 127),Z1121,Z1121⟩,⟨(R Z2028 u104 104),Z6366,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z3118 57),(R Z7003 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z496,(R Z5171 u127 127),(R (R (R Z7685 u58 58) u122 122) u123 123),Z496⟩,⟨(R Z1411 u123 123),(R Z5810 u127 127),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2269 112),Z6556,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3462,(R (R Z7115 u58 58) u122 122),Z3462,Z3462⟩⟩,⟨⟨(R Z666 u73 73),Z5363,Z7818,(R Z666 u73 73)⟩,⟨(R u32 Z1636 32),Z5998,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),(R Z6717 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3755,Z7298,Z3755,Z3755⟩⟩,⟨⟨Z927,(R Z5503 u120 120),Z927,Z927⟩,⟨Z1846,Z6142,Z1846,Z1846⟩,⟨Z2731,Z6857,Z2731,Z2731⟩,⟨Z4736,(R Z7390 u123 123),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5058,(R (R Z7602 u58 58) u122 122),(R (R Z268 u2 2) u5 5)⟩,⟨Z1167,(R Z5721 u120 120),Z1167,Z1167⟩,⟨(R (R Z2134 u73 73) u121 121),Z6402,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3235,(R (R (R Z7024 u58 58) u70 70) u122 122),Z3235,Z3235⟩⟩,⟨⟨Z512,Z5213,Z7750,Z512⟩,⟨(R u96 Z1457 96),(R Z5832 u120 120),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,(R Z6594 u123 123),Z2315,Z2315⟩,⟨Z3515,(R (R Z7164 u58 58) u122 122),Z3515,Z3515⟩⟩,⟨⟨(R Z718 u70 70),Z5394,(R (R Z7843 u58 58) u122 122),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6030 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6741,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3818,Z7327,Z3818,Z3818⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z5541 u127 127),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6202,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2787,(R (R Z6882 u58 58) u122 122),Z2787,Z2787⟩,⟨Z4779,Z7444,Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z4825 u127 127),(R (R Z7487 u58 58) u122 122),(R u3 (R u1 Z90 1) 3)⟩,⟨(R Z1038 u88 88),Z5574,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1946,(R Z6288 u123 123),Z1946,Z1946⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z6930 u70 70) u123 123),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R Z347 u67 67),Z5097,Z7648,(R Z347 u67 67)⟩,⟨(R u32 Z1218 32),(R Z5757 u120 120),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2188 u122 122),Z6446,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3376,Z7067,Z3376,Z3376⟩⟩,⟨⟨Z591,Z5280,(R Z7785 u123 123),Z591⟩,⟨(R u32 Z1523 32),(R (R Z5864 u120 120) u126 126),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2347,(R (R Z6644 u58 58) u122 122),Z2347,Z2347⟩,⟨Z3620,(R (R Z7224 u58 58) u122 122),Z3620,Z3620⟩⟩,⟨⟨Z767,(R Z5427 u120 120),Z767,Z767⟩,⟨Z1763,(R Z6078 u70 70),Z1763,Z1763⟩,⟨(R u113 Z2617 113),Z6778,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3864,(R (R Z7359 u58 58) u122 122),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z160,(R Z4893 u127 127),(R (R Z7536 u58 58) u122 122),Z160⟩,⟨(R Z1090 u81 81),(R Z5651 u127 127),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1994,Z6332,Z1994,Z1994⟩,⟨(R Z3078 u58 58),(R Z6970 u70 70),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z378,Z5145,Z7667,Z378⟩,⟨(R u89 Z1339 89),(R Z5786 u126 126),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2237,(R Z6486 u123 123),Z2237,Z2237⟩,⟨Z3434,Z7094,Z3434,Z3434⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z5323 u120 120),(R Z7801 u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5970,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),Z6688,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3668,(R (R Z7269 u58 58) u122 122),Z3668,Z3668⟩⟩,⟨⟨Z883,Z5478,Z883,Z883⟩,⟨Z1819,Z6114,Z1819,Z1819⟩,⟨(R Z2679 u120 120),(R Z6827 u123 123),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z4572,Z7376,Z4572,Z4572⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4971,(R (R Z7565 u58 58) u122 122),(R Z192 u67 67)⟩,⟨(R Z1143 u88 88),(R Z5696 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u48 Z2044 48),Z6374,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3153 u121 121) u126 126) u127 127),(R (R Z7007 u70 70) u123 123),(R (R (R Z3153 u121 121) u126 126) u127 127),(R (R (R Z3153 u121 121) u126 126) u127 127)⟩⟩,⟨⟨Z500,(R Z5183 u120 120),Z7735,Z500⟩,⟨(R u32 Z1425 32),(R Z5814 u126 126),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),(R Z6564 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3491,(R (R Z7134 u58 58) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z671,(R Z5372 u127 127),Z7822,Z671⟩,⟨(R u96 Z1646 96),Z6006,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),(R Z6724 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3759,Z7307,Z3759,Z3759⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5508 u126 126) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1853,Z6150,Z1853,Z1853⟩,⟨Z2750,Z6863,Z2750,Z2750⟩,⟨Z4752,(R (R (R Z7395 u58 58) u122 122) u123 123),Z4752,Z4752⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5065,Z7614,(R u3 Z306 3)⟩,⟨Z1186,Z5727,Z1186,Z1186⟩,⟨Z2151,Z6414,Z2151,Z2151⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R (R Z7034 u58 58) u70 70) u122 122) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u3 Z520 3),(R Z5231 u120 120),(R (R Z7760 u58 58) u122 122),(R u3 Z520 3)⟩,⟨Z1482,(R Z5836 u127 127),Z1482,Z1482⟩,⟨Z2328,Z6602,Z2328,Z2328⟩,⟨Z3524,(R (R Z7171 u58 58) u122 122),Z3524,Z3524⟩⟩,⟨⟨Z724,Z5405,(R (R (R Z7849 u58 58) u122 122) u123 123),Z724⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6042 u70 70),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2511 113),(R Z6746 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3825,Z7333,Z3825,Z3825⟩⟩,⟨⟨Z993,(R Z5550 u127 127),Z993,Z993⟩,⟨Z1901,Z6218,Z1901,Z1901⟩,⟨Z2807,(R Z6894 u70 70),Z2807,Z2807⟩,⟨Z4785,Z7456,Z4785,Z4785⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4802,Z7468,(R u65 Z23 65)⟩,⟨Z1017,(R Z5558 u127 127),Z1017,Z1017⟩,⟨Z1920,Z6258,Z1920,Z1920⟩,⟨(R (R Z2834 u120 120) u127 127),(R (R (R Z6914 u58 58) u70 70) u122 122),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z320,(R Z5071 u126 126),(R (R Z7624 u58 58) u122 122),Z320⟩,⟨Z1193,(R Z5739 u120 120),Z1193,Z1193⟩,⟨Z2166,Z6424,Z2166,Z2166⟩,⟨Z3322,Z7054,Z3322,Z3322⟩⟩,⟨⟨Z548,Z5253,Z7769,Z548⟩,⟨(R u89 Z1499 89),(R (R Z5852 u126 126) u127 127),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2334,Z6615,Z2334,Z2334⟩,⟨Z3564,Z7184,Z3564,Z3564⟩⟩,⟨⟨Z739,(R Z5412 u120 120),Z739,Z739⟩,⟨Z1751,(R Z6052 u70 70),Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z6766,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3830,Z7338,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4859,Z7496,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z5581 u120 120),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1971 u104 104),Z6300,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3003 57),(R Z6946 u70 70),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z353,Z5110,Z7655,Z353⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z5767 u127 127),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2205,Z6460,Z2205,Z2205⟩,⟨Z3394,Z7075,Z3394,Z3394⟩⟩,⟨⟨Z612,(R Z5297 u127 127),Z7790,Z612⟩,⟨(R u96 Z1546 96),(R (R Z5870 u120 120) u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z6656,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3641,(R (R Z7235 u58 58) u122 122),Z3641,Z3641⟩⟩,⟨⟨Z774,Z5455,Z774,Z774⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6092 u58 58) u70 70) u122 122),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2647,(R (R Z6803 u58 58) u122 122),Z2647,Z2647⟩,⟨Z3875,Z7365,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z181,Z4906,Z7548,Z181⟩,⟨Z1101,(R Z5668 u120 120),Z1101,Z1101⟩,⟨Z2018,Z6348,Z2018,Z2018⟩,⟨(R u57 Z3106 57),(R (R (R Z6979 u58 58) u70 70) u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z459,Z5154,(R (R Z7675 u58 58) u122 122),Z459⟩,⟨(R Z1381 u25 25),(R Z5794 u126 126),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2243 48),Z6536,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3447,Z7108,Z3447,Z3447⟩⟩,⟨⟨Z652,(R Z5336 u120 120),(R (R Z7809 u58 58) u122 122),Z652⟩,⟨(R u96 Z1604 96),Z5980,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),Z6700,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3708,(R (R Z7280 u58 58) u122 122),Z3708,Z3708⟩⟩,⟨⟨Z920,(R Z5484 u120 120),Z920,Z920⟩,⟨Z1828,Z6124,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z6846 u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R Z4692 u127 127),Z7383,(R Z4692 u127 127),(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5024,(R Z7576 u123 123),(R u65 Z238 65)⟩,⟨Z1152,(R (R Z5707 u126 126) u127 127),Z1152,Z1152⟩,⟨Z2083,Z6386,Z2083,Z2083⟩,⟨(R Z3180 u58 58),(R (R Z7014 u70 70) u123 123),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z505,(R (R Z5189 u120 120) u127 127),Z7740,Z505⟩,⟨(R u96 Z1444 96),Z5825,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z6578,Z2295,Z2295⟩,⟨Z3500,Z7153,Z3500,Z3500⟩⟩,⟨⟨Z692,(R Z5380 u126 126),(R (R Z7831 u58 58) u122 122),Z692⟩,⟨(R u96 Z1653 96),Z6016,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z6732,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3764,Z7315,Z3764,Z3764⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z5528 u120 120),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1865 u104 104),(R (R Z6160 u58 58) u122 122),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2770,(R (R Z6871 u58 58) u122 122),Z2770,Z2770⟩,⟨Z4763,Z7414,Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4808,(R (R Z7476 u58 58) u122 122),(R u65 Z64 65)⟩,⟨Z1024,(R Z5562 u120 120),Z1024,Z1024⟩,⟨Z1927,Z6270,Z1927,Z1927⟩,⟨(R (R Z2838 u120 120) u127 127),(R Z6923 u70 70),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z334,Z5083,(R (R (R Z7630 u58 58) u122 122) u123 123),Z334⟩,⟨(R Z1198 u88 88),Z5744,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2177,Z6432,Z2177,Z2177⟩,⟨Z3333,Z7059,Z3333,Z3333⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z5264 u120 120),(R (R Z7773 u58 58) u122 122),(R (R Z562 u67 67) u73 73)⟩,⟨(R u89 Z1509 89),(R Z5856 u127 127),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2340,(R Z6622 u123 123),Z2340,Z2340⟩,⟨Z3613,Z7196,Z3613,Z3613⟩⟩,⟨⟨Z745,(R Z5416 u127 127),Z745,Z745⟩,⟨Z1755,(R Z6064 u70 70),Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6771,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3857,Z7342,Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z141,(R Z4867 u127 127),Z7503,Z141⟩,⟨Z1071,(R Z5585 u127 127),Z1071,Z1071⟩,⟨(R (R Z1976 u70 70) u104 104),Z6314,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u57 Z3011 57),(R (R (R Z6956 u58 58) u70 70) u122 122),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z359,Z5127,Z7659,Z359⟩,⟨(R Z1328 u25 25),Z5776,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2219,Z6468,Z2219,Z2219⟩,⟨Z3412,Z7082,Z3412,Z3412⟩⟩,⟨⟨Z618,(R Z5305 u126 126),(R (R (R Z7794 u58 58) u122 122) u123 123),Z618⟩,⟨(R u96 Z1557 96),Z5930,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R Z6668 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3656,Z7257,Z3656,Z3656⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5463 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1808,(R Z6100 u70 70),Z1808,Z1808⟩,⟨(R (R Z2652 u50 50) u51 51),Z6813,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3879,Z7369,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z185,Z4916,(R (R Z7554 u58 58) u122 122),Z185⟩,⟨Z1114,(R Z5679 u127 127),Z1114,Z1114⟩,⟨(R Z2024 u104 104),Z6356,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3112 57),(R Z6996 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z478,(R Z5164 u127 127),(R Z7680 u123 123),Z478⟩,⟨(R u89 Z1398 89),(R Z5805 u126 126),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2255 48),Z6544,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3454,Z7112,Z3454,Z3454⟩⟩,⟨⟨Z660,(R Z5359 u120 120),(R (R (R Z7815 u58 58) u122 122) u123 123),Z660⟩,⟨(R u32 Z1629 32),Z5992,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),(R Z6710 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3716,(R (R (R Z7290 u58 58) u122 122) u123 123),Z3716,Z3716⟩⟩,⟨⟨Z924,(R Z5495 u120 120),Z924,Z924⟩,⟨Z1839,Z6136,Z1839,Z1839⟩,⟨(R u113 Z2724 113),Z6852,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨(R (R Z4732 u126 126) u127 127),Z7387,(R (R Z4732 u126 126) u127 127),(R (R Z4732 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z5053 u120 120) u127 127),(R Z7595 u123 123),Z262⟩,⟨Z1163,Z5714,Z1163,Z1163⟩,⟨Z2110,(R Z6396 u123 123),Z2110,Z2110⟩,⟨Z3222,(R (R (R Z7019 u58 58) u70 70) u122 122),Z3222,Z3222⟩⟩,⟨⟨(R Z509 u73 73),Z5205,(R (R Z7745 u58 58) u122 122),(R Z509 u73 73)⟩,⟨(R u96 Z1451 96),Z5829,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2312,Z6588,Z2312,Z2312⟩,⟨Z3510,(R (R Z7160 u58 58) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z703,(R Z5389 u127 127),(R (R (R Z7840 u58 58) u122 122) u123 123),Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6024 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2480 112),Z6736,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3813,Z7320,Z3813,Z3813⟩⟩,⟨⟨Z980,Z5537,Z980,Z980⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R Z2783 u120 120),(R Z6876 u123 123),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z4773,Z7427,Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4818,(R (R Z7483 u58 58) u122 122),(R u65 Z71 65)⟩,⟨Z1031,(R Z5568 u120 120),Z1031,Z1031⟩,⟨Z1937,(R (R Z6282 u58 58) u122 122),Z1937,Z1937⟩,⟨Z2864,(R Z6927 u70 70),Z2864,Z2864⟩⟩,⟨⟨Z341,Z5091,Z7645,Z341⟩,⟨(R u32 Z1210 32),(R (R Z5749 u120 120) u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2185 u122 122),(R (R Z6440 u58 58) u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3341,Z7064,Z3341,Z3341⟩⟩,⟨⟨Z579,Z5269,Z7778,Z579⟩,⟨Z1516,(R Z5861 u127 127),Z1516,Z1516⟩,⟨Z2344,Z6634,Z2344,Z2344⟩,⟨Z3617,Z7217,Z3617,Z3617⟩⟩,⟨⟨Z749,Z5423,Z749,Z749⟩,⟨Z1760,(R Z6072 u70 70),Z1760,Z1760⟩,⟨(R u113 Z2605 113),Z6775,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3861,Z7356,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4878,Z7533,(R u3 Z151 3)⟩,⟨Z1083,(R Z5631 u127 127),Z1083,Z1083⟩,⟨Z1989,Z6322,Z1989,Z1989⟩,⟨(R Z3074 u58 58),(R Z6967 u70 70),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z372,Z5139,Z7663,Z372⟩,⟨(R u89 Z1335 89),Z5780,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2230,Z6480,Z2230,Z2230⟩,⟨Z3420,Z7091,Z3420,Z3420⟩⟩,⟨⟨Z634,(R Z5311 u127 127),Z7798,Z634⟩,⟨(R u32 Z1576 32),Z5958,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R (R Z6680 u58 58) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3663,Z7261,Z3663,Z3663⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5474,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1815 u67 67),Z6108,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2675 u120 120),Z6822,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3885,Z7373,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4940,(R Z7562 u123 123),(R Z189 u67 67)⟩,⟨Z1128,(R Z5692 u127 127),Z1128,Z1128⟩,⟨(R u48 Z2035 48),Z6368,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3121,(R Z7004 u70 70),Z3121,Z3121⟩⟩,⟨⟨Z497,Z5172,(R (R Z7686 u58 58) u122 122),Z497⟩,⟨(R u32 Z1414 32),(R Z5811 u120 120),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),(R (R Z6558 u58 58) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3465,(R Z7116 u123 123),Z3465,Z3465⟩⟩,⟨⟨(R Z667 u73 73),Z5368,Z7819,(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z6000,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z6718 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3756,Z7300,Z3756,Z3756⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5504 u120 120) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1847,Z6144,Z1847,Z1847⟩,⟨Z2734,(R (R Z6860 u58 58) u122 122),Z2734,Z2734⟩,⟨Z4737,Z7391,Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5061,(R (R Z7609 u58 58) u122 122),(R (R Z270 u2 2) u5 5)⟩,⟨Z1168,(R Z5723 u126 126),Z1168,Z1168⟩,⟨(R (R Z2135 u73 73) u121 121),Z6404,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3264,(R (R (R Z7028 u58 58) u70 70) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u3 Z517 3),Z5225,(R (R Z7751 u58 58) u122 122),(R u3 Z517 3)⟩,⟨Z1466,(R (R Z5833 u120 120) u126 126),Z1466,Z1466⟩,⟨Z2320,(R Z6596 u123 123),Z2320,Z2320⟩,⟨Z3517,(R (R Z7167 u58 58) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R Z719 u70 70),(R Z5396 u127 127),(R (R (R Z7846 u58 58) u122 122) u123 123),(R Z719 u70 70)⟩,⟨Z1712,(R Z6032 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6742,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3820,(R (R Z7329 u58 58) u122 122),Z3820,Z3820⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5543,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6206,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2795,(R Z6883 u123 123),Z2795,Z2795⟩,⟨(R Z4780 u120 120),(R (R Z7450 u58 58) u122 122),(R Z4780 u120 120),(R Z4780 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z4848 u127 127),Z7489,(R u3 (R u1 Z91 1) 3)⟩,⟨(R Z1040 u88 88),(R Z5575 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1950,Z6290,Z1950,Z1950⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z6931 u70 70),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z348 u67 67),(R Z5101 u127 127),(R (R Z7649 u58 58) u122 122),(R Z348 u67 67)⟩,⟨(R u32 Z1219 32),(R Z5760 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩,⟨⟨Z593,(R Z5283 u126 126),Z7786,Z593⟩,⟨(R u32 Z1532 32),(R (R Z5865 u120 120) u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),(R Z6646 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3632,(R Z7225 u123 123),Z3632,Z3632⟩⟩,⟨⟨Z768,(R Z5429 u126 126),Z768,Z768⟩,⟨Z1765,(R Z6080 u70 70),Z1765,Z1765⟩,⟨(R Z2626 u123 123),Z6784,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3866,(R Z7360 u123 123),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4900 u120 120) u127 127),(R (R Z7543 u58 58) u122 122),Z161⟩,⟨(R Z1091 u81 81),(R (R Z5652 u126 126) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1996,Z6336,Z1996,Z1996⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z6973 u70 70),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z379,(R Z5146 u126 126),Z7668,Z379⟩,⟨(R u89 Z1341 89),(R Z5787 u127 127),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R Z2238 u123 123),(R Z6488 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3436,Z7095,Z3436,Z3436⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5330,Z7803,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5972,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z6692 u58 58) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3670,Z7272,Z3670,Z3670⟩⟩,⟨⟨Z894,(R Z5479 u126 126),Z894,Z894⟩,⟨Z1820,Z6116,Z1820,Z1820⟩,⟨(R Z2680 u120 120),Z6839,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨(R Z4588 u127 127),Z7377,(R Z4588 u127 127),(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4978 u127 127),(R Z7566 u123 123),(R u65 Z231 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5701 u127 127),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u48 Z2045 48),Z6376,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3154 u121 121) u126 126) u127 127),(R Z7008 u70 70),(R (R (R Z3154 u121 121) u126 126) u127 127),(R (R (R Z3154 u121 121) u126 126) u127 127)⟩⟩,⟨⟨Z501,Z5184,Z7736,Z501⟩,⟨(R u32 Z1426 32),(R Z5815 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z6568,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3493,Z7138,Z3493,Z3493⟩⟩,⟨⟨Z676,Z5374,(R (R Z7824 u58 58) u122 122),Z676⟩,⟨(R u96 Z1647 96),Z6008,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z6727 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3760,Z7310,Z3760,Z3760⟩⟩,⟨⟨(R Z934 u81 81),Z5513,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1854,Z6152,Z1854,Z1854⟩,⟨Z2754,Z6864,Z2754,Z2754⟩,⟨Z4754,(R (R Z7396 u58 58) u122 122),Z4754,Z4754⟩⟩⟩,⟨⟨⟨Z308,Z5066,(R (R Z7615 u58 58) u122 122),Z308⟩,⟨Z1187,(R Z5728 u120 120),Z1187,Z1187⟩,⟨Z2158,Z6416,Z2158,Z2158⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7035 u58 58) u70 70) u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z522,(R Z5234 u127 127),Z7762,Z522⟩,⟨Z1486,(R (R Z5837 u126 126) u127 127),Z1486,Z1486⟩,⟨Z2329,Z6604,Z2329,Z2329⟩,⟨Z3525,Z7176,Z3525,Z3525⟩⟩,⟨⟨Z735,(R Z5407 u127 127),(R (R Z7850 u58 58) u122 122),Z735⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6044 u70 70),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2513 113),Z6747,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3826,Z7334,Z3826,Z3826⟩⟩,⟨⟨Z999,Z5552,Z999,Z999⟩,⟨Z1906,Z6220,Z1906,Z1906⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z6898 u58 58) u70 70) u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z4790,Z7457,Z4790,Z4790⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4803,Z7469,(R u65 Z30 65)⟩,⟨Z1018,Z5559,Z1018,Z1018⟩,⟨Z1922,Z6260,Z1922,Z1922⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6918 u70 70),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z328,(R Z5072 u127 127),(R Z7625 u123 123),Z328⟩,⟨(R Z1195 u88 88),(R Z5741 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2167,Z6426,Z2167,Z2167⟩,⟨Z3326,Z7055,Z3326,Z3326⟩⟩,⟨⟨Z557,(R Z5257 u127 127),Z7770,Z557⟩,⟨(R u89 Z1503 89),(R Z5853 u120 120),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2335,Z6616,Z2335,Z2335⟩,⟨Z3566,(R (R Z7185 u58 58) u122 122),Z3566,Z3566⟩⟩,⟨⟨Z740,(R (R Z5413 u120 120) u126 126),Z740,Z740⟩,⟨Z1752,(R Z6054 u70 70),Z1752,Z1752⟩,⟨(R u113 Z2552 113),Z6767,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3831,Z7339,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4860,(R (R Z7498 u58 58) u122 122),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z5582 u120 120) u126 126),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6302,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z3005,(R Z6950 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z354,(R Z5111 u120 120),Z7656,Z354⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z5770 u120 120),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2209,Z6462,Z2209,Z2209⟩,⟨Z3395,Z7076,Z3395,Z3395⟩⟩,⟨⟨Z614,Z5298,(R (R Z7791 u58 58) u122 122),Z614⟩,⟨(R u96 Z1547 96),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z6658,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3642,Z7248,Z3642,Z3642⟩⟩,⟨⟨Z775,Z5456,Z775,Z775⟩,⟨Z1796,(R (R Z6094 u70 70) u123 123),Z1796,Z1796⟩,⟨Z2648,(R Z6804 u123 123),Z2648,Z2648⟩,⟨Z3876,Z7366,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z182,Z4910,(R (R Z7549 u58 58) u122 122),Z182⟩,⟨Z1102,Z5669,Z1102,Z1102⟩,⟨Z2019,Z6350,Z2019,Z2019⟩,⟨Z3108,(R (R Z6980 u70 70) u123 123),Z3108,Z3108⟩⟩,⟨⟨Z471,Z5157,(R Z7676 u123 123),Z471⟩,⟨(R u89 Z1388 89),(R Z5798 u120 120),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2248 48),Z6538,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3449,Z7109,Z3449,Z3449⟩⟩,⟨⟨Z653,Z5337,(R Z7810 u123 123),Z653⟩,⟨(R u96 Z1606 96),Z5982,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2427,(R (R (R Z6702 u58 58) u122 122) u123 123),Z2427,Z2427⟩,⟨Z3710,(R (R Z7284 u58 58) u122 122),Z3710,Z3710⟩⟩,⟨⟨Z921,(R Z5486 u126 126),Z921,Z921⟩,⟨Z1830,Z6130,Z1830,Z1830⟩,⟨(R u113 Z2718 113),Z6848,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨(R Z4708 u127 127),Z7384,(R Z4708 u127 127),(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5028 u127 127),Z7577,(R u65 Z239 65)⟩,⟨Z1159,Z5711,Z1159,Z1159⟩,⟨Z2084,Z6388,Z2084,Z2084⟩,⟨(R Z3181 u58 58),(R Z7016 u70 70),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z506 u73 73),(R Z5191 u127 127),Z7741,(R Z506 u73 73)⟩,⟨(R u96 Z1445 96),(R Z5826 u126 126),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2308,Z6580,Z2308,Z2308⟩,⟨Z3501,Z7154,Z3501,Z3501⟩⟩,⟨⟨Z694,(R Z5381 u127 127),(R (R Z7834 u58 58) u122 122),Z694⟩,⟨(R u96 Z1654 96),(R (R Z6018 u58 58) u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6733,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3794,(R (R Z7317 u58 58) u122 122),Z3794,Z3794⟩⟩,⟨⟨Z967,Z5529,Z967,Z967⟩,⟨(R Z1866 u104 104),(R Z6162 u123 123),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,(R Z6872 u123 123),Z2779,Z2779⟩,⟨(R Z4767 u127 127),Z7418,(R Z4767 u127 127),(R Z4767 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4812 u127 127),(R (R Z7480 u58 58) u122 122),(R u65 Z65 65)⟩,⟨Z1025,Z5563,Z1025,Z1025⟩,⟨Z1930,Z6272,Z1930,Z1930⟩,⟨(R Z2839 u127 127),(R Z6924 u70 70),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z335,Z5085,(R (R Z7631 u58 58) u122 122),Z335⟩,⟨(R Z1199 u88 88),(R Z5745 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨Z3335,Z7060,Z3335,Z3335⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5265,(R Z7774 u123 123),(R (R Z564 u67 67) u73 73)⟩,⟨(R u89 Z1510 89),(R Z5857 u120 120),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2341,(R Z6624 u123 123),Z2341,Z2341⟩,⟨Z3614,Z7198,Z3614,Z3614⟩⟩,⟨⟨Z746,(R (R Z5417 u126 126) u127 127),Z746,Z746⟩,⟨Z1756,(R Z6066 u70 70),Z1756,Z1756⟩,⟨(R Z2574 u122 122),Z6772,(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3858,Z7353,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4868,(R (R Z7509 u58 58) u122 122),(R u3 Z146 3)⟩,⟨Z1076,(R (R Z5586 u126 126) u127 127),Z1076,Z1076⟩,⟨Z1977,Z6316,Z1977,Z1977⟩,⟨(R u57 Z3012 57),(R Z6959 u70 70),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z360,Z5128,Z7660,Z360⟩,⟨(R (R Z1329 u25 25) u58 58),(R Z5777 u126 126),(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨Z2224,Z6472,Z2224,Z2224⟩,⟨Z3415,Z7087,Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z5306 u127 127),(R (R Z7795 u58 58) u122 122),Z621⟩,⟨(R u32 Z1573 32),(R (R Z5942 u58 58) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6670,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3658,Z7258,Z3658,Z3658⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5464,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1812,Z6102,Z1812,Z1812⟩,⟨Z2664,(R (R Z6815 u58 58) u122 122),Z2664,Z2664⟩,⟨Z3880,Z7370,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z186,Z4926,(R (R Z7558 u58 58) u122 122),Z186⟩,⟨Z1115,Z5681,Z1115,Z1115⟩,⟨(R Z2025 u104 104),Z6362,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3115,(R Z7001 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5167,(R (R Z7682 u58 58) u122 122),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1400 89),(R Z5807 u120 120),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2259 48),Z6548,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3456,Z7113,Z3456,Z3456⟩⟩,⟨⟨Z664,Z5360,(R (R Z7816 u58 58) u122 122),Z664⟩,⟨(R u32 Z1632 32),Z5994,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),(R Z6712 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3733,(R (R Z7291 u58 58) u122 122),Z3733,Z3733⟩⟩,⟨⟨Z925,(R Z5497 u126 126),Z925,Z925⟩,⟨Z1843,Z6138,Z1843,Z1843⟩,⟨(R u113 Z2725 113),(R (R Z6853 u58 58) u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4733,Z7388,Z4733,Z4733⟩⟩⟩,⟨⟨⟨Z263,(R Z5055 u127 127),Z7596,Z263⟩,⟨Z1164,Z5717,Z1164,Z1164⟩,⟨(R Z2130 u121 121),Z6398,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3225,(R Z7022 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R Z510 u73 73),Z5208,Z7748,(R Z510 u73 73)⟩,⟨(R u96 Z1452 96),(R Z5830 u126 126),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,(R (R Z6590 u58 58) u122 122),Z2313,Z2313⟩,⟨Z3512,(R Z7161 u123 123),Z3512,Z3512⟩⟩,⟨⟨Z707,Z5391,(R (R Z7841 u58 58) u122 122),Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),Z6738,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3816,Z7322,Z3816,Z3816⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z5538 u120 120),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1873,Z6186,Z1873,Z1873⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6879 u123 123),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,⟨Z4774,Z7429,Z4774,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z4821,(R Z7484 u123 123),(R Z87 u70 70)⟩,⟨(R Z1036 u88 88),Z5572,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1942,(R (R Z6284 u58 58) u122 122),Z1942,Z1942⟩,⟨Z2865,(R Z6928 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z342,Z5092,Z7646,Z342⟩,⟨(R u32 Z1215 32),(R Z5751 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2186 u122 122),(R Z6442 u123 123),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3372,(R (R Z7065 u58 58) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z588,Z5274,(R (R Z7779 u58 58) u122 122),Z588⟩,⟨(R u32 Z1520 32),(R (R Z5862 u126 126) u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,Z6636,Z2345,Z2345⟩,⟨Z3618,Z7221,Z3618,Z3618⟩⟩,⟨⟨Z761,Z5424,Z761,Z761⟩,⟨Z1761,(R Z6074 u70 70),Z1761,Z1761⟩,⟨(R u113 Z2613 113),(R (R Z6776 u58 58) u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3862,Z7357,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z158,(R Z4882 u127 127),Z7534,Z158⟩,⟨Z1084,(R Z5637 u127 127),Z1084,Z1084⟩,⟨Z1990,Z6324,Z1990,Z1990⟩,⟨(R Z3075 u58 58),(R (R (R Z6968 u58 58) u70 70) u122 122),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z374,Z5143,(R (R Z7664 u58 58) u122 122),Z374⟩,⟨(R u89 Z1336 89),(R (R Z5784 u120 120) u126 126),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2233,(R (R Z6482 u58 58) u122 122),Z2233,Z2233⟩,⟨Z3432,(R (R Z7092 u58 58) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z5312 u126 126) u127 127),Z7799,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z5964,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z6684 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3665,(R (R Z7262 u58 58) u122 122),Z3665,Z3665⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5476,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1817 u67 67),Z6110,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2676 u120 120),Z6823,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z4172,(R (R Z7374 u58 58) u122 122),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4952,Z7563,(R Z190 u67 67)⟩,⟨Z1139,Z5693,Z1139,Z1139⟩,⟨(R u48 Z2038 48),Z6370,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3151,(R Z7005 u70 70),Z3151,Z3151⟩⟩,⟨⟨Z498,Z5173,Z7733,Z498⟩,⟨(R u32 Z1419 32),(R (R Z5812 u120 120) u126 126),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R (R Z6560 u58 58) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3488,Z7117,Z3488,Z3488⟩⟩,⟨⟨(R Z669 u73 73),(R Z5369 u120 120),(R (R Z7820 u58 58) u122 122),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),Z6002,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z6722 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3757,Z7302,Z3757,Z3757⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5505 u120 120) u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1848,Z6146,Z1848,Z1848⟩,⟨Z2748,(R Z6861 u123 123),Z2748,Z2748⟩,⟨Z4742,(R (R Z7392 u58 58) u122 122),Z4742,Z4742⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5062,(R Z7610 u123 123),(R (R Z272 u2 2) u5 5)⟩,⟨Z1173,(R Z5724 u127 127),Z1173,Z1173⟩,⟨Z2136,Z6410,Z2136,Z2136⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7029 u70 70) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z518,Z5227,(R Z7752 u123 123),Z518⟩,⟨Z1474,(R (R Z5834 u120 120) u127 127),Z1474,Z1474⟩,⟨Z2326,Z6598,Z2326,Z2326⟩,⟨Z3519,Z7169,Z3519,Z3519⟩⟩,⟨⟨(R Z721 u70 70),(R Z5399 u120 120),(R (R Z7847 u58 58) u122 122),(R Z721 u70 70)⟩,⟨Z1723,(R Z6036 u70 70),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6744,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3823,(R Z7330 u123 123),Z3823,Z3823⟩⟩,⟨⟨Z989,(R Z5547 u120 120),Z989,Z989⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6212,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2796,(R Z6885 u70 70),Z2796,Z2796⟩,⟨(R Z4783 u127 127),Z7454,(R Z4783 u127 127),(R Z4783 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4850,Z7491,(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1041 u88 88),(R Z5576 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1955,Z6292,Z1955,Z1955⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6937 u70 70),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z349 u67 67),Z5104,Z7652,(R Z349 u67 67)⟩,⟨(R u32 Z1221 32),Z5762,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2200,Z6454,Z2200,Z2200⟩,⟨Z3380,Z7070,Z3380,Z3380⟩⟩,⟨⟨Z600,Z5287,Z7787,Z600⟩,⟨(R u32 Z1533 32),(R Z5867 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),(R Z6648 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3633,Z7226,Z3633,Z3633⟩⟩,⟨⟨Z771,(R Z5430 u127 127),Z771,Z771⟩,⟨Z1770,(R Z6084 u70 70),Z1770,Z1770⟩,⟨Z2628,(R (R Z6790 u58 58) u122 122),Z2628,Z2628⟩,⟨Z3868,Z7361,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z178,(R Z4902 u127 127),(R Z7544 u123 123),Z178⟩,⟨(R Z1093 u81 81),Z5658,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2014,(R (R Z6338 u58 58) u122 122),Z2014,Z2014⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z6975 u70 70),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z5147 u127 127),Z7669,(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R Z1359 u122 122),(R (R Z5788 u126 126) u127 127),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R Z2239 u123 123),Z6490,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3437,(R (R Z7104 u58 58) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z646,Z5331,Z7804,Z646⟩,⟨(R u96 Z1600 96),Z5974,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R Z6694 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3672,Z7273,Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5480 u127 127),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6841,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4620 u127 127),Z7378,(R Z4620 u127 127),(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4993,Z7568,(R u65 Z232 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5702 u120 120),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u48 Z2047 48),Z6378,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3155 u126 126) u127 127),(R Z7009 u70 70),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z502,(R Z5185 u126 126),Z7737,Z502⟩,⟨(R u32 Z1431 32),(R (R Z5816 u126 126) u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z6572,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3495,(R (R Z7142 u58 58) u122 122),Z3495,Z3495⟩⟩,⟨⟨Z679,Z5376,(R (R Z7827 u58 58) u122 122),Z679⟩,⟨(R u96 Z1648 96),Z6010,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z6728 u58 58) u70 70) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3761,Z7312,Z3761,Z3761⟩⟩,⟨⟨Z936,(R Z5520 u127 127),Z936,Z936⟩,⟨Z1859,Z6154,Z1859,Z1859⟩,⟨(R (R Z2756 u50 50) u53 53),Z6865,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z4757,(R Z7397 u123 123),Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z309,Z5068,(R (R Z7620 u58 58) u122 122),Z309⟩,⟨Z1188,(R Z5730 u126 126),Z1188,Z1188⟩,⟨(R Z2159 u58 58),Z6418,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7038,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u3 Z529 3),(R Z5246 u127 127),(R (R Z7763 u58 58) u122 122),(R u3 Z529 3)⟩,⟨(R Z1489 u25 25),(R Z5847 u120 120),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2331,Z6608,Z2331,Z2331⟩,⟨Z3528,Z7179,Z3528,Z3528⟩⟩,⟨⟨Z736,(R Z5408 u120 120),(R Z7851 u123 123),Z736⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6046 u70 70),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2516 113),Z6751,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3827,Z7335,Z3827,Z3827⟩⟩,⟨⟨Z1005,(R Z5555 u120 120),Z1005,Z1005⟩,⟨Z1912,(R (R Z6224 u58 58) u122 122),Z1912,Z1912⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6901 u70 70),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z4794,(R (R Z7458 u58 58) u122 122),Z4794,Z4794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4804,Z7470,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1019,Z5560,Z1019,Z1019⟩,⟨Z1923,Z6262,Z1923,Z1923⟩,⟨(R Z2836 u120 120),(R Z6920 u70 70),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z329,Z5077,Z7626,Z329⟩,⟨(R Z1196 u88 88),(R Z5742 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2169,Z6428,Z2169,Z2169⟩,⟨Z3328,Z7056,Z3328,Z3328⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5258,Z7771,(R (R Z559 u67 67) u73 73)⟩,⟨(R u89 Z1504 89),Z5854,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2338,(R (R Z6618 u58 58) u122 122),Z2338,Z2338⟩,⟨Z3572,(R Z7186 u123 123),Z3572,Z3572⟩⟩,⟨⟨Z741,(R (R Z5414 u120 120) u127 127),Z741,Z741⟩,⟨Z1753,(R Z6056 u70 70),Z1753,Z1753⟩,⟨(R u113 Z2554 113),Z6769,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3832,(R (R Z7340 u58 58) u122 122),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4862,(R Z7499 u123 123),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z5583 u120 120) u127 127),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1973 u70 70) u104 104),Z6304,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z3006,(R Z6952 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z356,(R Z5114 u127 127),(R (R Z7657 u58 58) u122 122),Z356⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5774,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2211,Z6464,Z2211,Z2211⟩,⟨Z3397,Z7078,Z3397,Z3397⟩⟩,⟨⟨Z616,(R Z5303 u120 120),(R Z7792 u123 123),Z616⟩,⟨(R u96 Z1548 96),(R (R Z5872 u126 126) u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),Z6660,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3644,Z7249,Z3644,Z3644⟩⟩,⟨⟨Z777,Z5459,Z777,Z777⟩,⟨Z1797,(R (R Z6096 u70 70) u123 123),Z1797,Z1797⟩,⟨(R (R Z2650 u50 50) u51 51),Z6806,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3877,(R (R Z7367 u58 58) u122 122),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z183,Z4912,(R Z7550 u123 123),Z183⟩,⟨Z1105,(R Z5671 u127 127),Z1105,Z1105⟩,⟨Z2021,Z6352,Z2021,Z2021⟩,⟨Z3109,(R Z6992 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z472,Z5160,Z7678,Z472⟩,⟨(R u89 Z1389 89),(R Z5800 u126 126),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2253 48),Z6540,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3451,Z7110,Z3451,Z3451⟩⟩,⟨⟨Z658,(R Z5339 u127 127),(R (R Z7812 u58 58) u122 122),Z658⟩,⟨(R u32 Z1627 32),Z5984,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z6704 u58 58) u122 122) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3712,Z7286,Z3712,Z3712⟩⟩,⟨⟨Z922,(R Z5487 u127 127),Z922,Z922⟩,⟨Z1832,Z6132,Z1832,Z1832⟩,⟨(R u113 Z2719 113),Z6849,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R (R Z4720 u120 120) u127 127),(R (R Z7385 u58 58) u122 122),(R (R Z4720 u120 120) u127 127),(R (R Z4720 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5035 u127 127),Z7592,(R Z244 u70 70)⟩,⟨Z1160,Z5712,Z1160,Z1160⟩,⟨(R u57 Z2089 57),(R (R Z6390 u58 58) u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3182,(R Z7017 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R Z507 u73 73),(R (R Z5192 u126 126) u127 127),Z7742,(R Z507 u73 73)⟩,⟨(R u96 Z1446 96),(R Z5827 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2310,Z6584,Z2310,Z2310⟩,⟨Z3505,(R (R Z7155 u58 58) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z695,(R Z5386 u120 120),(R Z7835 u123 123),Z695⟩,⟨(R u96 Z1657 96),(R (R Z6020 u58 58) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),Z6734,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3810,(R Z7318 u123 123),Z3810,Z3810⟩⟩,⟨⟨Z969,(R Z5531 u127 127),Z969,Z969⟩,⟨(R Z1869 u104 104),(R Z6164 u123 123),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6873,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,⟨Z4768,(R (R Z7420 u58 58) u122 122),Z4768,Z4768⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4816,(R Z7481 u123 123),(R u65 Z69 65)⟩,⟨Z1029,(R Z5564 u126 126),Z1029,Z1029⟩,⟨Z1931,Z6276,Z1931,Z1931⟩,⟨Z2841,(R Z6925 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z336,(R Z5087 u127 127),Z7643,Z336⟩,⟨(R u32 Z1203 32),(R Z5746 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2183 u122 122),Z6436,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3337,Z7062,Z3337,Z3337⟩⟩,⟨⟨Z565,(R Z5266 u126 126),Z7775,Z565⟩,⟨(R u89 Z1511 89),(R (R Z5858 u120 120) u126 126),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨Z3615,Z7202,Z3615,Z3615⟩⟩,⟨⟨Z747,Z5420,Z747,Z747⟩,⟨Z1757,(R Z6068 u70 70),Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z6773,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3859,Z7354,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4871,(R (R Z7528 u58 58) u122 122),(R u3 Z148 3)⟩,⟨Z1077,(R Z5597 u127 127),Z1077,Z1077⟩,⟨Z1978,Z6318,Z1978,Z1978⟩,⟨Z3018,(R Z6961 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z365,(R Z5137 u127 127),Z7661,Z365⟩,⟨(R (R Z1330 u25 25) u58 58),(R Z5778 u127 127),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2226,Z6476,Z2226,Z2226⟩,⟨Z3417,Z7088,Z3417,Z3417⟩⟩,⟨⟨Z622,(R (R Z5308 u120 120) u126 126),(R Z7796 u123 123),Z622⟩,⟨(R u32 Z1574 32),(R Z5954 u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6672,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3660,Z7259,Z3660,Z3660⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5469 u120 120),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1813 u67 67),Z6104,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2670,(R Z6816 u123 123),Z2670,Z2670⟩,⟨Z3881,Z7371,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z187,Z4928,(R Z7559 u123 123),Z187⟩,⟨Z1116,Z5684,Z1116,Z1116⟩,⟨(R Z2027 u104 104),Z6364,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z3117 57),(R Z7002 u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z5168 u120 120),(R Z7683 u123 123),(R (R Z484 u2 2) u9 9)⟩,⟨Z1403,(R Z5809 u126 126),Z1403,Z1403⟩,⟨(R u48 Z2261 48),Z6552,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3460,Z7114,Z3460,Z3460⟩⟩,⟨⟨(R Z665 u73 73),(R Z5362 u127 127),(R Z7817 u123 123),(R Z665 u73 73)⟩,⟨(R u32 Z1634 32),Z5996,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2434 112),(R Z6715 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3750,Z7295,Z3750,Z3750⟩⟩,⟨⟨Z926,(R Z5501 u126 126),Z926,Z926⟩,⟨Z1844,Z6140,Z1844,Z1844⟩,⟨(R u113 Z2726 113),Z6856,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4735,(R (R Z7389 u58 58) u122 122),Z4735,Z4735⟩⟩⟩,⟨⟨⟨Z267,(R (R Z5056 u126 126) u127 127),Z7601,Z267⟩,⟨Z1165,Z5720,Z1165,Z1165⟩,⟨(R (R Z2133 u73 73) u121 121),Z6400,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3234,(R Z7023 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z511,Z5211,Z7749,Z511⟩,⟨(R u96 Z1456 96),(R Z5831 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,(R (R Z6592 u58 58) u122 122),Z2314,Z2314⟩,⟨Z3514,Z7162,Z3514,Z3514⟩⟩,⟨⟨Z716,(R Z5393 u120 120),(R Z7842 u123 123),Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6028,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2483 112),Z6739,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3817,Z7324,Z3817,Z3817⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z5540 u126 126),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6198,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z6881 u58 58) u122 122) u123 123),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,⟨Z4775,(R (R Z7431 u58 58) u122 122),Z4775,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z4822 u120 120),(R (R (R Z7486 u58 58) u122 122) u123 123),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1037 u88 88),(R Z5573 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,(R Z6286 u123 123),Z1943,Z1943⟩,⟨Z2866,(R (R (R Z6929 u58 58) u70 70) u122 122),Z2866,Z2866⟩⟩,⟨⟨Z346,Z5093,Z7647,Z346⟩,⟨(R u32 Z1216 32),(R (R Z5752 u126 126) u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2187 u122 122),(R Z6444 u123 123),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3375,(R Z7066 u123 123),Z3375,Z3375⟩⟩,⟨⟨Z590,Z5277,(R (R Z7784 u58 58) u122 122),Z590⟩,⟨(R u32 Z1522 32),(R Z5863 u120 120),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2346,Z6640,Z2346,Z2346⟩,⟨Z3619,Z7223,Z3619,Z3619⟩⟩,⟨⟨Z765,Z5426,Z765,Z765⟩,⟨Z1762,(R Z6076 u70 70),Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R Z6777 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3863,Z7358,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z159,(R Z4888 u127 127),Z7535,Z159⟩,⟨(R Z1089 u81 81),(R (R Z5649 u120 120) u127 127),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1993,Z6328,Z1993,Z1993⟩,⟨Z3077,(R (R Z6969 u70 70) u123 123),Z3077,Z3077⟩⟩,⟨⟨Z377,(R Z5144 u120 120),(R Z7665 u123 123),Z377⟩,⟨(R u89 Z1338 89),(R (R Z5785 u120 120) u127 127),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2236 u123 123),(R (R Z6484 u58 58) u122 122),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3433,(R Z7093 u123 123),Z3433,Z3433⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5318,(R (R Z7800 u58 58) u122 122),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5968,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),Z6686,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3666,Z7268,Z3666,Z3666⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5477 u120 120),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6112,Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R (R Z6826 u58 58) u122 122),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨(R Z4512 u127 127),(R Z7375 u123 123),(R Z4512 u127 127),(R Z4512 u127 127)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4957,(R (R (R Z7564 u58 58) u122 122) u123 123),(R Z191 u67 67)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5694 u120 120),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u48 Z2039 48),Z6372,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z3152 u121 121) u126 126) u127 127),(R (R (R Z7006 u58 58) u70 70) u122 122),(R (R (R Z3152 u121 121) u126 126) u127 127),(R (R (R Z3152 u121 121) u126 126) u127 127)⟩⟩,⟨⟨Z499,(R Z5177 u127 127),Z7734,Z499⟩,⟨(R u32 Z1420 32),(R (R Z5813 u120 120) u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R Z6562 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩,⟨⟨(R Z670 u73 73),Z5370,(R Z7821 u123 123),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),Z6004,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z6723 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3758,(R (R Z7304 u58 58) u122 122),Z3758,Z3758⟩⟩,⟨⟨(R Z932 u81 81),(R Z5506 u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1852,Z6148,Z1852,Z1852⟩,⟨Z2749,Z6862,Z2749,Z2749⟩,⟨Z4751,Z7394,Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z300,Z5064,Z7611,Z300⟩,⟨Z1185,Z5726,Z1185,Z1185⟩,⟨Z2145,Z6412,Z2145,Z2145⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7031 u58 58) u70 70) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z519,Z5230,(R (R Z7756 u58 58) u122 122),Z519⟩,⟨Z1480,(R Z5835 u126 126),Z1480,Z1480⟩,⟨Z2327,Z6600,Z2327,Z2327⟩,⟨Z3521,(R (R (R Z7170 u58 58) u122 122) u123 123),Z3521,Z3521⟩⟩,⟨⟨(R Z723 u70 70),(R Z5404 u120 120),(R Z7848 u123 123),(R Z723 u70 70)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6040 u70 70),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2509 113),(R (R Z6745 u58 58) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3824,Z7331,Z3824,Z3824⟩⟩,⟨⟨Z992,Z5548,Z992,Z992⟩,⟨Z1899,Z6216,Z1899,Z1899⟩,⟨Z2797,(R Z6886 u70 70),Z2797,Z2797⟩,⟨Z4784,Z7455,Z4784,Z4784⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4851,Z7493,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1042,(R Z5577 u120 120),Z1042,Z1042⟩,⟨Z1956,Z6294,Z1956,Z1956⟩,⟨(R u57 Z3000 57),(R Z6939 u70 70),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z351 u67 67),Z5106,Z7653,(R Z351 u67 67)⟩,⟨(R u89 Z1281 89),(R Z5764 u120 120),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2203,Z6456,Z2203,Z2203⟩,⟨Z3392,Z7072,Z3392,Z3392⟩⟩,⟨⟨Z605,(R Z5288 u120 120),(R (R Z7788 u58 58) u122 122),Z605⟩,⟨(R u32 Z1534 32),(R (R Z5868 u126 126) u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z6650,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3635,Z7230,Z3635,Z3635⟩⟩,⟨⟨Z772,Z5448,Z772,Z772⟩,⟨(R u3 Z1772 3),(R Z6088 u70 70),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2645,Z6793,Z2645,Z2645⟩,⟨Z3873,Z7362,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4903 u126 126) u127 127),Z7545,Z179⟩,⟨(R Z1094 u81 81),(R Z5659 u120 120),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2015,(R (R Z6340 u58 58) u122 122),Z2015,Z2015⟩,⟨(R Z3103 u123 123),(R Z6976 u70 70),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5148,(R (R Z7670 u58 58) u122 122),(R (R Z404 u88 88) u104 104)⟩,⟨Z1360,Z5791,Z1360,Z1360⟩,⟨(R Z2240 u123 123),Z6492,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3441,(R Z7105 u123 123),Z3441,Z3441⟩⟩,⟨⟨Z647,Z5332,(R (R Z7805 u58 58) u122 122),Z647⟩,⟨(R u96 Z1601 96),Z5976,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R Z6696 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3677,Z7274,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5482,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R u113 Z2712 113),Z6843,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4632,Z7379,Z4632,Z4632⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5001 u127 127),Z7573,(R u65 Z233 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5704 u120 120) u127 127),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u48 Z2048 48),Z6380,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3156 u121 121) u126 126),(R Z7010 u70 70),(R (R Z3156 u121 121) u126 126),(R (R Z3156 u121 121) u126 126)⟩⟩,⟨⟨Z503,(R Z5186 u127 127),(R (R Z7738 u58 58) u122 122),Z503⟩,⟨(R u32 Z1432 32),Z5823,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),Z6574,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3496,(R (R Z7149 u58 58) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z680,(R Z5378 u120 120),Z7829,Z680⟩,⟨(R u96 Z1650 96),Z6012,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R (R Z6729 u70 70) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3762,Z7313,Z3762,Z3762⟩⟩,⟨⟨Z941,Z5524,Z941,Z941⟩,⟨Z1860,Z6156,Z1860,Z1860⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6866 u58 58) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z4758,Z7404,Z4758,Z4758⟩⟩⟩,⟨⟨⟨Z310,(R Z5069 u120 120),(R Z7621 u123 123),Z310⟩,⟨Z1190,(R Z5731 u127 127),Z1190,Z1190⟩,⟨(R Z2162 u58 58),Z6420,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3318,(R (R Z7050 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z544,Z5247,(R (R (R Z7766 u58 58) u122 122) u123 123),Z544⟩,⟨(R u89 Z1497 89),(R (R Z5849 u120 120) u127 127),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2332,Z6610,Z2332,Z2332⟩,⟨Z3533,Z7180,Z3533,Z3533⟩⟩,⟨⟨Z737,Z5409,(R (R (R Z7852 u58 58) u122 122) u123 123),Z737⟩,⟨Z1749,(R Z6048 u70 70),Z1749,Z1749⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6757,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3828,Z7336,Z3828,Z3828⟩⟩,⟨⟨Z1014,Z5556,Z1014,Z1014⟩,⟨Z1918,Z6242,Z1918,Z1918⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6909 u70 70),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z4796,(R Z7459 u123 123),Z4796,Z4796⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36316 ok36316)

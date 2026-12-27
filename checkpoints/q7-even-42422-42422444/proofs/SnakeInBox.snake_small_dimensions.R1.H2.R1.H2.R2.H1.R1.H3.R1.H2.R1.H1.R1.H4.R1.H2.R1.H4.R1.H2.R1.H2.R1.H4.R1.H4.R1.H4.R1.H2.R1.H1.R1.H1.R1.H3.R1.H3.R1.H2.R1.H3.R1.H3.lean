import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s25107 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 8043744288718243676218) (lf 1204357) (lf 1204357)) (node (lf 3624304691) (lf 1044916484389896200) (lf 3624304691) (lf 3624304691)) (node (lf 51132995624981) (lf 7748380193164053757978) (lf 51132995624981) (lf 51132995624981)) (lf 140754603131102)) (node (node (lf 10403094675) (lf 9372063014101892137072) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 1098993765584617480) (lf 12416639157) (lf 12416639157)) (node (lf 51133398278219) (lf 882795694300626980) (lf 51133398278219) (lf 51133398278219)) (lf 3506545)) (node (node (lf 102814874558611) (lf 1157552657516003348) (lf 102814874558611) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 9002677718788222386190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 7748515314347014651954) (lf 1810641) (lf 1810641)) (lf 9371756723147742019612)) (node (node (lf 57727112241189) (lf 1157552660871446598) (lf 57727112241189) (lf 57727112241189)) (node (lf 6040436811) (lf 693635713857699860) (lf 6040436811) (lf 6040436811)) (lf 138555110105300) (lf 9371864816135868874792))) (node (node (node (lf 4899086345) (lf 8855419050058031251528) (lf 4899086345) (lf 4899086345)) (node (lf 64324987297813) (lf 84670582833160) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 882790194326568986) (lf 119311307415701) (lf 119311307415701)) (lf 3547567)) (node (node (lf 46182978256917) (lf 108862456250376) (lf 46182978256917) (lf 46182978256917)) (node (lf 11585104751533025091610) (lf 6567707499954620760076) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 120960977617050) (lf 1107975676206366756) (lf 120960977617050) (lf 120960977617050)) (lf 3383707)) (node (node (lf 121508719730843) (lf 1157560354500165658) (lf 121508719730843) (lf 121508719730843)) (node (lf 1613893) (lf 7748371179367729233934) (lf 1613893) (lf 1613893)) (node (lf 61579698176040) (lf 9002956961756329164850) (lf 61579698176040) (lf 61579698176040)) (lf 9150566931048665137180)) (node (node (lf 1044931881915957412) (lf 1157560358258262098) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 9002758786880050085908) (lf 1695823) (lf 1695823)) (lf 136905775308983) (lf 9371864818334892130348))) (node (node (node (lf 112711552868493) (lf 9372062994310682837068) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 1098969576328445960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384967) (lf 84669777920026) (lf 14564384967) (lf 14564384967)) (lf 3408159)) (node (node (lf 7822230220957683957892) (lf 1157515273583230988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107381) (lf 747674508923813900) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 882796793812254758) (lf 14832803997) (lf 14832803997)) (lf 9372026932528314974224)) (node (node (lf 14966579343) (lf 891803996489564198) (lf 14966579343) (lf 14966579343)) (node (lf 5302198343) (lf 801718807185211406) (lf 5302198343) (lf 5302198343)) (node (lf 8322416684) (lf 8560235113882099269700) (lf 8322416684) (lf 8322416684)) (lf 7527109338470707314718)) (node (node (lf 11611185293) (lf 693631310173929480) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 882786899012911124) (lf 5436465225) (lf 5436465225)) (lf 136905641238713) (lf 9372026949020989390894))) (node (node (node (lf 95668115996815) (lf 9372081013107238862932) (lf 95668115996815) (lf 95668115996815)) (node (lf 12282388647) (lf 1098986069003108360) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 7231871364596804927524) (lf 8120901717) (lf 8120901717)) (lf 3522881)) (node (node (lf 117659959279762) (lf 891801246435426318) (lf 117659959279762) (lf 117659959279762)) (node (lf 4228243487) (lf 9076689873965052117004) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 8560235097389424853030) (lf 17114587351) (lf 17114587351)) (lf 6641539521041959993372)) (node (node (lf 95119098552453) (lf 945853789087875122) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614661) (lf 1107963581578166286) (lf 114912455614661) (lf 114912455614661)) (node (lf 140753663492272) (lf 115456908869706) (lf 140753663492272) (lf 140753663492272)) (lf 9298140884738121613342)) (node (node (lf 3288719377) (lf 882783596853706760) (lf 3288719377) (lf 3288719377)) (node (lf 8855378520966094717072) (lf 1107966880113344532) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389566557) (lf 9371900852629469298742)))) (node (node (node (node (lf 13221601413) (lf 9371909862027747311674) (lf 13221601413) (lf 13221601413)) (node (lf 100617462112403) (lf 81372047900680) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972254741) (lf 9076545766473557393434) (lf 48933972254741) (lf 48933972254741)) (lf 1056895)) (node (node (lf 1466515) (lf 17247584289) (lf 1466515) (lf 1466515)) (node (lf 12416622761) (lf 127551536955400) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 7748524313849688014884) (lf 52232909905947) (lf 52232909905947)) (lf 3424633)) (node (node (lf 120409073901723) (lf 141297177280532) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564833) (lf 7305604285601620901902) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 891810587720859698) (lf 2105561) (lf 2105561)) (lf 8043618171436002656284)) (node (node (lf 89462576903014139050622984) (lf 141300532723782) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 42336231399437) (lf 6567779561946705330196) (lf 42336231399437) (lf 42336231399437)) (lf 1135043461982617780) (lf 8855419032465845207080))) (node (node (node (lf 40134926016521) (lf 9372062992111659581512) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702591025331) (lf 891802890870751240) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 9002893898167406329882) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490065)) (node (node (lf 99516339626131) (lf 115459526115336) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325107) (lf 8559955859918876213260) (lf 12819325107) (lf 12819325107)) (node (lf 6241869853) (lf 7305712385186817523750) (lf 6241869853) (lf 6241869853)) (lf 5829873768000938803216)) (node (node (lf 8117414157133615939724) (lf 141298250629156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5637734469) (lf 7231871352502177021966) (lf 5637734469) (lf 5637734469)) (node (lf 132506789159081) (lf 97864723054642) (lf 132506789159081) (lf 132506789159081)) (lf 9372026939125384740892)) (node (node (lf 12550791341) (lf 1157560359734657128) (lf 12550791341) (lf 12550791341)) (node (lf 61028197556239) (lf 7305712375291212873748) (lf 61028197556239) (lf 61028197556239)) (lf 136356019486902) (lf 9150566939844758159404))) (node (node (node (lf 112711552966797) (lf 9150548944137946316878) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 891810587452260360) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 8560235090792355086362) (lf 135804116164807) (lf 135804116164807)) (lf 3506473)) (node (node (lf 14429659283) (lf 945844441829752844) (lf 14429659283) (lf 14429659283)) (node (lf 12685058221) (lf 9002758782482003574796) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 7748524314949199642662) (lf 6376087639) (lf 6376087639)) (lf 6862891440528599253016)) (node (node (lf 270365) (lf 945847192018108454) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 9002893891570336563214) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574767) (lf 945863682075279428) (lf 69826572574767) (lf 69826572574767)) (lf 8043618172535514284062)) (node (node (lf 846773498580074636) (lf 882782497342062600) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 891794097462362132) (lf 7583965257) (lf 7583965257)) (lf 9445854496202495295672) (lf 9371864822732938641460))) (node (node (node (lf 1187857) (lf 9371927891819419615318) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 945864778902454280) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 747687705479266340) (lf 8120901657) (lf 8120901657)) (lf 3391821)) (node (node (lf 84628054252200188107194376) (lf 1157540562485264398) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 1107962482066538508) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 945847189400862758) (lf 17114587295) (lf 17114587295)) (lf 7526983236581629083676)) (node (node (lf 94569275629700) (lf 1157559256599134258) (lf 94569275629700) (lf 94569275629700)) (node (lf 128107668906183) (lf 9002956941965119864846) (lf 128107668906183) (lf 128107668906183)) (lf 68727597867093) (lf 9372080983420424912926)) (node (node (lf 7583703081) (lf 1044913185854963720) (lf 7583703081) (lf 7583703081)) (node (lf 5772050515) (lf 6567779565245240213530) (lf 5772050515) (lf 5772050515)) (lf 1153060609204125884) (lf 9372062982216054931510)))) (node (node (node (node (lf 882795696851353733) (lf 9371927876426256826426) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 102266662445202) (lf 882790193923571720) (lf 102266662445202) (lf 102266662445202)) (node (lf 119311307530437) (lf 801725401033752602) (lf 119311307530437) (lf 119311307530437)) (lf 2105599)) (node (node (lf 14161436819) (lf 88520215609352) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 7231763265011608305676) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 945846087204814884) (lf 67626072694811) (lf 67626072694811)) (lf 3539321)) (node (node (lf 981886983818403986) (lf 1157532866709061658) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105533) (lf 9002704740385986658318) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 9076689894855773044786) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371783744745506291740)) (node (node (lf 101716168335525) (lf 17247879242) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344237589254090412032012) (lf 738671710936793108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 66528440148023) (lf 9298275998224501112872))) (node (node (node (lf 42333143965709) (lf 9298122895628379537484) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 1107975676205760520) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 7748524308352129875994) (lf 1761367) (lf 1761367)) (lf 3424537)) (node (node (lf 99516071190661) (lf 141303619682312) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124077) (lf 7305604284502109274124) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 801732000519438374) (lf 6241755165) (lf 6241755165)) (lf 8043492064049366286352)) (node (node (lf 52228882915343) (lf 1157559255659610148) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289221) (lf 8560036925811680657422) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957033337000) (lf 9002902928456405270596) (lf 131957033337000) (lf 131957033337000)) (lf 6862963501421172195358)) (node (node (lf 12483674284) (lf 141303753916526) (lf 12483674284) (lf 12483674284)) (node (lf 122609439662223) (lf 9002812830075578630164) (lf 122609439662223) (lf 122609439662223)) (lf 66528440393833) (lf 9372080991117006307372))) (node (node (node (lf 918828892453732493) (lf 9150566958536455831630) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258023) (lf 1098976173398310920) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038151) (lf 1044919783328120858) (lf 14967038151) (lf 14967038151)) (lf 3359023)) (node (node (lf 12282224787) (lf 1157560353560641548) (lf 12282224787) (lf 12282224787)) (node (lf 16980091053) (lf 7748434228663000907788) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 9076689888258703278118) (lf 8523604055) (lf 8523604055)) (lf 7527046284777389129752)) (node (node (lf 1319069) (lf 1157559255793827878) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 8560181040999756775438) (lf 1646665) (lf 1646665)) (node (lf 69276749652014) (lf 1098987168514785350) (lf 69276749652014) (lf 69276749652014)) (lf 9371783745845017919518)) (node (node (lf 11879702671) (lf 1098955282677071880) (lf 11879702671) (lf 11879702671)) (node (lf 14027448521) (lf 945837291111792660) (lf 14027448521) (lf 14027448521)) (lf 69827243499579) (lf 9371927873127721943092))) (node (node (node (lf 82209907429036952849072140) (lf 9372081014206750490710) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 115454224449544) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 7305712384087305895972) (lf 14564384921) (lf 14564384921)) (lf 3375457)) (node (node (lf 32437673631771) (lf 1157560353694859278) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 6051198666989325418510) (lf 17114325175) (lf 17114325175)) (node (lf 729121) (lf 1044926381203193894) (lf 729121) (lf 729121)) (lf 8855148809891132719132)) (node (node (lf 3691323431) (lf 1157540566109143108) (lf 3691323431) (lf 3691323431)) (node (lf 972891882211819716) (lf 78073513754638) (lf 972891882211819716) (lf 972891882211819716)) (lf 68177774944340) (lf 7379535391378320605224)) (node (node (lf 11879702673) (lf 78073512968200) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 7748371185964799000602) (lf 119861130461395) (lf 119861130461395)) (lf 69827243728991) (lf 9298077849736501100602)))) (node (node (node (node (lf 319503) (lf 9372080998813587701818) (lf 319503) (lf 319503)) (node (lf 33538661834773) (lf 1044919782924828680) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319301) (lf 9002812833374113513498) (lf 134704470319301) (lf 134704470319301)) (lf 3416479)) (node (node (lf 46732801155093) (lf 91270269943816) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 8559928838321111941132) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060556427474) (lf 90168141365284) (lf 122060556427474) (lf 122060556427474)) (lf 3473789)) (node (node (lf 85835946946058649289785356) (lf 1157540563290570778) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1450145) (lf 6567779558648170446862) (lf 1450145) (lf 1450145)) (node (lf 62129453998121) (lf 1107983372787466290) (lf 62129453998121) (lf 62129453998121)) (lf 9371864809538799108124)) (node (node (lf 128104984289445) (lf 17247977546) (lf 128104984289445) (lf 128104984289445)) (node (lf 114362968211596) (lf 747678906970325012) (lf 114362968211596) (lf 114362968211596)) (lf 65978684325942) (lf 8043618180232095678508))) (node (node (node (lf 41784394874893) (lf 9150666036628746534988) (lf 41784394874893) (lf 41784394874893)) (node (lf 134702591025317) (lf 891803990382395400) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856315822150) (lf 9076689881661633511450) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3375389)) (node (node (lf 117108525670533) (lf 1157506477490077708) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107765) (lf 738667312084975628) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 7305793449980110340134) (lf 16980353243) (lf 16980353243)) (lf 8855355968876922372112)) (node (node (lf 10551960982613844549646) (lf 801732003941990438) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 116561655931012) (lf 801718803963985934) (lf 116561655931012) (lf 116561655931012)) (node (lf 8389533741) (lf 1044942872669405252) (lf 8389533741) (lf 8389533741)) (lf 6863008537417445982238)) (node (node (lf 11068316686594672459788) (lf 135250735743094) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122059751022734) (lf 8560172037099036901396) (lf 122059751022734) (lf 122059751022734)) (lf 136905775554793) (lf 7896134300734210031662))) (node (node (node (lf 25840603766799) (lf 9372062995410194464846) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639143) (lf 107757106135048) (lf 12416639143) (lf 12416639143)) (node (lf 5973401685) (lf 1107970178648227866) (lf 5973401685) (lf 5973401685)) (lf 3375425)) (node (node (lf 100066162573458) (lf 1157516373229092878) (lf 100066162573458) (lf 100066162573458)) (node (lf 4228341791) (lf 8560172032700990390284) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 91266847686694) (lf 14967070927) (lf 14967070927)) (lf 8855419023669752184856)) (node (node (lf 2953117733) (lf 891810593559330866) (lf 2953117733) (lf 2953117733)) (node (lf 57729796874309) (lf 945833992576909326) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211049) (lf 1044950569250865226) (lf 7584211049) (lf 7584211049)) (lf 8043735266125826129950)) (node (node (lf 12819226767) (lf 693632409685573640) (lf 12819226767) (lf 12819226767)) (node (lf 16174948557) (lf 1107966880113049620) (lf 16174948557) (lf 16174948557)) (lf 2072701) (lf 9371846809433940754486))) (node (node (node (lf 7674638256168252850316) (lf 9298276025712291807322) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 135247849668616) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 7305793448880598712356) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 49480036745243) (lf 1157522970701611028) (lf 49480036745243) (lf 49480036745243)) (node (lf 516157) (lf 666610815142625294) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 1098969576731738150) (lf 1827025) (lf 1827025)) (lf 6862945485923151052828)) (node (node (lf 12215189671) (lf 1157560357318737988) (lf 12215189671) (lf 12215189671)) (node (lf 1044953874766045380) (lf 7231817312605183361044) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 139104933028053) (lf 8043681228427855724584)) (node (node (lf 11879653521) (lf 882786895388639240) (lf 11879653521) (lf 11879653521)) (node (lf 119861130453138) (lf 6567788572444494970906) (lf 119861130453138) (lf 119861130453138)) (lf 115457138711704186634747966) (lf 9298086856935755857978))))) (node (node (node (node (node (lf 1196164) (lf 8855401027962940342330) (lf 1196164) (lf 1196164)) (node (lf 3892740147) (lf 81371242594312) (lf 3892740147) (lf 3892740147)) (node (lf 64327135158341) (lf 8560036932408750424090) (lf 64327135158341) (lf 64327135158341)) (lf 1153061708849987774)) (node (node (lf 12013707411) (lf 9372081028500401651824) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 1108000964973576200) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978123) (lf 9076680879959936892964) (lf 67626206978123) (lf 67626206978123)) (lf 3539313)) (node (node (lf 120407060603027) (lf 141297177182228) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564861) (lf 666610818363850766) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 882803390882021426) (lf 2105565) (lf 2105565)) (lf 6863008536317934354460)) (node (node (lf 57727112241161) (lf 141300532625478) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9002704743684521541652) (lf 1679437) (lf 1679437)) (lf 138555110105268) (lf 7896134297435675148328))) (node (node (node (lf 4899151881) (lf 9150566955237920948296) (lf 4899151881) (lf 4899151881)) (node (lf 93091568025198314593222676) (lf 747687700647411720) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 7748515301152875118618) (lf 134705007206597) (lf 134705007206597)) (lf 3383707)) (node (node (lf 86321931657363) (lf 141300532297736) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107379) (lf 7231790286609372577804) (lf 12685107379) (lf 12685107379)) (node (lf 122060489244826) (lf 90168141660196) (lf 122060489244826) (lf 122060489244826)) (lf 3408255)) (node (node (lf 121506572181645) (lf 88521021800474) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 9076536752677232869390) (lf 46734412161093) (lf 46734412161093)) (node (lf 65977744687144) (lf 9076743938051301589042) (lf 65977744687144) (lf 65977744687144)) (lf 9298140883638609985564)) (node (node (lf 1044936279962468516) (lf 141301338030162) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197556295) (lf 9076545763175022510100) (lf 61028197556295) (lf 61028197556295)) (lf 140204310192311) (lf 9371873825534146887724))) (node (node (node (lf 95118293049477) (lf 9372081008709192351820) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 1107976775717404680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 1098962979258974234) (lf 122609976631495) (lf 122609976631495)) (lf 3522847)) (node (node (lf 7822230220957885309060) (lf 801729253753634828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107373) (lf 7748380185467472363532) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 9002893904764476096550) (lf 16980353229) (lf 16980353229)) (lf 9372080975723843518480)) (node (node (lf 8191210140627843104910) (lf 891803994342080550) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5839069255) (lf 7305793436785970806798) (lf 5839069255) (lf 5839069255)) (node (lf 7516815404) (lf 945863681269973060) (lf 7516815404) (lf 7516815404)) (lf 7600896314765679738910)) (node (node (lf 12684992653) (lf 738667307118723080) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 891794095046443028) (lf 5436448841) (lf 5436448841)) (lf 9445854497302812360920) (lf 9372080992216517935150))) (node (node (node (lf 113260302041231) (lf 8855419057754612645974) (lf 113260302041231) (lf 113260302041231)) (node (lf 135801968418983) (lf 1107993268392067080) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 7305658340891777351716) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 1253401) (lf 1157533965415399438) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 891789700221157388) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 945847188595556390) (lf 14967038111) (lf 14967038111)) (lf 6715326497336932417564)) (node (node (lf 99517145063557) (lf 1157540564901183538) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125765) (lf 78073513459726) (lf 119310502125765) (lf 119310502125765)) (node (lf 140753663295664) (lf 127551536955466) (lf 140753663295664) (lf 140753663295664)) (lf 9371927861033094037534)) (node (node (lf 3288703017) (lf 891790796242665480) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 81372048637972) (lf 1728595) (lf 1728595)) (lf 8389566525) (lf 9298122883533751631926)))) (node (node (node (node (lf 11074183301) (lf 8855419042361449857082) (lf 11074183301) (lf 11074183301)) (node (lf 102816619585683) (lf 738675003700232200) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 747682208726433818) (lf 51132995510293) (lf 51132995510293)) (lf 1056893)) (node (node (lf 1728659) (lf 10805583994) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 135248118464520) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 891802893555384356) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 837756402579759250) (lf 738678859909857306) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105535) (lf 7748326143371455447054) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 7748524321546269409330) (lf 1777825) (lf 1777825)) (lf 8855274910680699322396)) (node (node (lf 89464347826477860678582280) (lf 115459526115402) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6241755211) (lf 7305649324896429572116) (lf 6241755211) (lf 6241755211)) (lf 2023543) (lf 9150566937645734903848))) (node (node (node (lf 40134926082057) (lf 9372081006510169096264) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915996995749) (lf 90164919828488) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 9076680874462378754074) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522833)) (node (node (lf 117110136283283) (lf 115457378631688) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325083) (lf 6125012663782550487052) (lf 12819325083) (lf 12819325083)) (node (lf 6241820749) (lf 801731998103519270) (lf 6241820749) (lf 6241820749)) (lf 6862891436130552741904)) (node (node (lf 8117414157133615890572) (lf 1157552658589745188) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5637767237) (lf 7305658328797149446158) (lf 5637767237) (lf 5637767237)) (node (lf 136904835670185) (lf 891820483325509700) (lf 136904835670185) (lf 136904835670185)) (lf 9372080982320913285148)) (node (node (lf 1433773) (lf 127554154348648) (lf 1433773) (lf 1433773)) (node (lf 61028197523471) (lf 801722102498869268) (lf 61028197523471) (lf 61028197523471)) (lf 1144050661371592886) (lf 9298140892434703007788))) (node (node (node (lf 774704907479523460) (lf 9298122896727891165262) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424767508531) (lf 97861501337608) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134471) (lf 945840591525789722) (lf 14430134471) (lf 14430134471)) (lf 3522857)) (node (node (lf 12282224793) (lf 1157540562351046668) (lf 12282224793) (lf 12282224793)) (node (lf 12685058205) (lf 747674512145039372) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 8560181054193896308774) (lf 8523604059) (lf 8523604059)) (lf 8043483061248158040088)) (node (node (lf 270361) (lf 1157540564095877158) (lf 270361) (lf 270361)) (node (lf 13826064583) (lf 882783600478027790) (lf 13826064583) (lf 13826064583)) (node (lf 62129856700463) (lf 1044942873877610564) (lf 62129856700463) (lf 62129856700463)) (lf 8855274911780210950174)) (node (node (lf 1433647) (lf 891789696731021320) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 9002902902068126203924) (lf 5436416017) (lf 5436416017)) (lf 69827377979483) (lf 8855419039062914973748))) (node (node (node (lf 9346855575561) (lf 9372026971011221946454) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 108859033698312) (lf 16577454263) (lf 16577454263)) (node (lf 14564384981) (lf 9002758795676143108132) (lf 14564384981) (lf 14564384981)) (lf 3359055)) (node (node (lf 12416393365) (lf 1157552657113350158) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 76974001831948) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 1044926380397887526) (lf 778329) (lf 778329)) (lf 7822131141761518780444)) (node (node (lf 98967322140804) (lf 1157560356110778418) (lf 98967322140804) (lf 98967322140804)) (node (lf 128107132035269) (lf 9076743918260092289038) (lf 128107132035269) (lf 128107132035269)) (lf 68727597867061) (lf 7527046293573482151976)) (node (node (lf 7583703057) (lf 78072707661832) (lf 7583703057) (lf 7583703057)) (node (lf 6040485971) (lf 7231862351899992031258) (lf 6040485971) (lf 6040485971)) (lf 140754468700348) (lf 9372080996614564446262)))) (node (node (node (node (lf 122889) (lf 9150666026733141884986) (lf 122889) (lf 122889)) (node (lf 102266796662930) (lf 891797393312530440) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704738771155) (lf 7748434236359582302234) (lf 134704738771155) (lf 134704738771155)) (lf 2105597)) (node (node (lf 1220629) (lf 78073982730248) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 7305550241306580729868) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 90167336058916) (lf 67626072629275) (lf 67626072629275)) (lf 3375485)) (node (node (lf 981886983952621714) (lf 88521021407258) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515697) (lf 9076491716680959082510) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 891810590942085170) (lf 1908841) (lf 1908841)) (lf 8043681221830785957916)) (node (node (lf 128104447402149) (lf 141303619682378) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 6567788569145960087572) (lf 114912724033677) (lf 114912724033677)) (lf 69826975031351) (lf 9372062974519473537064))) (node (node (node (lf 42334217805837) (lf 8855419052257054507084) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 90168141053960) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 8560181047596826542106) (lf 48934106587207) (lf 48934106587207)) (lf 3473689)) (node (node (lf 117108257235077) (lf 141303753916424) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124061) (lf 693631313395269644) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 9002812839971183280166) (lf 8389369885) (lf 8389369885)) (lf 7527046280379342618640)) (node (node (lf 52231030431771) (lf 1157560355171254308) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561924391109) (lf 9002758783581515202574) (lf 116561924391109) (lf 116561924391109)) (node (lf 136355079848104) (lf 9076689904751377694788) (lf 136355079848104) (lf 136355079848104)) (lf 8043555122140730982430)) (node (node (lf 1417261) (lf 10805526638) (lf 1417261) (lf 1417261)) (node (lf 122059751022790) (lf 7305793440084505690132) (lf 122059751022790) (lf 122059751022790)) (lf 113643749955258445950812216) (lf 8043699246124900122670))) (node (node (node (lf 918828892453707908) (lf 9298140911126400680014) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11437260579666835947558) (lf 1107983372787269640) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16577716439) (lf 9003056027753991962650) (lf 16577716439) (lf 16577716439)) (lf 3424565)) (node (node (lf 14429708435) (lf 141296640409612) (lf 14429708435) (lf 14429708435)) (node (lf 16980091037) (lf 7305793435686459179020) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 891803993872318502) (lf 8523604047) (lf 8523604047)) (lf 9371765728147973521432)) (node (node (lf 1319065) (lf 1157560355305472038) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 9002902898769591320590) (lf 57729259987013) (lf 57729259987013)) (node (lf 61580100878382) (lf 108859839037510) (lf 61580100878382) (lf 61580100878382)) (lf 8043681222930297585694)) (node (node (lf 97318524477583) (lf 1107962482066030600) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 1044916484390338580) (lf 16174948559) (lf 16174948559)) (lf 69277555056730) (lf 9372026952319524274228))) (node (node (node (lf 82209907429036952849072136) (lf 9150666044325327929434) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 127550328750088) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 801730898591891492) (lf 14564368585) (lf 14564368585)) (lf 3408225)) (node (node (lf 50029859676187) (lf 141296774627342) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 6124985643284297842702) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 1098969576329035814) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9150296715071022415900)) (node (node (lf 29689901285415) (lf 1157552660737228868) (lf 29689901285415) (lf 29689901285415)) (node (lf 1044949476249747652) (lf 1107963581846962190) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 68177774944308) (lf 8043618178033072422952)) (node (node (lf 16174686383) (lf 693635708220506120) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739747986) (lf 8560027925209495666714) (lf 981902380739747986) (lf 981902380739747986)) (lf 69827243663455) (lf 9371864826031473524794)))) (node (node (node (node (lf 581647) (lf 9150503904843137646664) (lf 581647) (lf 581647)) (node (lf 29140480991253) (lf 84669777526792) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 9076599809669085937690) (lf 117112149942421) (lf 117112149942421)) (lf 3449251)) (node (node (lf 46732801187861) (lf 91268122460168) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450035) (lf 639588120282644492) (lf 67624193450035) (lf 67624193450035)) (node (lf 999920078253867162) (lf 945846089083928612) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506557)) (node (node (lf 85837127663781805736280084) (lf 1157552657918656538) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 7231862345302922264590) (lf 2105521) (lf 2105521)) (node (lf 66527500509225) (lf 97864722759730) (lf 66527500509225) (lf 66527500509225)) (lf 8043735265026314502172)) (node (node (lf 128105521160357) (lf 1157552661676752978) (lf 128105521160357) (lf 128105521160357)) (node (lf 120960239378572) (lf 7748380189865518874644) (lf 120960239378572) (lf 120960239378572)) (lf 69277219209270) (lf 8043699245025388494892))) (node (node (node (lf 86321394720901) (lf 9298239989218691383372) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460773) (lf 91264431472648) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 891797396802551834) (lf 119311441748167) (lf 119311441748167)) (lf 3391773)) (node (node (lf 117110136283269) (lf 725164211797442572) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 6567788564747913576460) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 882796791396335654) (lf 14832853149) (lf 14832853149)) (lf 9371864802941729341456)) (node (node (lf 10671579279) (lf 882796790993436705) (lf 10671579279) (lf 10671579279)) (node (lf 116561924366468) (lf 7748434229762512535566) (lf 116561924366468) (lf 116561924366468)) (node (lf 7583932461) (lf 1098986069003157572) (lf 7583932461) (lf 7583932461)) (lf 8043600158137004769310)) (node (node (lf 11879686309) (lf 141303753949302) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378695822) (lf 882786898207604756) (lf 999913480378695822) (lf 999913480378695822)) (lf 136905775554777) (lf 8043708253324154880046))) (node (node (node (lf 43432789811215) (lf 9372081009808703979598) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 945863679390810120) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 84670583521306) (lf 5973401673) (lf 5973401673)) (lf 3408193)) (node (node (lf 117658348617874) (lf 801729253887852558) (lf 117658348617874) (lf 117658348617874)) (node (lf 8523341883) (lf 891789696999931916) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 1098969576328740902) (lf 17114587355) (lf 17114587355)) (lf 9372026936926361485336)) (node (node (lf 3489988645) (lf 1157533967831318578) (lf 3489988645) (lf 3489988645)) (node (lf 57730333745221) (lf 1044913185855455246) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211025) (lf 115456103563338) (lf 7584211025) (lf 7584211025)) (lf 8043744273325080887326)) (node (node (lf 105015105872015) (lf 738668406630367240) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 81372048343060) (lf 14027432081) (lf 14027432081)) (lf 8389615733) (lf 9371864823832450269238))) (node (node (node (lf 936845490254913678) (lf 9372063002007264231514) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825541145) (lf 8187887624) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 882795691884707876) (lf 14564270233) (lf 14564270233)) (lf 3539297)) (node (node (lf 49481915793435) (lf 1157532866306408468) (lf 49481915793435) (lf 49481915793435)) (node (lf 516153) (lf 7748299121773691174926) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 1107976775986495526) (lf 2105567) (lf 2105567)) (lf 8043537106642709839900)) (node (node (lf 12215238823) (lf 141300398506052) (lf 12215238823) (lf 12215238823)) (node (lf 49483258363979) (lf 7305604288900155785236) (lf 49483258363979) (lf 49483258363979)) (lf 139104933028021) (lf 9371846801737359360040)) (node (node (lf 16174686377) (lf 891794094777597960) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 7231871359099246788634) (lf 1744981) (lf 1744981)) (lf 115457138711704186634616894) (lf 9371873833230728282170))))) (node (node (node (node (node (lf 10000375941) (lf 9150548933142830039098) (lf 10000375941) (lf 10000375941)) (node (lf 3892756531) (lf 1098959680723648520) (lf 3892756531) (lf 3892756531)) (node (lf 46734814781461) (lf 747682207921127450) (lf 46734814781461) (lf 46734814781461)) (lf 140754602934462)) (node (node (lf 14161191059) (lf 9372081032898448162936) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 115456908869640) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 882795695105933348) (lf 51133398212635) (lf 51133398212635)) (lf 3375481)) (node (node (lf 120409073885339) (lf 1157559254585868308) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 6051225688587089690638) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 9076680887656518287410) (lf 1810593) (lf 1810593)) (lf 9371765730346996776988)) (node (node (lf 57727112224777) (lf 1157559257941311558) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448843) (lf 693635714663006228) (lf 5436448843) (lf 5436448843)) (lf 136355885252788) (lf 8043708250025619996712))) (node (node (node (lf 22541666230281) (lf 9298239987019668127816) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716973740197) (lf 801730896981164040) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 8560172040397571784730) (lf 121510330671253) (lf 121510330671253)) (lf 3408145)) (node (node (lf 99516071190675) (lf 17247584264) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648923) (lf 7305577262904345001996) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 1098968477220110372) (lf 6241869901) (lf 6241869901)) (lf 3506559)) (node (node (lf 6936696433977169445004) (lf 141297579933722) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46184589230149) (lf 738668412401909774) (lf 46184589230149) (lf 46184589230149)) (node (lf 136905372803273) (lf 945853786470629426) (lf 136905372803273) (lf 136905372803273)) (lf 9371927859933582409756)) (node (node (lf 1044936280432255142) (lf 141302814326888) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 43435743043599) (lf 747678910191550484) (lf 43435743043599) (lf 43435743043599)) (lf 139654621749462) (lf 8043744281021662281772))) (node (node (node (lf 112710479093893) (lf 8043744299713359953998) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 91267652698120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068499) (lf 1107970178647932954) (lf 135804653068499) (lf 135804653068499)) (lf 3424553)) (node (node (lf 10671562899) (lf 882794047046451212) (lf 10671562899) (lf 10671562899)) (node (lf 12685107357) (lf 8560036924712169029644) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 882796794617561126) (lf 14832738461) (lf 14832738461)) (lf 5829873772398985314328)) (node (node (lf 1318945) (lf 1157533967026012198) (lf 1318945) (lf 1318945)) (node (lf 5839118407) (lf 882783597256802318) (lf 5839118407) (lf 5839118407)) (node (lf 8322121772) (lf 9002956971651933814852) (lf 8322121772) (lf 8322121772)) (lf 7822257243650597011486)) (node (node (lf 97318390243469) (lf 747674506507681800) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 7748524305053594992660) (lf 7583965261) (lf 7583965261)) (lf 9445854497302812229816) (lf 9371765743541136310324))) (node (node (node (lf 113261375783055) (lf 9150566962934502342742) (lf 113261375783055) (lf 113261375783055)) (node (lf 16577388723) (lf 107760327360520) (lf 16577388723) (lf 16577388723)) (node (lf 8120901705) (lf 747687703063347236) (lf 8120901705) (lf 8120901705)) (lf 3457353)) (node (node (lf 10330573028833030774804) (lf 141296774234126) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 945832893065281548) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 9002956955159259398182) (lf 17114587343) (lf 17114587343)) (lf 6862900449926877265948)) (node (node (lf 99517413499013) (lf 1157552659529269298) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 8560235084195285319694) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153054011328954544) (lf 115456909099090) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 9298239963929923944478)) (node (node (lf 3288702993) (lf 78070291742728) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 1098959681127088148) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658288700) (lf 8855419040162426601526)))) (node (node (node (node (lf 13221666949) (lf 9150566947541339553850) (lf 13221666949) (lf 13221666949)) (node (lf 837769598330101906) (lf 747682203089190920) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 64327135043605) (lf 7231925402294775332890) (lf 64327135043605) (lf 64327135043605)) (lf 1056889)) (node (node (lf 12013756563) (lf 141296639508488) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 6051171644292049518604) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 9076689887159191650340) (lf 67626072694859) (lf 67626072694859)) (lf 3473785)) (node (node (lf 981871590655615122) (lf 801729254693158938) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548465) (lf 8559982882616152113166) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 8560181060790966075442) (lf 2105553) (lf 2105553)) (lf 9150422815860589019164)) (node (node (lf 89464347826477860678565896) (lf 141301337702474) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5167996941) (lf 738671707715567636) (lf 5167996941) (lf 5167996941)) (lf 69827109511255) (lf 9298239969427482083368))) (node (node (node (lf 1155085) (lf 9298086866831360507980) (lf 1155085) (lf 1155085)) (node (lf 103915996995733) (lf 945846087204503560) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 882790197547794458) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375385)) (node (node (lf 86321931657349) (lf 141301337702408) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824091) (lf 6567734521552385032204) (lf 12550824091) (lf 12550824091)) (node (lf 8389369941) (lf 7748434242956652068902) (lf 8389369941) (lf 8389369941)) (lf 8043483056850111528976)) (node (node (lf 1302559) (lf 90168611422244) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 747675608435441678) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549880520) (lf 7748524331441874059332) (lf 136355549880520) (lf 136355549880520)) (lf 6862945487022662680606)) (node (node (lf 1532077) (lf 141302814425192) (lf 1532077) (lf 1532077)) (node (lf 100949364644900102929432590) (lf 7748434233061047418900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654554370230) (lf 9150666019036560490540))) (node (node (node (lf 918820095555379332) (lf 9371909873022863589454) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 34638307680295) (lf 945853783786012680) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577650899) (lf 9002956948562189631514) (lf 16577650899) (lf 16577650899)) (lf 3391789)) (node (node (lf 14429708441) (lf 141296640311308) (lf 14429708441) (lf 14429708441)) (node (lf 16980091061) (lf 7231925394598193938444) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 891803993067012134) (lf 6376087583) (lf 6376087583)) (lf 6862900447727854010392)) (node (node (lf 270353) (lf 1157552658723962918) (lf 270353) (lf 270353)) (node (lf 14362935495) (lf 891790796511559694) (lf 14362935495) (lf 14362935495)) (node (lf 69826438094895) (lf 107760327704644) (lf 69826438094895) (lf 69826438094895)) (lf 9150422816960100646942)) (node (node (lf 11142112670088899641358) (lf 76970780098568) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965201) (lf 9076689878363098628116) (lf 7583965201) (lf 7583965201)) (lf 69827377979451) (lf 9150566944242804670516))) (node (node (node (lf 26939175854093) (lf 9298276023513268551766) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 1098987168514752520) (lf 16577388711) (lf 16577388711)) (node (lf 14564384969) (lf 747687706284572708) (lf 14564384969) (lf 14564384969)) (lf 3391829)) (node (node (lf 972878685320454292) (lf 141296774529038) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292335) (lf 945832895749701644) (lf 12819292335) (lf 12819292335)) (node (lf 761945) (lf 9003056034351061729318) (lf 761945) (lf 761945)) (lf 7895918118056491204636)) (node (node (lf 98967590576260) (lf 1157533969039278148) (lf 98967590576260) (lf 98967590576260)) (node (lf 128107668906181) (lf 945833995261329422) (lf 128107668906181) (lf 128107668906181)) (lf 66528305913909) (lf 8855211866882985787432)) (node (node (lf 11879702701) (lf 1098956382188716040) (lf 11879702701) (lf 11879702701)) (node (lf 6040502355) (lf 7305649328194964455450) (lf 6040502355) (lf 6040502355)) (lf 2089087) (lf 8043681238323460374586)))) (node (node (node (node (lf 319497) (lf 9298239979323086733370) (lf 319497) (lf 319497)) (node (lf 1482805) (lf 84667361607688) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 8560090975604278968346) (lf 121510330785989) (lf 121510330785989)) (lf 2105593)) (node (node (lf 29139004497941) (lf 141296773742600) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 639588117866725388) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 1098968476817113124) (lf 121510733439131) (lf 121510733439131)) (lf 3391869)) (node (node (lf 1286173) (lf 141297579540506) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 693632416128122894) (lf 1515681) (lf 1515681)) (node (lf 66528037642313) (lf 945853783786209330) (lf 66528037642313) (lf 66528037642313)) (lf 8043699236229295472668)) (node (node (lf 128104984289447) (lf 141303753916490) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 7231871355800711905300) (lf 121509793800333) (lf 121509793800333)) (lf 69277286588502) (lf 9372080988917983051816))) (node (node (node (lf 41783321034765) (lf 9298140910026889052236) (lf 41783321034765) (lf 41783321034765)) (node (lf 134702322573461) (lf 801731996492808200) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232641470535) (lf 891797395997245466) (lf 52232641470535) (lf 52232641470535)) (lf 3490073)) (node (node (lf 117110136316053) (lf 10805526536) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107771) (lf 6125057699778824273932) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 9076599816266155704358) (lf 14832853205) (lf 14832853205)) (lf 9371765723749927010320)) (node (node (lf 10551960982613844549658) (lf 90170759004196) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 954875284611965060) (lf 747675611656667150) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1117024664621220008) (lf 891820486546735172) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 6862999530218191224862)) (node (node (lf 3288702989) (lf 17247977582) (lf 3288702989) (lf 3288702989)) (node (lf 999913480378695822) (lf 882786895791685652) (lf 999913480378695822) (lf 999913480378695822)) (lf 113643749955258445145505848) (lf 9298077843139431333934))) (node (node (node (lf 7527046286980976582788) (lf 9371927887421373104206) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11437512784544570728486) (lf 97864722563080) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16577650887) (lf 9076843004048964386842) (lf 16577650887) (lf 16577650887)) (lf 3359031)) (node (node (lf 14429905043) (lf 1157506477624295438) (lf 14429905043) (lf 14429905043)) (node (lf 4228341815) (lf 882782497745174540) (lf 4228341815) (lf 4228341815)) (node (lf 8523603999) (lf 945847186716442662) (lf 8523603999) (lf 8523603999)) (lf 8043618169236979400728)) (node (node (lf 1319057) (lf 141298385240102) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 9076689875064563744782) (lf 40136939708425) (lf 40136939708425)) (node (lf 69276682272814) (lf 8560235114981610897478) (lf 69276682272814) (lf 69276682272814)) (lf 8043699237328807100446)) (node (node (lf 12819226791) (lf 76974001324040) (lf 12819226791) (lf 12819226791)) (node (lf 14027448465) (lf 81371243036692) (lf 14027448465) (lf 14027448465)) (lf 68177976049722) (lf 9372080995515052818484))) (node (node (node (lf 82209907429036952849055752) (lf 9298239996915272777818) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 7382581256) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 7748434241857140441124) (lf 16711885013) (lf 16711885013)) (lf 3440993)) (node (node (lf 50031738724379) (lf 725164212334313492) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 7231790287708884205582) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 91267653287974) (lf 1827037) (lf 1827037)) (lf 9297870667660967264284)) (node (node (lf 100617059377319) (lf 141300398407748) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874296258756) (lf 6125012668180596998164) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 65978550091828) (lf 8855274917277769089064)) (node (node (lf 11879686313) (lf 738671705165299720) (lf 11879686313) (lf 11879686313)) (node (lf 117661972979858) (lf 738675008666370074) (lf 117661972979858) (lf 117661972979858)) (lf 69827243663423) (lf 7896134307331279798330)))) (node (node (node (node (lf 581671) (lf 9371864833728054919240) (lf 581671) (lf 581671)) (node (lf 64324987412517) (lf 1098962979258581000) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 801725404254978074) (lf 134704470319253) (lf 134704470319253)) (lf 3482023)) (node (node (lf 28589181566997) (lf 97867339808776) (lf 28589181566997) (lf 28589181566997)) (node (lf 67623924949019) (lf 9002650696090946486284) (lf 67623924949019) (lf 67623924949019)) (node (lf 999920078253867162) (lf 9076743930354720194596) (lf 999920078253867162) (lf 999920078253867162)) (lf 3539325)) (node (node (lf 85837127663781805736280076) (lf 141297579835418) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 7305649321597894688782) (lf 2105505) (lf 2105505)) (node (lf 65978214719560) (lf 8560235103986494619698) (lf 65978214719560) (lf 65978214719560)) (lf 8855401011470265925660)) (node (node (lf 828759099802173604) (lf 141301337931858) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120960037978252) (lf 8560036929110215540756) (lf 120960037978252) (lf 120960037978252)) (lf 140204444672215) (lf 8855355984270085161004))) (node (node (node (lf 95117487743109) (lf 9372026965513663807564) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322458773) (lf 945847186716147720) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384979) (lf 945840589646675994) (lf 14564384979) (lf 14564384979)) (lf 3440925)) (node (node (lf 7822230220957885309074) (lf 1157509776025010188) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107757) (lf 7231871351402665394188) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 7748515307749944885286) (lf 14832804045) (lf 14832804045)) (lf 8043708236831480463376)) (node (node (lf 14966579355) (lf 882796795087323174) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 8560090969007209201678) (lf 1630279) (lf 1630279)) (node (lf 8389238829) (lf 1107993268392116292) (lf 8389238829) (lf 8389238829)) (lf 9371765731446508404766)) (node (node (lf 11879686285) (lf 639588113840177160) (lf 11879686285) (lf 11879686285)) (node (lf 122059683840142) (lf 9002893894868871446548) (lf 122059683840142) (lf 122059683840142)) (lf 136905775554745) (lf 8855419035764380090414))) (node (node (node (lf 113811198713999) (lf 9298239993616737894484) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015642841255) (lf 1044942872669356040) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901719) (lf 1107970178916728858) (lf 8120901719) (lf 8120901719)) (lf 3440961)) (node (node (lf 117659959230610) (lf 1157522970298957838) (lf 117659959230610) (lf 117659959230610)) (node (lf 4228309023) (lf 7748524300655548481548) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 1107976775717699622) (lf 14967070879) (lf 14967070879)) (lf 9372080980121890029592)) (node (node (lf 3490021413) (lf 97867340005426) (lf 3490021413) (lf 3490021413)) (node (lf 57729259970569) (lf 78072708153358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161873) (lf 1098993765584617546) (lf 7584161873) (lf 7584161873)) (lf 8855419026968287068190)) (node (node (lf 855780697969049742) (lf 747675606019325960) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948553) (lf 945837292990906388) (lf 16174948553) (lf 16174948553)) (lf 8389615709) (lf 7896134305132256542774))) (node (node (node (lf 936845490254913676) (lf 9372081016405773746266) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8120639529) (lf 1044950569250865160) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 7748515306650433257508) (lf 16711884953) (lf 16711884953)) (lf 3457393)) (node (node (lf 49481915809819) (lf 1157533965818052628) (lf 49481915809819) (lf 49481915809819)) (node (lf 516145) (lf 8559955861018387841038) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 7305793456577180106802) (lf 1826977) (lf 1826977)) (lf 8043555121041219354652)) (node (node (lf 1384489) (lf 141300532330566) (lf 1384489) (lf 1384489)) (node (lf 5235114059) (lf 693635711441780756) (lf 5235114059) (lf 5235114059)) (lf 136905641074869) (lf 8855355982071061905448)) (node (node (lf 1466419) (lf 81368826675208) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 7305658335394219212826) (lf 48933972369429) (lf 48933972369429)) (lf 115457138711704186097745982) (lf 8043735281518988918842))))) (node (node (node (node (node (lf 11074117765) (lf 9298122885732774887482) (lf 11074117765) (lf 11074117765)) (node (lf 102816619602099) (lf 1107966880112607240) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 9002758790178584969242) (lf 64327135158293) (lf 64327135158293)) (lf 2105473)) (node (node (lf 1269907) (lf 141300398063649) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 127550731649032) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 891802891139465252) (lf 52232909905995) (lf 52232909905995)) (lf 3408249)) (node (node (lf 102815008776339) (lf 1157560354097512468) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 6567734522651896659982) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 882803391687327794) (lf 1777873) (lf 1777873)) (lf 7379535384781250838556)) (node (node (lf 57727649128457) (lf 1157560357452955718) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996997) (lf 6125057704176870785044) (lf 5167996997) (lf 5167996997)) (lf 138554908508340) (lf 9371909852132142661672))) (node (node (node (lf 40133852274697) (lf 9372026963314640552008) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716973740181) (lf 882795691481792520) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 882790196742488090) (lf 134704470204565) (lf 134704470204565)) (lf 3440913)) (node (node (lf 117108257235091) (lf 115454224113672) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107355) (lf 666609715630997516) (lf 12685107355) (lf 12685107355)) (node (lf 8389369947) (lf 7231925408891845099558) (lf 8389369947) (lf 8389369947)) (lf 3539327)) (node (node (lf 8117414157133615939732) (lf 1157532867380150308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5100863557) (lf 6567788565847425204238) (lf 5100863557) (lf 5100863557)) (node (lf 136905372803241) (lf 1107983372787761202) (lf 136905372803241) (lf 136905372803241)) (lf 9298239962830412316700)) (node (node (lf 1044936280432255140) (lf 1157559260223012968) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 61029271330891) (lf 7231925398996240449556) (lf 61029271330891) (lf 61029271330891)) (lf 139654621749430) (lf 8855419034664868462636))) (node (node (node (lf 112711552835717) (lf 8855401038958056620110) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 882803388063301640) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 84670583226394) (lf 14967038163) (lf 14967038163)) (lf 3457321)) (node (node (lf 12282175635) (lf 1157532865769537548) (lf 12282175635) (lf 12282175635)) (node (lf 16980091067) (lf 747674511339733004) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 891803990651093030) (lf 16980353181) (lf 16980353181)) (lf 6198808653873847435288)) (node (node (lf 270367) (lf 141298384846886) (lf 270367) (lf 270367)) (node (lf 47284235075655) (lf 7748515294555805351950) (lf 47284235075655) (lf 47284235075655)) (node (lf 69826572574799) (lf 9076743947946906239044) (lf 69826572574799) (lf 69826572574799)) (lf 7896044219945569435678)) (node (node (lf 103915460010125) (lf 801717702841434120) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 8560181044298291658772) (lf 5436448785) (lf 5436448785)) (lf 9445854497302006923448) (lf 8043618184630142189620))) (node (node (node (lf 113261375897743) (lf 9298140915524447191126) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819292327) (lf 108856617779208) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 7748380198661611896868) (lf 5973286937) (lf 5973286937)) (lf 3539273)) (node (node (lf 10330573028833030774792) (lf 945844441963970574) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 1044912086343827468) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 9076743931454231822374) (lf 14966972575) (lf 14966972575)) (lf 7379409283991684235292)) (node (node (lf 98967590600869) (lf 141299190448178) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107132035271) (lf 945833994456023054) (lf 128107132035271) (lf 128107132035271)) (lf 2007157) (lf 9372026940224896368670)) (node (node (lf 3288670225) (lf 945833992576417800) (lf 3288670225) (lf 3288670225)) (node (lf 49483795300435) (lf 6125057707475405668378) (lf 49483795300435) (lf 49483795300435)) (lf 140754468896956) (lf 9372026953419035902006)))) (node (node (node (node (lf 13221798021) (lf 9298140900131284402234) (lf 13221798021) (lf 13221798021)) (node (lf 100067639189650) (lf 801725399422943240) (lf 100067639189650) (lf 100067639189650)) (node (lf 102762974726248130400518164) (lf 7305712378589747757082) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1056881)) (node (node (lf 14161240211) (lf 78067540279304) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 6124958620587021942796) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 891802894360690724) (lf 50033349713947) (lf 50033349713947)) (lf 3506553)) (node (node (lf 981886983952629915) (lf 882794047985975322) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 693632415322816526) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 891810590136778802) (lf 1712289) (lf 1712289)) (lf 9297996768450533867548)) (node (node (lf 97318121824421) (lf 141302814277706) (lf 97318121824421) (lf 97318121824421)) (node (lf 5167947789) (lf 738671710131486740) (lf 5167947789) (lf 5167947789)) (lf 69827109511223) (lf 9372026945722454507560))) (node (node (node (lf 24740957921293) (lf 8855401037858544992332) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460787) (lf 90167335747592) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834291348) (lf 891797393581326362) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408153)) (node (node (lf 99516339658901) (lf 141302814277640) (lf 99516339658901) (lf 99516339658901)) (node (lf 855787295844221082) (lf 7231817308207136849932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820701) (lf 8560090982201348735014) (lf 6241820701) (lf 6241820701)) (lf 6862900443329807499280)) (node (node (lf 34636696870927) (lf 141298250924068) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111478853765) (lf 7748380186566983991310) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355549880488) (lf 891820485741428804) (lf 136355549880488) (lf 136355549880488)) (lf 8043537107742221467678)) (node (node (lf 1532079) (lf 141303619682414) (lf 1532079) (lf 1532079)) (node (lf 114912858267791) (lf 801722104914788372) (lf 114912858267791) (lf 114912858267791)) (lf 2039929) (lf 9372026947921477763116))) (node (node (node (lf 918828891648401540) (lf 8855419053356566134862) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65425170161715) (lf 97863917256712) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804653068487) (lf 9076743924857162055706) (lf 135804653068487) (lf 135804653068487)) (lf 3457325)) (node (node (lf 14429905049) (lf 1157559254048997388) (lf 14429905049) (lf 14429905049)) (node (lf 12684992669) (lf 7305712370893166362636) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 9002902911963730853926) (lf 6376054863) (lf 6376054863)) (lf 8043492068447412797464)) (node (node (lf 1319071) (lf 141298385141798) (lf 1319071) (lf 1319071)) (node (lf 14362984647) (lf 7748524301755060109326) (lf 14362984647) (lf 14362984647)) (node (lf 69276749652046) (lf 945864778902487110) (lf 69276749652046) (lf 69276749652046)) (lf 9297996769550045495326)) (node (node (lf 11879702695) (lf 945832893064773640) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 891794098267668500) (lf 14027448525) (lf 14027448525)) (lf 68727731871803) (lf 9298140896832749518900))) (node (node (node (lf 26939175854089) (lf 9372062999808240975958) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 108859839004680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 7231925407792333471780) (lf 16711885015) (lf 16711885015)) (lf 3359063)) (node (node (lf 1269787) (lf 1157559254183215118) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 5682263785514463297550) (lf 12819292319) (lf 12819292319)) (node (lf 1056857) (lf 9076843010646034153510) (lf 1056857) (lf 1056857)) (lf 8043492070646436053020)) (node (node (lf 1368103) (lf 141300398112836) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1044913187063660558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727329169461) (lf 9371765736944066543656)) (node (node (lf 11879702697) (lf 1107963581577674760) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 738675006250450970) (lf 120410953392339) (lf 120410953392339)) (lf 69827243729007) (lf 8043699252721969889338)))) (node (node (node (node (lf 581641) (lf 9372026955618059157562) (lf 581641) (lf 581641)) (node (lf 31339638579221) (lf 945840589646282760) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206611) (lf 801725403449671706) (lf 134705007206611) (lf 134705007206611)) (lf 2105585)) (node (node (lf 46731190542357) (lf 141297176444936) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 7748272099076415275020) (lf 67624059232307) (lf 67624059232307)) (node (lf 122610245066907) (lf 1107975676206071844) (lf 122610245066907) (lf 122610245066907)) (lf 3416479)) (node (node (lf 15944730714125) (lf 945844442769276954) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105529) (lf 6125057700878335901710) (lf 2105529) (lf 2105529)) (node (lf 66528037642281) (lf 97863917453362) (lf 66528037642281) (lf 66528037642281)) (lf 8855355975473992138780)) (node (node (lf 128105521160359) (lf 10805526602) (lf 128105521160359) (lf 128105521160359)) (node (lf 120960239378628) (lf 7305658332095684329492) (lf 120960239378628) (lf 120960239378628)) (lf 69277286588470) (lf 9371765739143089799212))) (node (node (node (lf 41784394776589) (lf 9371927886321861476428) (lf 41784394776589) (lf 41784394776589)) (node (lf 101716973625493) (lf 882796790993436680) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 9002902905366661087258) (lf 65426781003847) (lf 65426781003847)) (lf 3522841)) (node (node (lf 99516339626117) (lf 17247977480) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 7305649320498383061004) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 801732001324744742) (lf 14832853197) (lf 14832853197)) (lf 8043618164838932889616)) (node (node (lf 86441664369572614550798350) (lf 141298251022372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112163609419908) (lf 7305712371992677990414) (lf 112163609419908) (lf 112163609419908)) (node (lf 8389533773) (lf 945863679390859332) (lf 8389533773) (lf 8389533773)) (lf 8043591150937750011934)) (node (node (lf 3020201997) (lf 1157560360539963508) (lf 3020201997) (lf 3020201997)) (node (lf 114363102445710) (lf 7748515297854340235284) (lf 114363102445710) (lf 114363102445710)) (lf 113643749955257345633878072) (lf 9371864819434403758126))) (node (node (node (lf 1171471) (lf 9298239990318203011150) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 891820483057057800) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 1044919784133427226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359035)) (node (node (lf 14429905055) (lf 747686058359308302) (lf 14429905055) (lf 14429905055)) (node (lf 4228341807) (lf 7748515293456293724172) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 1044926379994988582) (lf 14967070935) (lf 14967070935)) (lf 9371864807339775852568)) (node (node (lf 1351717) (lf 1157532868319674418) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 891790799732785166) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 945864781586907206) (lf 1974385) (lf 1974385)) (lf 9298077834343338311710)) (node (node (lf 11745419407) (lf 666610811518697480) (lf 11745419407) (lf 11745419407)) (node (lf 14027432137) (lf 1098959680724090900) (lf 14027432137) (lf 14027432137)) (lf 69277487677498) (lf 8043618185729653817398))) (node (node (node (lf 792721505079378060) (lf 9372026973210245202010) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3825639449) (lf 134148203823112) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 8560090981101837107236) (lf 14564368537) (lf 14564368537)) (lf 3490145)) (node (node (lf 50031738740763) (lf 801729254290505748) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 7305577264003856629774) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 9076897053841562697766) (lf 1827033) (lf 1827033)) (lf 9371657643955939688476)) (node (node (lf 11678318759) (lf 1157559257807093828) (lf 11678318759) (lf 11678318759)) (node (lf 1044953874766045382) (lf 6567734525950431543316) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 68177573347380) (lf 9150422822457658785832)) (node (node (lf 16174686381) (lf 747678904554258440) (lf 16174686381) (lf 16174686381)) (node (lf 119860996235410) (lf 738675009471676442) (lf 119860996235410) (lf 119860996235410)) (lf 69826975227999) (lf 8043708259921224646714)))) (node (node (node (node (lf 1677860873) (lf 9371873840927309676616) (lf 1677860873) (lf 1677860873)) (node (lf 64324987412501) (lf 1107970178647539720) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 7305793443383040573466) (lf 134704738771141) (lf 134704738771141)) (lf 3514795)) (node (node (lf 46182978224149) (lf 141300398063624) (lf 46182978224149) (lf 46182978224149)) (node (lf 11585104751533025091634) (lf 6124985642184786214924) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122060556427418) (lf 945846089889234980) (lf 122060556427418) (lf 122060556427418)) (lf 3359103)) (node (node (lf 85837127663781805736230924) (lf 1098966830100152346) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 738668409180684302) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 65978214719528) (lf 945853785665323058) (lf 65978214719528) (lf 65978214719528)) (lf 8855419025868775440412)) (node (node (lf 8560118009301034123428) (lf 1157559258746617938) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989720716) (lf 747678909386244116) (lf 990906280989720716) (lf 990906280989720716)) (lf 140204444672183) (lf 9150503889449974857772))) (node (node (node (lf 95118293082253) (lf 9298276018015710412876) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936804533563976614036) (lf 91266847391752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1044919782925221914) (lf 135804250415303) (lf 135804250415303)) (lf 3359007)) (node (node (lf 7822230218758660702340) (lf 738678858970333196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107741) (lf 7305658327697637818380) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 8560172046994641551398) (lf 16980353237) (lf 16980353237)) (lf 9371927853336512643088)) (node (node (lf 105014032031887) (lf 891803990382395425) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 801718806379905038) (lf 47834058006599) (lf 47834058006599)) (node (lf 8322416716) (lf 107760327409732) (lf 8322416716) (lf 8322416716)) (lf 7379535385880762466334)) (node (node (lf 12684992677) (lf 666609712007053320) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 9076680871163843870740) (lf 5436465229) (lf 5436465229)) (lf 136905775456473) (lf 9371927869829187059758))) (node (node (node (lf 113811198828687) (lf 9372026969911710318676) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322675) (lf 107759522054152) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401625) (lf 6567788577942053109796) (lf 5973401625) (lf 5973401625)) (lf 3506497)) (node (node (lf 117659959279768) (lf 1157532865903755278) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341879) (lf 9002902897670079692812) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 91267652993062) (lf 14967038159) (lf 14967038159)) (lf 6346391615862070296604)) (node (node (lf 99517413531813) (lf 141299190153266) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 1098956382189207566) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 111225898279995991730552880) (lf 1108000964973576266) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9150566932148176764958)) (node (node (lf 3288719405) (lf 801718802353078280) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 945837293796212756) (lf 14027399313) (lf 14027399313)) (lf 8389615677) (lf 9150512902146787754038))) (node (node (node (lf 1220755) (lf 9298276037806919712880) (lf 1220755) (lf 1220755)) (node (lf 8120639513) (lf 115456103563272) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 8560172045895129923620) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 102815008792731) (lf 1157540562887917588) (lf 102815008792731) (lf 102815008792731)) (node (lf 401441) (lf 666610817558544398) (lf 401441) (lf 401441)) (node (lf 1810649) (lf 882803388466102322) (lf 1810649) (lf 1810649)) (lf 8043591149838238384156)) (node (node (lf 22542605918217) (lf 1157540566243360838) (lf 22542605918217) (lf 22542605918217)) (node (lf 6040420427) (lf 7748326146669990330388) (lf 6040420427) (lf 6040420427)) (lf 139104664330421) (lf 9298077839840896450600)) (node (node (lf 32439284441139) (lf 945837291111350280) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 747682205505208346) (lf 51132995625029) (lf 51132995625029)) (lf 115457138711701987074490430) (lf 8855392020763685584954))))))
set_option maxRecDepth 524288 in
private def p25107 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192e31d86970c5d187630e867c87931fcc2e7883683d3228c44f8353115d029e04c80970e0102960038002808f003c0d3404186360c5c0d2403f8c2e184c30887eb0fce368430886170fce184c3f58e030c2218543f480470da609fc0a580a70fb2119430b87e7014a00fc02086b503d638046ff403f814a184430a87e90c261fac01f856b0f8a011c369827f0c2e1f9c05387d90a2a11941e4850d0a060c6c188839f03920c840ab815f06be1dbc33381e9031a1884325403f8c2218543f480470da609fc30b87e7014e1f6428a84650792184c3f586070a1a140c2db85370d1a1f6c30e8665014a0d7c01f8321073d029630880470da6029c3ec80271bee1ad2023ce07008d01260458002807f00b430886170fce18543f480a70fb2145423283c90c0e09fc2db86890c3601240a586270e0a00fc35a81eb00e9012601686110c2e1f9c30a87e9014e1f6428a84650c261fac39e85370d6a01043ed40478c22185c3f380a70c261fac02383390eea3682023c6110fc2140c28686110c261fac30b87e7014e1f6429b87db073e00b430a87e90a2a0c5c18885390f2e010402380490d6a1c14704827d04fe09e43b786d30f8a057c00180a5011208fa707c6170c2a14b2053c6110c2e1f9c30987eb014e380a706c6150c261602312c44b01b9029e30b86150a1a14240538625065a14bc1bc4e0b810a37ee00280028c4b184430b87e70c2a1fa4053876f0a2e09f431286130fd6181c28685090a060c7418b87e10ad2118425685b70d0e186433685390f2e37dc35a80250da603b4049807f081e0c841cf8047000502ae0438002814f184430a87e90c2e1f9c30987eb0a1a142428185391c161e5c6fb86b51bf60e7c1bc802d008e012428987051c121f84053873d0ace15ac21780ab0f89029e30886150fd2142418e831708d21b4c05380ec8e7b184c30887eb057e12cc30b87e7079a07ac0a686150fd2181c18e873c9c13184c30887eb057e12cc30b87e7079a07ac0a686150fd2181c18e856908c21cf62db86870d12186430d863b0c4e19d408e807109e603bc09880571bae1cf26fdc6110c2e1f9c30987eb0a721e5c70586150fd2181c2848503063a0c5c1888321065a1f842b48461095a382428985b70d0e1864336840f012603b436980971bf5382630986110fd60cb43f086150fd215a430b87e70a721e5c18d8317034e057c2c489a71c0b15644d746258c2218543f486170fce184c3f5850d0a120c6c18b86250a26145c3b78379034e14e429b87970fb6057c19687c50b1215ac4584e018c4e186c31880e68c4b184430a87e90c2e1f9c30987eb0a1a140c29c85370f2e1f6c7058e091c0a0e7c016804100921ad4382814d03d612cc15f8dff0c4a186431d811d023e38042348e070da5382e30886150fd2142418e831704fe09e436987c501da02c60588d8e9c13184430a87e90fc2118430987eb0ad2185c3f385370fb614e43cb860706360c442db86890c36189c4578df711621ad40f585891bfe07240af852e9bff00b402086b5029a37fa703c509063a0c5c07680b3014f029c0014e058c22185c3f386130fd60cb4701c5370fb5380607786110c2a1fa430b87e70c261fac303850d0a12140c18e8311012610bc09385670e0a16dc08b86890a7214dc30d87970fb6189c1cf80410d6a07ac6ffc3cd00e937f6249898c9bf71c14024812a9bf31a5c34a4df78a1a0c7418d804100f937d630a86170a5d18de31086369be7143428483789be3241c2d889009bdf049c6f6c08d000537ae281831d062204ac04081289bd30c4418582ae9bcf26241d189b49bcb04ec0864de387120dfa6f0c50d0a1200241bc4ddf88960d3a6eec08f0005376e110815c9bb3184427285109b9b07d40af8dcc9baf0c2c27d814282030404001467789e619dc2074dd589e617ec34f86709ba70fd424d48c788e610b21dac4d91ba20ed2462c8c5118e0c7a2b2c6170ac9374625a84b70675373e32d83008aa715642a943b587a20ed42884dcd82f606726e0cdc10601372e0af81a6876b0d8c1da4dc98c4219ea6e3c61b0d113716279863b0d2e19ca6e1c151098a012409446778ce61a5c336461f8c3e19dc2794dc18cb21a7e350869e9b7f327c2478c989b7b11e42e348c18a56172245fc1f50592057c46088bf063d24d649a8937063d194e29585808447047c111863d0d16194a6ddc15f059209026dcc2c903ea0c7a6dbc32d06f136d60c8816a8caf1a8432b45ff8c1217fa6d9c60b09660c0408f865b1b631a5c31d4daf88360fda6d6c1c1009536ae04180028cdf1a84337466b8d4219aa6d4c23d02d91dde30b86130c221f0c3e085370f6d1dd618d8311001e00240e447718c2e18543bb87710a2a1dd26d3c3a10701369600580029b4707040b64da18a721e5a6cfc40307d536760068002815702ac00140fb822e03ea05dc0bb1b1d366e21883ec9b3310dc1f64d978016363a6cac56b0405364e1b2852c9b2300346c7c07f0005363604c89049b170e341bf4d89822e02826c3c2510409361610e82029b07087c1014d8187060dfa6bfc59110b135f630a86130466160a6bdc3a3070135e600480029aef0e1c1bf4d758c2a184422485a49ae718543088d71889a16926b7c089000535b60db838d022e00e26b5c8550a92213a6b4c44b07f1359e29d853d10e9) (q (ReplayFast.packedGroup 6 0x22042848503062e0c443bb40a7814e022400180050c22185c05380890006002400380a30db6184c441861511021424281831706221ddc3b780a71afa159c30886150c2e220405186db04fe11a430986070a12140c18d83170002002448381a70a2616dc2c086650d1210ac30d865d0c4a07860c386110c2a185c44080a30db609fc0a586131106181c1038175102e1f0415a82d7060207840ef86c1007a1eba483c0a30c2e185470c40a78c2e184430988830c2a220418b8311014e03440018007000a08fc3e9856b0ede24c4482821b12d123e6704898484ab001470340a78c2218542d3803f0c22185430b888101461b6c13f8469029600b430988830a060c7418b8311014e000c0038005047e1f4c12a81270c971ca4259809512da192c07242558c26184430b88830622029c0018005062e001c11f87d30572095430a888101461b6c13f84690296181c286831d063604ec03d86c1120e039447c88d5112e18c4127806f0c36248632e8300920f185c30880a700060c440028317000e08fc3e980a30db602543948043008a387a053c6110c2a185c44080a70b22034c43540a7810e029a12ac96b0c2e184418b8311000e001411f8933120e086c3e940a7830e05bc30886150c2e220405186db04fe11a430383110616029c2b385b30d0a188c32a825505aa0abc40b41878c2e184430a88811c36000c0448087030e1d9c06880d3007e21ac2d58591124225ac6f489bb053a205a0c3c6130c22185c44183111c36000c0438503063a01fc0938729057e028c36d80a70ace022430a888104fe11a40a5860706360c5c1858e210c3218bc32d868701ce16dc2d985130b160694137878f007e061c7024e218c26184430b88830622386c00180870a060c7403f81270e520afc25980a30db6022c0a5802d09f618ec08e80f3093a21da70fc6bb0411029e30986110c2e220c30a88810a12140c18e8317062201fc044808b010e090c21681270fa6217c053856b1209387618b83110482020c1224e1b8c2e028c30a831b062e001c0ce8e198a6a14bc6f04777885e091442f87770fa5385e0a580e900ea0326318868b0c4d031624988768147385c30b86110c2a220406280a30192031c04480870ece1ca4435803f0b56164449080f11bd2205a70bc0031c2b142418e8317000a03b2051c503063a0c440518087024d37166e2811c9c271a3c708c6790c693826458835512ed1f1628c87c49c0f02040014e0585ba0c024b6c2bf023d1fa604283f483d307a44b6477b8c2e18443bd85150fd11dee30b86110ef6209a6e5c31b062e372a3ecc5170fb1380e6ff86709c0318c434586749bff1a8431f496d92da25cc1ab889e9bef003419d4dcd88960fd26d0c6170c2618443b485370ecd363614e82049147185430885a510e310c41f447b78c2a184418b830b04de11542d247058c2e185430887b686870d0c19441e983d20d7438247198c2a184c2c1887104111aee30b86130c221aec38c888290e308f441b884186360c4441ec1c90d761e0241bc0051b1d207670683fb06511fce03e86c08fd3146c3c747e79b4a069a3f0c979070e26523bdc5170ef51f1601488ae8f6f1e8429b88810b2221aa3d0c6150c261844442859110e11e0630986110c2e220c18d831103921c6629d87b08d77185c30886ba8e0b0d544c045358c2e185429a861111021b6c3c788270a3600ac45746bb8a6e14f43d742098d76000c03f82088ccb185c30a850d0a120dc429642098e0a185c30a852f0d7619943088617107a184c42185390f42000c38c831106361b4c30a850d0a060c7418b8781011a160c0938209009a01ec0ce81d71b991e0638c86650c260c4430a8317047e160a38cc7190d7635ba3bbc56b1b191c6630a86111082184c4218665062e0c4412087c90ad624c44b4821b120a1aec6c746d78c4218aa35dc6110c26210c30b883d0da61aec30a861110820c7418b85090da6001407686d704fe11a40a586131086185c41e81eb0a721e840218719057e1ddc3e4876f0ad6025448247778622199438285130c2218544208607062e09142b385b70d1206ac0d6861b0f6e1fcc32e82d706011b4e18d86650c22184c4218617107a0c440e486d28d771aec01e86d28e0b199430a86111082185c41e831b06221c140e487c50f02145c3bb8de1007a207445780290d751dde3bb80028fb705fc4a64777811201fc3bb47d9804a22ba3bbc6150c22210430b883d0f8a1e0428b89650cca24ac18b8311120208fc3bb47c58cca1e5e18d8317034d1dde10d87c88ccb184430988430c2e20f436981c10cc91dbe30a86130b051cf604880028447052411147018156049a332c6150c22210430b883d0a12140c18e83170622199428b87810e021c140b0815f0f921cf4095871901da1b5c04a855912051cf630a86111082185c41e8515103a144c286850906f20cec2138e048e0b184430b883d0c261b4c42147018c2218544208617107a199428b87810c26210c2b587010f9119f6286831d063601f2332c6650c2a185c29786110cfa1f2430988430c2e20f4380c15f0da714e43d046b58c2e18540c9852e8cfb185430982150b0619f2346c251007d19f630a86111082184c421856b0cca185c2978193116200544a846658c22185c41e8613108614e43d081ab0eee26944c7854b06f9) (ReplayFast.packedGroup 6 0x52c13f846901ca384c2db40a380f2028c05581650edd01e603c81ad1c3e1434281839a81a7034c392871101ee1bda069c11b0ea203cc40840798a0614341cd82090d76140c286839b04121854309858305ae0c440368611063606ac0e48d7d02ca057c0018177030e040c3db803f0c9a034c382853700f226ec0f0887c85af140c27d849e84470cb41cf41e1892612444c64187811635a2094c6210c85046e07a80f10ec5040e2868503073608242818311063a04a403686130c2214dc03c8da10e5603c440c40c58ab201b2051c31b06220722036c0c50c22185c286831d0146140c188806d0e5204ac081800d073d040e3088617014601b439481019bd6000a062ce1f0a06028c188831d0c22185c0368729025637ac18d8da5039102d618d831102be072203cc915071a22f2037c207055d01b605a806d0c3218ec05186170c221434281839f00de01e4080885f065a209a037c6110c2e028c188831b00de07243d7850d063a00bc3f940b580de028c18d8311107a0822037c06d0c3218ec30986110c2e220c259814901461854440850d063a0c6c03e86c100f2217c08185670ad61f4c08d896d005e1ebc0af806f104e14d405a80c480df028c30886170a1a0c6c18e807d0d82184c44184b3029201b430c863b0206159c30a88810ad61f4c08d896d00621b4c03c885f0a1201bc6db411b8c2e184403c885f0a1a0c6c18e80a300fa1b0431d85090a060c5c049811b01da10bc0c386da8207185c308806d0c3201e442f850d06360c74051807d0d821a5431d861311060afc25986070a120c5c2f28103012603b436d80950fa6046c0378379030f0cb410480310d7622340af80250f1d046e3088617063a0c5c284809301da1b6c04a87d30a1a0c6c051807d0d82209c29a810102be00bc3d741038c22185c286831b063a028c03e86c10c26220c15f84b30292140c27d896d023600c407786d3073e0cb441380c5084e106c24e899f092221da062c6110c2e143418d831d014601f43608509062e03b444b80270db501e630886170a1a0c6c18e80a300fa1b04336863b0c26220c25981490c2a2204281856908c203144b6840f00620c8403c40c58c2e1844284831d062e024c04b80c48203184430b850d06360c74051807d0d82184c44182bf096605242848317023e22340498027018b03b436d406f8c22185c286831b063a028c03e86c100da1864334863b0c26220c15f84b30292140c27d806f06420cb41048031078e04741c880ef11a6127c062406f8d6a184430b850d06360c74051807d0d8201b430c863b0c26220c15f84b30a12140c1b8806f006201e61cf86d280df05242848503063a0c5c08f809301da10ac217808b089635f43db80dc80db184c30886171106052405186151102181c28685090a060c7418d862f0d0e01b43e9806f0db611a413f80e701ca024c04b807d10be1b0401280270f1e209c080815f0f5e040c1bc8079085d040e19682d68203181c18d8317062209140d380798ace144c2db406f8c22185c03687d30162142418e831701d901b632d86410c5e184c308861711060afc0a480a30c2a2204303850d063a0c6c13c80a70db60404275845d10d603340678767007e0b74180813900ae01e4360806f0c2e184417e806d027203343b3406f8c22185c30a88810202117443584eb0c5e029c36d82790cb619043098883057e05240518607019a033c3b3803f05ba0c0409c806f1119040630886170c2a220431780a70db6142418e83170202024c07641018c22185430b888104f2184c441856b0c0e1a1c2db862f014e1b6c284831d062e03b408085130c22185430b8881042a0454051850d063a0c6c18b807f00fa1b0401886d302061f9c3bd41038a1a14241bc800d065a0302080c5130c22185430b888104f2184c441856b057e12cc051831b062e088c0ab888d034e06143c740a784f20524234809501c9028e30986110c2e220c30a8881005a028c36d814b08d209fc0c387d30c9607843088617014e1d9c05186db0296140c18e83110d0a049c07781010f82000c40b869302060b6431188770c7e133409a47c18c26184430b88830c2a22040c387d30ad60ae40f086070202000c40b810310ee129c2e785e48eef052c259809512d90b5e29e820883bf37c448241898c2a184413185a6830f061c04481e10005061e30b861503be14bc0c386170c22077c28687770a120ddc0bb81790f821e3c4838157030e05bc30886150c2e220405186db04fe11a40a582d70d8200940f380e7031218cc323c67f0c8d0b5e16b8d7901aa0d3a483c31706221a1411f47c183be37cc3bbc0a30a69077e0ef868583c2363a0efc1e10c22185c053818701461434281831d06360c5c188823f02ae057c3d781df02f6036404381270096075c03d464d8c2a18442d342e18c2a184c20c858083bf184c308861711060af40538767030e185444080a30db609fc0a5802d0c0e05d43e082e103be0c0432d86190c9a06e2312c0d50005186e345863085af143418e831b00ba01ea0f0c6110c2e028c36d83170622001c002800905ae1dbc11f86110c2a185c44080a30db6001c002800905ae159c13f84690c0e0c6c18b8907034e144c2db86890c36197434286230caa1dbc0538767030e05bc0fe81e1007e0b7412942d78c26184430b88830c2a))) (q (ReplayFast.packedGroup 6 0x18f412982f905aa046440c80ff0e55122e021850d09f60ee46ef41038c22184c3ea86dd008a010c13e839106ca122404985130c2a221430388610ada040a244c02b0c26184418e85090a060c5c188824501da02d421787d50dba241404c88608723184c3088615110a01b41c885170f2a01143cb4391808a184c308831b062e24ac45781a707221f6c3ca4391808a0d7c18d831704c2069c0bc435f8056269c49586130c220c5c188824112ca08743ea427d8c22184c0368615110a20ac28a827d1c1e22ba16bc02b134e24ac3098611062e0c4416b427d8c26184441580450c2a185c18e850d06360c5c03d86c300521e5429681a6808b365c02241e1913e00ac45886130c22142428188ad03bf10a42018860820300b430986110a1a140c080839f0e5600c442140a784fa0632022c6130c220c74286831b008a015603d86c2808b010c01586130c221854442831d0a12140c18b831101da1b74022802d000e029c4158055112e2414012879500d20d9421788fb10c2100c2b688ff09161f52034c02b120a184c3088615110a1424281831b062e0c440ef81a50312090c3ea856d10c235d421640558c26184401680a710560c7418b850901da1b74034804300561854442806d0a0612c4395809710c210bc1b280550911029e3088613063a0c5c28480ed0dba00ac30a888500da009c1af88b1014e225a022c6110c260c7418b850901da1b740ab802b00da140c188812b008a1cac04b809510c21f5421781e1005e00c43d8884302be0cb43ca8df50a69078619086130c221854442806d062e0c2c446835f004a20ac3ca832d117e387a021c02b0c26184418e850d0a12140c18d8317062201ec361804303c20e44076812b0dba1cac0228097012a21843ea842d09171cf412143919b1e078602181e1001a002c28686130c22140c1cf87811085078602186110c26143418d831d00f61b0c2848503062e0c44076812b0dba1cac1c8800f0916011645c889700d62352021c8370c261844021872b005a143418d831d00f61b0c30a888500da142418b80ed0dba01141c8832106be20ac31480250f2a015446a88fd03c2240a314c6110c26143418d831d00f61b0c021872b072214240368615110a00b418b80ed0dba0c841af882b06ee011430b889700aa14ba1afc469079a07ac0a68515004e01d41af862b0cc6199a1c8c6110c260c7418b850901da1b74015850d0a060dc4217882b10c2009c04b8896808b00ac30986110a1a1424004800706e202d447c882a8087184c30886290006011402183910f6118a603f8001063a140c1888700896300ac3098611063a142428183170622024c07681270dba000c047808d118e090c43080990fa90156049802b0c26184418b83110e56025c04a88610faa0cb4122815f00a9122e01586130c220c7428183170622024c0958245078b1cac04a87d48723184430988430a7601b216bc901048a08843ea41e18c26184428684fb07560eec42d40a78056184c30885090a060c8420680a6816b00ac30986110c2a22142848503062e0c44122842f0faa15b443040a7885e218203cc6790c5101c60f583cd00e100ae015851303c2159c30986110c2a2214303831d0a1a1424281831b062e0c4407686dd0c76040c053876f06e201e46fa80b50002001c11f819d04c2160406e844b085502d630886130dba0c742848503062202ac093872b012e2184024842a814f184c3088615110a0c7418b81e10a1203b436e846904fe159c01585130c0e16dc34786790c6a052c073863b0d121a2c33a86870d2e19a4286850306360c4419082e10c820b5c1968843072204ac03e872b0d86029c01287d50f2a02d470f439180da0f1430986110c0e0c7428184fb062200b405581270e5612c42798391093621f4243848b12310b5e30986110c76190430385670056144c18e831703c2142407686dd0c2a221408185030622218419d80970e56049c04382d68c830cbc706463b8c2a00ac30b852c8057078430986110c2a2214036831d0a12140c18b83110056049c09580ed0dba18ec4158515115e009c361803b015518ee18e81e10622140c015812b024e18be6f080aa89131f643ca402b8c22184c31787d503c21854442806d063a1434284831b062e122407683790dba20ac28a863b115e00ac3ca81a70116058c001463f82be08fa31dc6130c221424281842b0c322182244c6110c2607841708489105601b430986110c2a221428a899b063a1434284850309f60c6c18b80ed115e1b7401386c300fa35e4043898f0936246c247887c89130b8430886130c5e1f54395814903c2159c30a888500da181c18e850d0a12140c27d831701da0ddc36e807904fe11a4004863b1086014c1e284b11b961e5428b899b0b6e1a2434580030cea021c279891b0912126c43e463b8c2a184c19685808c5f18543098623842a160a30cc90112e610144cd41e183c2184c308850d0a1218641bb882b03d21886213800d067118660f086130c2a199421385808a6b1f1441543c78a2e069c3ca41e1906e01e2051c1d700cd01e603c80a30e3202046ce81e08147028c03c8087078e387a207c44b01b50f1e0f082d78c2a184c18b831105ae000c198800f047e162216bc6150c2602342c08331000507862868503073d059645183fb0b01046e0408da48207) (q (ReplayFast.packedGroup 6 0x21b443785cd0b96201443282ad09390f161e2876f1ae61854308801d12fe25f424687799b361692258c50309f6126428683b309161b6c1d1895f11ca192c28184fb0932184436989150d820a742a388108917122c29a84b08b27185430885928963184c30884b08edf00743b4c983130e26044c487510bde01b2321c08d0c851d9e23f83ec8b2709942d3403f8c2a18442c98d7f007d164e2c685930fbd1d8e18e850d063601ea3a8c55913051cf630b86150c2618443fa8847109a212442587830a2e17344d6458f8b1e213236ec6dd13611ca6318872913691c064c4870113751c6638c89528e2326044d4843713351a1630a86848db71c4436d89828d0b1a14395c78b0a2a1de2394c6130c22140c27d884d10961a5c2e6849d055a1fd238cc945086e252a388c3a9075625f2382c5db13091c0621b89a28def13ec2868057077626d44c189910dba0e9434b46dd930610dc4ce46db874a2642344c13b00c61a2406c46d38da637f448c46d38922123448a46c38a0613ec24f808f093119a633488f28b23185430885ef0b2221ea360c6170c2601b443a85cd10151aee30b861300da172c42b46978c261844425884d0b9621122afc6130c22157c29a88090b96201a34ac48f10891a3630b8611136226544d083a3091a1a322ebc5ef0bad1a4e24983808d1b35ac3dd455f8c2618442af88008d13385433e468789220fb2342c6170c2a2084439851b0f1119e6185831704de184c4da894f1362259c4ce8251086e00fc3f185cb07d919d6185831704de260c4c48987128a199c4ad46318c2e184431887b88b1f1f742c788488cdb0984070454b8c2e1854309854a8c6b1854308806d0ef618d428c88288cd30c2c18b826f11da236447888dd0ccf17bc346465b810e04ec07046558c2a1844036886f0a2e1e1a325c0870c8704ec0894641840a25aa31ec58f040918ee00e894e8c6b1854308877b0f2515562f785548c6321342a488468c5704ec0334629936e268417089788abf219c2e688688a9721fc3c6851b104914d62e885cf005512c624588550b9a214a245c6130c221fdc3fd85cb0ff1122630982090fe2172c3f7442f870e24421e3c01d12a90f1600e898887230d4c19343758f3217343d54373871a234a1afc54d0a9601b217cc91d092626d216bc06d0a961efa13ec49306fd094e41a88330a721e6a0f0c149012e09ec07441df8aa2145c2cb413986e6141c1ba411985a617aa081c3d7096e1442080c60f0abd0336309828d0af61712061c151025502f604883f88163030c00080bc815b13d427c839a80d311b426f83d10a2101662798e0302710156005816a808b021420e83f6808709fc23484f31c020392015c0450056184c3088615110a0c7428685090a060c6c188805500fa1b0c0a680690dba09fc23480430d1618c40728093085e04ac02c40698a1a142402286110c260c6c18e805500fa1b0c0158615110a140c18b80ed016201fc3ea8003015a02cc39588610ada233c018839f1085010e30886130a1a0c6c18e805500fa1b0c022806d079a07ac0a6804300ae140c313807300e200943ca839f1086387c42081610201015641b86130c2201a4066872b00aa000a066c02b062e0c4430886130a120114281842f10c2185444280cd0ada1f54121831d00d237ba066c6110c260c7418b850901da1b7401580450a0610bc43080690622241404b87010e5501a60228007000a122202ac0450056184c30885090a060c5c188842f10c2015404d87d51ade090a022c0450056184c3088615110a0c7428685090a060c6c18b83110012003c006812b00fa0914076872b0d861f5436e8095120a225c2b6802710c20cbc4154045800601fc02280558056184c3088615110a0c5c188890500aa21842b687d50112090a022c6130c220c7428483170126011407686dd00aa218404b84b10e55015601585090a06022c21640459c1e184c3088615110a01b42868509008a01a402a40cb801e000a034c51506ee20aa022c6130c221854442806d008a003c02a85170f2a032c001808700fe00ac3098611063a14242818317062203b4034812704860f1436e40cb808a02d60078d6e80b3218404b872a80ab01140078d8f0056269c3098611062e0c444808d6f0486259410f87d4808b184c3088615110a01b418d8317034e1e5428b82d706be00346d540438c26184430a888500da0c6c18b8043008a016402a805b078e23aa02dc6170c2a364a02ac6130c220c74286831b00aa00ac02c88ef008a02d402d80850196000c1fd804500b2237c01588ef016a184c30880b3112a1b740138328819700ac02c88ef008a02d402d80851b9a010a02dc05911be00ac47786130c22142428181df11d1016602280430c26184430a831d0a1a13ec18d830b04fa0e441b2807b0d86122408180590286033406587eb0b561e84459806b04aa234202cc31d0c22184c286831b00f61b0c185876900b21f0c0ee86130c221da413e80430a1a0c6c18e839100f61b0c02d885b069201141b2848900fe038402c87c302ea37d2081c045062e0c6c021827d0722184430986dd0a1a0c7403d86c306ca122c0f080250f2a06740b7802b0622140c2848429020609040fe8e1d00d61854442846904fe1224049814d09f60c2c13080e50fd60364316863102861a8434580ef0caa) (ReplayFast.packedGroup 6 0x19e61a8867587420d2a339c40507d119c6130817a8cd316c42cc46678c3e1a92332c00f0675198e1d0834e8cc30e1c195465f87420df232ec08d04211966007816c8ca30e341be464f800e02aa322c387064d190e24783808c8308540ae463d891e0fb231dc4271bed010e0a580428c6305246d941e188c60782302c14912d9180e1448db88c03185446045b78c1a16da2dac60d0b6904760a4811c823f052408f45fb8c1217ea2fec6090bf917e630485f88b6718342d94075829a01d2074c14b01d103960a580e481cf052c07345e58c1617922f5c67f0c9d13ce33d84f28bd319cc27945e78ce213ca180c65f060104d60a38134826f051c09b4073829a01ca2e4c6151b79046630981188b8f003c19c45c5801636a2038c14d00e1170e0038dac8b270a246dd407d82aa01f203bc15500ed01ee0aa807a824f0544093412582a204922b1c6170ac5158630b856081db054c07645918c2a17222c7c6150b8d157e30a85c4896318542e14143829e050a245c6110c09115e3088602878f184430043c58c2617aa1dec6130bd10eee30985e6859f0b3c6e1418b83160c0432e83b78d1619121afc30109e63724330432f8cb20c0218ec3010cc6198217cc01514590b5e09d806281ab12341c0403f877a13e41db403d807e35cc01f803d01aa260c4c489870bde00ac33282e10e09035634680d5007e143428184fb03ae022c17c83b30c56127a06ac0d5063a19d206ac31d05ae140c27d832f093e1b0c1858317063a09bc28683b301a90cbe01f808b05f10c7601f80910c2a00f430b852f0a0613ec18d831705f2127c15682110006058c0ce42f98c2a00f430b852d007e143428483f700060cbc1b842d7803619a2095c6a10ca103563448002808308144b1403f808200fc4c4897f12fa123430a86110ef1010606a803f1312260c4c385ef12fe1844286850309f60ecc4be849900821234471885503ae0b5a06ac03f128a26244c189870bde142427d845712fe18442868503076625f424c848d10d221542c8835f01aa05f40b940d59bea00f201fc6150c22140c27d8499007e164c2d285a701ae0354136812b078e164c258863a8257185401e86170a5a0c7428685090a060c4418582af000604341b8800d001204aa01fc2f907761dbc01f43bb878a0be628684fb0766185401e86170a5a184428482f90b4a169c06b80d500c6000c1b880090cf90be628684fb076600f417c81d70ef6028c33280650cfa03446bc42f98a1213ec22b8503093214341d9858e807f18f431887110a0613ec24c850d0776142422b83110616157c24582f9052a0abc0438003007e091c32086110a1a140c2f7802b00da14e429b87a304121dd41cb403f8ec600fc06e89a111e2385424688b311a201ac35e46318a0613ec24c850908ae26c437b88ec878b0c2c18d81dd09f614341dd850908ae0f144da87010e2218c21e2c3c50c75163e2c78679078e0c2c18b826f0e32190c1d189950cce257a321c50909f6115c245865b1bd1163e28184fb093218ec1e2858f055a190a1e2c4fb0a1a0ecc00e871885f3265421b898c807b0be401e86150c2235c43b442f9807a260430b850d0a0613ec17c83bb11c626243a884990db61aec42742f9878a00f44a2877b04da1da2020c98912fe184428184fb12fa126436d848d10a900f630a8611007a35c401e86150c22169c1368040833f09b43bd40418a0613ec24c850d07660f1430b8615129e25344aa894b128e12341d1884f10a2145c0208784807b067c1e2850d09f60ecc4aa82f9007a1a3600b801b112918f600d88f2807b0c441858787055e00f22c7c50d09f60ecc4cc8de70c790be61e2819f12aa1a340cf89bb05f20f144aa850d09f60ecc28484570b1e1c4438087290c7a00fc0ba82ad0e7918f627d85030936142422b899913461c0434a89248b1f142427d84570a1a0ecc0eb89990e02379c39442f9833e26d201fc03f0c2a18442c7419f85f2067c1e2850d09f60ecc31e87830d2e00f60eb877b00ce034401e47838f060f140cf82f90a1a13ec1d9863d06220c2c15787870d2f1c4434b801b11d51a5e34b86150c221434284806d10b214541bb881e8f070f140cf82f90a1a13ec1d9863d0d1b024434647118db60e8c472463d8c2a18442868509129a254c4a385ef074601b442c85b10a2a254440f82e106dd0be61e2894f0e22259c4d886150c22140c27d8311061626443c1849f055e247417c829d102218f440647838a1a13ec1d987870f051c461e2894f0f061b76130877a8d1b1a343c0403d863a143418d81d700ca06c4001803d00f91a36048831d0a12140c27d831706160ab424f83f704c21dec1078143017603b406c419f878a1434284850309f6115c0cf86dd0766126438c855f0e2212c42ac81af00da17bc34646978bde1a5a062c5ef01891a5e00d88f08abf143427d83b306220c2c34b855f0db60e8c15788e50f0f075c31547198a0613ec24c850908ae1c644a383a30d2d1e0e00d88ec833f1b743b7819e8dbb140c27d84990a12115c30b8613133a1b744c8855f091a06b443188670a721e923c0c26104251dee0eb817a8edf142427d8457063a0984044817b01c2075c6eb8655855a084a0cfc50909f6115c1e2831b062e25344a987190bde1dbc32a85b1033e35f44a8476f8c2a184c308850309f6)))) (q (q (ReplayFast.packedGroup 6 0x1e7401786b881ff143427d81d7077102be4cc838712f500ce1a886150c26146403680330b96176c05780ff020a046c1bf85811325046e30b850d0a060e5c419806d0c2a18441fd83ef0b4a20bc2c6832b12f1041608d8135020a0fec19082e103d210c41f3837f131907a603686170c2a1844431858d0b4a0fac31441358a0613ec24c82e10209046e286850306720ccc004839a820b0dfc4c940ff8c2e1854286850310e620e4361839b1af20e5a057c0330a3201b42e686170c2a14f40578813035a1eb2057c0330a7a146403685cb0c2e140c27d80af01de127c36081ad0f4d02be28983510a320e0c019853d0a3604142ed806d0c2a184c05784d302360e1c07f86231325046e036893112dd03fe28983510a320e0c019853d0a36041403680af0be21f8409a85db0c2a184c2848503070e24ac4c9815d1aea24a42c0811b085502be28983510a320e0c019853d0a36041409a81e908ca0f0c2ee86070bd202bc6d880fe83d3221c1c38888826b10bc48a41058c2e0cdc3ba87d10ed903fe1a8851900da00cc2e585dd0bbe146c07f85db0a2618543098105070e24ac4c9858107de0d32082c06d0c2e1854309861112de25dc1c68581023a0fbc2d2871d0b1a1f8207fc3830a26185c342871f0fa204741c7838d12dd02be01985dd08ca181c1e185e71bfe187c28d853d0bb6146403685cb06a202bc019851900da172c30b81e901fe04143ae82e3026907a628d83830066176c28c806d0b9617341a885130c2e185430987710d821f443f0858d10060fbc2c087ff064625da057c68f0a0613ec2c585b304fe09d413c80af1ae61262057c617062e0c4434286c10f4e1b643f287cb015e081c31f40338a3201b430b86150c26181c28184fb10fe11940f4849910ea14d426586d3102a03bc29f854107861294019872701fe1ea43b2403382920aec0198dc48f53051c1718135025304a427947918c2e184c188830b011e024436182af10ea14d440a41e98a320d4429f8541107a0d442a5851306360c5c0f48751034d14663c883510a2a14642ac85390a6e00f43d489b106960e841bd85cb117a0d323d4c03d0a0613ec6ba8499007a35d430a8611133a12343d4887b035a25b22cac5ef0b2914663c8851506a2144c30a86130a1a140c27d85191266156429d883f072e25444be849910f212344ce497d87f6143428186130c2a20fc1cb82e10ae226ba499c5130ab215141c1838712ea1f4602383368f2315644c8404786360c5c023451986a21854309854b0a3214543c847cf8442056a3e6c6150c2618443e687cf12661f421f7c50309f60fbc24c496d8c2a184c43c85cd101923460d98158919b23342f788d092d701f4032496987120df24b2cdf90bd1258e085803b00c1256e1c183fb0cc9255624683ec92a30c6c18b85c7034d253e4aa8015116d253622a834e929711541a64945934217bc4d149338b9a3652498c5cb070124ae4c7897d06a625ba48ec2870b1d246e25a849e9233017c4834917801e0cda488c1f30ac5241e1798142920b0a3c07648ff883e0d8c47ec009067123ee2ac854291f3333c479c017148107c603181f100f923c600a8a5a91df005452b48ed97f6005450848eb86a20d32474c47101d923965fe80171419238e65480171469237e00e886e91bb17946fc8dce91b30e1c42248d588fe0fda465c24702f123260c98178918f005c4f548c1802e293a3b4c1b30ed120ae415878e917f005453641ed859207b418f48bd88621652458c8cb11920c7a457c919122e0c7a456c0151491228e12882008ae716c42b9489f88062e8244bc38d070e2af244ac1f70ac5223600b8a3e910b1fac0b54883802e28da440c015149921f600a8a6890df0054509486d801e02aa435c3d3069521a60c981768bfb37042fe486786ba1912432c28903492186119820e8d2b123c34a485f833608e40b5485b802628e242cc40d0cc1215e1f4835108620d3242ac7a118c5214e048821290a30d9433a484f8036276a3f3c0170fcd2136143855e909702441084849802e28b2423c01d191121161bf847f07ee0fec195484180362c5a41ec44b069920ae1d08dde90530d9419b4827870e1fea40fc419067520666648817802e28f2402c80507ed20461b2880980120cda403c41907ea2016000833a8ff71e3c1d0867e8ff3065c3fac25902f11fce00b8a268fd7085410047e780262c723f1c3a306f91f7e1ec85628f2b0d943cb834b07421e541be47dd87a6158a3cac43107061e5419947db802e28ba3e2c5590a411f0e0ca81768f8330a42038b788f7f303c3c18c368f77005451347b986c20d2a3dbc36506951ec61ea83b28f5f05fc0ac47a5879e0cda3d1c01713890d1e1d183468f430054514479786ca0d323cac3fb07d11e4e1c183fb06751e3e1c3837c8f13002419c833708d612f4288478588de157a3c1c21d04011de61fd83388edf00746194751801e06cc3a8876982fa05a23b1c24702fa05e23a8c3830a760cdc1a885208e7b16c42ba47298276018238cc3870e23123c1bf4705847236d2380c21f04011bde1ed807a8db711f405f42d3898e0b4c06146bd831e05da1cac39506751aee32f834a8d430e1c202832a8d2f06140ac46958c7a1a361c086638862198a345c48f1b4e0d2a344c17d02ed19fe1a5867d86a20c9a33dc40707d1) (q (ReplayFast.packedGroup 6 0x59434b86170c260902019c02b006603fc0948134806700cc094802b06a204d6193897a825300ac01e8129008e0cdc1a8805b135a04d40d9816902fa1f144da4135805600f402d89ad0a8615644da4129805600f402d86170c260c6c18b8937034e05943be877f0a720562023c02b007a1434284831b062e0c941e1813712f6016c3ba800d001e011c03e825301da04d4094413783d200ac192831b062e0c441858137126a002c484865f005600f41a78ddf086219cc4d1413787860c940ab8465026d0f0e192802b001225ec1e18465864e03fe01586170c2a0d4407f852d13590f0e015800912f60c9433e8032864b00ac0f480af00120dca170c50d0a060e6c004839684a7185c30a851a848314f429d878c841701ec0254209880e0faa0c4c4d505c63752019c02b007a185c30a852d103600cc4d64165935a22dc0c28936826f185c30a850d0a060c6c188839b0392146a09ac02b11a606dc49b41298c2e1b44359879d0fb21daa023c05b008d047e38a875501e21fba062c6df0e6603d4398406d8966047a020c48d06dd00ae020850d0a0600f4015805b072e185c30a831b062e14bc0f484fb026a17bc062819d02521f842c68d75093218d424681c100d904a606280410a1a140c01e802b00b60e5c09a85ef09f604a410584991aea22cc00a895282530314020850d0a0600f4015805b072e04d42fa85f30c2e185429681e90c26181c18d830b0906124c2e5883b107e15242ad85470f6a20b40ee805f0692015c3ab8831028e04dc22e8128818b01042868503007a00ac02d8397026a17bc30b86150a5a0d440f486b5018a1914493413588ca0822036c6170c2601b43cd87ab0a6e1e9a062c0c500561ad4020850d0a0600f402d839703d20c5c188813504160e1c3f08d75031218d44ab816512ee090410e87cc8417185c1048253091220cc0d485490f65031601e802b00b6185c30a852d06a207a424680c51aea19144b840c5807a00ac02d86170c2a14b41a880c4826b140c01e802b00b6185c30a852d06a213ec24c8d75018b1f84193897880db06cc30b86131ace094a020c02b007a016c4ba802b03d2185c30a852d06a21912015c03d008235d4036813507c607a430a86130056031431489b7070e134c2c040c580da0314015804100da04d40f486150c2626bc170858112ea0fec1c3832480ab003c0b4402b8bb600ac01e80411aea01b40f480550ab217bc3c8853f071a1f846bc88cc80ab00f4020806d026a0f8c28184fb078616c429185730ae205f410a83fb00aa259c04885f10421015610a821f043a240c02a892e80db00f40208d751352082c4d385db00da00aa105c03d008235d44d481e90a1a140c170839712e60e1c104806d8bde2692020c63f0082266c03681e9091a00f41b783eb04160e0c1c383fb1bee25ca105c99b007a07a41b783eb07060fec19d861880db00f46f08009000a0d344b98901086219ca020c20b008201b21b7c51d06f5082e09a863f0a0613ec24c81e90a1a0c6c18b8009000e0dbc2ee8397034e12342e58635094901b6036820b1339059630a861302c9082e0f4803d07d60fec1f68431069e0e841bd8383070e0cec4ba406d81561b4a020c1350c7e185c30980410da6156403685cb0c5e2092020c1350c7e140c27d849906de19b42ac800300da1b044a282950c9a091c10580408cdb04d431f850309f612641b7803d03d20fac1f68431069e0d341d0837b07060fec286850906760de231fc1e90c7e19b42868503073607a41bf858d071a0fac1fd8e0d1bee233c20388b88cdb0c6c18b83110616362c458463f8a1a140c1cd81e90c2e184c18d831706220c2c246899b11620e3410485cb107615644ce4635870e25c22b6c3810a3b0e846cd834e86df185c30a831b062e378400388231042069c28b872a83d300f41b7896f132215b44c781350c6a22940f4895f0f8a05f40c281791252091c007888483d3229428e89930ada263c09a863506360c5c0c48d7d132a24a40d3818502f207a4291451d86de25bc4c8856d131e156409a86350f8a14740be81850b6205e44948995048e003c0c4816b0fd6257a1b7c36f132615b44c7813510390dbe19089910ada263c2ac81350ace0ca43e2851d0ad205f41b7456d80b625bc31a86b51252185c30a852d06a214bc0be861302b2056c1938329042a14ec29e83fb0b1221fc2b6899283d3091c31a86150c2616c44c981e90b0518d64a380151149189622a826e8c47203c07887228c23023408945f1855a127c1fb45df810a36ba2eec31b062e37840d386348a37146c41c44898c26082441a85cd0911094e30b861304a5163618d831706220c2c1c683871189152e13080d88a6b06dc0ac451b8c2a184c41f85390f3d146624783ea86df263c4c9896f0c2e1854309850d0a12140c43f854b0b620dbc4ca8d75131a10a4201885c89a70fec19244a58c2e1854309883b0efe145c41f446580da14dc015442f811219b21f7c37906990f9e1c1837c878726c46ba899c857710dc1f441e9842a0804130895e826b00f4019c351006604d435d8998826b26641c180af10120dca08dc1c1000e05a2082c2470ef503fe019894f007a0d441a5834d0a2a144c019831b062e03fc0bb817b034e189430b850d0a060c6c188800702c2002c1cd807d018626641b988d30e2e) (ReplayFast.packedGroup 6 0x47c078842902aa053c35882b300b601642858145063a2484180869d0c3601e428a875305b21cdc14f875f04f2159c2bd83750aff17943b0429f823e03c40a782d90e6e016c0aa86b1028a10a415989210c360c0403c85150ea614a43ae832f0cae0c7434e830f0a0a0a7c1de857f0ad61d6216cc145023e03c421482b31242186c02d809505b203a22b5c097003e03a214fc11f056603c402c814f02a20dd43b085e50ad614e42b38737018a164c0fe829e8a53143c18c85290ac9145601383cb095b03a4230c11700e910a60a7860f0c1a1d74293875e85b3047c0a780f100b6055400f86b084a700940f386b301d1047e282830f02a2047c1e28722823f053c0a886ef05b2016c15a84ad0e4209fc234860b02a20554356814f0dde016427e81450a1e0c64184811f08ae034c26a82530a26159438f81eb0ab217f2129c14f02a21bbc26a860b02aa1ab40a281e50e3e07ac1e6831d06be1a442f085b683cb143c18c8562823f182c0a881550d5a0514287858b023e144c2da8691063a07940f586fd112a1c7a08fc58b00b2182c0a881550d5a142c0a781450a1e141418c856513561c7c2ac81eb0a2a145c29b8539063a1c4c37d811f0dfa1a9c34885f90b66118412980d30ace1c6c37f8593065a10a404882130b4602f2256c2b50c16053c0a886ef05b20554356805b00b2142c18a81450a1e0c6436780d30e1a15942c7859113561c7c2c585670ab207ac2fc86a30d4e37e418e85e504ee12b437f857d0e351c3602c815102aa1ab445a8027004a1c4c29586fa8d9f13f41848457029e054c2cf859d01bd1b3627e830909151b260aa814f0d5e07ac3a54683829e05443a680f30e1900f60a781510079199e0a7815102a61b2407986cc8bff01c408b80e480b313f4184848b00b10dd607884b30ec1016e0a7815102a61b3c07886ca80b3141418783c502aa053c0a8850f01a6016c3aa86b700b217fc0f281eb06ea225440545ff82a21c24282830f078a203c25982bf029e1d2426a82e302a61b540aa86b70c12051428783190cce0c7435386910bfe162c341880b0aca144c3ab880d0a4a1fb41e5846706bd1d5e282830f078a203c0a986d508d2176c2db4683828a0c7434181530daa055435b850b062a0f34064835f0a2611a42c7880c8ccf053c3a484d505c6054c36a81550d6e18242858315028a09ec139827f04ee1dcc3eb880d0f8e149c40583cd0eae163c211858b0b421ff42ff880108b2199a3abc5130a5604043f6868108ce187a293c50f0632149c2b240598a0a0c3c1e2814f02a2034c02d87550e12203c259874909aa0b8c0a986d502aa1adc30484fd028a143c18c856310160f342a387f707660ee402b805908be119c40083490fd9016e0a781510ba2173402d4755829e05442e5803d807a1d3a026c15502a20c3c18c81c900120132399c913071a22ea398c089041d0a9604682a504210fbe39583ee8ad3075c0bb446188c215a42d94423851a15f42c8441f883e108c07f472b869a0f441a74727855a08c410840c187f6030238ec0011bc907460ec81d101750e5600483948e2f160414685868e2b0234387c2110502084a215c2e502da10ac0b546df86c60ce236cc3650a611b4e0e585548c4b0c540a7830902a6036431280da8da308cc0b546c3880a0faa360c155029e018a35dc21b0405103e0a781530116103a35cc5b90b051ad62ed85448d67186c4904685857e1792103c207047d19f6144828102f1008e04f8023065119ce09d864b010e19b6085864d8976030a064c1eb079a0402039c27f08d2039c06480728c7f006442d4635812218d4109862f85d2050c223862e8c6b024417780d7028618be26e83f88c5312441f5461982f605e4107821305ce07bc144822f0175185e239846b06991856250849f09b2110c1a741c789ea14041dc41c5838a071c05d4069869201a448b84bd0b8d184e1a5834f08da0de2303c26702f5180e0bc82ed050200aa0d5c1ab02cd180625c83c48beb0f5403e45f382c605da2f8c28502f117760ea80ba8b1b064c14381788ae30cfc1f6406980d2137c2e3846b01fd11f626b847c8ab70e2419344e389c6241a2a5c5db0aed15264b285e48a7b12341f5451d898a030a28dc4c1018514460b6828902d114361ae83268a130704003811b051205b2281c4bd01fd13ee22a80dc873b0f3c1dc4399873a14041cc44f1837e170c00382cb02d9134e272848a894b0d541934489851e0362241c3f512360fe223ec46d020511961d4838088570a0c16143c389ce00fc1dc83d101ae0d32161c1f5058602ea1dac40d06510dce0c98532864b053c0a9854a863f05540a7831b83ae018218bc4290b8a10aa188c017003a28ea185c46f0b1d0b8627684ef09e2173416d88dc8527022c22683f484f30a44300425384f215ac2d9424185a20f120f6c47d052603b20f4c4b7097a0fda0b2c19704b605e2015c02b03d904de0158788820700ac0814069805601a209ac02b076904a6015860281ff00ac28840bb80560c7a057c2cb04860234093405b8c461d82023c1b702b900f6079870e806714843b48542805707a4015803307060b840558003124a022c38889a2806700ac0f4803306e600f43278047015e0cec2818311038205b402980bb024d00f601e802b006602bc02d89ad116e0c6c18b8937034e))) (q (q (ReplayFast.packedGroup 6 0xc60a78151021e009449185050a1e0e5c0188151073600240aa804b0366053c08780250b86242c18783c5007a24340ae82150436161c21388f4807b141418783c50a1e0e5c0188151073600240aa804b0366053c08780250b86242c4898641062a0c3c18c83090b0e212c1fd853d115d00c60a8850f0a0a0e6c1cb800902aa012c0d9814f021e0094016891f0d6a248a017c48d06fd00b6489815502a20e0c399838700a2170c026890e804f18e432b82a0804b009c0a8802f004a03dc0aa814f01ea1aa40f286f1079a07ac30781530d8a0164187850f0a0a00b41de86f5094e0ad436680d305b614dc374803108c6119c37586e7065a0e5a018c14f02a60544362850b028a179c1af869f04e609fc2fd86e30de6162c426402d804e0544017802501ee05540a780f50d52079437883cd03d6183c0a986c500b205142b385930dea129c15a85e50d36187c231845f08d21bac37686f30afa032437080d304ee0b82013c02f02a2053c27e83090996122c069402582aa053c2878319004e1abc01283cd0ac61d2a012c50f0632158c0178667004a1a0c2348145029e054401386e50952029c36680d3099613cc13f81550d5e1b2400f86370dae12b2012c0a7029e009c017815100da009402184c909961d1c06480d2804b053c01381510dca00bc333850b062a118c22f84670e8a1d1c39f80c901a6016c364802d004a163c2c884230b4215e439a8739007a0ae404a827705be18c2012c05b0d92053c3a5806d02aa1abc27e850f0a2614ac396802500ea01e434081010a8e1d0c1a483b2805b053c0aa86af02a21b942878505005a00c4111874080b7143c18c805a80db053c0aa86af0a1e0c641e683cb0e961cfc02dc5250ac9010e017814f02a2009c37284a902aa1abc33381450a1e0c6430f85e909e61a6c3248db10dae18dc021874b0aca149c292872d0e7e079c13d8514808700bc0a78151004e1b9425481550d5e199c02c850b062a0c3c28785050aae07ac0218567077a164401e85130a6e14e43a080c500b61d14036873504ee1ddc28a802d04461cfa036c14f02a21b9415f81550d5e0c541878071005a01b403a8093004a09140af872c80e30c3c2878505063207241cf815f065a14c202dc14f02aa1abc0a886e5061e0c6404b856f0c0a1cd401681c902ae057c396802504f60632021c14f02aa1abc0a886e5061e1414342874f077a15e42bd87450e6a09dc2b540278a0a0c3c1e2815502a200bc07986ab03ca1c2c1e681eb029e1b340698609008613343338059028a00f425389b30ab226ac013868304fe11a41af861f0bc61a3c2db402782aa054435588b5004e0094383852b0df1010e0aa8151005e03cc3558667029e0bf4171812f05ba034c38181e50b3e1c2c34183cd003e01ca017c02f0a1e0c6402185631015010e0a9802f0daa016c40680a702a21c240aa86b7029e1d240a2830f0a0a010c1e28622808707ac234827f057e010c0998131060201e470885fe80870afc25983cd03d611a413f835f09e604bc36b8071022e010a02dc0a7005e054c36a81510e12055435b814f0e9201642858315028a0c3c28280cd00b609ec13982770ee61f5c3e385270b3e202c06983cd09aa03941de855f04f2188c2c587ed0966119c0c440e582a61b540a88709029e1d240a285670afa15ec3fe8623095e118c2a440a780b2222a02dc02f01e2033402d81530daa054438481550d6e053c3a480590a160c540a2830f0a0a0c641808dcf124201e470880e91bf20edc3f680e50ee600940f087fd014e0ef42c886230a2614940c6880b02ae0f3429c80750f3200b40e440e5805e03c4066805b00b20392078c14f0e92054417182dd01a6167c3eb40cd82a200bc384814f0e920c3c28282b7057e1f1c066862281cb054c36a81510e12055435b814f0e92142c0a283011b9e38446fc80e90fda09e405387fd08c6025c07240e99c2201e42338514814f159c2bc86230966179202dc1550d6e079c0f587730a4e202a017c05902aa053c0a2815100b6047c07882b30d6200bc27584ef09da118c22f846708d21d643ad87530ebe029c06480d301d2094c18e81e703d61cbc294875c84a7142c0a7827b04ee1cbc39b857d04f103a62858315029e1a9c34e85fb0b16157c2b385790afd032627e83090b3a115a053c14f02a20b5416d873b0b3e034a017c14f023e03c40aa86b10566016c18a814502a20c3c064872f004a079c13d829f01a607943ae860f079a094c16a873b0b3e1d7c28b802f1c2e01d404980950c4e1cdc6e383b70b6e029c2b38157048900be13d81e7004a053c0a8830f063200b40178117018a03a40e4863302ae191c053425384f6079c012830104a601e4230429f80b609ec0aa814f01e21ac40f380250566051428783190c120b6c1298301022e01e403a83cd05b103260a7811f01e20554358805b00b205140a8830f0a0a10a414f82fb04e609fc13b873b0ebe1cdc293875d079a167c06980c90b1616843ad84d10bf61a9430f8375019b15ec1de40c9829e0544078859f01a6055435883cd0566142c18a8145019a163c42683750ec2144c2b389b90bca1a6434d861d0c3e17dc064459f89fa0c242cf8456853f053c0a8829f05b61b340694593861e14141e2429f823e03c40aa814f0d62143c18c829f03d60b662b1875c853f) (ReplayFast.packedGroup 6 0x1060dc80910082209c1f185708373209c020835909e606e2277c4e1091512a646881b08083022c0208359043612a42d18131104e3582276c2470b6d12a604584a8895b15a40be845e8953168c276838700820d64253821b0c7e177425686610402103412884a908be0c9c28f817f06a213bc1a58627150518fe2d1804106b2131425345a389e60d62265c5a3010a023c5c0435986b2132c268c71909a118e603f8be28c6f0e8436944cb904e132a319c07f160118c603f8ba086df12341b7451f8302147a1b7c38706dd16462c885a48c4f16e4021853303f61f72311c0891955187e03f8bd88c3b12442f4461180fe2e7a307c0871809182e043807f13e5182610a81308c0b00044cb8a7b0afe03146b140338ab200ca2ffc08717ed05362dc8584808305342ff84f309960e1c043807f00822e122ffc14d0e3217fa301c07f17b517fe27984d08bfb01fc5ea44d18aca01fc5ed84910c520a74098846707f6175410a84d10bb2161a2b2c0890ac917962dc85a485ff006458f414d8bfa022c0a6800105fe209c2f245fd811600544138a708bf728f40098b2e812f161404b85828bd70d9c2b142ab8176074415581b08bcb35644c5857f19a9174615381c3036116de218802c8aff21a40c9816b0c0605a2205c21f0a9500ae33e802a86b716a42d2857f069d05360a68359811601fc4138bd0829b05342fd42ff8116209c648428d8b0e1604146830a857b29fc0098b66829b053404588270373022468a414d811605340dc405f8ba201b402f894d09ce241a0dcc8271ab505362ac835b0b6e0e1c42c866111f60c9c29f878f06fe102c1ac860b057a0e9c24985e50d321a6c2f5861f029a052417f8035037116de0008c911ac204c410a816d036607042db88fa8bf7209c27645f9848e36322fbc5d90bed04160828d8c8bef08542c345e9853a175a2f1c087011630c22f0c0131495017e4a685d100be01b217ac2f509a51776043808b189517461368455129605e406680de8b970b0412145c3869e0e843c745b7871e2b922dac6790f8916ce2068d888b47312c0408bdc8b43061422f459f87620ebc07f4409889e0ec41a7435b86b6102419444c584361312279c40510ae13ca2c4c17d0f89147e1fd85590f8a147c0ad83230b5e085429f85d90b1116760c287c48b270e3c0db88fa8b2316a42bfc2f109a510fe21f834c8af702240458d008ae3022c68a456b802e292a2b2c07f175515261438590894f022c25345478116021c5f8453b811631f229cc08717d5131626282008a53022c03f8bb68a4f022c03f8b9a8a4b06dc08e45178116308a28ac07f1769144e289808501023002289cb9b011e2dd2285c35309e7101419444ef8116021c62444ed8116021c61e414b8292052c04e404d809a384c07344eb86820c9a26ac4d5010a020461e44d597a2023c5be44d180fe2f5a266c48f07020d1431e44cb80fe132a251c0ef011e128a265c08716f9131e2018518898b1d8c22f44b388061982257c08b09450e461c38390895b021c60044a9810e3132253c0870112304a251c07f010e2dfa250c08f011a2b4224ec1b71bb512261c7832a88cf124414e832488c70e3c1c8446180362bba22fc21b02b5115e00a8a60888316bc2914429803a3182071c1f904b1027e071809e84b305dc0bd8259034d108e63b818318bd0f360c087ce8797005c4f043c984da05e21dec21f013d013e34b804f064d0ed61aa83b4876f13d428083b2873f06040c28a3c872f1034195415986a605641c8804f8a761482025c04b009e1314093437989b2246a139c273162d0dd60c0817f13d10d7e02586f700a50bee0a881550095082e16582c905f60c3416582c904150cb60ca80ba864b176c2ea431d88f60de2091c12300a50c6600b89e68603113c1dc42fd85ea169a17dc05307b6012a171c2e5017504be08f812e85730b9415c42e183961a240ad42df8a02071c30940cf81d6033c0bc82dd82f607bc0d342db86aa191216cc3870fc50b5612c848902f10ae6173817a856f2d542d88b50856b0e8c34942b385ea122a13dc09104f50a8610e827e853f0d541a989e884ff056c0be88cb040109ee131820e83d700740f542798122083a13bc43b069909ce00a89da84a70da4220834c848316bc2ba4223870e0dea103c01513cd07ae00a89e283cf005c4ee41e190e207820f2cb33002a27b20f0c8eb0651068e156865c834308740ad418d87f60a4a0c4c48d070e0dec2b8832682bf12346bb414586a60ca2099c49d004904c614e8202825f2bec2068b68823f100c2028b0082330234393410183aa05da057c1cf0d7902a605480ae809b11a402640f783460c4c0d040f5803618fa079c089064903c6156861080b7022402d40e985d60142072c09107e9034e2618240819b11ec48240c9898e0462062c35d0651029e0bc817b0322063c2ee409785a2025625f83c480f308ec0b3407584c201d433e873080eb0984044873104260b04122407388320fd4000833880e3128c27a84a080db09b40bd405b84ca083a02cc313061a081a028c4db0915013613f85b4806311341fc402d8bde166a012c14f02a2043c0128923029e05440878025006200b427e830f0a0a0c241e280510916013441a85d11085014627e83090fe2122c026c3c90b9617343f740438b7214b201ec5b90a5d)) (q (ReplayFast.packedGroup 6 0xc34189824289d3021424dc00d0836108217dc4d9069d04d626c84b508220bec07f81350f49036e09d80da86f31bd42268151021202f217bcddf030e112c12984d906f21cac24a80fe856709b422a82b285eb13a417b848a85670d3c1a6817b02f20acc1f7852b05ea16aa159c4f708f20acc2d5447d8ab21542235c3cf06d60cda1bcc3f506f20fe2215c419084104de19b8393026d108621083f4803f007c2154421803e1ba2015c01f0055107e00f8502881f007c2104331803e11aa0f9c01f03e50c7e00f86ea8503007c1404315803e1aaa184c01f0afd0aae00f82aa85f7007c2cf42c3803e107a053c01f014d071600f81c483a3007c0e841af803e11f20d4c01f0c3101a600f806882ab007c1614137803e04da081c01f020504d600f813482a7007c6ec4129803e04a207fc01f01fd02ee00f80ba82a30994109414f8276196c099c0db050a03b2079c0010351007e0a8801f01e6054c39a8133003e02240a7800282670544099801f01e600544a04151826622840a8814f1122054e396801e829f053c207815500c206bc39c41519ade007a099c01b067a007c079801d0a1e235a012c17f02b5007e09983090266007c46184fd02aa053c282831b00c2143c20786250002021c17d849b0049007e099895d09fa05540a8850502a60c54043808b0cf224344b0849b022e123c35686cb003e227218ac13302aa053c18a88db06361894287431582660c7c48683150e650c7e19884fd0a0a03bc18f849a866304cc4ae814f02a61cbc48680db08620cc4207863d12c10cc60a78133066224e40aa831b0e61143e27e850f07661b02198c13302de0cc239ac01511ad1cc639888da8663189439a431f82660c5620787308613236c009889c82670c7c099840f06120c5400988a0862b05540a7831b11c10c26099808b03fa0c540a7830902a60cc406d472f829e0544086431f8266022c0fe8315029e0c240a980db01b21134137831f0e6d0cc606c844d04dd06a619883f6804b06a4012413383fa1cbc04381328e5f1cbc0a7815301b610c40fe814f02a204cc3b3810c8e770d9419c472f82aa22a439d814f06361cba099c4fd02651cee454801512911ce600084fd029e054428280250216126a39bc01b002e224239ac01d12b11cb6079872c8e6713f40a781510a0a1264086473180362562397c01311cd1cb600980191131109602080028843108421280fe8e4f07d40d244bd897a10b2391c19102f11b6e23a86da85df08cc2c242e981220ba4177458f8b1e0c2c23a83f48e4305e40f7817a87770eec30082e3078911de238847707e912fe0fc807c88d711ac25f80fe8d1f1c84617868f1a9d1c8638f8d57092630c238fc48f091a30ea07cc48f01f1031e06380028e3707040d8442b846610aa389c2cb01850b8e20b83f685030a04171470d86d614c2385cb0b16b2124c5b647098e121c2c24784911a7d1c2e6a484931a6d1c266168c23091a3082383c70717ee2fc42468bee8e0f36fc249849119210f0e1e184e7120e05ea381c00f02d51bfe65d838f158115c62b88ce91802124c66a45718ae212442468bfe8ae315c460546fd81220fda37dc3d312211be625b849e8def08cc0b346f58122113413280e085ab022416a46f38de632f4661840717291bce379889f17351bce206840519c90bbe17782128de306fc115816d00020842093c4c1024d1bbe15681b0885710ac10841f385da07cc05d46ed88320fd2375c4b508d6135c07f46e98dd20ce22e9c48d0ba50a1e14082870b051ba619d847d07ed1b9e26f83b88a070ce419b846b0a050d9e1b3886b0a591b9611e816a8d57001c35546e38002258a28bc0870a2d1b86144819c8daf005453346d593f6002c51446d387ba2252196c569063e1aa40cb832c8d9f00645924347886e0c8e1d183e9068e0c8c1be46cd8026284a364c0891a111b1659b801314911af603f8b8a8d2301fc5e644d189a21a4402086b1002e021c51046b1810e30ea302c8b50c091a4635886910d6f10141a146b189a201040af86b08d67021c5f646b1810e30ba357c08717f91aae0b5816d03220712354c26903b605ea353c3d90d391a960bd85a70b52138415946918d22134400b860a8d4714cc34ec1fb0ac51a4602084d10c63021c03f8b7a8c0b15fc5444565802e28ca268c6910c62159426884050d3a1314266860519311a762b280890d42346a348c6310aca1a442668cde8d230074318463380fe2f3a318c565008201fc5e784050d220faa2b2c6310d3a124436184cd0ac918c62fb869b0922367c318869d053a081400d82470ef618ca318c6310bef0a7424885f68c631a742488d9f0922007436186308bef17dc1f5469f8b72160234ec69b0112010434e80410d36124414e807f1b3e0fac5e585f787f6175610185f70ba91a7603f8ba88d3710143144699853a03ea1a1c34307d11a46248848f1aa5190e1d186428d1f12446a9468d8bde174a344c1f900f51a1627083c68d0716e41ad4681802a277a33cc07f11ed199e00c89e68cbb2c940098a328caf021c5ff464984360802323c0131641082e10582428c83100c0f0463f881a35722eec66f087116de246868d12a9168e2468d9e861f004c52241338612141418782af0265017e03f808700bd15c62478cde8a3f087c0984359802629320dcc2210a95) (ReplayFast.packedGroup 6 0x11cc61087e30fde0d3423687f706a2304462187fd17de00ac0be85230fc11ff63b08a148fef172c40382770c4e0d3a21dc449088610ec20c879b0f3203fa239c7dd187a0c843f7834d07de11cc04583f48fc71f8c5ff47f1811612d23f7c44b18791fb6048844b09691f9600780c08fc7005450a47e1826a3112170c2e10aa91f760a48c3c8fb312e424f415584f20554425403d82ee244401e47d7802e282a3e8c01b16091f363e68b048f1f0ea43c747cd8026282a360c4d70d811dfe1d1896889cb1dfc65d43c789ca0f1a3e5c4df01fd1f1e61c8017143d1ed623d834c8f6712342498c128f5f007460747ad8f6e16961d080d48a9316942a485ac8f57112c04581328f5328f453e818114591e9e22a80e0812b0b1c04a44d98012014a1e8c36b0665054e1e88152896f003420d833a88db024425a43f388e611b4072413382660382166c3f30836021425b84d91ba5034e06983c5059a19623d2cb6716da17bc5b5479f979e2dec14e8ba88f3b2f3c2ed8bca87e7106c04283f28b9710641f845118cb214442e546538ca60a323cdc28d098612e43ac43d78012106440f879b07ae0ce21c9c393122d1e6e20a8394826f0d9409b442d8a02141c216879986c20ccc1e787b88d8f0d94178462586ca03ca169c7590c4a03ca0f8c18108bd026e0f8862a81330fec0498215013602642c2858703da0b4c36342f3870600ba0c1c2f303061e640c28cbe873f0e7c0ad479982fe060a3c8c0131445072617682e5060e0c0c0e481b0831f063c0c880ba862b063c0c883150f1b08ec05d44bd846a0842120c2410b490cde19c84bd066d1e2600a8a468eff33142468cbc88fb073c15180ba88eb17bc23e445188ea039217dc45105f51df600a89ca8eef10c432d4775886e1a1a15cc2b9041d0b9e14482e68387070c0ee4773802629a22cbc5b10b2d1d1600b87448ee300745f6436380262c6213bc36304ed1db6636876b802a28ca2dac21f0b691da6203854a887f0d8c21f45f1851e17c23b3c7671a4a124c68a4767891e124468d45b58402091c2a9c17b02f2072c0be85b50aa51d9600a8a808ec7021c61546a7802a298a351c48f08c916a62478208859f075405d40b1817e02c404082ce8a5b14cc353852c85e31a8c29640518b7217942d482f100a11d8610e86788ebf160c2c3847512390ae615c8212815b12dc056849e8ebb09b40704679830a056a22dc56708b518660ab86788aff15fc30c414f810e053a134c08904d1045602f81148eb71d1c31347598832201232ac08d0ca9036e04380da8eaf136437c46f185461bc23aac2c70c01189e25b862682a302240a847538b721604166814c89c316a427085a68e9f02ec0e2819900a91d3600080c08e97000465d8c7b061234e2396c1b70f5d17761e983b888b71d04203840d1a010136128804c867f133c19f43c186aa0ca219fc45b067e0f042e3c5dd0bcd14ae00e8c1e89df0074618449b8c42171c11f42f3830629740c08a3684cb020c24d40e9812209940a8844d01d216b213dc27b04c613ba134c2650e5a054208ac94b08aa09b403683c901c214ac179811484b709a412d80ba8e9308a411780ba8cdf0e3447d45ab86a21f12275c5590a7d134e1c482f789d60df2067c2610e42033c05d4115929a115426985aa81830d9417b403980720cac08a80c08287037c06e8087028518b6337862c8e8f13dc27f84988b3f06142cf4745803a288a0c1ca2718fe060c630474394ba134453e46798e8619e451f474382fe060454342f985f2319a3a0cbad1762100c5d3461789860f12162c00f061107ee04582610c2d04de0048136830f136426e80668167000413685a901ba02cc0f640438b72010c29981fb033904d64a684550e5e0a4c0c3813505891cfe20c83f68e77218448e82ee8c2f083c277c2b910a50bae2d485a705d613ba15cc2c105721c8430b41b9880e06e230bc67d0175016602c828088d7003c39d441f86c203fa17bc34d069611ac20f42c58c2e0fbc0a4c08b05ed03ce20c833301e60ce20a3c4710c960b1406140f98292051c07c41a9811206a239cc0dd03da16a239bc3a501a91cd611a820e8577100c15d41db83b6181a399c4931aed1b6e26b849e89631b6c25847238122007a12bc2570e451cc626e89068e5f000422484b587f20fd41a7872b09b212d430b80fe8e5b0d3c2d684e505d6122a140c2c10501189e26c83cf01fd11e623c855e8bd714cc2f5852e883f137c20f43498b7216441a4862682ab0b940b6816b0506055237ac7970f6e0d9426f86f4821b044c08682c50a39148e2d885228e3b0ea44b446e580161b920d2c28f03491bd6006833706720f3c207406986960d341e780688d5b018435680668dd70e3c193463586a60d74534437981120de431a86f48d6b0e3435a406f85820b9403746e9802a29ba365cd930db20a443c287968d8311b407f401f803e218220ec41d0fd111c638e80aa87af0f5c07f40cf82f60bcc33e80d901c211c40768231019d0b9e16082e7017506a613081a88057003c0bb81790e0605a4176802a8d5b0f5425f41dd861a0c0c0ee81b08d5733cc10e8cb08cf333ac0c28c688847108c0bf8185195d18961eb839a8c33291c1a98a488b3f060451b8353147115fe1ab835d19f9143e69d848f185114165c1821b1831140e09d810a89fb))))) (q (q (q (ReplayFast.packedGroup 6 0x31c60080bd07e2031c1138050817b040c2748c0704822dd2028c075004a01445fd8523104e2fea028c02500ea031c0288bfb017a2ff40c48c0a817b302c601853f0b46301a028c02518062f9c5fd8075018e30040288c07017a2fe410e815d008e06cc555866107f610345ba8513000a1fa41fb8445093e07a4091402588820ddc012813505e6054c0c087af0342138a0a9cbf318a6305410e84e0804b0ddc0a98441004a01d409a84110ee2060420a818108be007461a8b7b0b56188220acc1d182e123429a87c507d62ab41a883fb11f910466198c570f36314209ac0c70882169c236818102690dde063826911bd054e0a9837709dd0fc6149844d0116105420883f90886127a1bbc025018e0fc40a984410ee20a4c20d801506ed0fc60638025044f10641494153844e110401280c708921cbc21d8277069a0d3c2a48153082a37441f8444389b61522220c025018e1cd446f404386ca010a120c2210526113404582408207106403987530d3e0db41b586170206201425c86c0804b0094063844b17d630940c0852b026b252c22183510881009609a80c700ea112c5f584b1181a153c614821d004a28422a7c469185914fe2dc8442896309a4295444b826a112c03a44698a7a25541fd84310d3e17942ec85ed0ba5112e0af86628887253422a8590826b031c221852b026a308a221c07508860e1c4138c31094a285a221c443018d0146226808b00a20fe2221c07507830634330424187f609041fc42f38fae2fb205ec44d0179031e03a80c705e630046058571181215b41e043cd801a0cd66c0833a85e7031c19a8be70a9e239421d8c07141a300c0c287610f9e2fe41798b74866b031c50680c71812153c03a83351802302c3d683c1886e2ff219ac0c7066a153c1b2883c866b005c5fe404d88d20132063c0c70ff90bce2218334818f153c23683cd018e0f0403a844b00ea005450c8a21141e060424683eb08be0fec4f982f31bed112e31b83650c42005450789f30436228a063c46d089601d42a783cd07c601c4063801506ee031c00680831442123407b8a1d143216c40c0815b0f16085425840c7818e18da25bc02f0f2614f2063c0f7018e005450c8a2113e606040ad853d042a0fec04c8089041e161447f891c8897153c1e68075089618da239c79b1701112e1b280150fe228821e6c46d0a9e1be41e684730896005425b801d0f7d12de1288a0e88971f74166c4b708960b346ef43cd88da153c29f86f9044e1fb419a876f030200745bd87cf186d0dde50c8a1d079a27ca19ac091001a106c2ef80e5087a111c24f850103d20ddc19a4443812212dc20d85df03d20394221849e8df3089c2a7846d0a7e1b6e04586da8a7f14fc3ab88de88e731342398c1280e7106407980730666135c37c47578eae1bd43eec015141e28744f982510e0114fe46f86630eae1b2c113855704ca005450e89f30bb6127429f89c1070620423abc2270c4b0d9420c86250f6e1d5c199479b8746035236dc4190dda1cfc3cd86da8d1b303c00b8a0e87830f0400a8473141d10ee21d87f68a9f1f74476437b8bde0e8c346854f0a6e0dea3fec015143d18de31b843710dd1fc63f1834c8fdf0e243fd47e38862255221bc43712a91f763ee8075070e0b9c5fe84a514191f7603a882711bd19d61c4832a8cc700545104637803a30ea2d3c015143114ce1c488448a470e445fe44e3803a30da270c025143111ce10e88a288db0054505444f88961fc21e0c01514390b9e4138074844f005450b415981b2138c06e40758fba1f8c03a826d02b1054602f800280eb1f74622815100ea1f8c015817d032630fc1138c430a460d44034c069122d089e3f1815100ea00ac0ac8267031e08ec0df865882b31f8c0a880750056064c2708c3e82a330843ee807508da13440f084051b4a2df2067c405091101d603a8c1117de1f8c06782a11885033e50a815900ea30445f78151187e061433c845f042a2df4310842706a211042c240758fc60f040a882e700b601d40448227045a033a173c1a90fc505465f783c1089e310c3f183c902a205f40d08c1082a30f24036805b02a20654173444f8fc60f040ac8a1508e60a0e2dc879705060d9c0b2844f032a096c161875289c3154c62043c18fba05646228bef142a0f0461f8185188e31042ac87c50bde0d4433a854e87831f8c060800915660a0c1aac17d0a690a0e3db81770df61b620accbef08da308414181591886100c2998c2f078228520accc2109c2169c617835502b230fa2d3c5a7188230fc3f1826d0aa5169e08a87e284b7096c05d82fd02f513863f1817d07910ae613182b886ab13840be8a1506aa0ca41fd815b042a0532299c64108d913861e487e285072fbc62282830a6a2acc3ee846d09a237ec2798b7c850705f46208283188d0c160bb81790396091c2aa86630059077e0be817702f2072c12381de850711b43f18283086210dc61781770c6e0d3a141c7e3119600b2021c5b9008614cc182828309c2122c2d3473586ca252a134c45504d102c6007842701621992063c083001a1cd411a8427018e02fa2e5c08b052609b41fc85cb0b59090612085cb89b6246a081c5cb00e6201c2f284db020503a60bf845e817b03a405e47e18ea608fc0a647dd985e005c50a446d942a11b4239c017185d11b661e87dd187e) (q (ReplayFast.packedGroup 6 0xe4a2cdc9ef13da1cf44f44599843e31aa2c4cb87043a2e822a7c16b0e4e05b208cc0af017608ac151884a81e30ab408c80f10de219b22a3c005157512f621885c288b7001c6ee43358642116a0bfc15702fd0c76043831c84eb0cd42a340438506010a058c0b10b89034e26180d28107020c25e404d84ea01322a4c5dd0f6d14e612282c903b914ae42886928a471cac1dc84f707dd11ee3c88b16861f0c3c59a42e3811e1254171431d88aa252c06d872b08f60c746ce814e875f0ebc3dc4513802a28aa282cd9114b511a641b89ce813f113414980dd07f6027a05cc0b908d113be4e58d7914ad138e03f8bba89c3000406344db891e031e06383ea898300540448a4a89731c4401244b5802a27e2258c695004912be5e28041176d12a6044808b1a15129604380248907007443e447d802a29c222dc74108b6101469040b9815602e42384473803a1b5a236cd7908d311c42608146813704ec04d4461802a29e2225c01514ed112600480c0888b00744774443802a2962220cdfb13a510ee00a89fc886f00544fd441d803a22b2208c01514950fde23f8d7a87a70f4c10043e58436117c0b8820087a705c40ad41138cda044a1e6c3a906f905fe0b7817f0f510f0e1b2868a86f7006400a89e486af00743d0433589a214e2170cd91028d0b3609d810c85730064340427f802e289213bc015048300644ed4181830214d2103c38f152d07fe00a801913c1077e03f8bb2838f00544e74197968e0d744f3414980823502081c019040d031e1fd833480d7022c6bc4025804a01ac05e819f018e065c0a480750206071c1208b0f13b20d5c2ce4197804a0d0c035414983be01aa05ec02500d609b43bd80bd018e0f9420840c7804a01ac136877b0f9902f6012806b05720d0c346406b818e065c03580bd004a01d40a48129098a09040ff83f68483004c5108a17045a286a0ffcb1516162bbc24684270799071e50c8013161905260128197018e01d40948707160a11945fa40c7804a02f40358197038e07fc36d814903fa13a415080c683ff15a43bd81d703fd071e0cb80bd004a04a413b82cd1bbe0f0c3d5419780ea071c0cb82410206006c58a8b0f0f362c2a120c02500d609040cb81c7017a1314274827e8483065c0e38148832f071c05e802500d601d42b4817d0482065c22f82e11b222e142398b7a85c32dfc2578d9c848300943bd856903ae02f40ffc08b1af21ab40e7c0d70282120a0e3c0bd004a1e5c3a686f501821edc218800909be10541dc83c307a61e641b3824107f616bc0f680d9048e16641f48c4e832f2fdc5f68bf10f362fd2035c06b004a04a40cb8b070026283a0cbc025025219c41308089039e05641bd8178825315a40eb8259060e0c340fa8671055e06c2035c025017a01ac09481ff004a1fe41308089026b05ec0ea847d042504a601280bd00d601d42b4877b03ae065c0ca8129026a098460e8c0f182e1e6c60941358ef601d42b4817d03ae01ac1f18261183a306c6078c17074613a4170820d16ee088423f84a70e7e3062094cbf717d22fd45f6825d0f3602ec5f882a3109604a40d8406b80ea1e5c06087b709be00243428135183a306c5078aad182e17bc20a83d3038e0ee458382410c2a0f5403587b30d7d10562b4877b075e12fc06b831a826b1b7409a41ff83fe303a208c3f700260a8450e43f785422c421f8c013142d0f4e36587970f6e0f4c37343e58b721a9215cc08905710d0e036826d00be25343d384e7123109fe2308b7a8483189421d40c78a0a09fa05ec025017a0d0c0638c2d0566307c03a879b184d031e1a180bd004a09040cf80c686f717c40d342e7802e006c4ec40c780ea0c8c0634241817a01d412082e686a70fec3a94343817a0d4c03a834318ba01d41a2c48d07020d144aa4343886e06820e9c1d30f850c8e1d1832306860f941c04353817a01d41208c1f05cf1c7c6bb4241817a01d4173824085e705f41064135811204d2120c5b7185908b61d480d4841b175c14a84a8826b1fe412982610ce21c840ac81d501da11f405d822d041902f601280bd0482308c09a8c4905e630c41a9801b161615a42c48c4a85e702f41598024826b045409a4241817a077e0128153889a172a05ec075017a054c6118c49104e0e446184153817a01d40a98c2b18aa077c1c88c3883bf01d46158025008231643c78b1301c61dec06b84b482a702f4012807506f62fac61681530482307a0a9cc2517d630b401282f3181a309c2a985ef048e165c0ef859b1852117c218815286f701d41bbc08b11b1038e18d81d701c615a2179c1fb004907fe00d8b0682931f445f640bd829204d40a480bd004a01d40ff8c2b183e30b4120c51703f6303461383a30aaa19440e58aaf02ee37ec0be845f16f107fe0a480bd004a1f1c03a824103f607fc1c384a500ea022c33083fb143623541bd41ff8cc20fec0458c0f186a0fdc1fa847f0862175c13f81ff0059090661d8387094a28820d0c0171441052603a8149104e308a0a9c41d16f104d66188017142d040e3668b08818f006c58740bd97e20bcc5f5882b00e90146123802c804b01d406380251816014405e8103026a2ff43cd8c04826b2f9c6018a0d030a3014091c5ab0fe1040e0818c0b180e12341048b75091a00bc1f5838307f637da081c469181502f6028802517ce) (ReplayFast.packedGroup 6 0x9b4226873885c3007442042dd85c214041db809a859b005c515426f9092159400b879b14550976203840a83e316e4175417f802e213a092c2cb0249017e086817f00be09b427d417f8be209b416e83c882e716ec1f7410d826e05cc3ca810d013a04dc00a85b71515043604e8015026e02740b9817f03e2009400c810d04a205bc0fe83e50946182c5018d790d1a00b20f8c29d1b0d05fe54481f10d2a28242518a20821b16dc4f8409d813a04340bf8173026e1edc1d080d519f504360b9817f018200243cb809d026e0434009821d0f5a2dca0bfc10d013a05fc677818502e604dc3b0845f19ee2e8c213800d1bee0e0c70384b882ff02740868013026e07f42ce85b716e5043604e8a4302e604dc34a84c5004a128c503409d82e605fc3db83a1013a04dc12e80d5026e1bd43db83a1018200243a683650786004c1c08025166a11fc09d846d02190976262825c821b0434199425d82e602740bf8013018200243cb87b709be0e8437a813704de0f0c150825d004909be3d6813684bb1d341b28be516060ebc1618381066611fc166417f87fa027409b817f0026086c137845f040200940c2824704ba2cc43bb895482ff0ff40b981370b6e05fc5d243fd898a0ff40b9813703fa05fc2ce85b716050ff6009809c84a706142d5409d826e094c10d845f02960804101815d02fa091c125824f03c60ac40bc889b148a373c490853d026236c430d840107fa039c292809c84a704dc0b9817f0b6e28220bfc4a3096105ce0bf813702e6094c00a8041151612341f28a071bc61102129c01504a204dc32485b7008228246fd87ef13a905ce0bf86a702fe05cc00a817f04a205bc09b81fd14ca12340ff8a5f005a17a4218802504a6053c18fc255039105ce0bf8251026e05bc0c1801514ca297c246820d039605ca0bfc505066205fc020813703fa1a540f08025080a0c7c009848b1bf614dc3f78523159514de59a866d151d122e5d2848b15e50c7e522831f0cda2712282c33103fa28dc0bf8137198a004c59485050d2a0094291c68d12a9141609b8cc5146e1a54012801304aa25543f88b2908620da61b4814e897b15a40eb877b048e1ab409d8d8d00490cc64138330865b192c09d82fb0659122e4aa82530862053a198c331026e1a5426280250026122c5dd8bc1177e2bd4246830503ae0bca245c255073a11a63858568873b2d2c3408a908663298c52f813714ca1234182817d08ca08340eb89e082ff05fc198839d008204dc4338197173a37ec3f78ac4873b0cc40bf8cbf030616845ca88370a6a2af2198c17f104e28da18fc0411bf613cc4fb417f904e07f42ce813702fe004c291843112aa2d2a0bfc1fd0b3a27840bf89c914be0ea4328417f83fa16740bf8137098a1a54012801304aa2bd20bfc13713c2297c351817f04aa00920cbc21b00471014011417f898a27e209bc44f017228b400a844f0172065c0bf8c670f6e1e5c26f8137145a004c590821d8ad2075c36d877a832f113c05c8a2d002a113c05c8c7d145a319c31b817f00262c843bd8247193e065c08a8c9c832f12f4016417f889e02e4633844f017207f4516859d0c8d02e605c817f032e00542278a8514fe1e5c21887350d0a2a0a0cbc0b9002a02e42278a5b0ff60f4c1c4821b08d227fa05cc21d02fe113c0cb8331165e113c67483af018200243db83a10f2e1bd43a683650d2600941ce8333063e02e21cec75b05990cc60bf80c100121e5c3db8331073a15a41d78415897e04ec18d439d8f2e1edc26f86f506ca113c57d839d0a920ee410d83331b2610b42be85b90af20f1c3d287d50f9214dc3e943318742113c01284150d262db210ec44f043a209c65e432d893212ec085421d832e05fc2828827089e2d1c2b48409065a1aa40be848b02b6085410e8d450b7217943a986b906ce0cc2282c827032e113c2828b471a86351c2b481d702fa083434f87088a0b113c4138d48832f004c352417f832e0054227817f08be27fc28287ef08d1065e227819719c2113c6718a3d030a16843b08b9b19ca219c2d586211979128e0408d9c832f065c0fe859d0d4a004c2278b6516ce16843b08afb16d20034213833b070617b42518d9c832f1a94227819719c232f42fc835d089e16845cd82550ab62b0a0cbc1fd0d4a167400981968b3b15a40eb860704b20c340fa81f903620c6c09d82ae832f113c5b281970b3a2d9a352c44f147a1afc2278d910d491afe2278a3d14b6010435f85f88e3f1ab40bb44a3898a128a385c1d702761ab237cc2a703611afe22786bf13ce12b44ff82550d991afe2278a7f07521afc4b489ce8d3f113c52d8cbd18fa004c5a3856902fa117c5db82550d3d17e641385f88db7035c35646cd889e1b063f789ce8d7f37ec22786a5898a27fa2fcc025089e296c65e8013168e1dec2fc8d488d3f14d456b4663880e198a346c43103911a16128802c8d030e34017466d891a378a331c21f0e7918de2278c9a8c4b02ec30ac1d50c0d17b61e6870b06fd177e1d486928bbb0a7453d4285802a2992137c13104b9072606d865b050a0724137425d98da33c433c8a448233095c12e81188b33001c6d145898b12086c2cc43c78d0a0f1c1a745d982fa16aa2e9c38904f9148e291834e8b97004c51545b1843a011a2d3c21b026111e623c852e86ab0d54182439386c2))) (q (ReplayFast.packedGroup 6 0x341c0cf810c88830be412f84411b3a00940828d0319fe1e6c67e444184be367469a801714c9105617c825f082a37ec2738c6f097a321220ac25f04de367463c42f985f2097a1eac48b18e90ece1378c888687341c3cd8cfe865b140404d42f984aa11a212fc6dd04be075c0bb817d02de12e40cf832d004a0d0c1d982f917ba347c2568c9a85f30194178809d05f10ece01283b307aa2ebc5ea810d171d0f561ea8d170d42340a1eac4ad020a328a1d9c1d702ee05f403283b30d2a2f6c5ec849104190ece25687670d2a0ecc68d43438dba097c6bc84e6865b0a9c196425f868609040cf802504be0f1c5ee84ad1a3d0f1e2b4817d03ae0bc42568bc517be0ad45e842f19a4a348c3b3820c84bf0d0c012819f04820bc412f84ad17922f8c3ba8be084bf097c68742f186861dec1238025078e11041ea841505e111060cf868f179a2f3c3cf85d6882b36341eac64317b509061378240878f01941a183d5004a0f1c24781d7033e15a40be8d7b095a083468843d580ca00941e3848f1af612b468943c7804a0bfc248819f0767075c2b484ad02fa083468c436d8ad634221a1c1d70f0e04ec03083d5076613dc26f814e85ff12b468d42f997a2117c68a42f18f362eaa16ec01714f509de00b8a8484bf34a46938775182d090616e8c8a83f711e42984153802e2952092c5070b7e0db417840cd8a020edc4b5406582a60334227806518c6033422781530f41019606681fb00c9033606682f9019a019436e8b21193e32441d4841f0d262fc2066c0cd02de049412040cd80ca022413b825f024a0d0c012806508f61a2c338826102f203340ac4277867a049612f8343004a1c1c09286950a09049613b825f06860094383807100ca1dac0448d7904d201941e3801513ea270c518811701f617bc14a8725024a084213bc06504ee0bfc36e849718d90bfe36e8c6484ef019436e8c6d18ca02246bc84fa84bf110413b825f05fe1b3c246841508e1097e03282ad011a0cb41a141bd855a023410886550e2a097c0de42fb85f60d8a238c46515e109de220827700ca02346bc82ad011a04ec339810b05960a92220c471088231b424b8c6488e301942208c6d011a35e427d8c648883019420fc2ad011a1e0220ac0190d422c6a0dec22f0e9207440de86ee872b0a542eb434385ba099442a42dd84ca019436e82d48063022c018426d811609b2120c471048109d620280c480cb0994032844f14520e541328065089e28a43f3826500ca113c647827518f2321c166873317d909d61328065089e31c41668275089e323c5f68c8709260a7407d8b8a859b113c01d427580d62ada032c27505c209d420a80650e0e1974220802505ba004c2f482cc85bb00942f4834316450b361a18a3084eb1054032841f05ba31d45c48c7304ea28943d6812905990b7620f841500ca1c1c012848b05ba041428284bb002a125a282cb8d0d8631ea245c13719210b760328415004a1c1c20f848b02520b7227dc6811569122e14e83c30916147c5c644e7825208743cb42dd8b6e0b72245c3c3192a175c0218c96883f10540328c9f17222fdc20f8c85080a146464c441f993e2fdc64c83c302521db220ac2651716323c644806517da1a6c63c826518e22e2c6478c8900ca2fb42488c87082a2adc00480c6882b09946478c8901b7124434c4065883e10540328c7517120b8406d82758d4231ba06dca25059a11b42344065883e105409b806504ea12ec009848b083e105403282750eda04dc4aa8431029e1ed406d449782be318213ac0ef04ea04dc24b84e709f608b44ed44fb80262c6c3508af089cf075c2e884b8897727d43508a26897315a42ce819507f9125e09b8c850d422e4213ac01104e9110622084718026122a13ac2750005019620a841f00ca00240778d790bfe12dc09b446d801203042ce406580ca1db4238846d1385122e00a8b1688e301943b6846d002a2ad2236c681026d019609b846d00ca1a044e14065826e004c03286811519019609b81d70ad20ebc25f85a500c911b6519846900262c9220fc41504ca2e2c644841f0d4231e220fc26514520e54077841f0d6635e220fca29002611a458e4415883e10545c68c9109e631ea20ac415067911061208a22882b105416e442f8e6a0c7220ac41f075e1054214c009015510560eb841502ed107e1328c86872b0054631433986721b7c1ca8409083d0d8e25d8498867b172c58f42e186c6289216acb1d002628a2166c01518bd09963ed8153859a054c047826f03f60b6421440b79ade024415681a302761c54325810b016e125438982cb03a21b8a0a9c15304ca0b8213fc2ad03461c5429c426582a609bc04782650122098442986550c5e10bc16a80d9087a03b20a9c7450dba023a01dc03b08d1023e3ed808f05b20b32047c08f0fe5028e0eb871e807704ec05580a306360f5401d83b3092e11c2047c17f04de023c012874509d2075c2b4877b048e022c6bc86ad04fe035c6c686ed08822e42047c74504de023c19e815288831c0465241539af2054a205c403091104ce27b84df09ce04ca200c3a3044509be13787da87fb1fe431242dd94560054632418789ee03b20a9c1d705ba1e1c09d8061030e1ec2059c153016602aa036c44d00da00c4398875c816f212c05b810a81671134059829285d70f6c31382d684db) (q (ReplayFast.packedGroup 6 0xf402f82a104b50116022803d00db017c00b89de808b00f41738141007a02f400d88c700360a740e980851b0a005c4f6804500da11fc2eb89ee84b7005c4f641d3832a35ec2478318832b005c4f24141828200f402f80b2828302f401e801b002e169c4ec40bd807a006c00b89f08167005c4eb405f803600f601e82d5007a0b8402f80b30b6e04da059c03d0679017e32e803d807a1b1401e805f017a02cc5a68141010a382c2518a930a662d0a0a0c025169a2d5c7058a9301c70e3413e40b3807a017c05940bd807a017c0598b4d16ae2d3c2468d911aee2d0a059c4c515ed017e02f803d016602f40a08e0b0282004c4e580e30946059652b871d14d5038e012849301c5050600984c513f5017e01e805f01661dcc01e848d028102ce01e80b2822b1a044e540cd895e13445d94037836e0e3c01b40bd807a017a04ecd9113f5017e0098a6e807b017c01e8b411672113c2db8b3a80bf017c227803d06b1017e01e805f013a004c527409d845a178202fc03d0026295201ec0bd007a017c01e816f06362d7202fc05f16b900f6066809d050604540e982cd02ca16e41a48367069600f41a8819506520d4c12d42cd822a13cc020810d16c22be41828dfb02fa14d454a41d3854213cc02081d3160219b46fd8a9c850705bc18d8b62813b033404e8115889e04dc5ac409d813a045416682830d061f8c5a242cd821a2d1437a84c515f104560b782ff06362d1204ec16f16962d8c17f804301390336227805f16b22d8c4f28b5b054213145af8af9019a013c5a240cd884e128c012829d0922175205ec0cd017a004c0b7831b14e902f606680bd002605bc166831b0686045453c4343889e010453884f313fa37ec1aa89cc859b05bc18d8a7a817b0b34009816f017a2962066c44f068604dc0664343859a0d74009834286bb0d74009804109e6017c53989fd1bf6164c4e6435d8026017c52c404f830a0d7402742cd859a1e5c3db84df0862113c17f83b900861e641b3810d07f616bc1f484791ab616546af42cd80260b341a1c05f14e90b3602f8a7b14e6154c262824713fa36341664331801210aa18dc11501390bfe22786f50f2e1edc21686e685e729342688a46859b128c01241d385422d7a0a9c0131699050600980e388ca29aa066c01314e102f6159809c8167004c533408f810202cc01dc08f0102113c0668d131a22343c63880bd0076075c012849305e615a2066c0cd011e02f40e98025092635ec46040cd82a6023e040808b01c605040eb808f0102113c0bd80cd0ad2091c1668dfb02fa117c3cf82048283050407141d3859a02020a0c08103ae023c0bd8247059a00940668dfb1b1a12b417f40cd8102074c0eb82cd02f6113c06680a30282035c24f83f885ff005c50442f187ee0112082c3a30aa9023e040844f011e041464741cf80ca322a082c081089e00ec0828024817b020405e808b01c70204227877b01c600ec0e740bd8ef6091c040844f059a02f41b6844f05e236346a942f1802e1774102426f8a8605f41a8821d8aae14c2094c065192503be00b8a50810308740448081043a0bc402082ff01de04a41378d0082531d3409442ff81020bc40eb83d502ee05f410e8041004a0bfc680846d0a6a128217fc08105e20f5410e8137095a1352178c081043a0bc46928d0b082a129a178c081076608741788105033e01fc1e38d6484df04dc0208d3684bf019464d4241802e29c2040c21d011202043bd824704820874268825f004a1c2417f8469033e15a40be81d709a209bc681820d1a0909be268833104dd0bfe6378d8d190909660328c808483020410e874d03ae15a4094825903f207d418d81070361077e0328ca281030874044821d09a209040408cfd0686340a040c241043a134404082ff18f212b40ef42ff843a134413282ff088212b42714441856a129217fc265043a1344137c4ad0a290206120821d09a211042688c85004a02042568bc08483087400082ff0482342425b8d128483090410e82ff08e21294256829d033e09ba238c21d095a18ca17fc21d05e20bfc3b3847109c2067c3ba8d1888e334a43218d1a85ff0bc410e82ff0922138417882ff0482169c10e85fd0c3a067c30f42ff85e2090410e82ff091e12b46bd863885ff0bfc30142f9800212da178c4a504390906120821c84df01fc3188691179212442eb425f810e0872120c24104de024c35e421d85f2087412f802508e2075c36e877b0ad211e4123817d033e11ec09b82f11a3d11ee6c68d1488f3358409b8d2488e3087412f86dd07a9097e10e82f904be009436e8dfb0ef63674123847108f2363468544799b1a1052238cd571aca3584576877f1a91105668f82b51a29087636e841508f20be4238802504be37ec0eb856902fa067c10e834d06a2170c23d8491020a34641068d1688f71bac575447985f211c412f8dfb082a1b7410e84790b8600940828c7288f3170c64c44718dba105417c825f03ae37ec0bd8177004a091c0be8471033e11e4347847b091608346c68d0e89173634688447b9aee354a23cc4790eea133429a8ae888f3133429a8aea88e31c1c1378c711916323c14e85d7033e323220ac6dd0829110669a8d3f0c86353220ac2f904be10542208dfb004a11c42b484e702fa041429a8acc88e30be4220825f082a37ec27384699a7e) (ReplayFast.packedGroup 6 0x90c278805d14ce1edc43240a1814234da029c1c11a2a33fc2038659042a152c68d404d8092013402986a10ec9014e013801d009a115c0e0807b1b2e05bc08d86590316142427e871b048613c40e1805d10ca1edc45f404d90b20124013804d043e039c02984070a7a001c104848f04e5014e0248027003a013410f80e7080e365c03d81c1000e05bc08d86590316142417f82430596014c6bc838310ca1c44060853d0d61039e00380a100063524098851681430704003807b1b2e05bc08d865909fa21940608482809b05bc6cb807b0092009c00e804d080e028429e8d06814301ec0248027000e08aa026c1c1000e342c680811b0cb2142427e8865024a03c2013c04d08960124013804d08861034050801508162732050c48915c90136013804d0092005454089d114c201b62028674809b01b4013801d00920284026838d0e020df412883a110b2351c4a68d2c814301ec00a8a4d0d42291a036c027003a012403d8d9703de028442c8ad6804f009c225801d004e01b4024847d01430054203821f041219ec380857509920944124845d077a10e431680e680db01ec20880278092009c00780151502136c0558a1c804f01b4024801d004e0284026c407043e082433d838d0e0215d4240848706fa094400a81710c1a11740a583bd0b8e0cfc026855d0a4102861c6870106fa094400a83a114d225345414027809201b400781c709b6009a036c01500f6012452684070a7a2952013c4070a7a087c10487011b06120412680a10aee0afc013811c80930b340368007009101b6036844f003a22fa036c2070426365c143821f089e08041238251003a0a441aa85b300da34ca148c44f00da2b82143c00f0091084e143844f003a00541094287801e3772092c00f024a0d9419b4273815630b2119c64f16f108ae00a8a4d096e2952109ca5710b229b2103c44f03ef01ec20e41ef95422b443508acc82d3001c17340f190521b2c3ef819902d207dc0fd40c384661b44061816c80f701ec078808906ce08cc430821105520a8c05d82870b82025417740f180f608cc0f780f109a20844151805b04660844103886081e307bc078847d00f608cc0788599034600544e78a850ba6285a103c75f012a0f1427f873a83df01ec11980f102de05ac478844302de01ec119816b0b3200540ecca650d0227220b5c00f0cb21c0c061c54f0522025a05ac4f509ba030c04640a9825e081c195407b816a365c03d80a902d6006400a837b137a19b44f8416b816a03c408140b59b2e01ec05480f1016a0f5400a816b0e3227342058a7682d701d40f78389138102d66cb807b1b2e0ab437886728153365c05a807b8de2070400385990a12046c1ae804b03f202ec154871b03b20bb41af807b0426140405440b582d602d46cb80f104561c241f587c1002a29644e480e314c908ae3788d97055a19cc0ff41ef80ea00bc510416b81e223c40788d97001e00740f7816b076608ac00780f10fca353c56e8d8b1bda1a3a0f7cd9702de07bc1b6859883df03c40f782730cb10236156808c83df03c40b783c700aa21940f786ef07ab005453889cf150a038c50b408d811a04421e3c0f104e706cc00a82728457166408d81c104561d3c1ae82a900961c6c0ec86888767141c1b5833686db08ac007811b038221940fc835d00950da600b89f886b3365c1ab4147828e13fc0a74357803a10da178c015137d0ba62488074844b365c25a419b802a27fa0b5c225033605aa152c51b0a3a0cea078c44f06ae0bc415282ad01e21c5417480bb03761bbc0e88270854b08ac15242f1803a0bc40078155042a024421083fb0e460d5c2278d9706b230dc5e58d8915bd0d66048842107f6113c1b6844f012210841fd836906b10db62a58c3a86d336242bb85db15c50bc622782f111bd0d9e0dd81990ded0bc600e835705e2113c1b3801508e6174c5374367889e1df21aec007055a1bc428486550e360bfc17680ba856f0adc2ba435997961e742bb4357812202921aacb7b00da30e21a9caa70a162b9a1a1c0ab13e50cf60558a128673003c215432d881a078218dc45512960da418e4319865a051a182c09b07b60b5a11bc9df002e2cda01fc561007e0f8205fc00b046e02fa17fc1bb02d207bc0d842f1889e23ba166c01d05990bae327807485cf07140b442e1889e0d5a16ac71112b61462166c44f0dad0a865498b0901c62d5a075c44f04e102ce0598880817f03ac05f429b803a1ba214bc409087e0ebc07f42838156283a139c9cf15022a1435a8a7084e300640f541a5803200544f840b18b8a1b9405881f50349074e0048338839f0c8444b4149889e05220d3c0810f510656227842c8317003c288417f810e140a09ac44f07a9043628382ea81e3023407840bd84ca073a05cc157021902ce0ab80b8816308f4058409f8102319a022c1570089023e047803c807700ec01e4081810200f2036c08b013d017e02f803d04e5017e00c8791007b00f420f803d0112098433881790e4205642f881a704c21fe409a403d808a05fc01e4045807a01b4059805f017a00f40228195002e27844f8888f112605bc4f582f113ae086c35d845f0402057414d829703c609c41c8818a832b005c4f389e113d627c424684008167017c0ca803c808b02cc25180448167017c01e84c50165050600b859a817b)))) (q (q (ReplayFast.packedGroup 6 0xf040af8ce280630214018858b023a04fc4a1893f19a6255429e8459005e03541c58385074e171a09fc1570746190c3288025010e1e6c6bc8aca823b04744a1893f19a632e424689550a7a0e1c1ff8327067e088a08ec1570c86009408e83231989047624689550a7a062439b837f086210d4219893d12762ca41c583850cb6091c32487830ced00c608e8031027e005c664413f947a00c60ab808b089a0a4c01886ed07f6106c23f85891af6334c2a58cce823b047409f82db0cc20634664413f802e32e208eca370cc20fec14982d9199102160ab803b010a32ac6588cb5023a28d465b844f195a12340ab8955086204fc6538797195e108c23a81cb041904fe2278cad091a1a846f184250a8e2e4a08ec1570076021447141058622331a042c1570076021405c8a3b020a04746c88b988257004c596411d8436168422f815d0406335c0be81b3052a0d9436c81b10df60d2a082c0b902ae00ec2278cd5147632ec0cb8b99106e040e5608cbb14761bfc02781b70a6a1bac1378cd6810b055c01d808519a2055c01d811c810b055c01d8085020604146c88b96820b086c0ae8cd3036e169c55f86af1af1040e6c88103173e086c0ae8cf5036e169c563860f1af1040e08183e30036366423f810517322cb410d8203052a192c2b841058f36037a081c1031732335410d815d011606dc6bc8ac082070e8c0ab8103173633a432885a7158610a4012410380d6040c10d813e8207080c0ae8295036606c40e58105036e2b2a042c15700760214081814b198e2e5c10d845f0402092c49f8943040632e40ae82b1049e078c197812b02fa334c3c783870bde0734193859f0aa20d4410e8cca829705c416c893d12762e5410d845f0402080c0ae81e30496093c158832f0256006c66281cd020902160ab803b012602146668cd9198233d42698387031209f456384cb1bf502160ab803b029605ac6638cb9199202142998837157d05ae0ab803b110601fc6fd816a82e3005c51d414b82ae00ec0a58cc71972334c3c7871912aa2cac0128431063d05ae0ab803b02d61dfc3d1416b80760c420a5c01714760d1c51b413f802e27da092c0131481047600b8a42821f03d4086c1e71655041e4418cb88207223466640f199a6037e00b8a44812f004c51e407b804e32146c881de80df1234174406789ae03fc08683d080c3009c170405d98261344606405583a2019a013c0271b2e10ec030805d000e009c02a84250449017602a8061004e365c02e80150fde27e2030c055004e003c2278d97002a0d0c26d89fe80bb365c178405586b2009e013807b00ba040c02a806104a201bc3f5859880df0174227810300aa00544e68a71019e2962030c44f1a2a13cc67f4055801e009c08e82510206005453d80ab1b1a01d2013c103004e01540b580f108c1015602a810300ba113c01380610a7e01740138455029501865748d5f019e34f202acd9700ba009c0b7800f00aa16640b980ab00950156081846100ba040c01387e5001e365c0b7809706f6003c11d82a504720ebc00182971ba2015406f826b00de0bfc05d405583a2043c02a81b1097e041c030410f837606b405d813f021d047603d841102070174081817103360662078c59901e20c1c2dc811d024a1c6a0cdc0270b3205cc00a8599042a001c2128a650c9e04c45084199802a017408187e503321a843664199889e062e4e48a5b0d0229920b9c39308d615f4363417180ba040c03d8015089e293435087e5148d05b620481708207040c0b5c0271b2e05bc0b94103802a040a06fc94d08aa16442d681ed05ea037a081c05d089e040c53e86a114ba003c05586951431040e02e816d02de009c0b581030d42062c1c686810e22288443681d88317272400784db01562702081c44f004e159c4e788ab114e2a0c1c68251040a0dfc0818201052a11fc10b82190c9629fc50b866f09d6038c2428299036a23720b5c94d08aa0e842c885bb07de003c0b5857d07ce0cea0b6c0271b2e05bc0b681738c9e012e00381c10b32046c11d886503f2012a0b8c2c303a505b602e844f002a01ec4e38a4d071a1a841bf8a47091e003c141414b82e60d6a092c2ed05f9047614081f0812f05b404b854e81e3001c42f81c502d205b40cc878c80bb09c40fb805d004e166411d850903a21c6c14a82150405017623980f1003a01743be8389065600542028a6881e3007402e877d071203c202ec05d088903c60458844814302842448463080a3562050c35315c9025e2de809680f306fc03c405d88e6017400e8015001e136c19e405d850e120a024c0070091009e6cb80f1004e01ec050805d17562f5c5ed846705d501766cb802701e205bc03d805d00a60284003811d084a2ef41198467178104765d884b3174d014e0e0811b0726196434e84fd00a62192078cd97004e0284078811d17ae2a9c2058bb4823b005450284b313f103c66cb80270876009c00780a10006136c00a860a8143365c02e844f004e066a02ec02706b1014e22781250d950136147816680931664284820a804f01240138007009a014c6ae805d1a761344001405380f60124026802700a60284073c4d1014902862068d15043e152c6b0405380f60124026802700a6028402e825d1a7d017600e804d004e070403d8d9702de046c32c818b0a1213f438d801506f6) (q (ReplayFast.packedGroup 6 0xe0c31d86650382166426c823b024d016e02d826919cd016e671803101623004674805b003d02c6674801f0c8a02ae1a8834d09da195202dc19b04f901461c382f6808f1bbc0f98530808723e4021803118d6365c5d08047180e33e40218cb3089e339400f848f006231ac098829d042a03ec2cc8ac8808f010c227803118d6365c00f80ab001e330c37986608087010c60382ad11e6333c22781250282192c17d817e808729040238a410086007c34a8ce4808f113c021c017199d007e0d680470086319400f8030808f007c0588cbb008e336c065803118c9011e66b801f1956011c63287611475011e0588cbb001e011c6c78b98808f007c655821f0412101c2bb82030b9e337a00fc04718ca010c00f4047820a02c465d8d911732011c66b80510442336c02d8ac1023e28ea028c1b5008f02c465d874d04d233742248797158210c40238215041e33640288cde8163041405880bf00863194190810309a237ea05fc0c5080602fc66d40c599ae031451d40bf99ae28ec06280d518ca13441fd84051732002c05f40b189e62e62021c1ab19aa039c56080b11976010c66d81bb019e2e62073c14501ce32ea0a2c0070289039e0d580e719a9010e0d68043173205b435b8cc682db010c1968b98808706b402181048197032c31181ab19aa032c32b85f719bd053611786728163003c0a2405b8012000c02d8cab0162052c63240b1829a02c4043804a829b00240a2c0c10209016e6bc81fd0c45010e6c886411975007e021808919ae32ec02d8cdb003e002c5cc8a3b029a09d466a405b835a159c65d8cd70806051402d81e102d9051610a873d19ba09a40a28cc683770414005842519761bd405841b599ae19e451d404399ae010c66d8cd90ab2337c2ed84eb0ea215020d6ccd50357113c082419b870e33520ccc199198e0ea4666419987560e9466c419780620994631418d836605720c4c0271479060e0c981ab10d105ce2af837282e30c2c2e4834c82ab0b7c30983b909ee1f2c1f7414182822ca4596838706fa0c9c1d0835106820d2c5954141965a04345978b3502821a045474141801204345978b35096e2cb208fc1b70d2d02fe05f823d0a9d046600b817281d70de408c80eb0219046608f844f007a095c08c819303f605041b983f307ba0b141b841418f0a11442af411f889e047c138810c823f09ec01e8171001e055410a809108420fec08c811f089e0adc01e8171001e0554048842107f6085408c814082e3060c086803d0232047c0b8818904f208c40c6829f002e0ca420689d6831b0f2c0b841898306098408641718306043408c811f0122113c5a18b5716a20624123826316aa19a4218817107f211fc19241898232047c01e844f04f208c44f18af7081a031208cc03d012204644304183889e07aa0b9c44f13c627a44f0839113c9047e0b989ed023e020400a8b32823f047c007818301562c420c1c11f001e2d7c0b984db16d105ce227825b16a5047e0f28b4904b62d4c2278b69023e096c5a9844f16d200f45a484d11b49047e08f81e082e30a544258853042a091c2b985cd0b2d0436227810c81870644061414d889e0532070c4050c7d01a622780690101013606c80e111d20a2c026416d99b632ec66e82bb198d054e00b815282d718ac2fa872882d3001c382831502d1053600b8cc6813b027452b414b83fa003209fc1910fe904ae0db8abe823b019463440c38cfa059a047c01b13c9021604786dd0079013e00a804f06ca1d341a58d79074219444ea404f802a29ea022ca651b222822021c00f018500c60428031033e0112018c00d1956010c55d8cb1009e329c018844f195a06dc3378caf0f5a32da021c00d009e329c0428031146a00240608043196632bc33c801304422c9c5c98409075e103c0e94043801a32ac0278ca7010a00c451a844f195a32c40ab8043195e32dc29e82530ef1013e00680311956113c656815f196d00c6471800d810a00c40278cd9001a2e7c67a821b089e338c0ab86a119820474021876919e5047630c845e801b013c018811d001a024c3088002823b33042278ce319b2057c67a404f810a00c4027812b02ae04fc08e814b008606543cb83010f6d052e0a5801315e61684598411d8e6a0ebc0ab814d02d6074c0b683fb0b12047433c854b19e105ae0b585a1030a14d454f416b973a2b1410d8046829b0ebc0ab813f147627dc522825d0d0204740b689c4829728ec4ee822d148904ae6c8804f806202140ab804f029605340958b95043633142a5853f198504ae0ab813f02d604ac0af830e82d7055c09f816b0a320c6c012414d889e0fec379814d0fc216e414483130bd505ae66f8b99043604c418d80748297055c09f814b198a32ec41b8897005d052e41b814a825704ac51d414b82ae04fc0a581cf02d60d2433f416b8fde2b2c2d18ac882972b042d88cdb06920d2c091c3510dd5013e0ab8031027e048c0a5816b009e28ec35089f682d7335c3508b9c8247055c65d8cbf0306048c662414b82ae00c409f88370296164c66b866d19e1052e5608ac510ce271209fc44f026e335208ec1570b1233b433c8a40806300c466380310621035666b804f147500c60188cf5010a0354660811d19c61a0456380091af2136c307411d99ea022c22682930dda0fec355854b19e503560188cf5010a) (ReplayFast.packedGroup 6 0x14d2001c001000500d601a8c0b003e032c67480df0786334a01ac0f1148a007c0198acb071a004c1be81410742026a019c0011af100ae006802b001a007c0008003023a00143f78ab480570004001800b003e19842028066801b007c22780e719790006045800d000200ac01380350af600cc28b403580560004006807f011600d400e84ae806b00ac013800d011600d40208846806b00d4044808b001a2204015403584360f4c01540338a5214ec10d81311a9100ae015808b001a000465e804110310006000800d0056022c40c8001001a022c2414001801a0004060808b0066009c04480351a3a04dc6ac4035801a02240198027026a0034015807f011602241cf80b31a2a086c5e840338056007c00080c1011600340158089147a021c60080e50a4e338403f804901622b0c6718033022e008601080348093012c029400d809200ac00f8001010e00340458571018d01260138049010e12c4260802700fe0174028851280bb021c0798695009101461f2843a801b0124006808b09a2021c38484d10ada110a006c02b09a20224043800d17f50126268802b0092041c024802b003e03ac0284049803a0122028c049003a00ac04388e480930124043802b01e62ff2024c4d1005601fc0458089009233f40668cb9004e34d42d38c78809301fc02480eb190e1b245e1821b0262354a024c02b004e024400f402b80a2022c0408001061201fc044807500ba00ac050804901a2036403480db0026000418486050bbe29ca06dcafd16de2cf406d8a9881b30124044807f01b22bfc5b88b3f01b62a6a06cc01301d629d2068c08b0102000418480d900d20af202ec05d011601d40688d57095229a46c6824700261dec5a740d180ba022c0288075010201fc00080d10922136c1f586c91786101c14e8d5101f6041456d40d18002136c6a9407580ba021c04480d10bc618c46078075186e09743584075810e022c04080d100ba178c0828ab10d621a0403a40d180a2022c04080010612021c01580a101a22c3c0348b0c81a3021c045808100020c24068807505f20fc2068cc5b00d2315a024c08b010201fc044810500910286045808103ae1dec0ed80d1031e028c2cc82c10e350176028808b0142017416e80eb04ed0176045805d048201fc050805d002e022452589fd0a3e17dc53b405d81420ad402e80a10926138402840a1810e01d4043808b034201440008017096e285a02ec017011629fa028c0e1010e022404580a100ba01446808cfd0d2a33fa070c0890116028400b82f28143040c028c04109a2022c0408001061201446aa8d4f0c6a1912028c08b01020004268830900a21d0c16d8d5880a3022c04080010612134403f8635065201445e880e1020a0282081c0870116040c03f810b021a307c0668d2d1a5616a4698410d8002022c04083090206042c0868529029235142da8d42821b00040a8808b0102055c184816f00fe04345da874b1a7a198c69d410d80fe021c2b686950a1e2de461286630ec5042e0458081020a021c0858c1f1a5a34ac569838d0e21042e0458081020a01fc043870902120dfc2b6838d15ad042603a8bb515aa1a6469f4103802e040a082c61502d1040e045808714b6284452f864314b103f60df86f880d301a42ec802a81eb27fc1cb8a8081e7009c01240eb891e1382073ccc501d6039c65c40eb87c613942b6400d801a3312073c79b1981003600f800d18c2329c07386090b31039e44b8710801b003465340e5889e04dc65640d996ca004c53e40918e320b5465c406b808602440358cb88123024442c8b96812302446fd40d381a60356631814b1951034e0e0845b01a632e432c850909d2334c12180d505960e0c26c40d3870e032606a8cd2817f027c2278c62817b34345678cfd1a1215fc2ad409b85ae0d2c1ef809a815b29dc3f789d080fb004c0b289ca80e7009c6c8824480c7018c05c40679aee113c5cd848d1749018e32f894c80b31634297405580aa022c376405580c601641138055083213a4227843d00ce13d427c84d701e600c405e80d30736194c08d4067844e018c033805900aa113c1eb80ff01160f3c39f8339015a0c1401d810d003e006c0cc8651157d019e04581e880c7016411380550832113c332803b032d0166033801d01161cfc0b780c908320fd4223843108fe13a40138331089e089c02a80bf00e6009424f805906d60edc38b85810b0e16bc11f830d019e01f4031812d01b20a7407e40d99a1e1654688406782de032420c808b07ea10f4223873f004e015417180ff00ce0dac19983d90a5a1c342e0819d03ea0c3406c849b0b0d032620c808b07ea111c198873f044e0a34064805907761d54168817f03b90366300875503b9035613e8bfc819f0b2416081dc80b301cc02c87d90eb101660d784c305a501560678419045e01541f980e508de160430b833280ab033c11484190dfa11fc048833909d203b402a885301b20a54096810901fa009202ac0cf083203940d486fd09ae08a42748091066208bc326833900b2035c0858055093d0316062801e80ab113c1db805501ea03aa067c4190dfa161c3aa884a817f02fc20c808b05260ce40d4803a817f02fc065c44f01e1031655f8b971ada318a05fc44f053502c600f8383033632f433283fb071a2b0c2cc80b1042a33a42a580428163))) (q (q (ReplayFast.packedGroup 6 0x1c007801f002600fc006856902ce08540bc8247002e09b40144017889e080405e801b046d003601a8303007e00ac0058013089e003c0038039015e064c00681d702ea00c400b8021009a04f401180ff0242125402b4023887a01a40a14017801600340ba81d7005600d401f804100720a9c0268075030e241a006c02b001e008c0058193007e004c227801f000e00e40d8829502f6091c10280bd01de005c0068a4709a6271a01ac03f0082002c01580af017607540d882e5014d008e01f8035004500fe020800b005602bc02840358082002c01580af0be608ec1674023802600ac00580410072060c011826d00cd008e020802b0072004c02980ed001602bc0c18167089e003c00385850b06105c04a81b103ae05d401880ff088e0162010c44f007e113c01a807d0541004e009801f801600ac05782570de202ec0ea82a9020205840d840138086008400f802b001e001c0118013073a2d1a011c021002e002c0eb8043005602bc0118561003e003c00380a302d60bd4384807100ba016c6978d430b6e353202ecad91a96038c612405b8ab20e0443b854d0f79010e010801f001600ac0078007007233fc0098b45014604ec3848108804700ac02d800a8043007c015800f000e062c52c401f803e008401580070046010c3508a6905b229fa021ca670d6e29c2011c02309e629c2011c4f30d81007e005802b000e00e401181d710d2010c0bb817b0be60584123801f03620a5417282af058e067c051875f01ae0d341a88205066a0ca2021c00b0056008c0eb88690042010c00b8d4f10ce3552021c405002e002c01581d7000e02bc0b5868f07d500a6005802b0052010a011c021001600ac0078007007202bc009805d027e0acc035824704ce008c05d8043042a06fc16f815502e2018a035c02b001e002c159813f000e00e446480a702f20b7c0aa8171037e058c031c507062e161409781e10151008e0118201167501760098017169e1a840a94021801600ac010805b832600a41e48042804300ac00780070072008402d805d06d22eca02ec0390056001c007802100b6055c02e8063154a0b6c4df406389a60e2428686d480432f4c5da8aa7004227f202dc00b0056003c003803900b62edc5518bbb17720e3447d83cd0d2a06cc57a801f16f1016e1c3802b000e00e43f78aa90a1a26fa021c02b0016064c057805b03f6010c2b140298052030a02ecbc7002e280202dc00b005602bc0c9807907f9010e28383dd02e50106005813f005500fe0a9808f14cd00e66cb802a806b006c08c4031873201dc09c803e80570214005402980821634369837280430e3c286401f815e075c07e80c3055500365258cff076a2eaa005c00b001a007c1a28034801b01ac40b800b8042007c014800d004a1a54005400d80520084005800d0056128c08e400d8062007c0058039001a00d41c3801f005e00a201cc029008600e4044801e8087128c01989c50026050454f8029006a0ab40dc8043029a01b201cc38d003d00a6035801f005200e4019838d158500e603585fb006a008403580290066007c00580e5006e09f46004037855a026c325817f07620d8a014c01f0042002c072806b013e016c0064021801601740358157005600846cb8b9a8043055c014801f00d6018c561805d001a066c0498097028206246f1837d08fe0e8418c8c01022e0082014c05d0055002e0058bfd010e00a46318031055a068c025822f006e1bbc0e8810e806f08540c640298052017401b400b80d6332400f8091005200dc0058033018900a60058b9700d63324350801e8017007c6c88cb9070e007c0648d911972007c12a8abf0072002c6318a390052156a01cc08b1b2232e412a8abf003e0e2404c8c63025600e204cc08b1b2232e400f8255157e0e2404385c5036600e2045c087046a08f406a4087803e021c55f838d003e01ac6648089805e00d2043c04300d6332400f80331972021c5fe82550d422e5a043c4c7003d01ae00f844f010e022402a808b157e01ac069408b811201740448087089e022c2748b968117021c1f180bf0112015424e80428113113c0438cb906ee007a043c01f010e2234044808b004a0ad401a408b803602dc0a04089889e065c043c087002e000c0078a36810f007c00b806309a62712000c00102650136000804c81030004089407f800213ba03ac00102b100e6000803880db00041084069800211da033c0010b1d018e00080a480b3000406e405780020442010c021064d014e00084130b0a11bc1fa405182c206fc08080ba8083064402c4037801a32e201ac0cb003e33a401a806718d900d60208037006a36445d24041806600da01ac093006a0c3c67483eb07d211fc2b88431028d00d60ab803719d2101c0218a45006a33c407b8185013219e201bccc519d2007c01b805718d900de020803709a6007a020cacb00a203c201bccd3089e33a40208ba5080a00da020ccd3008232dc00f838900c501060008cd3089e33a40208043046a084402982ad1815019e02b8cc500bb003c0014057800202945658003001601b45d2403799a6113c01b404199a6113c67484030081014e0288acb003e0e243884051889e33a40f08001089e33a42028dfb1749012e000870e8093015c02f403b8076072201ec03d04fd0106669803783c233a2014c0370052) (ReplayFast.packedGroup 5 0xa601380250d160dea000c0310026001c0008003001200a402787970862008401b806f07d900a60108031002600040018009000e00dc01c8029000e009c25840398026001c6c88005004e04a403d80650d022ae2014c00f14e606044e640018066001c0d28d91005200ec0008038807700a400383b90073009c012834f08621a1a014c00702de0ab40d18029019e0ee4040834f01ae1952014c00702de0ab40d180cf016a0202009c031000e009c0098025004219540d18215055a012c00380271b22097c0058039045e00ec1b2815b02fa00a40ae403b8042009c00a81a702b500e601080271b22097c0b7819500e60c342b186e10db200e2009c013006100e600a8021034e1f3c54040138042000c00480071b22009c12f8013001e273c0d38534802700840018009000e009c6c8825f009e14ac538872d15c900460798006800b003c0028039007a00840088007004e00e451682ad04aa020c4e78013150100460108039000e009c190803f008637b40208011150606f401d80f48087008400380390ccd01060108039007e005c0118a8514fe00ec0558326807f00e401ec007004e00ec01e4039800e00bc1908007004e00e40018011008229d453d803f004a01bc314840314ee09a4041839514f100fe0038027064200e4001803f002101060038027064200e400180110e32009401fc2ad010619040564039806220dc279800a800b0084007800514aa293452586a10cda002c41b89c6800b00840038027001e00145168a2b02be28ca002c0070072000c00283e5001500f60108025150a09f4538403b80420e1c5384039804200e453f8021000e009c4e78a71026e1dfc01140398076005c011803902460d3201cc0170046001c01c843114ea29ec342845514f100ee4e68039800e00bc3f7836f13a900d60038027026e00ba018c017004500be00e8022805700840a78747028d008e0118033000e1ba40158007002a04542394023806200ac0038015004500ae010800f14d1008e0118473003a1a844fd82550e32284a011c473003a272c1c4802f14dd0086003801d089e00840158321001e0272010c0210046086c1e98006806323bc0034023800e009c018802b1b22015400a8023004a02dc01e4023889e0c840118a6f01c601fa015c007002a113c0158a568063001c22788ac80570ddc01140298366011a011c44f08e6001a010c061000d007e32d864b02fe114c1b1401b8f12001a00bc01d000d004e0db838f091205742b78544801f0054003400d886200ea005c0070016005400689ff141216dc4fe400d86ae001a005c007002a007422789fa800f000c01c800b0056)) (q (ReplayFast.packedGroup 4 0x2a000c00700060034000801d002a008c34a8a4a801b00840008007110200d4010847d000d000e0018007000a004c0ff40038032001c002801308ae000c008800f001a36143c18295048e008400f4019800e00bc00380050026000c00a8a1103fe14fc18e400f801e004e003802f000e000400982b90036004c0038d91001a002c00c837508bd006e39a80028027001c0138003085e0092006c003000e009c02f800901e600342178022801b001c01382648013001c01380050f75000e0028007004e000c6c8800917d609540038027000a00046418c6f190a094402f8c81001a00b2004c0031b220024007c0050002006a004c003000e00bc05c80071b22001422140038002001c0018009002a294a004c0310006001c013800900ca3282004c003000e02e45ec80e914f1000e0018029004200040078a4c8007001c01480130002009c0128033000e000400c800f14aa277c4aa8003086200240154033801e292a014c007004e00a40328015145d00a60038251003a005401180b90c9227f2009c001000a001c013801d002a008c12c80130172291a009c0050886001a000c0210002004c003800511e1004e0008007000a110c01885b70002001c00282848003008401880071b22004c000850109f20d8424c8033075e00a404687130345) (ReplayFast.packedGroup 2 0x1c01380010092003400180051b220194004848f0e220e0407c863d0a320efc25584cf08b2005c1d6866b125a179a004c007004e00040028d91025100160048001800e00140008443002e008c0018695001900060008003001e3644005400f800e0004002801507ca0112005c29d0d76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25107 : (runProg 6 (evenMask 217) (s25107,get4 s25107 0) p25107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s25107 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6758 u68 68),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2143,Z7416,Z2143,Z2143⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨(R u65 Z437 65),Z5870,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1440 96),(R Z6866 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2300,(R Z7527 u119 119),Z2300,Z2300⟩,Z3831⟩,⟨⟨Z650,Z6212,Z650,Z650⟩,⟨(R u32 Z1642 32),Z7050,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),Z7690,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5126⟩,⟨⟨Z993,Z6580,Z993,Z993⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7198 u119 119),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2993 u114 114) u121 121),Z5389⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5779,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1327,(R (R Z6792 u68 68) u125 125),Z1327,Z1327⟩,⟨Z2177,(R Z7445 u101 101),Z2177,Z2177⟩,Z3339⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z5994 u68 68),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R Z1490 u21 21),Z6906,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z7562 u119 119),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3881⟩,⟨⟨Z707,Z6344,Z707,Z707⟩,⟨Z1712,Z7088,Z1712,Z1712⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7715,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5184⟩,⟨⟨(R Z1038 u68 68),Z6648,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1977,Z7224,Z1977,Z1977⟩,Z3035,Z5480⟩⟩,⟨⟨⟨Z289,Z5815,Z289,Z289⟩,⟨Z1355,(R Z6815 u68 68),Z1355,Z1355⟩,⟨(R u75 Z2224 75),(R (R Z7464 u101 101) u119 119),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3462⟩,⟨⟨Z510,Z6048,Z510,Z510⟩,⟨(R u96 Z1546 96),(R Z6963 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z7593 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4900⟩,⟨⟨(R u75 Z768 75),Z6414,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u3 Z1772 3),(R Z7127 u125 125),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7748,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z5259⟩,⟨⟨(R u85 Z1127 85),(R Z6716 u68 68),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2035 48),(R Z7256 u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3093,Z5583⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5852,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u75 Z1400 75),(R Z6845 u68 68),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u48 Z2254 48),Z7491,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3619⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z6134,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1580 32),Z7007,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),Z7612,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z5060⟩,⟨⟨Z921,Z6506,Z921,Z921⟩,⟨Z1845,(R Z7150 u101 101),Z1845,Z1845⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z7802 u101 101) u125 125),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z5305⟩,⟨⟨(R u32 Z1209 32),(R Z6738 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2079,(R Z7288 u119 119),Z2079,Z2079⟩,(R u54 Z3175 54),Z5692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1283,(R (R Z6763 u68 68) u125 125),Z1283,Z1283⟩,⟨Z2151,Z7421,Z2151,Z2151⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z5922 u101 101),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z1450 96),(R (R Z6873 u68 68) u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,Z7532,Z2308,Z2308⟩,Z3860⟩,⟨⟨Z660,(R Z6232 u125 125),Z660,Z660⟩,⟨(R u96 Z1646 96),Z7073,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),(R Z7697 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5143⟩,⟨⟨Z1010,(R Z6600 u125 125),Z1010,Z1010⟩,⟨Z1931,Z7204,Z1931,Z1931⟩,(R Z2998 u114 114),Z5408⟩⟩,⟨⟨⟨Z160,Z5787,Z160,Z160⟩,⟨Z1337,(R Z6797 u68 68),Z1337,Z1337⟩,⟨Z2183,Z7450,Z2183,Z2183⟩,Z3397⟩,⟨⟨Z491,(R Z6002 u68 68),Z491,Z491⟩,⟨(R u85 Z1503 85),Z6911,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2352 48),Z7579,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z4751⟩,⟨⟨Z721,(R Z6372 u101 101),Z721,Z721⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7097,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2673,(R (R Z7729 u119 119) u125 125),Z2673,Z2673⟩,Z5189⟩,⟨⟨(R u85 Z1070 85),Z6668,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1993,Z7239,Z1993,Z1993⟩,(R (R Z3049 u115 115) u121 121),Z5500⟩⟩,⟨⟨⟨Z293,Z5825,Z293,Z293⟩,⟨Z1362,(R Z6830 u68 68),Z1362,Z1362⟩,⟨Z2229,Z7468,Z2229,Z2229⟩,Z3514⟩,⟨⟨(R u75 Z542 75),Z6074,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1556 96),Z6968,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),Z7598,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4910⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6422,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z7134,Z1796,Z1796⟩,⟨Z2796,(R Z7753 u125 125),Z2796,Z2796⟩,Z5263⟩,⟨⟨(R Z1147 u118 118),(R Z6721 u68 68),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2047 48),(R Z7261 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3104,Z5624⟩⟩,⟨⟨⟨Z353,Z5856,Z353,Z353⟩,⟨Z1404,(R Z6849 u68 68),Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R Z7497 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3672⟩,⟨⟨Z591,Z6144,Z591,Z591⟩,⟨(R u96 Z1601 96),(R Z7014 u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),(R Z7617 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z5064⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6524,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1852,Z7155,Z1852,Z1852⟩,Z2958,Z5312⟩,⟨⟨(R u32 Z1219 32),(R Z6742 u68 68),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7400,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3207 u125 125),Z5706⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5746,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6783 u68 68),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2164,(R Z7436 u101 101),Z2164,Z2164⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u65 Z452 65),(R Z5958 u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1457 96),Z6891,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,(R Z7539 u101 101),Z2314,Z2314⟩,Z3864⟩,⟨⟨(R Z669 u69 69),Z6312,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1651 96),Z7079,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),Z7703,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5147⟩,⟨⟨Z1017,(R (R Z6616 u101 101) u119 119),Z1017,Z1017⟩,⟨Z1946,(R Z7214 u125 125),Z1946,Z1946⟩,Z3009,Z5415⟩⟩,⟨⟨⟨Z262,Z5805,Z262,Z262⟩,⟨Z1341,(R Z6804 u68 68),Z1341,Z1341⟩,⟨Z2189,Z7454,Z2189,Z2189⟩,Z3434⟩,⟨⟨Z499,(R Z6020 u68 68),Z499,Z499⟩,⟨(R u32 Z1521 32),Z6937,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R Z7584 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z4779⟩,⟨⟨Z739,Z6392,Z739,Z739⟩,⟨Z1756,Z7101,Z1756,Z1756⟩,⟨(R (R Z2677 u114 114) u115 115),Z7738,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z5211⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6696 u119 119),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2021,Z7245,Z2021,Z2021⟩,Z3054,Z5508⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5829,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1375,(R Z6836 u68 68),Z1375,Z1375⟩,⟨(R u75 Z2233 75),(R Z7475 u119 119),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3536⟩,⟨⟨(R u75 Z550 75),Z6096,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1560 96),Z6985,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),Z7603,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4957⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6440,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z7139,Z1818,Z1818⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7773 u101 101),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5267⟩,⟨⟨(R u85 Z1177 85),(R Z6728 u68 68),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2061 112),(R Z7265 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3121,Z5646⟩⟩,⟨⟨⟨Z377,Z5862,Z377,Z377⟩,⟨(R u32 Z1418 32),(R (R Z6856 u68 68) u101 101),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),Z7513,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3758⟩,⟨⟨Z621,Z6164,Z621,Z621⟩,⟨(R u96 Z1605 96),Z7039,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2467 48),(R Z7622 u125 125),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z5069⟩,⟨⟨(R u3 Z944 3),Z6544,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1866 u68 68),(R (R Z7169 u119 119) u125 125),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5363⟩,⟨⟨(R u96 Z1235 96),(R (R Z6747 u68 68) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7404,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3223,Z5723⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5752,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1313,(R Z6787 u68 68),Z1313,Z1313⟩,⟨Z2170,Z7441,Z2170,Z2170⟩,Z3331⟩,⟨⟨Z475,(R Z5978 u68 68),Z475,Z475⟩,⟨Z1478,Z6895,Z1478,Z1478⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R Z7545 u101 101) u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3877⟩,⟨⟨Z692,Z6324,Z692,Z692⟩,⟨(R u96 Z1655 96),Z7084,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2647,(R Z7710 u101 101),Z2647,Z2647⟩,Z5164⟩,⟨⟨Z1028,(R (R Z6628 u101 101) u125 125),Z1028,Z1028⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z7219 u101 101),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5459⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5811,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1348,(R Z6809 u68 68),Z1348,Z1348⟩,⟨(R Z2214 u11 11),Z7459,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3451⟩,⟨⟨Z503,Z6036,Z503,Z503⟩,⟨(R u32 Z1532 32),(R Z6955 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),Z7588,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4872⟩,⟨⟨(R Z749 u11 11),Z6406,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7120 u101 101),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u54 Z2749 54),(R Z7742 u101 101),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z5247⟩,⟨⟨(R Z1116 u21 21),(R Z6710 u125 125),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2027 u101 101) u119 119),Z7251,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3080,Z5560⟩⟩,⟨⟨⟨Z308,Z5836,Z308,Z308⟩,⟨(R u75 Z1394 75),(R (R Z6840 u68 68) u101 101),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2243 48),(R Z7484 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3614⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z6120,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1575 32),Z6995,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),(R (R Z7608 u101 101) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z5047⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6498,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1830,(R Z7145 u101 101),Z1830,Z1830⟩,⟨(R u54 Z2841 54),(R Z7797 u101 101),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5293⟩,⟨⟨(R u85 Z1188 85),(R Z6733 u68 68),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2070 112),(R Z7270 u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3158,Z5671⟩⟩,⟨⟨⟨Z403,Z5866,Z403,Z403⟩,⟨(R u32 Z1426 32),(R (R Z6861 u68 68) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2285 112),Z7522,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3763⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z6192,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1627 32),(R Z7045 u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),(R Z7631 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5077⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6564,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1870 u68 68),Z7192,(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2984,Z5377⟩,⟨⟨(R u96 Z1244 96),(R Z6754 u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7412,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3233,Z5730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5739,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6760 u68 68) u119 119),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2144,Z7417,Z2144,Z2144⟩,(R Z3260 u125 125)⟩,⟨⟨(R u65 Z440 65),Z5871,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1444 96),(R Z6867 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2303,Z7529,Z2303,Z2303⟩,Z3832⟩,⟨⟨Z651,(R Z6220 u119 119),Z651,Z651⟩,⟨(R u96 Z1643 96),(R Z7052 u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),(R Z7693 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5127⟩,⟨⟨Z999,(R Z6588 u119 119),Z999,Z999⟩,⟨Z1924,Z7199,Z1924,Z1924⟩,(R (R Z2994 u114 114) u121 121),Z5391⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5780,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1333,(R Z6793 u68 68),Z1333,Z1333⟩,⟨Z2179,Z7446,Z2179,Z2179⟩,Z3341⟩,⟨⟨Z486,(R Z5996 u68 68),Z486,Z486⟩,⟨(R u85 Z1497 85),Z6907,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R Z7563 u119 119) u125 125),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3882⟩,⟨⟨Z715,(R Z6346 u125 125),Z715,Z715⟩,⟨Z1723,Z7093,Z1723,Z1723⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7716,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5185⟩,⟨⟨(R Z1039 u68 68),(R Z6652 u125 125),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1989,Z7225,Z1989,Z1989⟩,Z3044,Z5487⟩⟩,⟨⟨⟨Z290,Z5816,Z290,Z290⟩,⟨Z1356,(R Z6816 u68 68),Z1356,Z1356⟩,⟨Z2226,(R Z7465 u101 101),Z2226,Z2226⟩,Z3467⟩,⟨⟨Z511,Z6058,Z511,Z511⟩,⟨(R u96 Z1547 96),Z6964,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),Z7594,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4903⟩,⟨⟨Z774,Z6415,Z774,Z774⟩,⟨(R u3 Z1774 3),Z7128,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7750 u119 119),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z5260⟩,⟨⟨(R u85 Z1129 85),(R Z6717 u68 68),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2041 48),(R Z7257 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3099,Z5586⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5853,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1401,(R Z6846 u68 68),Z1401,Z1401⟩,⟨(R u48 Z2255 48),Z7492,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3620⟩,⟨⟨Z565,Z6136,Z565,Z565⟩,⟨(R u32 Z1582 32),(R Z7008 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),(R Z7614 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z5061⟩,⟨⟨Z923,Z6508,Z923,Z923⟩,⟨Z1846,(R (R Z7151 u101 101) u125 125),Z1846,Z1846⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7807 u101 101) u125 125),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5306⟩,⟨⟨(R u32 Z1212 32),(R Z6739 u68 68),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,(R (R Z7289 u119 119) u125 125),Z2083,Z2083⟩,(R u54 Z3176 54),Z5696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1292,(R Z6779 u68 68),Z1292,Z1292⟩,⟨Z2154,(R Z7422 u125 125),Z2154,Z2154⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z5951 u125 125),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1451 96),(R (R Z6883 u68 68) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,(R Z7535 u119 119),Z2310,Z2310⟩,Z3861⟩,⟨⟨(R Z665 u69 69),Z6294,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1647 96),Z7075,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),Z7698,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5144⟩,⟨⟨Z1014,(R Z6602 u101 101),Z1014,Z1014⟩,⟨(R u54 Z1932 54),Z7206,(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2999,Z5409⟩⟩,⟨⟨⟨Z161,Z5788,Z161,Z161⟩,⟨Z1338,(R (R Z6798 u68 68) u101 101),Z1338,Z1338⟩,⟨Z2184,Z7451,Z2184,Z2184⟩,Z3399⟩,⟨⟨Z495,(R Z6003 u68 68),Z495,Z495⟩,⟨(R u85 Z1506 85),Z6933,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2359 48),(R Z7580 u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z4757⟩,⟨⟨Z723,Z6380,Z723,Z723⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7098,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2674,(R Z7733 u101 101),Z2674,Z2674⟩,Z5192⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R Z6670 u125 125),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1996,(R Z7240 u101 101),Z1996,Z1996⟩,(R Z3050 u115 115),Z5501⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5826,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1364,(R (R Z6831 u68 68) u101 101),Z1364,Z1364⟩,⟨(R u75 Z2230 75),(R Z7470 u119 119),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3515⟩,⟨⟨(R u75 Z544 75),Z6076,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1557 96),(R Z6970 u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),Z7599,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4916⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6424,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7136 u125 125),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2797,(R Z7758 u125 125),Z2797,Z2797⟩,Z5264⟩,⟨⟨Z1148,(R Z6722 u68 68),Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z7262,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3108,Z5643⟩⟩,⟨⟨⟨Z354,Z5859,Z354,Z354⟩,⟨(R u75 Z1405 75),(R (R Z6852 u68 68) u119 119),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2269 112),Z7498,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3680⟩,⟨⟨(R u75 Z594 75),Z6148,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1602 96),(R (R Z7015 u101 101) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),(R Z7619 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z5066⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6528,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1856,Z7156,Z1856,Z1856⟩,Z2959,Z5318⟩,⟨⟨(R u32 Z1221 32),(R (R Z6744 u68 68) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7401,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3208 u118 118) u125 125),Z5707⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5747,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6784 u68 68),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2165,Z7437,Z2165,Z2165⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z459,(R Z5959 u68 68),Z459,Z459⟩,⟨(R u96 Z1458 96),Z6892,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,(R (R Z7542 u101 101) u119 119),Z2315,Z2315⟩,Z3873⟩,⟨⟨(R Z670 u69 69),(R Z6318 u101 101),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1652 96),Z7080,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2628,(R Z7704 u125 125),Z2628,Z2628⟩,Z5152⟩,⟨⟨Z1019,(R Z6620 u101 101),Z1019,Z1019⟩,⟨Z1963,Z7216,Z1963,Z1963⟩,Z3018,Z5416⟩⟩,⟨⟨⟨Z267,Z5807,Z267,Z267⟩,⟨Z1342,(R (R Z6805 u68 68) u125 125),Z1342,Z1342⟩,⟨Z2191,Z7455,Z2191,Z2191⟩,Z3436⟩,⟨⟨Z500,(R Z6024 u68 68),Z500,Z500⟩,⟨(R u32 Z1522 32),(R Z6938 u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),Z7585,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4804⟩,⟨⟨Z740,Z6396,Z740,Z740⟩,⟨(R (R Z1759 u97 97) u114 114),Z7104,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7739,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z5217⟩,⟨⟨Z1095,(R (R Z6698 u119 119) u125 125),Z1095,Z1095⟩,⟨(R (R Z2024 u101 101) u119 119),Z7248,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3075,Z5554⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5830,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1381 u11 11),(R Z6837 u68 68),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u75 Z2234 75),Z7476,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3566⟩,⟨⟨(R u75 Z551 75),(R Z6100 u125 125),(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1561 96),Z6992,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2409 48),(R Z7604 u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z5001⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6444,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z7142,Z1821,Z1821⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7775 u101 101) u125 125),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5272⟩,⟨⟨Z1180,(R Z6729 u68 68),Z1180,Z1180⟩,⟨(R u112 Z2064 112),(R Z7266 u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5649⟩⟩,⟨⟨⟨Z378,Z5863,Z378,Z378⟩,⟨(R u32 Z1419 32),(R (R Z6857 u68 68) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),(R Z7514 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3759⟩,⟨⟨Z622,(R Z6168 u125 125),Z622,Z622⟩,⟨(R u96 Z1606 96),Z7040,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),(R Z7627 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5070⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6548,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1867 u68 68),(R Z7172 u125 125),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5368⟩,⟨⟨(R u96 Z1236 96),(R Z6749 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2131 u97 97),Z7405,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3225,Z5724⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5758,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1315,(R (R Z6789 u68 68) u119 119),Z1315,Z1315⟩,⟨Z2171,Z7442,Z2171,Z2171⟩,Z3333⟩,⟨⟨Z478,(R Z5979 u68 68),Z478,Z478⟩,⟨Z1479,(R Z6897 u119 119),Z1479,Z1479⟩,⟨(R Z2343 u101 101),(R Z7548 u119 119),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3878⟩,⟨⟨Z694,Z6328,Z694,Z694⟩,⟨(R u96 Z1656 96),Z7085,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2648,(R (R Z7711 u101 101) u125 125),Z2648,Z2648⟩,Z5173⟩,⟨⟨Z1030,Z6632,Z1030,Z1030⟩,⟨(R (R Z1974 u101 101) u118 118),Z7220,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5476⟩⟩,⟨⟨⟨Z284,Z5812,Z284,Z284⟩,⟨Z1351,(R (R Z6810 u68 68) u101 101),Z1351,Z1351⟩,⟨Z2217,(R Z7460 u125 125),Z2217,Z2217⟩,Z3452⟩,⟨⟨Z505,Z6042,Z505,Z505⟩,⟨(R u32 Z1533 32),Z6960,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z7589 u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4875⟩,⟨⟨(R u75 Z761 75),Z6409,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1763 u97 97) u114 114),Z7121,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u54 Z2750 54),(R Z7745 u101 101),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z5253⟩,⟨⟨(R u85 Z1122 85),(R Z6712 u125 125),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2028 u119 119),(R Z7253 u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3081,Z5561⟩⟩,⟨⟨⟨Z309,Z5837,Z309,Z309⟩,⟨Z1395,(R Z6841 u68 68),Z1395,Z1395⟩,⟨(R u48 Z2247 48),(R (R Z7485 u119 119) u125 125),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3615⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z6126,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1576 32),(R Z7001 u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),(R Z7609 u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z5053⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6500,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1832,(R Z7146 u101 101),Z1832,Z1832⟩,⟨(R u54 Z2843 54),(R (R Z7799 u101 101) u119 119),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z5298⟩,⟨⟨Z1191,(R Z6734 u68 68),Z1191,Z1191⟩,⟨(R u112 Z2071 112),(R (R Z7271 u101 101) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u54 Z3163 54),Z5679⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5867,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1430 32),(R (R (R Z6862 u68 68) u101 101) u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),(R Z7523 u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3764⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6196,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1628 32),Z7046,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),(R Z7632 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5083⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6568 u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7193,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2985,Z5381⟩,⟨⟨(R u96 Z1245 96),(R Z6755 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z7413,Z2136,Z2136⟩,Z3234,Z5731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z5740,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6761 u68 68),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2145,(R Z7419 u119 119),Z2145,Z2145⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨(R u65 Z441 65),Z5872,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1445 96),(R (R Z6868 u68 68) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2304,(R Z7530 u125 125),Z2304,Z2304⟩,Z3858⟩,⟨⟨Z654,Z6224,Z654,Z654⟩,⟨(R u96 Z1644 96),Z7068,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),Z7695,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5137⟩,⟨⟨Z1005,Z6592,Z1005,Z1005⟩,⟨(R u54 Z1927 54),(R Z7201 u125 125),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z2996 u114 114) u121 121),Z5392⟩⟩,⟨⟨⟨Z158,Z5784,Z158,Z158⟩,⟨Z1335,(R Z6795 u68 68),Z1335,Z1335⟩,⟨Z2180,Z7447,Z2180,Z2180⟩,Z3393⟩,⟨⟨Z488,(R (R Z6000 u68 68) u101 101),Z488,Z488⟩,⟨Z1498,Z6908,Z1498,Z1498⟩,⟨(R u48 Z2350 48),(R Z7565 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3885⟩,⟨⟨Z718,(R Z6348 u125 125),Z718,Z718⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z7094 u125 125),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2671,(R Z7717 u125 125),Z2671,Z2671⟩,Z5186⟩,⟨⟨(R Z1040 u68 68),(R Z6660 u119 119),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1990,(R Z7226 u125 125),Z1990,Z1990⟩,(R (R Z3046 u115 115) u121 121),Z5494⟩⟩,⟨⟨⟨Z291,Z5823,Z291,Z291⟩,⟨Z1359,(R (R Z6817 u68 68) u125 125),Z1359,Z1359⟩,⟨Z2227,(R Z7466 u101 101),Z2227,Z2227⟩,Z3510⟩,⟨⟨(R u75 Z539 75),Z6062,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1548 96),Z6965,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R Z7596 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4904⟩,⟨⟨Z777,Z6416,Z777,Z777⟩,⟨(R u3 Z1783 3),(R Z7129 u101 101),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7751,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z5261⟩,⟨⟨Z1133,(R Z6718 u68 68),Z1133,Z1133⟩,⟨(R u48 Z2044 48),Z7258,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3101,Z5597⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5854,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u75 Z1402 75),(R (R Z6847 u68 68) u125 125),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2259 48),(R Z7493 u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3656⟩,⟨⟨(R Z588 u11 11),(R Z6140 u101 101),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1599 96),(R Z7009 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),Z7615,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z5062⟩,⟨⟨Z926,Z6512,Z926,Z926⟩,⟨Z1847,Z7152,Z1847,Z1847⟩,⟨(R Z2892 u118 118),(R (R Z7829 u119 119) u125 125),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5308⟩,⟨⟨(R u32 Z1215 32),(R (R Z6740 u68 68) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R Z7291 u125 125),Z2084,Z2084⟩,Z3181,Z5698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5744,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1301 u81 81),(R Z6780 u68 68),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2156,Z7434,Z2156,Z2156⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u65 Z449 65),(R Z5956 u68 68),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1452 96),Z6887,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,Z7537,Z2312,Z2312⟩,Z3862⟩,⟨⟨(R Z666 u69 69),Z6306,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1649 96),Z7076,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),Z7699,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5145⟩,⟨⟨Z1015,(R Z6604 u101 101),Z1015,Z1015⟩,⟨(R u54 Z1934 54),(R Z7207 u101 101),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3005,Z5413⟩⟩,⟨⟨⟨Z247,Z5794,Z247,Z247⟩,⟨Z1339,(R Z6799 u68 68),Z1339,Z1339⟩,⟨Z2185,(R Z7452 u125 125),Z2185,Z2185⟩,Z3432⟩,⟨⟨Z496,(R Z6004 u68 68),Z496,Z496⟩,⟨(R u85 Z1509 85),Z6935,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2360 48),Z7581,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z4763⟩,⟨⟨Z724,(R Z6387 u119 119),Z724,Z724⟩,⟨Z1749,(R Z7099 u101 101),Z1749,Z1749⟩,⟨(R (R Z2675 u114 114) u115 115),Z7734,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z5197⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z6672 u125 125),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨Z2002,Z7241,Z2002,Z2002⟩,(R (R Z3051 u115 115) u121 121),Z5503⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5827,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1371,(R Z6832 u68 68),Z1371,Z1371⟩,⟨(R u75 Z2231 75),Z7471,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3528⟩,⟨⟨(R u75 Z545 75),(R Z6088 u119 119),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1558 96),Z6982,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),(R Z7601 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4926⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6428,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7137 u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2807,(R (R Z7765 u119 119) u125 125),Z2807,Z2807⟩,Z5265⟩,⟨⟨(R Z1169 u21 21),(R (R Z6723 u68 68) u101 101),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2050 48),Z7263,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3109,Z5644⟩⟩,⟨⟨⟨Z356,Z5860,Z356,Z356⟩,⟨(R u75 Z1406 75),(R Z6853 u68 68),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2273 112),(R Z7500 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3708⟩,⟨⟨(R Z617 u68 68),(R Z6156 u119 119),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1603 96),(R Z7021 u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2461 48),Z7620,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z5067⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6536,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1858,(R Z7157 u125 125),Z1858,Z1858⟩,Z2962,Z5323⟩,⟨⟨(R u96 Z1229 96),(R Z6745 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7402,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3211,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5748,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1307,(R (R Z6785 u68 68) u101 101),Z1307,Z1307⟩,⟨Z2167,Z7438,Z2167,Z2167⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z471,(R Z5960 u68 68),Z471,Z471⟩,⟨Z1466,(R Z6893 u101 101),Z1466,Z1466⟩,⟨Z2328,(R Z7543 u101 101),Z2328,Z2328⟩,Z3874⟩,⟨⟨Z671,(R Z6320 u101 101),Z671,Z671⟩,⟨(R u96 Z1653 96),(R Z7081 u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2645,(R Z7705 u101 101),Z2645,Z2645⟩,Z5160⟩,⟨⟨Z1022,(R Z6624 u101 101),Z1022,Z1022⟩,⟨Z1968,Z7217,Z1968,Z1968⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5417⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5809,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1343,(R Z6807 u68 68),Z1343,Z1343⟩,⟨Z2200,(R Z7457 u119 119),Z2200,Z2200⟩,Z3437⟩,⟨⟨Z501,(R (R Z6026 u68 68) u125 125),Z501,Z501⟩,⟨(R u32 Z1523 32),Z6946,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),Z7586,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4848⟩,⟨⟨(R Z747 u11 11),(R Z6398 u125 125),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1760 u97 97),(R Z7106 u125 125),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2679 u115 115),(R Z7740 u125 125),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z5236⟩,⟨⟨(R u54 Z1111 54),(R (R Z6700 u119 119) u125 125),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z2025 u101 101),(R Z7249 u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3077,Z5557⟩⟩,⟨⟨⟨Z299,Z5831,Z299,Z299⟩,⟨(R Z1385 u11 11),(R (R Z6838 u68 68) u125 125),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2235 75),Z7477,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3572⟩,⟨⟨(R u75 Z554 75),Z6104,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1573 32),(R Z6993 u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2411 48),(R Z7605 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z5007⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6448 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z7143,Z1822,Z1822⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7776,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5280⟩,⟨⟨(R u85 Z1185 85),(R (R Z6730 u68 68) u125 125),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2065 112),(R (R Z7268 u101 101) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5652⟩⟩,⟨⟨⟨Z379,Z5864,Z379,Z379⟩,⟨(R u32 Z1420 32),(R (R (R Z6859 u68 68) u101 101) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),Z7515,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3760⟩,⟨⟨Z628,Z6174,Z628,Z628⟩,⟨(R u96 Z1607 96),Z7043,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),(R (R Z7629 u119 119) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5071⟩,⟨⟨Z967,(R Z6556 u119 119),Z967,Z967⟩,⟨(R Z1868 u68 68),Z7189,(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5369⟩,⟨⟨(R u96 Z1238 96),(R Z6750 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7407 u119 119),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3226,Z5726⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5760,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1316,(R Z6790 u68 68),Z1316,Z1316⟩,⟨Z2172,(R Z7443 u125 125),Z2172,Z2172⟩,Z3335⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z5986 u68 68),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1485,Z6898,Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z7550,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3879⟩,⟨⟨Z695,(R Z6336 u119 119),Z695,Z695⟩,⟨(R u96 Z1657 96),Z7086,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7712,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5179⟩,⟨⟨(R Z1036 u68 68),(R Z6640 u119 119),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1975 u101 101) u118 118),Z7221,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,Z3031,Z5477⟩⟩,⟨⟨⟨Z285,Z5813,Z285,Z285⟩,⟨Z1353,(R Z6811 u68 68),Z1353,Z1353⟩,⟨(R u75 Z2219 75),(R Z7461 u101 101),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3454⟩,⟨⟨Z508,Z6044,Z508,Z508⟩,⟨(R u32 Z1534 32),Z6961,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),Z7590,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4878⟩,⟨⟨(R u75 Z763 75),Z6411,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1765,Z7122,Z1765,Z1765⟩,⟨(R u54 Z2754 54),(R Z7746 u101 101),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z5257⟩,⟨⟨(R u85 Z1124 85),(R Z6713 u68 68),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2029 u101 101) u119 119),Z7254,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,Z3082,Z5577⟩⟩,⟨⟨⟨Z336,Z5848,Z336,Z336⟩,⟨Z1397,(R Z6842 u68 68),Z1397,Z1397⟩,⟨(R u48 Z2248 48),(R Z7488 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3616⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z6128,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1578 32),Z7002,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R Z7610 u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z5056⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6502 u101 101),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1834,(R (R Z7148 u101 101) u119 119),Z1834,Z1834⟩,⟨(R u54 Z2852 54),(R Z7800 u101 101),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z5303⟩,⟨⟨(R Z1199 u119 119),(R Z6735 u68 68),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2073 112),(R Z7274 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u54 Z3166 54),Z5681⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5868,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1431 32),(R Z6863 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),Z7524,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3829⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6200,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1629 32),Z7047,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),Z7688,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z5097⟩,⟨⟨Z989,(R Z6572 u101 101),Z989,Z989⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7194 u101 101),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2988,Z5386⟩,⟨⟨Z1254,(R (R Z6756 u68 68) u101 101),Z1254,Z1254⟩,⟨Z2140,Z7414,Z2140,Z2140⟩,Z3235,Z5733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z67 65),Z5741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1281,(R Z6762 u68 68),Z1281,Z1281⟩,⟨Z2146,Z7420,Z2146,Z2146⟩,Z3264⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5914,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1446 96),(R (R Z6870 u68 68) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,(R Z7531 u101 101),Z2306,Z2306⟩,Z3859⟩,⟨⟨Z656,Z6228,Z656,Z656⟩,⟨(R u96 Z1645 96),Z7071,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R Z7696 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5138⟩,⟨⟨Z1008,Z6596,Z1008,Z1008⟩,⟨(R u54 Z1930 54),Z7202,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R Z2997 u114 114) u121 121),Z5407⟩⟩,⟨⟨⟨Z159,Z5785,Z159,Z159⟩,⟨Z1336,(R Z6796 u68 68),Z1336,Z1336⟩,⟨Z2182,(R Z7449 u119 119),Z2182,Z2182⟩,Z3394⟩,⟨⟨Z489,(R Z6001 u68 68),Z489,Z489⟩,⟨(R u85 Z1500 85),(R Z6909 u101 101),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2351 48),Z7578,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3886⟩,⟨⟨Z720,Z6364,Z720,Z720⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7096,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2672,(R Z7728 u119 119),Z2672,Z2672⟩,Z5188⟩,⟨⟨(R Z1041 u68 68),Z6664,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1991,Z7238,Z1991,Z1991⟩,(R (R Z3047 u115 115) u121 121),Z5499⟩⟩,⟨⟨⟨Z292,Z5824,Z292,Z292⟩,⟨Z1360,(R Z6829 u68 68),Z1360,Z1360⟩,⟨(R u75 Z2228 75),(R (R Z7467 u101 101) u125 125),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3512⟩,⟨⟨(R u75 Z541 75),Z6064,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1549 96),(R Z6967 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R Z7597 u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4905⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6420 u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7130,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2795,Z7752,Z2795,Z2795⟩,Z5262⟩,⟨⟨Z1138,(R Z6720 u68 68),Z1138,Z1138⟩,⟨(R u48 Z2045 48),Z7259,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3103,Z5603⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5855,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u75 Z1403 75),(R (R Z6848 u68 68) u101 101),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2260 48),Z7494,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3660⟩,⟨⟨(R Z590 u11 11),Z6142,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1600 96),(R Z7010 u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z7616,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z5063⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6520 u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1850,(R Z7154 u119 119),Z1850,Z1850⟩,Z2946,Z5309⟩,⟨⟨(R u32 Z1218 32),(R Z6741 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7398,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R (R Z3206 u118 118) u125 125),Z5704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6782 u68 68),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2162,Z7435,Z2162,Z2162⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u65 Z450 65),(R Z5957 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),Z6888,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,(R Z7538 u125 125),Z2313,Z2313⟩,Z3863⟩,⟨⟨(R Z668 u69 69),Z6310,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1650 96),(R Z7078 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R Z7701 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5146⟩,⟨⟨Z1016,(R Z6608 u101 101),Z1016,Z1016⟩,⟨(R u54 Z1943 54),(R Z7211 u119 119),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3006,Z5414⟩⟩,⟨⟨⟨Z261,Z5803,Z261,Z261⟩,⟨Z1340,(R (R Z6802 u68 68) u119 119),Z1340,Z1340⟩,⟨Z2188,(R Z7453 u101 101),Z2188,Z2188⟩,Z3433⟩,⟨⟨Z497,(R Z6008 u68 68),Z497,Z497⟩,⟨(R Z1515 u125 125),Z6936,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u48 Z2361 48),Z7582,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z4773⟩,⟨⟨Z738,(R Z6388 u119 119),Z738,Z738⟩,⟨Z1753,Z7100,Z1753,Z1753⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7737 u119 119),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z5203⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R Z6692 u119 119),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨Z2010,(R Z7244 u119 119),Z2010,Z2010⟩,Z3052,Z5505⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5828,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1373,(R (R Z6835 u68 68) u119 119),Z1373,Z1373⟩,⟨Z2232,Z7472,Z2232,Z2232⟩,Z3531⟩,⟨⟨(R u75 Z548 75),Z6092,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1559 96),Z6983,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2406 48),Z7602,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4932⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6436 u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7138,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7769 u101 101),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5266⟩,⟨⟨(R u85 Z1175 85),(R Z6724 u68 68),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2058 112),(R Z7264 u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3115,Z5645⟩⟩,⟨⟨⟨Z359,Z5861,Z359,Z359⟩,⟨Z1408,(R (R Z6855 u68 68) u125 125),Z1408,Z1408⟩,⟨(R u112 Z2274 112),Z7512,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3716⟩,⟨⟨Z618,Z6160,Z618,Z618⟩,⟨(R u96 Z1604 96),Z7038,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2466 48),Z7621,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z5068⟩,⟨⟨Z936,(R Z6540 u101 101),Z936,Z936⟩,⟨Z1865,(R Z7162 u125 125),Z1865,Z1865⟩,Z2965,Z5362⟩,⟨⟨(R u96 Z1232 96),(R Z6746 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R Z7403 u101 101),Z2110,Z2110⟩,Z3222,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5749,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1310,(R Z6786 u68 68),Z1310,Z1310⟩,⟨Z2168,(R Z7440 u119 119),Z2168,Z2168⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z472,(R Z5964 u68 68),Z472,Z472⟩,⟨Z1473,Z6894,Z1473,Z1473⟩,⟨Z2334,(R Z7544 u101 101),Z2334,Z2334⟩,Z3875⟩,⟨⟨Z676,Z6322,Z676,Z676⟩,⟨(R u96 Z1654 96),Z7082,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2646,(R (R Z7708 u101 101) u119 119),Z2646,Z2646⟩,Z5161⟩,⟨⟨Z1024,(R (R Z6626 u101 101) u125 125),Z1024,Z1024⟩,⟨(R (R Z1971 u101 101) u118 118),Z7218,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5453⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5810,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1347,(R Z6808 u68 68),Z1347,Z1347⟩,⟨Z2203,Z7458,Z2203,Z2203⟩,Z3439⟩,⟨⟨Z502,(R (R Z6028 u68 68) u125 125),Z502,Z502⟩,⟨(R u32 Z1531 32),Z6950,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R Z7587 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4854⟩,⟨⟨Z748,(R Z6400 u125 125),Z748,Z748⟩,⟨(R (R Z1761 u97 97) u114 114),Z7119,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u54 Z2748 54),(R Z7741 u101 101),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z5242⟩,⟨⟨(R u54 Z1114 54),Z6704,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z2026 u101 101) u119 119),Z7250,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,Z3078,Z5558⟩⟩,⟨⟨⟨Z300,Z5833,Z300,Z300⟩,⟨Z1388,(R Z6839 u68 68),Z1388,Z1388⟩,⟨Z2236,(R Z7478 u125 125),Z2236,Z2236⟩,Z3589⟩,⟨⟨(R u75 Z557 75),Z6118,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1574 32),Z6994,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),(R Z7606 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z5028⟩,⟨⟨Z883,Z6496,Z883,Z883⟩,⟨Z1828,(R Z7144 u125 125),Z1828,Z1828⟩,⟨Z2840,(R Z7781 u125 125),Z2840,Z2840⟩,Z5283⟩,⟨⟨(R u85 Z1186 85),(R Z6731 u68 68),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2067 112),(R Z7269 u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5658⟩⟩,⟨⟨⟨(R Z400 u68 68),Z5865,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1425 32),(R (R Z6860 u68 68) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),Z7516,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3762⟩,⟨⟨Z634,Z6190,Z634,Z634⟩,⟨(R u96 Z1608 96),Z7044,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),Z7630,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5072⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6560,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1869 u68 68),Z7191,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5370⟩,⟨⟨(R u96 Z1242 96),(R Z6751 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7410 u125 125),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3228,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5767,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1317,(R Z6791 u68 68),Z1317,Z1317⟩,⟨Z2176,Z7444,Z2176,Z2176⟩,Z3337⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z5992 u68 68),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R Z1488 u21 21),Z6904,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7551 u125 125),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3880⟩,⟨⟨Z697,Z6338,Z697,Z697⟩,⟨(R u96 Z1658 96),(R Z7087 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7714 u119 119),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5183⟩,⟨⟨Z1037,Z6644,Z1037,Z1037⟩,⟨(R Z1976 u118 118),(R Z7223 u119 119),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3032,Z5478⟩⟩,⟨⟨⟨Z287,Z5814,Z287,Z287⟩,⟨Z1354,(R (R Z6814 u68 68) u119 119),Z1354,Z1354⟩,⟨Z2223,(R Z7462 u101 101),Z2223,Z2223⟩,Z3460⟩,⟨⟨Z509,Z6046,Z509,Z509⟩,⟨(R u32 Z1535 32),Z6962,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),Z7591,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4897⟩,⟨⟨Z764,Z6413,Z764,Z764⟩,⟨Z1770,(R Z7124 u119 119),Z1770,Z1770⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R Z7747 u101 101) u125 125),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z5258⟩,⟨⟨(R u85 Z1126 85),(R Z6714 u68 68),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2032 48),Z7255,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3086,Z5580⟩⟩,⟨⟨⟨Z346,Z5849,Z346,Z346⟩,⟨Z1399,(R (R Z6844 u68 68) u119 119),Z1399,Z1399⟩,⟨(R u48 Z2249 48),Z7490,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3618⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z6132,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1579 32),Z7006,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),(R (R Z7611 u101 101) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z5058⟩,⟨⟨Z920,(R Z6504 u101 101),Z920,Z920⟩,⟨Z1844,(R Z7149 u101 101),Z1844,Z1844⟩,⟨Z2865,(R Z7801 u101 101),Z2865,Z2865⟩,Z5304⟩,⟨⟨(R u32 Z1203 32),(R Z6737 u68 68),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),(R Z7277 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u54 Z3167 54),Z5684⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z5869,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u32 Z1432 32),(R (R Z6865 u68 68) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,Z7525,Z2295,Z2295⟩,Z3830⟩,⟨⟨Z647,Z6208,Z647,Z647⟩,⟨(R u32 Z1639 32),(R Z7049 u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2477 112),(R Z7689 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5122⟩,⟨⟨Z992,Z6576,Z992,Z992⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7195,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2991,Z5388⟩,⟨⟨Z1255,(R Z6757 u68 68),Z1255,Z1255⟩,⟨Z2141,(R Z7415 u101 101),Z2141,Z2141⟩,Z3236,Z5734⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25107 ok25107)

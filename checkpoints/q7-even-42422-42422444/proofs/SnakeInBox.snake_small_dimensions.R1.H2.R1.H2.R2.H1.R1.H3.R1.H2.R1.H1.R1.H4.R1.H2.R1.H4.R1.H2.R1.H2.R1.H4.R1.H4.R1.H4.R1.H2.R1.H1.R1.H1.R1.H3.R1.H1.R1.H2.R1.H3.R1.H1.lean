import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s20208 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 97866870046746) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 67626341195851) (lf 9224065668171392303116)) (node (node (lf 783713206245908618) (lf 9224254835848416624682) (lf 783713206245908618) (lf 783713206245908618)) (lf 17114325167) (lf 1990851) (lf 7305649321597894688782)) (node (node (lf 1302559) (lf 9076707919149887209540) (lf 1302559) (lf 1302559)) (lf 129206509478091) (lf 139104664576213) (lf 97866467393556)) (node (lf 61027123585067) (lf 6040485971) (lf 69827243729007) (lf 137450362978346))) (node (node (node (lf 581647) (lf 134150754304026) (lf 581647) (lf 581647)) (lf 16711622825) (lf 138003407855819) (lf 107761535320076)) (node (node (lf 14161240211) (lf 9002956957358282653738) (lf 14161240211) (lf 14161240211)) (lf 46734412161093) (lf 136904835899561) (lf 7453376396575170412558)) (node (node (lf 1026919682362613892) (lf 9224281872839343685702) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 121509793849485) (lf 69277286588470) (lf 111060607123476)) (node (lf 11879702673) (lf 119311307530437) (lf 3375457) (lf 134153572876356))) (node (node (node (lf 13624254603) (lf 9002893903664964468772) (lf 13624254603) (lf 13624254603)) (lf 138001528610971) (lf 14832804045) (lf 8781596011980690964492)) (node (node (lf 12416393365) (lf 9224254840246463135794) (lf 12416393365) (lf 12416393365)) (lf 5302198343) (lf 1957999) (lf 127553281785876)) (node (node (lf 1908905) (lf 8781596046065551425610) (lf 1908905) (lf 1908905)) (lf 122609439695047) (lf 136905775456473) (lf 97866870046746)) (node (lf 837769598330101906) (lf 9003002017000365523092) (lf 9150539916047970631720) (lf 127557442535506))) (node (node (node (lf 6346382602072256233604) (lf 9002956954059747770404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12685058205) (lf 17114587343) (lf 90169483231246)) (node (node (lf 8043618171440365453450) (lf 9224317890641246437426) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14027399367) (lf 132507124760752) (lf 90169885884436)) (node (lf 33538124898341) (lf 5436465229) (lf 9372081034555501134042) (lf 115459727441956)) (node (lf 103915996995733) (lf 5973401685) (lf 81373255860236) (lf 137455329034356)))) (node (node (node (node (lf 1597587) (lf 107762474844186) (lf 1597587) (lf 1597587)) (lf 12819292339) (lf 67626072629275) (lf 7305676342096147333132)) (node (node (lf 927837191354310794) (lf 8781541985277836836906) (lf 927837191354310794) (lf 927837191354310794)) (lf 1564861) (lf 15638241445) (lf 6567806580245934718990)) (node (node (lf 122058542669978) (lf 9076743947946906239044) (lf 122058542669978) (lf 122058542669978)) (lf 8634058124478226456770) (lf 139104664461525) (lf 7748515297854340235284)) (node (lf 16040468655) (lf 133605361377491) (lf 1148555360443547838) (lf 115460666966066))) (node (node (node (lf 13490266245) (lf 7305676355290286866468) (lf 13490266245) (lf 13490266245)) (lf 67623924949035) (lf 9224371956933029675210) (lf 7453376395475658784780)) (node (node (lf 46182978256917) (lf 130853293113386) (lf 46182978256917) (lf 46182978256917)) (lf 117111747322053) (lf 1117024664621449416) (lf 111060204470286)) (node (node (lf 1425576) (lf 9224317901636362715206) (lf 1425576) (lf 1425576)) (lf 990906280989769868) (lf 136905775308983) (lf 115458653700116)) (node (lf 16174686381) (lf 121510330785941) (lf 3416479) (lf 115462009143366))) (node (node (node (lf 11476885643) (lf 108862657576996) (lf 11476885643) (lf 11476885643)) (lf 138001260044443) (lf 14832738461) (lf 130851279847436)) (node (node (lf 50031738724379) (lf 9002902918560800620594) (lf 50031738724379) (lf 50031738724379)) (lf 118211393167559) (lf 69276682272814) (lf 135249863294996)) (node (node (lf 3892674603) (lf 9003083075740035301450) (lf 3892674603) (lf 3892674603)) (lf 122609439694991) (lf 1121531562716496056) (lf 115459056353306)) (node (lf 1089973376620322962) (lf 119311441748167) (lf 9150539933640156676168) (lf 135254024044626))) (node (node (node (lf 7527046286980775231620) (lf 7453286339975785627690) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 9298010295745849426076) (lf 1827037) (lf 111060204470286)) (node (node (lf 10478164998020038557708) (lf 135251876560946) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 128107132035269) (lf 16846332147) (lf 7305676346494193844244)) (node (lf 103915460059301) (lf 14027448521) (lf 9298289549712696230074) (lf 135250937036836)) (node (lf 134702322573461) (lf 14564384969) (lf 93467883945996) (lf 90170288537626)))) (node (node (node (node (lf 1351813) (lf 7748524308352129875994) (lf 1351813) (lf 1351813)) (lf 12416639157) (lf 138003542139083) (lf 7305712370893166362636)) (node (node (lf 11879456909) (lf 7748542331546732412970) (lf 11879456909) (lf 11879456909)) (lf 1548465) (lf 1099005867796758692) (lf 7231925395697705566222)) (node (node (lf 3489988645) (lf 137452107808836) (lf 3489988645) (lf 3489988645)) (lf 8634058124478159274122) (lf 9298276040563618513076) (lf 9224254823753788719124)) (node (lf 16040452267) (lf 8929188018558074372242) (lf 3547567) (lf 134152364916786))) (node (node (node (lf 92369178460292) (lf 7453286336677250744356) (lf 92369178460292) (lf 92369178460292)) (lf 103916399648923) (lf 9224362949183415074970) (lf 9076689873965052117004)) (node (node (lf 117108525670547) (lf 9076870034442821681194) (lf 117108525670547) (lf 117108525670547)) (lf 117111478853765) (lf 1117024664621220008) (lf 84672327663636)) (node (node (lf 11879653541) (lf 135253218738246) (lf 11879653541) (lf 11879653541)) (lf 43435743043599) (lf 1144050661371822262) (lf 9003056024455457079316)) (node (lf 3624304691) (lf 134704738771141) (lf 981902379597906006) (lf 135253218738246))) (node (node (node (lf 95117487743115) (lf 7748542328248197529636) (lf 95117487743115) (lf 95117487743115)) (lf 9224218816401005428890) (lf 8523603999) (lf 9076870017950147264524)) (node (node (lf 120407194837147) (lf 111062620389426) (lf 120407194837147) (lf 120407194837147)) (lf 117661570228418) (lf 140203773255855) (lf 7305604288900155785236)) (node (node (lf 102816082649227) (lf 9224444009022999085138) (lf 102816082649227) (lf 102816082649227)) (lf 131405532684431) (lf 69827243499579) (lf 134150754304026)) (node (lf 64324987412517) (lf 135804653068499) (lf 6567680478356856487948) (lf 1949806))) (node (node (node (lf 3154370575) (lf 9002812842170206535722) (lf 3154370575) (lf 3154370575)) (lf 12819325111) (lf 1810641) (lf 130851414065166)) (node (node (lf 103914386186381) (lf 108864805060676) (lf 103914386186381) (lf 103914386186381)) (lf 15638077641) (lf 16577880275) (lf 8781415872393642328084)) (node (lf 103915460010125) (lf 16174948557) (lf 139105067245789) (lf 108863060230186)) (node (lf 134702859460757) (lf 16711885013) (lf 111060070252556) (lf 7305676349792728727578)))) (node (node (node (node (lf 13221601413) (lf 9224263834251578359834) (lf 13221601413) (lf 13221601413)) (lf 12416622761) (lf 138003676356819) (lf 8781451896792614846476)) (node (node (lf 10403094675) (lf 9224281857446180896810) (lf 10403094675) (lf 10403094675)) (lf 1630403) (lf 62129453998121) (lf 8781451897892126474254)) (node (node (lf 125906229436549) (lf 111063962566726) (lf 125906229436549) (lf 125906229436549)) (lf 114912724082885) (lf 9298276040562678857908) (lf 8781541973183208931348)) (node (lf 16040452239) (lf 64327135158341) (lf 3359007) (lf 111063828348996))) (node (node (node (lf 109962438312080) (lf 7748515306650433257508) (lf 109962438312080) (lf 109962438312080)) (lf 138001394393243) (lf 14832853205) (lf 8781559983183671934988)) (node (node (lf 6641530511650192507012) (lf 7453367409167124955186) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8412634141899923931268) (lf 16846250187) (lf 107762072190996)) (node (node (lf 1450153) (lf 9076897071433748742214) (lf 1450153) (lf 1450153)) (lf 114912858300559) (lf 66528440393833) (lf 9224443974938138624020)) (node (lf 100617462112403) (lf 134704470204565) (lf 7822230220953321111580) (lf 130855440597066))) (node (node (node (lf 112711552868493) (lf 9076707901557701165092) (lf 112711552868493) (lf 112711552868493)) (lf 12685107373) (lf 14967070879) (lf 7305577264003856629774)) (node (node (lf 6862900449933387776138) (lf 9224281861844227407922) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 119310502125765) (lf 1144046262788145326) (lf 9224065672569438814228)) (node (node (lf 1053944578930204810) (lf 137455463252086) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 8781587041621250719886) (lf 139105067163867) (lf 97867541135396)) (node (lf 64324987297813) (lf 1108007568621101266) (lf 9224011624975863758860) (lf 134156391448686))) (node (node (node (lf 96217938927759) (lf 7453367404769078444074) (lf 96217938927759) (lf 96217938927759)) (lf 12819292335) (lf 1990885) (lf 84671925010446)) (node (node (lf 846763051944411276) (lf 9224263857341322543172) (lf 846763051944411276) (lf 846763051944411276)) (lf 5235114059) (lf 16309182643) (lf 7305712375291212873748)) (node (lf 846771849111306380) (lf 1728595) (lf 139105000128700) (lf 1392682)) (node (lf 9002857885867424759956) (lf 16711884953) (lf 134149814779916) (lf 7305712378589747757082))))) (node (node (node (node (node (lf 1204357) (lf 9224173762259030786074) (lf 1204357) (lf 1204357)) (lf 65424767508531) (lf 67626072694859) (lf 6567779557548658819084)) (node (node (lf 927828394321764490) (lf 7453376411968333201450) (lf 927828394321764490) (lf 927828394321764490)) (lf 17114325151) (lf 133056612303042) (lf 8781388847497343172622)) (node (node (lf 1288081174635470862) (lf 9224281871739832057924) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 113813212455051) (lf 139104933028053) (lf 9002812830075578630164)) (node (lf 61026049810447) (lf 6040502355) (lf 140204578889967) (lf 107764085456946))) (node (node (node (lf 17583095822) (lf 135250265948186) (lf 17583095822) (lf 17583095822)) (lf 16711622809) (lf 120410684874907) (lf 8781532961585907662860)) (node (node (lf 14161436819) (lf 9076743933653255077930) (lf 14161436819) (lf 14161436819)) (lf 5100863557) (lf 128108474212521) (lf 7748524301755060109326)) (node (node (lf 1026919682631049348) (lf 115462009143366) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 114912724033677) (lf 65978684325942) (lf 8781559987581718446100)) (node (lf 16174686383) (lf 134704738771155) (lf 3408225) (lf 135253084520516))) (node (node (node (lf 10403045515) (lf 9076680879959936892964) (lf 10403045515) (lf 10403045515)) (lf 102816351084699) (lf 16980353237) (lf 9076743917160580661260)) (node (node (lf 14563877013) (lf 7453376416366379712562) (lf 14563877013) (lf 14563877013)) (lf 5839069255) (lf 62129856700463) (lf 1212436)) (node (node (lf 12416524453) (lf 8781695125257353756746) (lf 12416524453) (lf 12416524453)) (lf 131405532717255) (lf 136905641238745) (lf 107762474844186)) (node (lf 1089973376620331187) (lf 9003002018649834291348) (lf 8043744281021662281772) (lf 1720402))) (node (node (node (lf 7526974222789667537028) (lf 9224317882944665042980) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16980091061) (lf 14966972575) (lf 93468018163726)) (node (node (lf 8043618172539877081226) (lf 127555295051826) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 128107668906183) (lf 1085498367650955440) (lf 9002749779680795328532)) (node (lf 24741897609229) (lf 5436448841) (lf 9372081034555501134010) (lf 1343524)) (node (lf 134702859460787) (lf 5973401673) (lf 9224038646573628030988) (lf 137455463252086)))) (node (node (node (node (lf 106662426919044) (lf 8781532969282489057306) (lf 106662426919044) (lf 106662426919044)) (lf 16577388723) (lf 121510733439179) (lf 7748398199865981878284)) (node (node (lf 9731956877) (lf 9002902914162754109482) (lf 9731956877) (lf 9731956877)) (lf 1564857) (lf 16443547845) (lf 8781415869095107444750)) (node (node (lf 122058542669966) (lf 9224317900536851087428) (lf 122058542669966) (lf 122058542669966)) (lf 8043708269824413548682) (lf 139104664461493) (lf 107762072190996)) (node (lf 131403519221903) (lf 120410953375891) (lf 1148555359906676926) (lf 127555295051826))) (node (node (node (lf 11342651537) (lf 7453250307880231714852) (lf 11342651537) (lf 11342651537)) (lf 67623924949019) (lf 8191345281055680184474) (lf 7748524300655548481548)) (node (node (lf 86321931657363) (lf 134151828045866) (lf 86321931657363) (lf 86321931657363)) (lf 125907840344261) (lf 1117024664621449384) (lf 9224416950041839468558)) (node (node (lf 1491112) (lf 127556637229126) (lf 1491112) (lf 1491112)) (lf 990906280989720716) (lf 140204310421719) (lf 8781596016378737475604)) (node (lf 11879653521) (lf 134704470319301) (lf 3506557) (lf 1622086))) (node (node (node (lf 13624369291) (lf 8781541981979301953572) (lf 13624369291) (lf 13624369291)) (lf 9224227824150620029098) (lf 16980353181) (lf 134149814779916)) (node (node (lf 31887850700827) (lf 9224263847445717893170) (lf 31887850700827) (lf 31887850700827)) (lf 963883583378350274) (lf 132507192090831) (lf 137448886583316)) (node (node (lf 3892690987) (lf 9224444004624952574026) (lf 3892690987) (lf 3892690987)) (lf 131405532717199) (lf 1121530463204868280) (lf 127553684439066)) (node (lf 1482805) (lf 135804250415315) (lf 9150666041026793046100) (lf 137453047332946))) (node (node (node (lf 7527046286980976582788) (lf 7748434245155675324458) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 4228309039) (lf 1827033) (lf 115458251046926)) (node (node (lf 86322065875085) (lf 137450899849266) (lf 86322065875085) (lf 86322065875085)) (lf 14027399365) (lf 16443662547) (lf 7453250299084138692628)) (node (lf 95119232770189) (lf 16174948559) (lf 9372076526007534436538) (lf 137449960325156)) (node (lf 101716973625493) (lf 16711885015) (lf 97865930522636) (lf 9224110711864247484442)))) (node (node (node (node (lf 1613957) (lf 108861986488346) (lf 1613957) (lf 1613957)) (lf 12416639145) (lf 121510733373595) (lf 7453286323483111211020)) (node (node (lf 14026940557) (lf 111062083518506) (lf 14026940557) (lf 14026940557)) (lf 1515697) (lf 1908841) (lf 7305712371992677990414)) (node (node (lf 3490021413) (lf 9224444001326417690692) (lf 3490021413) (lf 3490021413)) (lf 1679437) (lf 9298276040563618382004) (lf 7453376399873705295892)) (node (lf 131403384971407) (lf 8929206032956583854226) (lf 3358983) (lf 135251876560946))) (node (node (node (lf 109961364504708) (lf 97867541135396) (lf 109961364504708) (lf 109961364504708)) (lf 138001394393267) (lf 9224371956382669815962) (lf 9224263826554996965388)) (node (node (lf 99516339658901) (lf 9224443987032766529578) (lf 99516339658901) (lf 99516339658901)) (lf 117111747289221) (lf 16846282987) (lf 90169885884436)) (node (node (lf 12416524453) (lf 137452242026566) (lf 12416524453) (lf 12416524453)) (lf 61028197556239) (lf 1117028513516011702) (lf 130851816718356)) (node (lf 3892740147) (lf 119311307415701) (lf 6641530507245635469328) (lf 137452242026566))) (node (node (node (lf 112709673787531) (lf 8560199067492894195748) (lf 112709673787531) (lf 112709673787531)) (lf 9224227823600260169882) (lf 14967070935) (lf 9224443970540092112908)) (node (node (lf 120407060603027) (lf 8781560004074392862770) (lf 120407060603027) (lf 120407060603027)) (lf 1646665) (lf 1144046262788374734) (lf 7453178241490100633620)) (node (node (lf 129205167055019) (lf 130857453863016) (lf 129205167055019) (lf 129205167055019)) (lf 131406606491791) (lf 68177976049722) (lf 135250265948186)) (node (lf 64324987412501) (lf 135804116164807) (lf 7305550241306580729868) (lf 1998964))) (node (node (node (lf 5301854223) (lf 9076599818465178959914) (lf 5301854223) (lf 5301854223)) (lf 12819325103) (lf 1777873) (lf 134149948997646)) (node (node (lf 121508719730843) (lf 8781541999571487998020) (lf 121508719730843) (lf 121508719730843)) (lf 15638143177) (lf 16577880243) (lf 9002776801278559600660)) (node (lf 846773498580123812) (lf 14027432081) (lf 139105067245757) (lf 111062083518506)) (node (lf 134702322458773) (lf 14564368537) (lf 115458116829196) (lf 93468823470106)))) (node (node (node (node (lf 11074183301) (lf 111061009776666) (lf 11074183301) (lf 11074183301)) (lf 12416622745) (lf 122610245066907) (lf 9224173754562449391628)) (node (node (lf 12013707411) (lf 8560235099588448108586) (lf 12013707411) (lf 12013707411)) (lf 1663171) (lf 66527500509225) (lf 9076599803072016171022)) (node (node (lf 810742502202318980) (lf 8781560015069509140550) (lf 810742502202318980) (lf 810742502202318980)) (lf 114912724082829) (lf 2023543) (lf 9002902902068126203924)) (node (lf 8781505959783715651726) (lf 46734814781461) (lf 3408159) (lf 115461874925636))) (node (node (node (lf 9597722763) (lf 8560172045895129923620) (lf 9597722763) (lf 9597722763)) (lf 105015911276715) (lf 14832853197) (lf 9076707888363561631756)) (node (node (lf 7822122132367603810436) (lf 7748515314347014651954) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8412670170696942895236) (lf 16846250155) (lf 108861583835156)) (node (node (lf 15637815465) (lf 9224471024023693590598) (lf 15637815465) (lf 15637815465)) (lf 131405666967751) (lf 136905775554793) (lf 9224470996535902896148)) (node (lf 133602945179827) (lf 8117540287063797563540) (lf 9371783745845017919518) (lf 134153975529546))) (node (node (node (lf 95118293049477) (lf 9224281854147646013476) (lf 95118293049477) (lf 95118293049477)) (lf 12685107357) (lf 14967038159) (lf 8781316789903305113614)) (node (node (lf 8043492070650799079562) (lf 8560235103986494619698) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 128106595147973) (lf 1144045712696787118) (lf 7231862348601457147924)) (node (node (lf 1053944579064422538) (lf 9224480053213180903534) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 8781650092566125297806) (lf 139105067032763) (lf 107763145932836)) (node (lf 101716973740197) (lf 1108004270019068102) (lf 81373255860236) (lf 135255903092846))) (node (node (node (lf 113810124972175) (lf 7748515309948968140842) (lf 113810124972175) (lf 113810124972175)) (lf 12819292319) (lf 1876163) (lf 9224065669270903930894)) (node (node (lf 990878240020267148) (lf 7748542345840383574084) (lf 990878240020267148) (lf 990878240020267148)) (lf 6040420427) (lf 2007157) (lf 7453286327881157722132)) (node (lf 846773498580074636) (lf 50033618231379) (lf 139104999932092) (lf 130853293113386)) (node (lf 9002839869819446395028) (lf 1794139) (lf 135249326424076) (lf 7453286331179692605466))))) (node (node (node (node (node (lf 1204363) (lf 7453367395972985421850) (lf 1204363) (lf 1204363)) (lf 12416639155) (lf 50033349713947) (lf 7305649320498383061004)) (node (node (lf 927837190414786698) (lf 7748524317148222898218) (lf 927837190414786698) (lf 927837190414786698)) (lf 516157) (lf 16443580645) (lf 9076536752677232869390)) (node (node (lf 105014032031887) (lf 115461874925636) (lf 105014032031887) (lf 105014032031887)) (lf 129207314784459) (lf 139104933028021) (lf 9224173758960495902740)) (node (lf 11879702699) (lf 120410953392339) (lf 140204578824415) (lf 108863597101106))) (node (node (node (lf 11342585989) (lf 137449289236506) (lf 11342585989) (lf 11342585989)) (lf 1531963) (lf 138003407855771) (lf 9076680866765797359628)) (node (node (lf 945853788618653843) (lf 9224317886243199926314) (lf 945853788618653843) (lf 945853788618653843)) (lf 5637734469) (lf 132506789159081) (lf 108861181181966)) (node (node (lf 12282355881) (lf 9002956972751445442630) (lf 12282355881) (lf 12282355881)) (lf 121509793800333) (lf 69277219209270) (lf 9076707892761608142868)) (node (lf 11879686313) (lf 121510330785989) (lf 3539297) (lf 137452107808836))) (node (node (node (lf 11476787339) (lf 9224254832549881741348) (lf 11476787339) (lf 11476787339)) (lf 138001260109995) (lf 14832803997) (lf 9224317869750525509644)) (node (node (lf 118759605084308) (lf 108863597101106) (lf 118759605084308) (lf 118759605084308)) (lf 5839118407) (lf 69276749652046) (lf 130851816718356)) (node (node (lf 1400875) (lf 134153975529546) (lf 1400875) (lf 1400875)) (lf 113813078204559) (lf 136905641238713) (lf 108861986488346)) (node (lf 1089971177462849682) (lf 1761367) (lf 8043744288718243676218) (lf 130855977467986))) (node (node (node (lf 7527046280383705464964) (lf 7231925411090868355114) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12684992669) (lf 17114587295) (lf 97866064740366)) (node (node (lf 1286173) (lf 130853829984306) (lf 1286173) (lf 1286173)) (lf 14564270279) (lf 132506722107568) (lf 6567806583544469602324)) (node (lf 33538124898317) (lf 7583965261) (lf 9372081034555501002938) (lf 130852890460196)) (node (lf 99517816152213) (lf 8120901719) (lf 84671790792716) (lf 7453223280784909303834)))) (node (node (node (node (lf 1155205) (lf 9224254827052323602458) (lf 1155205) (lf 1155205)) (lf 16577454263) (lf 138003542139091) (lf 9002776796880513089548)) (node (node (lf 11879456911) (lf 9076689890457726533674) (lf 11879456911) (lf 11879456911)) (lf 1564849) (lf 16443547813) (lf 9076563774274997141518)) (node (node (lf 1351717) (lf 130855037943876) (lf 1351717) (lf 1351717)) (lf 8634004080183119200394) (lf 139104664330421) (lf 8781532965983954173972)) (node (lf 12819226795) (lf 8929206034056162730178) (lf 1148553160883421374) (lf 1458226))) (node (node (node (lf 13490135185) (lf 93469494558756) (lf 13490135185) (lf 13490135185)) (lf 67623924883483) (lf 9224371956933029675162) (lf 108861046964236)) (node (node (lf 117108257235091) (lf 135251339690026) (lf 117108257235091) (lf 117108257235091)) (lf 112713432342661) (lf 1080992018976014504) (lf 9003083042754686468110)) (node (node (lf 1491118) (lf 130855172161606) (lf 1491118) (lf 1491118)) (lf 1695823) (lf 140204310192311) (lf 9002956945263654748180)) (node (lf 16174686377) (lf 117112149942421) (lf 3383707) (lf 130855172161606))) (node (node (node (lf 13624500363) (lf 9002902910864219226148) (lf 13624500363) (lf 13624500363)) (lf 9224227824150620029082) (lf 6376087639) (lf 135249326424076)) (node (node (lf 49481915793435) (lf 7748542335944778924082) (lf 49481915793435) (lf 49481915793435)) (lf 113263121064130) (lf 132507191861423) (lf 6272586620770541846548)) (node (node (lf 102816082665643) (lf 9224480033421971603530) (lf 102816082665643) (lf 102816082665643)) (lf 131406606491847) (lf 2056315) (lf 1261594)) (node (lf 33538661834789) (lf 135804250415303) (lf 9372026973210245202010) (lf 1900648))) (node (node (node (lf 1171471) (lf 97867943788586) (lf 1171471) (lf 1171471)) (lf 4228309023) (lf 1827025) (lf 127552879132686)) (node (node (lf 103914386186389) (lf 9224443991430813040690) (lf 103914386186389) (lf 103914386186389)) (lf 14564270277) (lf 16443662515) (lf 7748398204264028389396)) (node (lf 103915460059277) (lf 14027448465) (lf 2072701) (lf 97867943788586)) (node (lf 134702591025317) (lf 14564384921) (lf 107761535320076) (lf 6567806586843004485658)))) (node (node (node (node (lf 10000375941) (lf 8781541976481743814682) (lf 10000375941) (lf 10000375941)) (lf 12416639129) (lf 138003542139035) (lf 7748434228663000907788)) (node (node (lf 14027202705) (lf 8781559999676346351658) (lf 14027202705) (lf 14027202705)) (lf 104466222612656) (lf 66528037642313) (lf 7453286324582622838798)) (node (node (lf 125905692598437) (lf 9224480030123436720196) (lf 125905692598437) (lf 125905692598437)) (lf 44535388921925) (lf 9150688575524852891828) (lf 7748524305053594992660)) (node (lf 12819226767) (lf 8929206034056095482002) (lf 3391773) (lf 137450899849266))) (node (node (node (lf 109962438246532) (lf 9224173767756588924964) (lf 109962438246532) (lf 109962438246532)) (lf 103916399583387) (lf 6241820701) (lf 7748542315054057996300)) (node (node (lf 99516339626117) (lf 9224471008630530801706) (lf 99516339626117) (lf 99516339626117)) (lf 8412670172896167502018) (lf 16040943819) (lf 93468420816916)) (node (node (lf 1384613) (lf 9003083073541012045894) (lf 1384613) (lf 1384613)) (lf 61028197523471) (lf 1144050661371592886) (lf 134150351650836)) (node (lf 3892756531) (lf 134705007206597) (lf 7895981168451274506268) (lf 115462277578826))) (node (node (node (lf 86321394720901) (lf 8781559996377811468324) (lf 86321394720901) (lf 86321394720901)) (lf 8389107741) (lf 14967070927) (lf 81373390077966)) (node (node (lf 120407194820755) (lf 9002920932959310135346) (lf 120407194820755) (lf 120407194820755)) (lf 57729259987013) (lf 1144046262788374702) (lf 84672327663636)) (node (node (lf 837765199746654346) (lf 135255903092846) (lf 837765199746654346) (lf 837765199746654346)) (lf 8781650092566125297862) (lf 69277487677498) (lf 137449289236506)) (node (lf 31339638464533) (lf 135804653068487) (lf 8781289767206029213708) (lf 2015350))) (node (node (node (lf 96216999387275) (lf 9224173771055123808298) (lf 96216999387275) (lf 96216999387275)) (lf 12819325087) (lf 122060556402896) (lf 135249460641806)) (node (node (lf 103914386137229) (lf 9002902928456405270596) (lf 103914386137229) (lf 103914386137229)) (lf 8560262142083443769540) (lf 16846315731) (lf 9224137730163476873236)) (node (lf 792728653582860428) (lf 16174948553) (lf 139105067049149) (lf 115460130095146)) (node (lf 6936804533563976614036) (lf 16711885001) (lf 1146892) (lf 9224137733462011756570)))) (node (node (node (node (lf 13221666949) (lf 115459056353306) (lf 13221666949) (lf 13221666949)) (lf 16711622837) (lf 138003676356811) (lf 7453367388276404027404)) (node (node (lf 14161191059) (lf 115460130095146) (lf 14161191059) (lf 14161191059)) (lf 1728707) (lf 65977744687144) (lf 9224173755661961019406)) (node (node (lf 1026919682631073957) (lf 9002920943954426413126) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 121509793849541) (lf 69826975031351) (lf 9076689878363098628116)) (node (lf 11879702701) (lf 64327135158293) (lf 3375425) (lf 1605700))) (node (node (node (lf 10403029131) (lf 107763145932836) (lf 10403029131) (lf 10403029131)) (lf 138001528610995) (lf 16980353243) (lf 9224281840953506480140)) (node (node (lf 7822230218758660702340) (lf 107764085456946) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8412670172895966150788) (lf 15772246187) (lf 111060607123476)) (node (node (lf 1515689) (lf 9224480031222948347974) (lf 1515689) (lf 1515689)) (lf 114912858267791) (lf 136905775554777) (lf 90170288537626)) (node (lf 133603213631667) (lf 9003002018649834406036) (lf 7822320299542938452008) (lf 135253487173706))) (node (node (node (lf 112710479093893) (lf 115459727441956) (lf 112710479093893) (lf 112710479093893)) (lf 16980091067) (lf 17114587351) (lf 9224038647673139658766)) (node (node (lf 8043618172539944263826) (lf 115460666966066) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 13490512069) (lf 132507192074449) (lf 7305649324896429572116)) (node (lf 1417261) (lf 8781650092566125265038) (lf 140204578791611) (lf 108862657576996)) (node (lf 134702591025331) (lf 1108007568621101254) (lf 6567707499954620760076) (lf 137454926381166))) (node (node (node (lf 113811198713999) (lf 107763548586026) (lf 113811198713999) (lf 113811198713999)) (lf 17114325175) (lf 1990891) (lf 6567779558648170446862)) (node (node (lf 990895282651873428) (lf 111063828348996) (lf 990895282651873428) (lf 990895282651873428)) (lf 6040436811) (lf 68177774944308) (lf 7748434233061047418900)) (node (lf 1433647) (lf 49483795300435) (lf 139104597278908) (lf 134151828045866)) (node (lf 9002857884217955877012) (lf 67626206978131) (lf 137448349712396) (lf 7748434236359582302234))))) (node (node (node (node (node (lf 1597579) (lf 7748515301152875118618) (lf 1597579) (lf 1597579)) (lf 16577405111) (lf 67626072694811) (lf 7453223273088327909388)) (node (node (lf 927837191354318991) (lf 108863060230186) (lf 927837191354318991) (lf 927837191354318991)) (lf 1441185969646010416) (lf 15638241477) (lf 9224110705267177717774)) (node (node (lf 122606218076303) (lf 8781596042767016542276) (lf 122606218076303) (lf 122606218076303)) (lf 129207314800843) (lf 136905641074869) (lf 7305793440084505690132)) (node (lf 11879702671) (lf 133605092925651) (lf 1148555360443678942) (lf 111062620389426))) (node (node (node (lf 13490069637) (lf 7231889378995314442276) (lf 13490069637) (lf 13490069637)) (lf 32439015923739) (lf 138003407790235) (lf 9224254819355742208012)) (node (node (lf 1220629) (lf 127554758180906) (lf 1220629) (lf 1220629)) (lf 5637767237) (lf 136904835670185) (lf 9002902898769591320590)) (node (node (lf 12215238824) (lf 9076743949046417866822) (lf 12215238824) (lf 12215238824)) (lf 990906280989769924) (lf 140204444672215) (lf 9224281845351552991252)) (node (lf 11879686289) (lf 134705007206611) (lf 3391869) (lf 111063962566726))) (node (node (node (lf 13624270987) (lf 7453376408669798318116) (lf 13624270987) (lf 13624270987)) (lf 138001260109979) (lf 16980353229) (lf 127552744914956)) (node (node (lf 1269787) (lf 8781541989675883348018) (lf 1269787) (lf 1269787)) (lf 47284235075655) (lf 69276749652014) (lf 134150351650836)) (node (node (lf 3087368235) (lf 135253487173706) (lf 3087368235) (lf 3087368235)) (lf 131406606491851) (lf 1121531563521802424) (lf 111061009776666)) (node (lf 1089973376486105234) (lf 65426781003847) (lf 8855392028460266979400) (lf 134154512400466))) (node (node (node (lf 7527046286980976582794) (lf 7305712387385840779306) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 16980091037) (lf 1585318752055656528) (lf 107761669537806)) (node (node (lf 15944730714125) (lf 134152364916786) (lf 15944730714125) (lf 15944730714125)) (lf 15638012103) (lf 16577896691) (lf 7231889370199221420052)) (node (lf 97318390292645) (lf 14027448525) (lf 9372081034554964132026) (lf 134151425392676)) (node (lf 134702322573477) (lf 14564384981) (lf 90169349013516) (lf 7748371185964799000602)))) (node (node (node (node (lf 1220741) (lf 7453376403172240179226) (lf 1220741) (lf 1220741)) (lf 1107989974287311026) (lf 121510733439131) (lf 9224137725765430362124)) (node (node (lf 14026940559) (lf 9224263843047671382058) (lf 14026940559) (lf 14026940559)) (lf 1548473) (lf 15369543845) (lf 9224137726864941989902)) (node (node (lf 2953117733) (lf 135253084520516) (lf 2953117733) (lf 2953117733)) (lf 8634058123378647646346) (lf 9298276040563618513108) (lf 9002893894868871446548)) (node (lf 11745452175) (lf 8043744303020015894674) (lf 3514795) (lf 130853829984306))) (node (node (node (lf 13490266257) (lf 7305712384087305895972) (lf 13490266257) (lf 13490266257)) (lf 103916399648939) (lf 9224371956933029609626) (lf 8781541968785162420236)) (node (node (lf 99516339626131) (lf 137450362978346) (lf 99516339626131) (lf 99516339626131)) (lf 125908377215173) (lf 1117020815994978472) (lf 9224470993237368012814)) (node (node (lf 1384489) (lf 134153707094086) (lf 1384489) (lf 1384489)) (lf 61028197556295) (lf 1144050661371822294) (lf 9224317874148572020756)) (node (lf 1466419) (lf 134704470319253) (lf 981891933633462330) (lf 134153707094086))) (node (node (node (lf 1155085) (lf 9076689887159191650340) (lf 1155085) (lf 1155085)) (lf 9224227824150619963546) (lf 6376054815) (lf 137448349712396)) (node (node (lf 49481915809819) (lf 8560199075189475590194) (lf 49481915809819) (lf 49481915809819)) (lf 117661167575234) (lf 140203773485263) (lf 6567734525950431543316)) (node (node (lf 96218878664843) (lf 137453047332946) (lf 96218878664843) (lf 96218878664843)) (lf 122609439662223) (lf 69827377979451) (lf 130852219371546)) (node (lf 29140480991253) (lf 122609976631495) (lf 78074720927756) (lf 137454523727976))) (node (node (node (lf 2080514063) (lf 8781451913285289263146) (lf 2080514063) (lf 2080514063)) (lf 8523341855) (lf 1810649) (lf 1163278)) (node (node (lf 121506572230805) (lf 7453376426261984362564) (lf 121506572230805) (lf 121506572230805)) (lf 15638012101) (lf 16846348531) (lf 93468420816916)) (node (lf 97318390243469) (lf 14027432137) (lf 1711436585662906428) (lf 107763548586026)) (node (lf 103915996881045) (lf 14564368585) (lf 108861046964236) (lf 7231889373497756303386)))) (node (node (node (node (lf 11074117765) (lf 9076689881661633511450) (lf 11074117765) (lf 11074117765)) (lf 16711622839) (lf 122610245066955) (lf 97865930522636)) (node (node (lf 936845489248256140) (lf 9076707904856236048426) (lf 936845489248256140) (lf 936845489248256140)) (lf 1614019) (lf 66528037642281) (lf 97866064740366)) (node (node (lf 125906229469349) (lf 7748542346939895201862) (lf 125906229469349) (lf 125906229469349)) (lf 42336231399437) (lf 9298262528114529304756) (lf 108861583835156)) (node (lf 16040583343) (lf 1744981) (lf 3490077) (lf 108864805060676))) (node (node (node (lf 109962438312068) (lf 7305793448880598712356) (lf 109962438312068) (lf 109962438312068)) (lf 138001394393259) (lf 8389369885) (lf 111060070252556)) (node (node (lf 117108525670533) (lf 7305793456577180106802) (lf 117108525670533) (lf 117108525670533)) (lf 7822338331541218279556) (lf 16040943787) (lf 97866467393556)) (node (node (lf 15637749925) (lf 9224444002425929318470) (lf 15637749925) (lf 15637749925)) (lf 114912858300615) (lf 1144050111280234678) (lf 137448886583316)) (node (lf 102816619602099) (lf 121510330671253) (lf 7600869292068403839004) (lf 1654858))) (node (node (node (lf 112710479126669) (lf 9002920925262728740900) (lf 112710479126669) (lf 112710479126669)) (lf 12685107381) (lf 17114587355) (lf 7231790287708884205582)) (node (node (lf 120409073901723) (lf 9076707909254282559538) (lf 120409073901723) (lf 120409073901723)) (lf 114912455614661) (lf 1080995317913600174) (lf 8781343814799604269076)) (node (node (lf 1053937981860438154) (lf 137454926381166) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8191291231262545068174) (lf 140204713140443) (lf 93469494558756)) (node (lf 33538661720085) (lf 999917878962176198) (lf 9076437672385918910476) (lf 2048122))) (node (node (node (lf 113809185431691) (lf 7305793452179133595690) (lf 113809185431691) (lf 113809185431691)) (lf 17114325179) (lf 1925349) (lf 137448483930126)) (node (node (lf 121506572181645) (lf 9076689904751377694788) (lf 121506572181645) (lf 121506572181645)) (lf 1663051) (lf 16846315699) (lf 7231925398996240449556)) (node (lf 846773498580123788) (lf 14027399313) (lf 139105000128732) (lf 127554758180906)) (node (lf 9002857885867424759972) (lf 14564270233) (lf 130851279847436) (lf 7231925402294775332890)))) (node (node (node (node (lf 13221798021) (lf 130852219371546) (lf 13221798021) (lf 13221798021)) (lf 12416524441) (lf 122610245001371) (lf 7748515293456293724172)) (node (node (lf 12013756563) (lf 8781596028473365381162) (lf 12013756563) (lf 12013756563)) (lf 1613893) (lf 132506789388457) (lf 107761669537806)) (node (node (lf 1026915284316102788) (lf 9076707920249398837318) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 112713566560397) (lf 69277286588502) (lf 7748542319452104507412)) (node (lf 11879702697) (lf 64327135043605) (lf 3522881) (lf 130855037943876))) (node (node (node (lf 11476770955) (lf 8781532974780047196196) (lf 11476770955) (lf 11476770955)) (lf 138001528610987) (lf 14832853149) (lf 115458116829196)) (node (node (lf 7822230220957683957892) (lf 9002893911361545863218) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1630279) (lf 1126030764498567338) (lf 115458653700116)) (node (node (lf 15637881001) (lf 115462277578826) (lf 15637881001) (lf 15637881001)) (lf 131405666967695) (lf 136905775554745) (lf 93468823470106)) (node (lf 133602945163411) (lf 9002984002601856041108) (lf 8855392010868080934952) (lf 137452510462026))) (node (node (node (lf 112711552966797) (lf 8781596025174830497828) (lf 112711552966797) (lf 112711552966797)) (lf 12685058221) (lf 14967038111) (lf 84671925010446)) (node (node (lf 8043618172539944263818) (lf 9002956961756329164850) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 128107132035271) (lf 132506789224625) (lf 7748371182666264117268)) (node (lf 26941055131685) (lf 8781650092016033906830) (lf 138004481663163) (lf 111061680865316)) (node (lf 103915996995749) (lf 1108007568553951430) (lf 7748299120674179547148) (lf 135256305746036))) (node (node (node (lf 113811198828687) (lf 9002893906963499352106) (lf 113811198828687) (lf 113811198828687)) (lf 12819226783) (lf 1925315) (lf 7231862345302922264590)) (node (node (lf 990895282651824268) (lf 8781560013969997512772) (lf 990895282651824268) (lf 990895282651824268)) (lf 120410416455883) (lf 65978550091828) (lf 8560090972305744085012)) (node (lf 61026184060971) (lf 5772050515) (lf 2089087) (lf 135251339690026)) (node (lf 9002857885867424645268) (lf 67626206978123) (lf 84671790792716) (lf 8560090975604278968346))))))
set_option maxRecDepth 524288 in
private def p20208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77c5444ae987e60312573c44106512b961b582cc95c704dc0944ae183ce0712536c40514d92b7e1cb8add87f60e0256dc37314292b6600b895c95af0dfc56ac2d3078a0b3a54cc2ef153101ae1cb839280cf01ac000806695a713d41c9839107922aea568c33b15392b3e2b4856304fa284a566c56b0ac209742be4acb84c615f2564c2170a8d0b7e19d82df05992b1e05181c6958b0b741674ac380c6067413281729583089c4b543a9813a0ea41c94abf89160eac15e4a1785a6285a55ecab307252aee206841908e92ae62b4857d0512163255bc3ab156b0e44559c00305792ac627a839494a704fc0944241813203ac00a89e1017602fc11c824114a52abe2598aa4955b0dac2704aab89662932554c189154f04ec0944aa589d20952551c40507012a861cb8380953f004c16e89a8953b0b5c166456785b60b322b2c56708fa159254dc183028d2a660098990952f0cbc1634a9585b60b3a549c3eb0a8d2a4614b848709052a3e0078036951b0804097812a951704d408d44ff8a7213fa544c233038d2a1e0968129020a2a16109820e9507101417d4a7f847229fa0f6c1ed0266275a540c1d3036129fe120829494fb07bc0914a7b8896099c07f4a79831229de098812894eb0c9415e4a73878e1d72538c36b14e1285e50b82cc94e306b42724a6f825e043a536c99b14d70bf4534c3c5148525fe202897f0599271e0a48113044a271a533c2dd056d2996097812894c706640944a61839e06c252fc39d06fd29761008a5b825a29660be814694af08040a5817d025929561cd837e94a7086c14a4a51821e051c097817d0251293e01e8019052e002a526c29709d227ca525c227036605240e5815d0245292625982991309291e1cc837e948b123c15e4a43865a26d250bc32d05f1283627b82471413027c0e3498589d226124f0c03d013203ac07049c78396071a4cdc405070516b614b89c6817b003c05e45938432266a011c5ad0b26008a4b2c29712c9016e02d8a1693a70a7450442bb803e0aea4d2c259141907ce00d81f2932f0a5c4f045a1853a16824c3c017130d264614b89a48b3f006c4cb42b9852e0ae2186c29b06190ade14b82b6857b0a5c15e4391853a0e421c7c29d071d0e3614e838c856b0a5c15a42cf85320b3a166c29905990e4e14e8392872b0a741ca430985360c22188c29b06210c2e14d830a861f0a6c1874591852e274a233c04d13210a1e14384670b22167a2cec59d050d290601d808b00c90b4614c835105a128fe04580828a3b06d428e8382947b022c040435f88060bf21acc35f08da0d622c7c0450b1d28ee20282fc94730fec17e4a37804a020251ac025001528ce0c7812c837b063c24181bd025928c629c8522945f0fec1c14a2d8b021552515c40905f928a611281b4944f101c1c14a2582c60522511c17d0295288610081b4943f0f1c1c14a1d8b02132228ec51d0aa9286e18982f894330b54151450988120bea280c5010a12120a50bc0b704ca03fa50ac1a7012d284e22b858c898f131c24b8520817b030405e4a1186de10ec23a4a0f86ee025a506c14d135d282e0d38176941313cc051839493a7004c24389d2940f08544fd4a0588d211b41944a0387d2116c500c36908e916662338599020527fe0e881d90df127f6275829d013a0ebc1c949fb87da03124e3c329056d163e0c7815a886f00544e34255890a120a0f9c48d03e503a612a84370b1e03a24f3c03d13cd27e614c801305ba0ae24fbc4e7090527d6276848293e7122c24149f18532120a4f7c22d029127b616e803293d7013400549e9808a002a15dc48f0575279e00a809900152796023800a93c702644dd40e984aa03a22d0c09d072116662d085ad0b31278600e82bc93bf0f141bf49dd891a1442161c2c30549276e201838293b311f428749d7891a04824eac2d30545274e17782b893a3063c09445198146002a289c51908f2144a4e7c00d0015273602180a113970a5c4be49c98022002a4e3c03f0015271600a800a8b57010400545a98096002a2d3c5a90b4d165e007800a8b1f165c2c785ab0add270e27b8247013e07224e0c04301c526fe18b82fa937b02844ddc043001526e60ec8112936f118423a49b585320b422cac59501d1037e21f80de935b096c1388294885726b421549b389d2120a4d7c19d02ed037e22a847481bb037c00280dc8b4b0a5c1b48455135e169423a82ff07de0af24d8c37509c926be21c843b057916961b485a508e926b61c7839109ea10ba4d5c2ff065126a614b82ba8b4b0b641ab45a3807a01822c8c5910b49165623385950b52168a431c863080a216a4d3c22b10c9269624382ba934708f427b82090385268611e820909ee0722253c4a70a95267e2778482933b12ec241499b84be069414a4999888e15f24cbc1eb132b04cc0904989852e26224c9c4f70905264614d84bd0621263e2c18536931b12ec122815a931712cc24142cb85320b2a4c4c3ad0725261e01f816b00c126162468482930713cc24149818136002a0f9c1f3024525fe19682fc92fb004c005497b8536006418f82bc92f30e641c04977803a002a4bac3c5070525ce16d84a892e3089c0da496f81ce02a24b6c1d1036525ae0e981b292d30c4c17d4967865e0bf24b2c01912b9258e01d808b0109258605181c892bf00344aec03b0015) (ReplayFast.packedGroup 6 0xe52609c34b182530de2c08524980706440944bf1890a14ec25549d388060bea4d1c4bb0ad1263e27980a3039214b44e94505815a0312250c20b09e612cc2c18531180612844d1812d025606241108294894313cc10584b30b06300c298898f043a128411e812d03120a52250c20b09e614c41f581c3039225842b1856b0012141461b812b090612845f84c038466300c13181c29883001425c842116ea0e342208c3f97e611d261ec19d02f51b8e61e86e307362102145c09b013e118c0848289051609ec13a81ff038530f61cc839d0db530ee04f8231038d30e611781c7000a056261bc45307ad30d622f8108975f12f45d74507843a141c2a543b187620ed423a4c33859e0da44da4c3187da0fcc1c64c2f84be07d2616c30f06ce0c42615c013056d30a621d832896a7019c030843b16a5309e05480c9036530960e58397017d308e0f384ed0a2d29d600c8a749843143c10e8516983f0c7c1854c1d839e306e08981b302ba08940ac4c1989722b324ebc27102462e2c4eb4b7986ce13d412884f515622de41c94c1787360e0260ac3d31369304e25a8310818303040184c1185b6121c2564c0f82fa2872606c58309a5302e1a280829813073c0d94c07890a14ec2574c0589da0712601c4f70466158a600c13d17b200e203ec36d00f92ffe10c821102552ff614a8231041d03fe21f80fe97f70b9c1664179806200dc1bb8a1482eb05d4148817897f30a4c147821102ee046a1efc03700620fa41bb847487b70f7c23583da97ef101c1c04bf583c60a525f9c3ef07ce0b3a5f8c5370a620f342a54bef88d211c41ad417180fa2bd20b7c16f02e20a525f6c27d08ba14b42c64beb80760654040827b02592f26023834506190aee14c82c917922c2422082ba95cb26d426b84d909662da24d8c9b115ca13925f4c371160d2f9e09a801109122b8c5f2c121164e04ac5f1c27904222bca5f0c48f02412f7e0088bd90d25231e0b581588d2700c45078b28866b15e42be8469087a16342b543318d260cc4199833511850cc64698331118d2f7621e857a97b72a2c1088b5497b308540954bd782b2056c0b4816717ab063414a46938d321a4c1978694977705ac0ab815904a62eea03ec1a100fa025a5e9c46906552f4625e827904e22cca588c28116212f0e2b2856b09d215f25dec01f091e013425e8bbd0246047c0ac825717852f3e230827d0b112f3626984db1797068c2724bc99406116c15d83e708e9291600f848f148a0c3c58483ef08aa10e45004467897a2ebc2338bc7859a26d4508c45314212f0618b82a29777005c0b58b2d17762f040914bc588060e025e0c25717812f0e25e8b3502ae09cc5e0c19f05292efe22480fe977b050c08f4995802226525ddc16b002e2cb410c812297730f9c1ee44e386ea138a5dbc011026a2ec25dac19902592ece22084749763047c12f8120975f01341864bad86ce0d6a4c3c169130e005c1308122951700445454bab802e2a2a5d4c5310a6e2e9e1f5854a974b11842c54b1188c22c425d1c2d505492e86022818f096e2e465c8858e973f10845584b9d82b609640ab4b9b828204a25ccc4b709b528461f48a10972f08dc0ac4b8f82522e3c0ad4b95863a0b6423a4b93809a12f45998b9182522e3e0ab8b8d84e22e2e1098b829713056c5c18156970f09d40854b8588c6119426d4b35897a2cd25c1c1a504b20a525c0c39f05492dfe0c7808096fb13e41c84b7b832204b25bcc3e716ef116c23a4a7189aa136c538812896eb10841874b7389ee071a06bc27508b2035c0844b7189ee07125b7c03b01160034520806304ca03f25b6c04709720c3a564c52915912dae1f58548894f08842534b6988ba2da258bc087010a117c13d8b1696d309f4296858896cf0fe40624b65801e003407f4b6387f2152a5b0c0c305da00ca129c03f02ae09cc0ac4251887611041c9413f827e081c09541fd84a20a2412941fb83fa0a3c0fd42c7878e0b1a0e0c1c116bf072c0884b5d844a06ca5adc4bd09052d66012808496af08a40d94b55826a04aa5a9c019064d2d461ce8380969f13d44ce4b4d89de26725a5c08b00652d2625d824902b12d1e01f89ce968b00f44e74b43845a052a58ec4bb1639262604e8988948300345204b4185560c9a59fc3990549260600a8980967b00540758099017d2cee02380889673060c0a54b378096108c1874b35809a0562599c04d02b52cc6020831f0619128e01884a300652cbe1e3837e965b05ac00b811e965708045194b29802204d401b4b2780222c9a28fc5810a3d2c9e09a811e964b076408845c782c626e224bc4970b8d2b560ae810e86fb0e641528ad506f92c8e051839496430c5c17c40558086036402a8080963f2b5424e4b1d809209240ad4b1b85fe10a258cc24302b52c5e021810894a3058c5284b1582c6043a589c22903692c46268858c961f085c2a44b0d8002025c0d58036885711bc23583f307da10aa585c439085d2c2600f82b8960f068c270419b8336067c0954b0589ea10940508392960709e41074b0185a60b3a57fc105032a022257ec39707f60e4a57dc20102552be6510812a95ef10940508ab095eb04d409449bd853a26f2579c25f033a0a52578c9b515df0b341f483d8959715ac2b1843d15952bb629c849c95d713a4286856889fb14e427e4a8989ee)) (q (ReplayFast.packedGroup 6 0x323a07ac02101ea19ba67bc0df0f85318e0e7811096df11e429e852e86430c8423c8477000a2dbc188834906360e8c1c683ed18c502be24682bf004219bc05780aa99eb073c0324cf3804219ba678c881101a089c4604ceb8e86027c3c140df81be33ac677c48f0f391d66359809b0eb133b60968213025133ae01080df057e02ac18f879c99bf1b1c04d879081bf037c66f82d5167e338e24687d299bf037c661c4890f99050e0a181eb0235037e15f802101bd30c611381489723081c09641a588ee2f3207bc74d01321b0a06fc0ab0cde001423b84a301be0c44002808b12c6020c618827f08b2042206fc4850626037c15140f5800a034a06fc34906260b4c16a8b4b0636030c62a86c081a711dc058c18f172228ca057c08b000a11dc1a5831118622dba055c66f0946001423b830d0672311c22a800301162904069806300be02bc05580f501ee02c406f809d169600c421683f5034a144c0b9855b0b1d019600284771835017e001800501a60194031826500bd2d061cd8ba28947000c002847715ba19bc0458cc3011611ec4f3800508ee335c5b784a30622030c5a04cc3988e0c3403183390156037c2518b6109212b76001800508ee2b74337808b01a6335c618831106920c6c1798141006931561cd82a69863001417f80d50105034e0018005188e034c0314add80c219bc002847908ee022c56e8cd7014a128c5b78311069230c418d4b6f85fe337a5a0c3490635128e00184a295bb022c0018005188e338c5b740618136027c3378add00c20aaa561c39b05490aae669846908da11ac5b78b410116000c62a428b848a0562030cadd013e026c23b80610916064a030cadd013e026c0518479051601820c9c003000a022c0c982ab0102118c0848289051a05cc58542ab95860d9c193819919d1064e0028cc308c6042413a807f02b501860018005011602040c98ac306ce01841558b4b006a087c062819908d60d52030c0610921064e002808b0102000c6618193086633a41aa8b6f08d60aac62acb4b0317315401a406180060014045808115860d9c193846f19d211240c5806102e60a3c06284a29587022c001800515862902661c005011602040c98ce919862dba674c46908e20d52673cccb0061337e0028cde95bb2b74672c0a30f85338e21f806299c326642b44cdf8116334c22c808299bb068414a4cdb841628ca631ca0316952b766318adc99a700146694cd981361b0a631cc6309161e72631c09b18c61b0a66bc31f0921318e002839b18c52b7604d86c319ae1f4c23b839d09220c7c56e8c4699af026c001808b02823356018812b040a332a669c08b12c6020c668c27f0211333e19a8ace999b0814096405f81fa017c21f8c46999703141fb803499930f9c1dd4cc788d211bc1eb4b0b80c2019422480fc959311545854a17942e0a8a0d1cbfb028204a40958ac903453316020831b08ea0cdc1864cc386ce0c9a660c341063532fe12f8172997b2ffc14a43c387ce0f0a0fbc25703ed32ee12f8257166932e613c8af2996f288452d4cb5801a050404982f1006931be23783dc86370c6c6374cb3825a2a140944cb1828204aa652c271194932ae23c8caa995f0b941674cad82fa2996532811099570f245f983909953089c52bca570369329e113896c96ef0c446168b76994b09cc0964c9f993e0a52651c46908d60f0a650c47108e60f0a64fc207193b04f40954c9b80c609940324c99872232641ca41a38592068c16484b106d613342704c9988720f0a64bc201024d3256140858a8347068c2584c93887a15da648c191173910ae21580c4991f0db41ae4c8981463222646c1d115f5322e11381b295f704440978afb0361322610581c4990f050401b4c858442152a641c2e10599320605181c498ff08945634c7d87920b3a63dc43908820c3a63cc3431369282604e8654939f11ec4e749df93be28225e3cbc706212de62108b7516f20c4263bc43908e931d617382ce94132c0415243c1848628221dfc3c108de0efa639c2490ad510de04e843698e315042584b97840215fc29b416d82da2e5a637c32108e931b60e88c6b845606ca634c34318cf0b34632c9b5061a28441884c6388ee03961c082a707f60c4c18740a9873e07641538313015226e4072815d00d11a4e09a8692975705ac5d54bfd84e22ff2630c2790215313e2208c4e97bf04d45ef417186da05c24ebc48d13ad0aee24782ba972b0b5c5ca4b8f971e04b2522ca45061910ce1b3843297f3084c5fc4b61803a2d8262fc4b3133d31760c6812897272e4c0964c5b830a29da5a5c00d16952ade2458ab68a0b0fcc2824c23891a308a591c4f9164530362598c0c9817011c6054c1f8082307a62cc21501892e865d08bb496eb12e45ba4b7f808a2dfa5ccc19117312c660248b1898a312f46284c3584f630d2283c3f10a0d129e1fa84a696c7088c5b14ac987d62b225a4c04916912df60518b7c96cf088c5b34b33897a2cca4b0c4f912c12c262478b08958f13e4563405b888a016a5adc29b16b52f56095812d026604c45ea4c57845e077c0e14c55843e0312629c36d012d3146026830e989f0eec239832a989b110c2bd4b9789762e5a219c47108e60da415c82b709160ef2218c43308d210c2625c4ed0a29312627a8482988f01041874c4582c6044a621c4f107a6) (q (ReplayFast.packedGroup 6 0x264a5d5c4f7133906765db8af5026a2c9c0958121033a09e465e4b5d95c604dc5f249a384ee16321a8c35103322b945da421d8a2e143c10e8b6a92d72dac28a48c7896a31a23a3c56d0e8d1fee25c8c488e8f072c28b4745845628b2032c05f00ca1eaa39ec09f0e891b063a280a10f511ace0e9884c8d631fec2dcc09b013e1ac21c5ca6d0f6d0196032838b0ae31b0c04d878c89271d3404f878c871701945618ce50f190d3e3c7809f0e9d0c863a3809f0f0d094e3c580a30f8108de0c18b4281831e1c05187b480cb019406080f682e31d4404c86c682db1acc04c873c82b31cfc050877482870c4c62840c195863434032c0c100ca29b468840c18182089c4b580c1044e3024671411587a60b3a060c0c119ea1de2060cce3073e074c4b787790ec617d423b800516ba231a032cca902b203043b180650ef103063db832108ee000c00287790d86119c1298c5b022a05c4060814282b332a43bc832119c6342c3db800508ee2e3c0c286c3053e04342498491069e089411581590fae05b411b817a869f28846718d0b0f6e001423b8b8f030a06342338341069e0a7c0868493092234043e88479025604f414a82370fae162c2038a2d0faa14dc1e28a26869f3444190c321044e25ac6718d1f06430c8405383790d810c863bc87b7069e33d40e9839f09f6029c06381af08ee001414f8763175603e41c583210c7e039c2dc8bff188d0d3e3db829f1a16338c249810d0922073c05380c7035e31ac23c8477000a02941a787d708ce2e3c28d8c4108420d0419b8570869f02943ea834f0fad08de2338337068211e423b89a3046e15cc588856282db00145c7818d030a000c0b64d278f8a02743624bab84a62eaa1c5c39f054e0a9418982d318a20e2c167411588ee001408a4d2582821242691c39f0dd9348630b8a17862e285a68fc227181115c61e48b1108ea15c42b04d1d88ea2aec1d3838c997732ec5ff81f4869f0f4c620433d869e0cf423a4d0787aa0d3c4da49a3830a11e4683814d046e15cc23a8411134531064da8c3308f20d046204d1b8daa03d44004d1988be020a67cc33305f9335e1138cf8991f109c18742e5830a341a0b6cc8f02da0b940618cd705291c86561872080cb074403240c1800604f40604c739622109c6394d07831a327a285c50b0ac5331623b8005015132be65787f901361b42660c08b00c5323e647841d082233120d1c1a318e932be04c809f0df12c5e168835103322ed45318b17005e0b32647c31119820c3a0a6c3cd195d050e0c68bd7029a050a56bc34508cd094e0b58253191d2b0e1cd8ad71585039600280e49a0311dc0028c6899df08ac4474cd7827a00da1ddc477000a0eea4bac3fb12e92f26299827d17492f1e1e682ce877731ec61f432188ee001463d8bf3077502a65e48345178d01863c180a30f35017e05480a30f8602a404d805f091e122466b86c280bf1d8c02f8ce50151017e054805f013e026c15f802100c2341a02fccef073602a402f82bf0f6e0a9c18b83210be933be66c80a981521e323fdc6b701321d023a4c7490142028c3a046d38ff6026c04f86d28ff71fec04c86fa8cbf1d84050873c81bf08045aa40a981be02a467740df81be03d60e7865e81bf03d405480f701be329e653877881bf037c3ce465f8cbe06c266ac775013a1ad25c0c0a70149298635a80990e7d297652e8a6085570cb404441938282298a054c19305aa02a45c08d1101ee2a3468040a98152338a0c9ccc30153335468c81cf00be02a40898163018e029c086829f057e11dc2fa80210cde064c15540a9815234323a5c7c101421d2a68ccd110153335400180051a320e6c5d18d0b14a202a42fa4d1981ee017c68bc7b71a2b101417e82c5858a266a689c6bd01321d1a688c6c3013a1f0a687c721013a24fa684cd090142027436a482181322082671cce30ec534363e180a10e99330e66187629a171f3424287d29a03017c3db4a8d87322a8a32fca8d18c5017e32f805f19df33bc3b1465f9a021234244865f0f9a0b543e98b81013a1b0a32fc65f0f852b060e786c28e932b043a44d098d7e02643a4446388c60422683c79d09161f4c2fa86c303b20e744b7874c9a0b20cc24788bc9a0707644734cdf87360e6466f465f9a0233bc680848d09121f3432f87d29a03017c3b140f981f2096c67fc26502b133f60cc8a7081570e6c055473187360e64398411582ae04540944cfb8bea33de1138a2480bf3354528805e99af1e745a087cc80bf017c2fa4cd581ea1de256ec1d1039e1bca360c1af0ccb031c052465f87322e8a251c0210cbd037e24587d281570e64379405f80be122c24784870155017e02f879c8157008415f8cd70155017e01080df013a028c251805f00061b04332808b026a04ac018821519951b0615f8adc81bf128c06f86c101361e22360c0210946037c3608ac100060294335808b026a3352560c09f11b91b0601084a301be0afc03088dc894703d42518cf719f6027436082d517021b0a360c09d0142122467e86c115821d2a67ec489114d33ee02f87d299f304d457c4c8f800605ac62d814382862a2c0f78294975705ac5d58bdb188f32ec0fc44a380be0afc01084a28643008403040af884e0c4202fc0af091a33dc050805f064233ca02fc09d057e11dc0028c47061a02ac02f841700da) (ReplayFast.packedGroup 6 0xa8417c40e981d21b4c35880f68adb2cbc69a40e9927203a42b6898501d22a8c3db498587362f1249ccbd50ada24e41cd80e915461e9a074c985014e03a4063806500120de45f280a4930b15b42b849399aba1e122b6c0c706f206bc5c0856c8adf12ec5dd456d8da603a42b684b91a2d15b62b6856f130a29aa2b7c6d3127215b44d98021147603a40328009133a2cac2b749b381d201940048b2f073226ca535c6d312720f1c2b6899b14d515be2b78ba10ce529ae3af80e90a9a01940048483191a303a4d9c99d0f7526163698d1514f915b607480090ada2614535456f878e291c3ec456d8da615bc2b680e900ca002459589b30ecd2cae1e38a468adf2cac2b680e918360194699856e98370194004899f0ed12cae2b6876300ca000c53581ed02cd29ae3698939078e291c3e9456d81d20194004856d13661f4a2b6c56d194d24e60748065001224e22b6c0e900ca00244ce856c8e8f06d41008747021d15b6369856d01d200140108673031e163c4e88157047e04f45c14939933e1f522b7c009133e1dfa2b6c0e9097215b20b3cbb7026a2c9c0b3856e909b12e464740af897202ba3acc73d118903a636986b101d11b4e5ea87aa8b7308340ca812c8b4f100c60b459b825a14c4299845d192915be62e829481d303a407b456d83a2306a28ec81301321c5a074c7d701d2101c60b857081d332a42b780e900ca08ac203851d0b3615b43bf456f880e25e42b780e88b37101c115851d070206d41cb86d3004208042738a330ce915be115877d036a00841008a330ce506fe2cd85a70add03a60df80e917aa23120dfc1bf19522f54443456d89ce24e41c041bf818e03a42b684b7000a06fa2b6c0e917aa23142b680e904562f5420380c700ca0de405285b9109a1d6423e8bf712730e5c369c6d3036521365ea8407045616e40328bf70732213453589388adb2f5407488c50456101c032856d165611f45fb83970da62bea595cbd50ada101c11585b90eb3019400489f712611d1e09781268adb31b42b646d38e8e154a2dcca2d0f5906fe5bd8c91032206fc0ad456d97aa1eba126cb2b036906fe138824c81d31b4c2dc86d3037e026c0d786b51a56101c116838112f20e5c66f80cd0292154c2b68c230eb2058c07446d38d622f5404f88131aa21ac61cd82c385860dfa0e1c0210cc506fe0d781bf0d62070c0df86d3035e2f1668a8ce28387357c0dfc1bf07361b4c0d78321035e34f20dfcbc507361b4c0df84f3041604ac096812f02a606140c681c303962ffc14a8c5706f20e04203811110c52f160048065130606fa369c1bf09e601945ad41bf837e12f425b8d29037e12dc25e8bd5178a027c04d81af0da52f161cd81bf097a2f120dfc065037e33646578d29835e2f543d887bd1a6a28ec3ed4caf99b206bc6a58d388da734dc36986d9195e356c6944d37813606bc35d8ce31a6e28ee1978a3a869f0d3c6adc32f06bd2f165978bc4837f00245bd81bf090524862038920978b0e6c5ea8bc499b3356c66c4d5f97aa357604d87169ab72f541cd8d5b165e1cf26adcd511aa70f1c52a4d5187362f545fb87b29a830f1c5134bc58f662f143d34bd586f22f52639cc73163934f65e28cf49a1711742c34bd581ca2b0c2b840e597aa03d4072416d873e13fa072c06501ca000c0b64bd581ca3442141c2830b192676274899c81cb2b0c69e8bd501ca03dc68587450fad2f565ea8c8d00ca00244ce84e90fa5039607287d497ab2f543b14d2d801234b269ecac31aa603da697c3411369342e69f87d094fb01940018d1314961dca535c00318b629f45354bd580ca34ba546c22b115d29ae5ea859f1a79277e0a08af886fb0e644ef40e581ca1f0a0b8c229181103960b8806500120df424184e709de03945358c6d0fa529ae64687e082e30194004837d0906139c2778a6b158635040b84a6b94d6029c04c8d1302e235443aa4a6b94d62b0c6898d5102e129ae56186ca86fb0df46858a8d0fae1edc2038a6a9aaf100c535ca6b13b5342e03280091a160e2c1be4d51880625e21becac301ed07ce0e98c6a81cb019400180e502db06743b040e59aa205b40f9837d00ca002424184e701ca0e643e9437d80ca002424184e714da1efc3dd840706f907ce0638d51035e029454681f30f852a3623e806516b6354a0f9cca903e61edc54687d283e7029c27d8d570ec61edc0f98a8302d6356618b85f49aaf1dcc3c08405150608ac2a9831701d203320b6c0650006355c561816c9aaf067432f416d80ca000c0ce816c9aab08a452b4d5180ca0024277899d1aa2354e65487789aa303dc5618d0c9a9f2c3c28a4d4d8b1a15826a5c39b01c9050e1cd838102860a9a60dc00518353526053866495ab2b540aa4d4793a204bc6314d45880e350e1168a2c9a830e640724d3f800a2e3a69ec20d052934ee1a289b4981f1eec27487be8a870cb460742e385c6150c2544bc9979214ba255cb07095534e63c9809b0d9134de362809b0f1d34d63a9809f0f251d16203874482870fec0a14d338006292a698c4b9062129f60b48a7c9a5f000c0ce4d2d896626ca5c7c191096e2e3a680c4e71a0134ae3ca809b0d9534a604d809f0dad342e25c899e9a0314ec28a4cf58eaa027c3ca4ce38f0e026c35e4c698976056a624c4f713150c6e18d8475188f104c1854be58972)))) (q (q (ReplayFast.packedGroup 6 0x30cc22a8439187d2e0e1398b82984711541b384749717116c6114a99890e004c63a8a9913f22fec1f3844108b60ba423a411585b60452091c27102462e2c0904591891e0672219c4b914990bbe2198a9c842b04a414b82ef00262a642c88215006a0dcc005807500a636326d7c187024d0fce68e83f318b224a26d6c2451667071c59981c89b572a542b382db1b47116c6d14da981c6036c12d8bbe9b4f058c0a34bd186662c82599c21116662cd45e88af2837706dc0dd8ace9b4b081c106816e86e3160c25983709b47007415c89a906ce0eca15dc2cd059e0d9c15d4da1897213a44f84d9f809a2de26cec03700620ddc17a4b7788f211dc1d48b769b37036c5c380e080b7012458284251692092402d80e0991f11e42118c8f072936661d68b049b2f0ebc5824b5d83222d745bd4c8f88f211dc211804b191e0e4a282c4790a0a0e526cac9b5186626da6c9c4210725142e23c8477036e142a6c8cb23191e337a145c4f70092270c14583c0835b06b410982948ad7160c25984d4847b08f42b5827d0391363e16e82cc9b1b068404b4d8b88aa0d6a55ec48b09d62af2559c2810b110d5e1d28d89156611bc23482c906ae2af427883dc8a5b0a342c44357874a2acc6c482c908e211bc234847708f2121c1c98005061e0f746748357176a06642968a709b130adc15a80031b0f11e41c94ab3871a0e3c23c8ab29b0b0c24185847700020af2608c343153a0e941d08475079e31e24b9c48712e630441108a931529360e00982bc95c3097414a485190a22b826c0c259052a08fc0bb45a189d60ebc2d044e3835a129427145038a06152a6bfc8f9045221da4ecc47713b135f62208a4186de11d2132c00d0076290413280629af721244438be182c618b24d5c3671355263600f812902562f845f1898c9af301245c74d29874211d20adcbbd02d2316c0ad8d2905290fd61fa8a009aef1eec3af81d10f0d1f7e3c9876903a21f7a430c3b313510cee19d84748dc71b8c41c8861073e1b7a6bac86d03a222aa605cc0b10f60e7437340ab815621fa681cd75039e340a6bac70103a21cd239dc70503a21cea6b9c8bd062e23423f4c7e90bfe058c3f94d71844a15a26b7c893062e21f26b6c291052607e26b5c09d003a0eb462b4d6980a200c26b3c0071315359606d825b0495320622c845f1645090e12181c8846b08d46404d63827204f414a42af855e245c16742e986ce0ba415c4d6188b60ae41b38c2295930e4456483949abf13ac1d58c56990f12e40544c5798ae0e42606c36906ea303263bc1c9038a329412b82948a0b26d422a8c33072232ac63b42159962321c10a85049827011c60948fb812e285447d4d5d802624e26a8c4f507192c4658885609a970cbc51542b380060aca69ec32b061934e604f89ba9a6f13dc12281c89a6b058c4f742b385660e4a4c8c2db13210ece1d983b708e92b862768ae09a67087c4fd4d2b826604aa694c13303b62f82691c45b07b1347649080c49a2f0fec4fe457d9646337c1f3845b07b915e62bc857d081a110c66f4ba787ba3262283c4f901462dac5e5850703ce2e9c5be4b6b8a922dac1f8839099ff04ac0cf812c99bb04e40c3812895cb062409481ad15c932e62bc8bdd100a15ea53bc4d5069a1622509c58d142611745914929843603f2490c3ed07e60e4248bc3e7088611d2408c23316e5203e408880f1242245a408ca77125210244084a77880a100c40c45a9853616a24ebc27919b92636247811e8897112c2be48fb8342055a02bc0570655218e22280fa90a313b40f389d6900f11141de4805874e329a3f5c18714ed1f9e1ce896e851708441458cb913191f9627681c68b1f163c3f28405080e240a3f2c90b081223ea2c7c80d100e100c402435d86ba1fac3f384030fc90d764318409080e21420dec4bd0536163c06981bc847730fc1ae415b897a013411d818d02b52f8600f8be099c701345ebc4bd17ad337e27c80a30725323e63d8c8e899b0dac2668b0699b310ec17f842e823b079c246811c9903012467f80d895df2bbc1ed44638102118c04240fd89f23202059c0b301f932be121804902a9275e4eb81c6994f13ac1c94c9189d60eac1c84c8f87ce2dda644c43907ce31ce229847498af315c4d44c6d85c20cdc1664c5d985a26dc1884a1194220c74501831098af0af45088392988304bc0884c2393520ae41f38bb298370c7c15c4c0b8732348a4fac48513e90c6e60580ae816b30b4224832a80bb017405a8bbe807b00f418d4c0f89ea3472605c4bb18e52f966208b9e80ab000c02a456f807e15ba3fdc29b0ff52f7e14d8be496f312e45bc4bd585262f7a26dc04509b52d3e14e8b4e979713c4644428b89760a2a4f6c01313d92ade2758ab6909b012c42640af809602ba4f5c29b13d52eee022800b08fe2a124aec29912b92e4602088c6950b28cc4e8858f09b609c4542435186a2298c5c0c1ad136102c602280b096bb2da45384b2b86560c2a4c2c0271815136e0c78b9113090dc660684db06e22f2a552c313065a0c22257c4af090a068a551c48916b912be5fd8c7505ce050422d84af07d60f6253ec29b14f92a5e658820112e129f625c8aa494d700fc5dd49e58532165a4d9c0110241034e02280d2930b27440c785b9171124e614d89e48153011c05446d3878e0a86197837f152e) (ReplayFast.packedGroup 6 0xd0c2b3427184f209c4146828902f60552098c13102660a526ffca510c8909960458264999707a43f24c7b8022047a285c47709ee25842858aca82a713e40518299171604b40e4815309052df663d83ef08e902360468462830b061411782948bdb17b46ac85f087e30fc45be4bed9716081402f84791bf22bd409a801117da37fc0f281df13ae332a6ffca8b134a071a6fec05f0a0937ee20b840b1a522df26e5c00f1b9536566ca852e9bf3017c23d89c897db2bd409a8a0e8a972d8c2a582211b392b8602f8ae08ab7017c23c8393090a071c2ad8390978f07745b84a0f800200dc01880750342283a408c4f7039215a42b284b317d908ce0518289052208cc5e385650966284a2bcc0a30af2098c408405d800600041238a0d109a109c02e80e0979f0f1461b4a7796d22f3a0d6c477052a2b940c48129035a29da6fbc20b16f52f3e5e789b49877078461d4df594f603826e5c47b13c52b861e9850485830b0417c4529801a16aa1c8c0a309f20e4407e8513042e14a45b5432380320c8c15b4adb9b960712139c27315c1016602c8ada99ff010c0444ce58426086407e4a5f851a297a662cd63025116ae14d85aa98fb25a40314c7784162e2a632c5390a412e2e67f805f08f231dc5ff81c48a0f141c5c54b7190222dc45ecc20505292f1e27b81c90ad2071c131821105292d8602f831f13f12d2e02f800512f6306c5988c7b07de0eee1a48474815b0e8c1e5838c80cb0b6463e405f80be0194247876280bf017c3d580ad01361b0c032848b16960eec3e94b4b99ca02b24fdc21f13f5297e0d5846291f711bc1f68b4b0b5902b6056878c90430b645e3421f843e2f623e3c44b11c21024466444b880a101c46c43bb958a0f1452f40ad80ca122c6fa8c8d104232340568065091632a445540ad9bea034c69f844b0776019400182dd158a0b3422d8bad06b60adc1b680ad13d90c9619282b68777019423b8dd118ca0d041dd8cc50006001416e82b7063e0c7447d8b6108e91d463a880a10f8d37be6f785368897017c3d5426784ce112a6fac065091606bc6818afa9be7096406e4df1878a2b126f7c52f040e152a6f6c40519f10196032879c9b4b36940954deb86be1c4213ac0050116377413a808098cb0b3423b800518c9346600289b51a3233426f4c0e91a192dde04e8505079e01342338b77066e379e20584749bcb144428b83f1161d2c7e29c8b1f1461372e65e81c89b6f09ec0844b8b80262b1416e82ef17160b326d9cd950a6d0e7627d839c895302842544da3842636da0fcc21103f10fce27c83f2950b0114542469380221a4a283c2dd1b4509be6958506820709bc0814b1b9636308a2a0c0150a812af61d58abc8b23004c2c84d9389ea364a6d5c4871b55140e1f885028487027c12149ab887626aa60dc0191835336622a8cd8833b00440ce4d01890a34026bec09b1b95156e12e855a9a9b13c46d94c238876308a647c0a1191d11961f78d7c85071194141453b8a76139c242850f04c634024bbc29712ed331e00889ea847b13dc11e8d4c991324e414d800b0066010458642e980060ba260fcdd9191122ee29b8531198e376422f83eb08e9114606a8c1e87bf00140cc808885ff10ec22a82ff0852028466c4097812e00ca081c451020502ce13080b2879b0f3423a409788ea0fb404b439d8e060e741cf88ba812f025c0d583de93ff149c1ee46dd8dba1bba464c6b3119227fc41746e184ae02e236ec6e102c61782359c6b3039e074438d46b38d661b72558cabb1561378e14082730ac5268e22e89a29b9b15a422b856298e710ec6394bf5813600741d684f918ad106e6e3841b08e92f2e5e5820b1b992bae22983dd08de10ba106c20d040e0a524c7c00f137907760ee8bf48a1b00344ae427d884a2c14506824713861434575856504fa12cc4c78a129bc312e421083089bbf000c5c582ce868f11b425a83469bbb00ec0458462966f0a64072800a8b47107c60f454181d6168a254c42300962cdc185847d06820cdc1c983951b360f9c222847485c70b6c24384a905c615044b94ddb972a0af2174c2db05d133460418cd10109357e00280011817122c6af405b853a012402d800a87330e6436387a107361f1a1ccc3990d7e0e7c3cd4399873a0e6435c4b1b88d611bc58d43f984f6083a1a3c3471799088e1fc82230a91075e0eb82868157302c05588a08e071bf438183990ded1cb636f872d03a21bf22bdc4470af5156e2ad8bdc80bb098402e4dd988da11cc1eb45598ab227626ebc4b90611375618c84749ba7373407e4b2b8096105c23684691655329e1d58ca69ba30cdc54e4dcf838a37364b08cbd84ae329467f8cbc9b9707844084dc9808e2de26e3c395072637161e78dc3874a11d2613c1cf184d370623b847d0a2936fe002847907220f3c1c98cab1b6a102c16b84749b7b0da41bb80829a470ce418642e9890e0b3c16682e9090e2e2a1a6c2cf1a460b32159c48b075613ac15a82b313510cee1a6833a9b472b146d182cc980b07a46024be388f204ac090812917c6047a6ddc5b919fe0a52585c453085d065e0cb8a7104fa04b24c3c987161536e60518850931713d414e898a9b6f04c414a41f9841e0a240fc4d2b840a34aa10ac141042936b627b8dac9b6b000415b8303059936ce0018db187a630fe1ca8391136a)) (q (ReplayFast.packedGroup 6 0x12e414d823d0a0215e21eac12f162901061ea84430ad201042b04343872e0d0a51ec1630292044c11281cb16e5273e540817d192d26de0098c22857311ac2c542718b72336c4e8818f008a118c012802f0116023c5dd82b915ce1fba01bc4f1139e00dc0328c5107a6305469f8c331bde2fbc4db421393a228cc0c780450426083c13d8a3d04e1273e0698cee938b017c4e7456b97962b8a1b4c2dd158a0b341e2832d06d10c8e1fd898885530454154407781ea1b3201bc375191100ce0518c83175e019414b8013064a0b7428c8c59059a00cc01b81ab00ee0c8c62944d581d213ca1bdc03b13890b0e0c38aa685430cbc15082c306f60bf2266c33306bd0b9e516822515a9068e0a08b9b03460b9c5fd8485099a12b225bc0f51a11127e24f856a87f333b41fc44a596ba12dc6018b7b03220b3c2528a7709a928d65bf8045146a27425aec4b716b931ce0698b4e988310341d44c2b86762b922adc1e9075e156a585cc41180525a60be8b9a8383052c11281c092bb058c0a48c7f022515661008c3686d30dfc17c8313072e30aa1abc2570ac902b627880ad0a7a1562154cc8907a613c403282cf186626d46f78abb05520d5c1b44929802a25721a1c96905790c961a183ad013a33bc5628929134e32ac1e78c73064a11d21bac2db090e0eac1ba856719b20ad24d7c3ab1922329c4d78b0a99df004c56282dd1ac20b32656c8c715a532266448ab68b5b20742d649db878e276a649c31714312bf618b82fb15fa0a9a63fc1cb18fd260601d898098ef0e5c1fd8cde924f249c1674bc79a6e017c5d549939716264a15dc2bb16112b8e63b850694d326845e3498398ee260a279c4f304162b6a4d2c129025605f41008a1d14d230da263c1dd0fc904de0978129025605f410084c6823b04dc0f38db9023a2b1c00b89a515c52f661048bd88a7714ec0fa8d0098470a746af8518956f2b3455b8065184626d2644c3d3079e0f2424583ab135e231c23a4927924e0b32641c4f91b9d31e61e98bae98bb32b450e412381fa048c5634c5189e236c2134c17504d12fc60948b0717e131362068804982311d419d8c82903b0bb440e418b831600ca5d9c4f506560ca41d583a10972317460c436786ce2eca606c32f164124f66b280e2924f0f2419e458788c2161a40bc817127a101c4934bf382c6185a232c46505991ff620184090ff92f4e5e98825151a1fca412c229044e20925e9c86d11d608b44004bcd85c211d22bbc57719260e9466f49f9802627e46c782dd158a0b2402f8337140e32225dfc25d1899299e24583ab156e280c15a436986d226da1ddc33907750b266c78ac506820b221a1c01d075a299a164c01d066e0b241d982b686130d0c18444a98096108c254830a975f13e40518c3e8573000c02f82b885b30b645f98c2a972313c46ca4ab1874a3714558841b15920b2a1a1c3a105b21fbc65582b486132e446e8830908220d041a14b91953a11dc23e8ab507420e9416782d71a5e11d2154c4f106ce310c1c6805f0552377a5c0c4411a5125ae55d8d50903313e40518b328fe320644338cef0fe1206640c896b045a232a40cc7f9045220625b0cd6d04be05da566c3ab09d60e3255ec36f05e925ae1158227111d15ee10e857b051e098c4b54ab987ce370a54eca9d079e0f242958337059237142088d88953b2a741e783c90a5637142088d84861337442088308956718fc0b1885c953f03845df830a94eb2d84520c0190b55280600b85aa89530d1425448fb80260fa41f388fa93ab004c175808f006526be24584eb043a111c21e8abc934f004c16e8929153e1fbc15b85ad08f209424bac01909160eac55f8975148226a2192c3a51b0e25d2191c3c9079e0b7419284750646024c1d68d3313d90c9600c83a5064925d61d28a74918f0b5c46382b492530b5c61588c786ce2a721eacacd13462ae21e6c3d50799207617584748fdf000c02f89a88a5b14ac1d28de114020ae21bac2db0565010602083748a570c746ea442d975e314419b8410882f316449480c486eb0f4c4d14371808e348a1a1c35708e906a60258413062106960d2804106e20d0c0d48c79078a363c146c743144e1e920d4c04b118d06960208343034a31e425a8975061106961a1841680830d0c02082cd05a612d4184831305460a32020c7ef06e2231c025828d06ea31e4229842d08e20d0c166804d0082380425a89a70a5612940d48489034a14b44d844a5894a2e020d4c11f176206a2295c7ef06e2231c025828d06ea31e4229842d08e20d0c70084b505362074241852b15462f3240ec489103a06924d3c7ef06e231e41a184b509a620765b48b548fdf0dc4463804b051a0dd4026804110ba227431f89af02c6135e4f7881c838b072412b81c4882f0c4c4ea82cc86eb0d0c25a89b5059a0f24169837508220c2418982a2851b1f0c146879c86eb11b41b88343096a0dd426b84d3136a0f4c5594411882e379a146cc111c020d0c16688c718f236fc14682bc868f33c41a3822d04521fda1a3c9a70fdd0a361468b9508ba0d1a1b8c371000a231a1b8c34306e212d416683090822107463c83e908ea378460683d886e30d0c5fd8b91059a31e41f4836f05ba380c6c98bd306e20f62701c2cd05520b341b784410655380600088c6935f013c6ff41a9935e05dc0d484d6851b) (q (ReplayFast.packedGroup 6 0x1ce039873f04ff08a459c40738b0208ac0da8201025a05f40cd8a1d04fe0a0403985ba8b4316843fa85e794a218022d0c781044e2ce22b0c16314b6156e1008b1281830304282c0950ebd030604a83790a0a030404a837901ea343a282c505012a010414c800b0f0e012462880950f7a1d3404a87b90f7e08ac64680f5145a1eec68b86bc8a0b0254282875f012a17c452887728a0b02541bc85050182343c07a875e8a0b010414c800b007e02541b9c7bf0ee635543c340418a06169428184f5084212e41bc8d93173e310c1e483cf0ac2245c19b8dd700820dbc1b94501884212e427a8379053227c4570805f17ca364c2b085010081140e04a87b688c32fb40ce411589e20f4c14c8115156e314402f8821186626d424184611bdd132e265819d026a2bd44e2812b04f2083c5ed821f1ad1132e09a8bd515ea2c0c0954417845606d21bac98b00be141209cc4eb02723222171c49105c312fc24141ad92e62a4416d84cb059904e61ba8065083502b61718c88813725cc4c88a9509ba32aa04ac0ad175e0f240d180a318a2140c04d8417035a13e456d8201078a156c5d783cf0792028c5348c4d027211d417080950071156e3ea85238fae30dc3e844d3840a08245b8829504c606ea19dca310d5a30dc35741ad815a2ebc1e484f901462b6c0d18503035a29a46268c2a835b028c62884f915b62ebc1e48b0f040a082453b81ad0522078c4d88ac704ba37942898477074e134a0d6cc5119720a540d6850f15ca0e9c19d4503815a140c4634189852a0624662450389f2028c56d8201175e0f14628843688372b4420d44378faa28c43e9435b840a082453c8bfd052a077c0e3409b875e16841e484f90ab6026c0f48d4e857704b4094820105750aa63b185f514a21de206fc7670efa29442fc40ad834610dc06f829915c2317c17b83d31866305427a848308c2362c154835b015a2fbc6d9820714be35442818565044a08040da878c81bf10dc0d180df0bcd0aee0978b1e81bf1f3429180df1912263415d812f05a61f4c57687d481bf1f345a582f701be0d6a291c7cd1492262c6fe80df878a1f4c3ea853901be148a2f3c4370cde1e3456985e715a6262c5fd8dfd180a31345734ad397321e32267c98b15a2017c6fe8cab15a50d6e27a89b5186630fc1ad8d8b013a328c6a84437886e305462880a10e9a0cb451587d688c31184267835a8a3f2b840ce4437886e19ba09bc5390b02147c09b83c516022bb25a5c48d0339159e6aa8662886f1e340d184370ace2e445a585910f492d2e5a585911aaa1dba5c8c5910f452d2e2528591026a26943cf45678fae2e44644875b01ea355435c876f13fa159c5a54b9197220bdc2b38bad0f4232343ad4bad853201945628cef00260b7419283cf00be0b340c58b4706b602546294b998ec632343e94437834610dc3eb8bad094a1f543e88135134910de21b87d717322eb66aa87789733159c2f3c7d10ec633e407a83fb13fa1b0a21bc5e7086e2e466aa877d191a1d5a21bc4370bcf1f84646876a886f0a7c14c8567086e32343b2833317a228ac2f383a3168d10de3b387d901ea2f4436384370bf1159e5cc8d79065a159a5bbc7df15f52a9e2478cee8a0b2a9c28289e495c7005c42844d38676134a020c1a5008114b61d0852c8e7706bc39d4703853e1c0a282c0050a09264e14c899294bf0f4c5c8419f833e297a32fcc0516ed137e2348bac85d30ba426f43a395c6197a056c3a3015908f60d2823c8aef15e42bb49ff87d627fa0c2c18d030932ae1d08dc491f711cc47d4c1f9bd21e725b8c9a116e1015e224805687e7028c1f941679bf2059a13ec09f04f9146614e8518870b0e1460f4c0580be32aa04dc09b1809325e04d8cca8837028420d4037894a35e401b4b9996f629dc5cc456794561d32171c4870acd0b7e174811505c625cc1ba84eb05be106a641c4091a852eb621e891719bd299e0a481630be9106e20d840f1b8d231e0d187cc8e77073c39d4567952a159c1d583cf118e0d6a1b5ca950ace0f3c5f78bad06b60dac533897298ff017c6774c718a1a1902391c723125218e2620c05f00060d0a60cc40506870d0c1c04bfb80be34b25ddc9d508e92ece536874c96ff246c286863891bf247c286863a8ac70a0c2b147038e060e741cd88de81ff036407f89c096bb010c4e540eb801e010c0758cc09347182c28688848bbf1c5428685de8ac315844d1856895bf0f1c4cd4ab1878e1e8a556c95f0bd1204659e8adf13c109f657b842504fa091c2bc881089bf13d45488487022a0b6c2598cad07560e844b98ab109be2ab42b34b4b87f633e43cf450589ea359c65584f51ace1414573c3cf1821142e2858ac6954f13d462047e7890e0ad20ecc1d90fcd280e27a842109720014001805f16ea0c44553831d071a280c4d445a580be1fea00cc0190b4a306a571c0e90eb50176025809f00b92b5602f8dde84ef09dc60c46b381322792145c28b0ee1017614d805d00151a0e52686b28d031a040d2868295730bcc6384aa789ea0c642208421154e00145d94aa78842329c5cf8ab91503117460c4371863e0dc45a5458d97be017c6d642898bbe2c5437642778b1a0a2413b8ce088870d9c1ee896a86e70ebc1b9818a8083364c5cf84f5084212e462183cf008108f63fd805f173e0f3c2108c431b26) (ReplayFast.packedGroup 6 0x674019803718a2028c60a83d309e22b840588b4f1a0e0b445e482cf000a02741fa80cb094e2742065c4f10a7e0e9c1c6843d0a2e07d46178257031e0552058c03707a631d401b8033182a053419e84f105322b842418c51014602740028d4d07a634ec61982d11a0e16e466e819d193e12fc278896b181e15d4222836703f637bc660855d04d100de07980b1014600cc01b89650196269c16e83a507420fcc19e89d519560b2a079c0b1006e032c1924037806602c40518299006e2b64230403781622ebc05881dd014613e4019829902a6274451a80370412358c0798c348463052c17e817d055503ce0518043081e08c407980e084a3061c0cf812883bb068c0ee4233862e0a9c63b82fa83bb02c405184f90066077401b8047068a102c128830a83bb028c27c803305322ebc6e98cdd06a200dc102820908e2137c14a81dd05c6103411941dd83ba0e9c1c8416b802201140b5808b130d0aa61e28522816300cc154821306ea02c21c4c09d09d60ebc5b58512870f02744bb437588ee06721b6c4bb01610dae685858713690cee0508af7084a2c1407080b7088a0f0a184cafd15590c0607a86c485d3065410742df8ed6369c2fe42db841e041407142d79aaa1efa15dc3c51486287201bc037187d0aa615d874d006626f400880a1006614341544037879e0f2401b803285771de4654878c8477031c0458d19065a28aa11bc3170a1107262048a2c835b20b409cc86d022b03d437740f9904e1b9c056c0f510c900de5e689268067140c01b80a30066280423040958b4a367a01bc033012a00da038c14b00e2033a04ac51f006501060088db8806f00442654033808202b404a86a9008200dc01980cb9ba22a746fd8b22806700dc0198040806f01040568505008202b401b8095008204543de4037808200dc056ca9d06120b3c4da83411729026e5018b9e80cb03d435e403780822a640328041015a00dc04d40ad8082133c032809b975a0102032c06518fe0102032c51b008202b403282e905b60dac09c809b035a2a5416f800107920f3c1c4838709ba366c23a84490fcd019605680cb0082019420d847919dd032e07c80ad0082025446988951286032c4a58c89045208ec4a440f9815a010404a80cb01f2025452789a5025e1dcc13f8b150c2503e644c8a9b149e058c31e40cb80822bdc1e484f5084a371c16b8d99059a27ec1b689ec815b01043a680ad1532153428d8095135e032c1168d55119e08ec46a40ad812a02b43df8041012a133c3dc40ad8082130404a80ad0f0e35dc57d407d95ba2bea020c041014608dc03e80f918a21a1207cc503008203e40208c79008208dc03e81c900fa08dc0208503014614a452885d683932f2c346407d846e01f415f85030d0206940208baf0a02374c1e285590d0d01f60208503046e01f407c82bb034a028c27c81c90d162ebc1e483cf18da11d420883a9100a196c35685290b8e17520e4c0a309f2072451683fb16460f1461b820115b5072605184f9044a07241008bcf175d0aee05184f9175e2b6c1e283c9079e080415d830103461aaa180c1a506762014636847485772ebc1e48c6d08210a0602689e4847b108c0258d90846f01f428181a50082028c27c8bcb01f208f414087db0fc608dc3bf42818602208a11ec4f901462b6c1008baf078a069429140f989f2028c56d8205103206145c9407d8a0608f4020c095008201f407c423b94460aea07cc1a50f0d01f602081a5012a1d7c11d807d008235e407c423b808201f404a81a50f7e13d4259898b15ee10945828c05079e08ec3dd8375194225b448b8d7084772bdc1e780a1189a304203ec0410e9a01f4115823b01f3355407c423b94422dea07cc1a5019702543b9407d8082025403e806f0e9a089c04a80cb034a302435e40cb834a02541ba87be80fb300c09781a518c601cc1ba86bc80e706943df406f834a1dca020c0410002000c6a6806f00e619f434c80950d2a2de434e869b134a10b40978689162a14a42e8407380de1e3c03980410006000403e807300de01040658d4d0f261d0421682370ed9032e001800116f21e52039c06f012a1e1a037c0730ce201cc3b2804100e600040018281071e01bc03ec42309520c0423e8c67185a0d0411d406f800600043a7822b001e14a436285f7039e039c2b0877b097a2e4c2338cbb01f2032c03e806f0b650e3e001800116f21f72140c0950f7101ce039866100e60104140838f1a9a19d21c7c38f134a03d40978655022200540e885cf0ce6294427586630cbe2d6a1c7c00300022de433b4281812a19a2039c04100e614141408d4d0ed10a06140827f085a1d5a140c00300022de43b540738082000c000850316f235341c7807308ca119c19b8341050213ac5bb446584fe1dfa039c9a501ea04bc08881d104fe01cc216cb930a86119a039c6b50efa27f421181fd00e50e3e0208503000600045bc87d68477366c224823b08ea0f241c74301991e12a42118c3f13e20e4c1e7830108c90a0661f83c9085a094423a40c1839e31aa020c78d0502198414080c10082159c07a8a088acf27ac2d585670d1e168652885d885031d8c3e880c100820a043eb837901ea3424115809d00be0de407a896d1aaa335436384eb16b50a0662889eb0b5216ac0fe85a100e61d4c115877f036a080452d81630bf5))))) (q (q (q (ReplayFast.packedGroup 6 0x17ea01cc93901c61d8c01c80ff86021e3a071c0470696066407140398072037e14d895e81b7305c35d403980721d8c6bd810f025e04a40be8147110d021630a8a5110d501fe07a872d15f500e626080df01fe35743b18047053600e41a48339010a16e42c5807f07760cac18783fb05120e041cc89f707060f145b7407f808e104c06d830f00fe112409680e1040208940da81a98eda023e52885ea810b0ce4023808506560c3c1fd84ad0f85021602384130b4900e6260804706220c340d483fb083e11cc6ec808f06de021464a82f11802031401c81250a6e14d42738c8485e31d8c256828881ff050465882f1173606546ae8047160e06a403f80db01fe104c14783bb1572083a0d4c1a91a790bc623982f1011e316401c40df8ec6037c144c3070402237409580f5025e0a22183c8dd01ea1cbc58986ec81bf1d8c23e84c1008e106c2dc80df060e2e9406d807f117604a4100812f0b76043c5f9876c81bf35743b180df083616e423e84770982011c2988c9d02560f5c6dd812f083e12ac08845318402357429883fb0ace16ec60b86b68a63357466e820d1272011c07181250402036c185825b00f20c4c627853d0a62159a29ec9d916ce14f455e8038883735743b180df19ba11f423b80470b6615d40ca841b193a04ac14a812f022212ac1fd84ad943e158c3d144ab83961d8c185825b189e145c681441b8aea0654023820f051e2ffc1258a9f07f62f741c08de50731037e6ae84770ec613040238b9b028232c40ca8201042e083c151841b01be0c1c03f80da8837168c46e42a38282301c1788bf081bf1d8c23b84c10b760a8c18583fb07020e5c1ce843f01bd0a8e1898be9095a0b4c1518566842f32c40a08b9b0836085c17884aa8b7703d40da86cb04521ad22d9c047060e169606d810500fe32ca2d1c1b1036a1cec1148adc8b0f0dfc1cd8a270dea32a4382453194321cc415343d788fa162c2988ba90a6e14f41eb4575950e33fa2b3c76f0f4a2c4c3c1456387020e6c364425b84ba37d2071c085004a04a206dc0e301b6096c652824a8abb038c4d680da81ff092c07f4559813e2eca2a1c7e9153514fe14c89828a7715ac1c8451f808a063c4e88a3312fe082401784628a2737441568c470799141653a83908a0713cc280885b105621643a6835d1a85140649c80a91a760d1423e82cd15b630d44c244ff813e13cc14c8d39068a0b34013c027064912be02f8bde8487063c121847d16310c0e2d28dc8855f372425c83711405066e6e884af05ba12e428382cf059a11e422d84a9060636d44fc82af025a378c0cd44df8062087c14a44dd80661d72267c22b0499132e0098c0a895f33bc02f8d5c89530a6416e8ad512f9115656b80968783115421441f783ee0b6a014c229068a0b340148af88487063c12183c1195e08242c989d0894f12f4542446580be000c60c444588060d0a21fc13f0a7510f666f8bb91645108e2118393072a0f9c1ee845b1655093e12d824e883732c410b8b9b02823004258808f160d103e057807f0817012c42684271b510e161c283dd08be036a1fac047077634c21eac48b09d635aa1e9c3490b450f3e53d82830ac90f2638889e70c4d0b6e02182da8767294431343af880628b20fbc429087e03620a9c09912ed042e17b81af02a502c607a8728812f0ea4468810b154e042c63f80b10e9a042c14c80130016010c0248a4f15320b741d480330a0e0b3c166847708b621b404b829f075217d4682869706ce2392085c10b03ee0ea415bc0e9117907de058874d05322d141d48d210f05042e1d480ca812f2b440cb809705de0b7416782cd08b60a64019850700be2d14009800b0086025c23a848b076603bc08582b706ea26ac0fb43a982a61eda1b4ca510be1054e1d4836902a507de06e8bff03ed0e4600982dd00662b141c882cc85df0a6400980330a0e017c00582dd059e0bbc0c589fb16190ea60a98aa7075e0ea40198a5110b90ebe0a98033075e0f0e02f8506875f02c43a68299168a17d21d4c0b102a61d3400982990752012463f800a875300cc44e439188b60d342398096871f092458e8b49097630f411a85730ac50d9e0b18a9a82a702c43a68153053200cc072838c83a7100c4df4153872202c41c7874d02a6074c0ce883c83a70cf40e9829913ce0ea20e9c19d107a074c14c83671aae24421b3cb4d06cd074e04c89e500921dba0a9c39101620e3c3a68153033a20f40ce81d30753294431041d3907a0a644f3833c82a7054c058819d0e9a00cc14c83a9108620ec41380491af21acc41f81d3133a211426682130cfd074e0e98840875306741d480430d66084c07c43a985321dbc0248d790d6603d464686570e1a1c3c199899d1bd50e461c7839101621d3450b8033053203945a283a7806617ca1c8c0b1033a1d34019883900660a6407a87090132279c4f2861f0092294443d438f81621e7402f82990e9a0e365a2835086eb003c07780be86cf03d43734351942e17d219ec0f50e15074e37186db03a613fa192c043006626d404182e3820e2bba04bc3ed08de025a168c3d502510b2e16e8033059e0b3422d88fb07b102c605887b685570a644f489d1146628d40148c35059d09a601d843b087e33020eec0331209054e01984ae81e708ac51040cb80662372058ca6d006f1f0c019c03715c2) (ReplayFast.packedGroup 6 0xa436f86ed057e29442ef4029807200a42798171004e0afc02a88910596268c50b887a80ab00e458b8029004e01544a8885f02c21d3469a8c7082c305c44a08b5d120e285c638405580722c5c0148171004e1d8c02a874d086213cc1b58161051234d40ea8287881208b42c08a2b02960cb4261817d059a1734271812882c305c42868a510c690156279805516ba0a240b08909142e0756286864282c316044d281c1025e08040878111186e14840b0815f03aa0f141f289b5065a0bf417c8a1d098a0ffc200836503020a1a144c50d1bfd01560b8893e80531d8c14480278072009c0b880290e9a1d8c02a81ad94da1dca02ac74d162e29b427982bf0f7e101c69a88df1a862dfa014c039004e1d8c58b80290d6a05c435e81ad08060a6469c84f30d8a1b244d28a2d06be29440e08125044a0cb42ed805505c626d20d6c1ad0e22285c28685e2835b259452885e28053009c01c8029035a1e042d38b5d0edd06b60b887728053009c01c87630052355c52885fd12ca06b2014c17100510ab6528863a805300a42f8896515861e62014c4f30b8e1eec2768adb040a0824183818705a1009e01c80970072009c0148d3b078a1cdc51386d4805334ec1a2802912710a3669a861680530f1452a828d078a0b3415882ad145e3612013c039068a0b3469d83c5008e24e43b180270a2600a437780ad94aa02b2014c3010e020d4c014893886a71cdc180cd3b068a0b3402389390a260f14180802914aa22f2180cd3b008e0d1416689390a2606b6561891082e313fc2804027868a0b340138938807300e43d54081923628b448f403986a61dd401c8353010206b43a684f308621d841808bb514c6080409787cb045a05c41ce81b50df90e76204822d07c50c06279839d06021c7c6a5872a860308b4218830108120f8e69a80c1049e18521cec4f30e5e03d447042c5858a28aa1cccd1511310d4e0d684f3010200e43a687631a2a06fa178cd150f7d06b60d68775007202040d6874d08621d843da87cb045a10241278d350be5093e4af803b011600342d78c7d194a093a0e0c12d025605f409781c0835b02040d6874d0efe35043c041ad807202040d682f106a606645da874d041237741cc8adf0fc634d42fd43998f7e0dfe6a08d350c750d4e01c808106a61d3456f837f1ab61f6a1bfc40506c7259c4ad435390361ef46a087be85e30bc45da874d040234544b888d71a822362178c2f11a2a1d32178c81b05e2112c46b88d31a862362178c2f1129a030439242f1878e289c3938363039e2594622863c835b02043a6876b1a821da20c9c89f0326226a040c2f109e602040d642f1810200e41a987750086272c07f8199176a333466e8bfd0412131c1784353810200e4055877501ff1dcc3c08d5b0ef502063b1804301022ed4531812f13960d4c27980ff0f12318c35f40ff840203fc1bf4353810233740cc8b9b0086272c5da8ced007202ac5fe8209098e0d4c3cd87c107322e8a1a9c209098e0e741cc837f06a6276c36443538d622cbc3d141718e3e318c46640ff96260d4a040c763007203fc04084f302e10c06180871e81031ed402189cb0f8a1f2c3e4879b065e2c8417c8a1d0be60c4c0be808b04ca02040828cc482e31f2c3c481710d7d0c0607a88cc81ff00e43b18043060213cc4e581bf0656356c07f43018072010c4e5839d06020caa1cec6bd0f7a354c3cc43019ab60c021b1c94d1206354c39343538f061ac435b432b8fba0a843d241f78116003467341bf80ca1e1a06dc08b001a00c2055c19919da2ed40218cdd0aea083c5fe835304f607da01cc0ab124602ac3b180db09e600e40df86e901ea219a0dfc7f114ae1be446587f9080e0cac1c0839b116d040e5f08cb68157036c055876309e60a22055c76301b600e408184f307fa01dc2038bf7144e0f146ae80ab09ce06fc3728c1710c906fe11581b5172e1552081c3e301b613cc01c876300da106c6aa8363087e101c1168bf713de155406680cf0aa60e740b08103086a06fa21fc7ff0d9e2d043fb441b89e6106c38286b11aba230220dc0f519521b621b1c96506c50f8e3b180db09e600e41f183fd00ee101c5fb8397087e01f44388b510dc901de03b87ec87fb1bd407a887487c7036c27980390ec635741bf8d1b07af25a45a1437f92221ac439b43639a3627bc6aa8bf281b700e406d8763124624e40718363126e222438c8815080e0cac1c0839b11e50d8e3b88363102e1c741958381073623da1b1c9331a8a204a195c96517c20c3206dc0db0eea036c01c832a8673073c622432b8536253c4af8ab309ad03e63128d351229036e6ae893901c600e406d895501f22cbc1cd89131a82202a07cc7391a821b5a06dc29b12be1d8c01c81d71272357407187630072036c07c8adb09da0e6459740f9878e080429140db965e0f1c06d80f90b0e0e6c36640db81b62f4c512430d910e204c4f78932851302c446e41d7904619344568d3512b1036e2ff86170e8a193a01cc93901c6011c01c84f305121d8c5ae87ad0f661dc435d87a90f2e1ec41cd80db0b020a9c152837f07f611341fe831306c60f8c185832d099231740bf818103aa075a144c7c30ec62d7401c852909e60a2466e84ed15b60824102830797fa131a180c7db0f3e354c362428985120bc60558b2f0efd0a261cc8b2f14a2)) (q (ReplayFast.packedGroup 6 0x5540b0c86b112208ac20485ae82ab10c40a9c22d0b5e35543e34107914a32a447040ff8f96020c05fc885113e352c4484083924634d431a8d4b0c8102063b080298056009c0148929162e04f43a68081017e00e40418a6d080e00e42798929014e1dcc11682ad145a2944391408394da020a05fc029027a025a040c02b00520aac014802b0e9a29b40158029162e04f40aa8096805300ac013813d01fe13cc01c808103322ed4531874d041202fc6ee802905e2064c3bf89db0ee502fe1ed874d08620d743b580bf1052213c53981d50b620dea05fc75f13b61da2040c0ff007213cc015813d086202fc0138763020e1d34203815302e2054c203803909e608b40b0824f0101054e6a084f30fb6356c3de4107805603fc09e874d0f6613cc0a940ff805604f421880bf004e041c5d08bb503fa1d34100876303a6203c3f885af06f61ecc07f81b510cd03fe0f880ff0c21074e3b1813d0056041c3a68a63025e2ed41008ba103fa0664218802703a608342dc8ddd082e06a2106c407041a0dec2d7822d045621cc4ed8868841b0b141068d41112d08366a08b150c75074e09e802b05e21d32083c027020e00ac09e8431017e009c0fe876303a6203c3a687f10b5e1ecc1bd820d110608dc304420d83e232a430841f18ac226fc46141d38ec604f401581fd0862009c0e9874d03e208341628894841b356c3b941f1880e08b42d7837b03e234d468a863883e3356c6aa8a510c25074e05f813d00561d341cc81d3054232a446c41d39a2a252a0b8c88d111228b44bc8225192e222a075cca9105102fe015802701d600e405f892902e21d340e981f1041a29b411140f9845a03e41d78a250c45088e43c8d350c3908361d9888083e313cc16541d3805602fc5d980eb017e05c458b8039005605562818854817f03ac279802b004e04f421887630e9a02fc1ed81550b1e1e943cb803909e62ac42d8898103a634d43b741d39a8218920aaca63025e00e4279896502aa074c3d541d5845a101c2e28b8d1af6170a0e9c1931a821dfa0c9cd351a8217ea0aac155111e2c5431941558f7e2b7c3f140bf807213cc0aa8193017e23bc43b88f3190623da0c9c8f9120628ec4894155807213cc4b2815502c21dc46a088971ab622c20b0c40709e608b40b080810326289431841939a6a320c317416189e60dfc69a8d411ab619420aac7b302a71efc2028adf06c504f606c802681d7009c07580d9012d03ae013810701d503fe11681b481d7009c015876301b203fc075813d0e9a1dcc1628770827b1d34146813d1a2a33dc316413d845a28942f840eb804e03ac083c045027d03ae3c0802700561d8c06c80ff01d62ed43a6820112e21e5207fc1fd086200ec4b2801500160d1c2c785ae81d71d343ca822701d6058c65b40eb8ca618f451d863281b3003c49c402b804e036401540e381c624e206cc0430b2e120466e8adb18762f6205fc7991ab61e7a05cc163138d015646e810b127d00ae0158043027e009a015c0270086279401588dd0086009c66e80550056054c05c808b01d6150418980bf197e2cf41cb82a6817f21ec6aa890a81731d843cd87cb0172182c4488885062e303450c8192817315842f940ab913e28b4451402b804e010c4f2802a81072264528863c8057009c02181530056165c14d80c3010603ac189829b0f2a274c3c340838f0606a441a860303a620c2015c027008604fc02180270b2e003c14d80b90056022c07582691636020a015c0b907f6009c05585b90086165c240802b02a607540cc8b9b017e331205cc043015616e449e8107004e165c66e8481027a06645da8cc504020362055c043004e165c14d800f005602ac07f82230172075207fc0430f5a3374007815302c2067c07f80bd032a022c4f08155052903fe0218597053603fa0eac7630bee1dec2b087dc8057010c013802b027f165c061c47f150900ae02180270b2e12040158cdd0b72054c0ea83fb027e02f414a80bf81da02ee0078381041a0e5c1008383017602fc1e280c303e2152c299413f83aa0fec013802b19ba003c2dc813f19620a5410080ed041b06c4612838083ab010c0138597090200ac66e85b9098224f4083813d8b1622ec100820d01b303b451480e08173022c13480838106041c214402b8086009c26080550172088c57f83fb0ec6054c11780bd0056041c214843903aa0dd2015c04315fe33740158082817b003c10f8bff027a2a3c05e83ef1b3900ae007820f052a04ac076802b0dc20362117ccb1041e2ffc55080bc844733a41e041d583962bea05cc0550ec6130401380430b2e003c6e5848119ba05840cf8195127a01e40e3828f01da083c070812b044a32f45c1827312da02fc05c8397044614440ea854101fd07561c0891d080624ea0e3cd6309bd03fe021859719ba067c0ca817d001e05842408dcb01fe08040958c9d1ac603b40708225197a09cc0d980bf01720e5c1118b2f0a221f7a0cfc12d19da2ff416d4161808632c40a08b9b032a24f41078079043e00c207fc0ff16260b7a0aac2590a81015601380430536165a014c77114a217ba013c027005200e61218045031e28cc4e88ced0412067c5c4829508fa08bc0e3825f02a900a60138763008a063c0148a3313a20804097810f02ba055411281b50d6d00a63b180271a8e1e32013c039004e) (q (ReplayFast.packedGroup 6 0x18c2dc84ef00862d7466e8085011600340e3823901e2099407083fb082a0c9c2398cb506de02ec0c5408599ba2d7402185b909de02a407a8a57044a1b0c05e808481532e6c65882a302fa08040d881d11b4e192a042c29501da03841fd80ba8107018c04180150ec6009c5ae808519ba02a44a389550542243a054c0f5143e2cbc1fd8397048206fc38582a10e6502165ae8369010a25543268c0d121d02165ae808512a61924649890c810b2d74369879c810700540138083152e1d32041cb9b032a050465882150586010c041808b001a32d406d81c71936087c11c8327082a0b6a041ccb104022e6c0ca808513be089404183fb143e259c4aa4085928e287c0da83fb044a020e02182c301c2270403c80ef050603b42b282951786099c5ff847708fa11fc2a28515016e278a03cc04301c20f3c4e0406983322a1a031cca90e99015e0cb8cb2805712cc24f899e802b00543b0802b0a520212015c01500561d8201ec41d07e900ae06c80b0802b1d8c013802b118a24e401e801501ea1c5a01ec8871af6036402b810314ba089c368402b8a5224e4007802b0ec6357443688bd0d6229442ee402b807a1d8c49c8529001e03d401586ee807b1d8c01e8529035100f629480270ec624e4007803c80af337402384b9084e102c2078057020a33b466284ef14fe096c2b440578816103c543403d81ea1b74087812f0252103c36a402b844e288c3a38c090db9009e3e18027000a03a40158b1700d200f40c78ad713a204bc02b809f19b61d8c3a6858f0f4a147c47f82e71201015e0158455007b00ac58b8057012e00f425f853e807b009c074802b00d200f402b874d00c629b443c4063804e03a4015806900ae2c5c01e874d0b1e1e943b18063047603e2031c0e911fe350c4804057804e00f40158d3b078a01a40748063144e202201ec02b004e027c04b8027013e0264034802b01d20d1469d82cd078a0fa4488876300ae341c03c803d0152020c45e40a9815a1b9a041c5610c4101e60028dbd06de03541854057804e03a4015806901321d8c04f8345059a34ec1f4800515fe02a423e805f19660c941ec807906ee11a420f8cc90616015c06e824b04ae0a3c12e820f0a2e04ac097833d0dee2c9445f406980560f0c013402b804e00ac034405581d22d0c3b7402b80aa00ac2018c41004d00ae01587b680ab009c01580550f7e027c02f800318321d3202ac02701d2020c3c1808300aa00ac01380e9017e041c41b8d470e0e0264267874c820f2e8401380e9020e1e7c3b180e91a961d3404c8d470d71041e01380e90f3102fe0418063004d020e015802700be000c04180bf026e230a05fc763004e015404187b3017e04e411581b303a2199402f8003020e1eba09ccd470a3902fe041802b0f4d020e0158027010602fc3e38c410f0d02fe0418027017e101c6208083017e015401580c717421ee43a282710f7902fe015808300aa1efc2028ba112ce1f72041c76300aa2e840158027010602fc1a78320817f33d40134083810603fc3a680991a8e1b2a041cd471a250156015802701d201b405f8763010623e443b88b71afe23bc20181390e9a25c45fb80cf019a0bec17e899b089e09b421a836100a904e60748d7f013230243834083804e03a43b78027010603a468a87988107009c0748083176a33ac1008b130f49020e01380e919d6009c0748139065608a40418c090d7104e640d8099037d04de22288ca820f0ee415e83130a1102fe05f87d70056009c3b980ff80be000c22240bf8fae35543c6408381321d3202ac3e10b3100ae02a81bd004e00ac034c0e90f39018e07487a48057009c02a805f0fae00ac031897b072e2fdc39e40638056009c02a8d7b013e0c32015c02700521f5c02a81af00be00ac1b8831f12f611f4031839717ee15b2015c7d10ec61de404f802b080e08b451681d7041604b40be8b428057027c01585e480c7082c2cd812b044209946dd4055894e009c034805501d21dba02ac06900aa1d8c013805f12f6018c1cb878101062fdc3f64083870203d42038a6080d3009c074808300d2355445e40698106015401380bf00c6017c4bd839717ee2002031c05f183625ec1f7831f0006001404c83d301fe201c1de806900c611c420981a7007a05cc03d8df2817f009c02a8083017e1d8a07fc3d300be306c4bd83ef000a0ed41d883bb08a236f205fc05f12f60e5c5fb8229181203da055c0f50d85020e3ca80270ec6020c654875481070264040c0f50d9501563bc808100aa1d8c04186171a6a2002041c08100aa1d8c2b08ca90bc9020602a876311d6193c0b18a5b040220940da40558ec6009c04c81390fae009c3b185f5018e00ae2b08492805306645da8c13069612d459d80d5170a36da013c027005600a40418929162e04f404082ab0e9a015427980bf114a227c448860b1146102407f88a1192e089405540ff8a120c5c43d81371b56226a05fc4f306d610c46ff822d020e294432082870c85020e0138083008a00e409f408380521dd40158029027a1d34040802701fe020c0cc8bb514c604bc1048ddd02e1020e3e580bf0f9610c404187b5045a10241274107944a18d207fc43103fa03fc0aa837b020e054c0b0415594c604bc5da820102aa05c420b886a82e32c5431f4155914a2c5432240ff83fa10c407f837b020e) (ReplayFast.packedGroup 6 0x1d8c27a896707f632a406484cb131201f2034c29d12be00cc57b8b05084a010c4de898f00f20f9c1ee8385047211a45b240578426009c00a805701421d340348033010620bc43388cb0fe234d43088a2b02960cb40be89628107009c00a805701421d34034808303322ed4659827b07be0cb4515879481071e546a5878e80af01a402b8015010300cc462405780d2005414e876300ae298c05e812f0e9a257c436828d162a186a02bc763004e01a400a829d00ae1d344af808110ea352c43740818e9a02044768d350c3102063a68d4b0f29015e02b8069004e005414e89cd12be1e0c3c58c930bd5015e0348015006623140138069010206645da808300ae1d344758409011a00ec17e832d07f20222046c28d10d9015e0408bb50332294c1618057004d020e03488328103009c034808101061d34204896707ae21ba041c08100d2009c3c782c3065e259c1fd819f02fa287426488730aa2052a040c01500d2009c14e88ed12be085430d8c0d118101a61098763004e00540198069013a02843a680810ee2020c0cc8bb514c632cc097827b07be0cb45158c630de9020e06a8780810301a4013801501421d3400280330102089c3d98409019e040411840818ec6009c00a80a10e9a089c04e8379010228845da4081844e02346a580c11a4d01a60348081176a080405e80830e9902fe0da822b0199020e54681b480d3020405e806280af010c0348057011102060138015006602043a68083017e223444788890fe2072205fc083002a009c3b180c701021d3406e80d9053a0dec17b89af01aa02fa06ec0270ec6020c040874d01aa0ff2063c02705ee0054040874d097e1d8c01980c70106221c06cc0cd01ab352c45440cd991a22d2063c29d09d60952041c063010300540198081110e010c00a829d0b2e009c040876301062b74088812f115e22b445488ab0dde273c063408381020054013829d010622a4064c87d181a2ab2041c02705ee020a040c0150102010c14e8596810300543b1829d010208a4604856112be1782040c0810ec5031e1978a1c817f22cc3078c0d110102f65318199002a010c4de8069146d02360d981cf0d95009e013878d191a1d8a013c027128a005401980470052023427a84b908422dd41888c2d0692110c2378276811b005405e809d0ec6129c3c8808d01ea1bca05ec4a70ec6239c00a8047053a22ac29485970c960ce439a4027804e01de03b87b6816f27f42ab838880ef0c0c00a4027804e00a4468802700522e8403b40298052038a046c7d70452021656081b2804f009c109837280ef0b5c44940278ec6009c00a84a700ee1e341bc80a9015901de00a84a709d601dc436801509d6023403bc015053e129c05b8085008e01dc00a84a701ea011c14e80bd045606d4100812b025e043c2cb85290db902f62cb83fc816f005401980df084502b61bc80ac80ef0a742cb8076811b29442948616810b0a746548a511a360dec2ff40278ec6009c47e8083802a13ac14e848b0906084c25f4027802a020c0468085002a011c14e8597004d0236275829d0756122c241808d00062afc182857b1599023624583ab09d6329c6488305043a0ad465c826307d20a3c2a48dc0810712140414085813a009e19e88bc802b02140138015190e023449f89050216285c46e83a700761434001809f04a2022c5f581c71a3209941968a1a811b021400a808d021602dc0748559117902de013836d0ef200542868015011a1d8c0138085021602dc1a88a3d0a1a188205bc8bd142e185c4948ac30e0102363b18085004e0054643836d112623f40748a510c6e24a43904085802a02142b58027002a321c04b4085804e005464382ca80bb09d4046817a802b009c1b680150f85002602f8009189100563d5805d01d2005404f8027095e1d343ce84650f6d0176042805d002a009c05b84b3033229c4279877f0afe2ed410083c70a4902de01380150ec602dc02e40bb947a17d205bca63025e0b0c5af8b7080bb005427980850efe009c00a8763010a01741e380bd0e9a266c3b9405d802a13cc0428763004e1dfc1e384b9008e017427989a109ee02345348b7109a6072c0e28111025e049c1c183fb16da34c44cc8b10811b061c0464085802a1d8c0138085017602dc27987d4816f0f1c05b80bd9342270c5068247008608140e58111025e04a40c3829504c228bc07040bb89e61f541e387d3148e35743ce4085802a13cc3b180850faa009c53483c7052602ec50680b68177072c0f48111022604bc0b181f70be902de3a6899b0f6d0216013801514d2011c02e81871342023200ac015010a1e22056c0f519a902a665484b6802b02144368085118a005404287630152124c6a48bc4815303a445e802709720dc40ba857109720dc42498bf300be00244cf80a711d2031c02f8003000a0f1c59783970fde0af40a4838314220c7406480fb0b6902163bc80150ec603d465480f6802b00543e14057865a28e42ae40158f1a015c00a80850e9a24640548887080a01b411388f1137e03340678a8313360e0460b8435089e0c541f08599050a1652054c9651af630c4443408580ae221c42480f514ae2bec5288717044a072c408862c810732c45cd821705d1015e0138083033212cc02b8583173629c202bc19909662e6c02b40838ef200543b180270106)))) (q (q (ReplayFast.packedGroup 6 0x293c1c8407789ee09145d584bb178e2b3c02f8209066a098c5b9406380c601ae0d287aa80c712e400784f700c62a443cb800f17be017c4d0829b097213dc548858d13ea14fc4c984d3052204ec6678129044a05f40a5876e80c7018c0078bdf00be01a629480ba80c7003c031858d08661dba031c4b9001e13dc031849113e21e5a031c00f0b1a018c3b8405d8536012c02e4065809a2e3a02ec0990b2d015e1d2842101362a04296400f8cde0084007402b853a00aa007c00f0ec500de00c8a40805702742cb400f8f56003c0158097006600dc46e402b801e023c0078097019600ac01bca75056e14a2015c02b0eda03a402e81430e0100ae45e80570721003e0158d55006e00ac0078299195203d433d865d13ce168201bc3a90056003c01b8d55034a255a01bc27f006600dc072852900ca0d9c3224065958600cc0728529195229442f385e300961aca01bcd55053200dc02b8ca906ce03d41e4880c80af053453a8dd1158a0f3418e82c905dd00de0a2829914ae03d454d81630a0a0f241a3402b87521de4015803700660774072805d006602c201bc00f034a00cc02b80371586039402e873280af015c01980e500ba2b0c3614057897a015c3d2842d0532323435c805d00be1e8c4fb87a080af013425e8c1c806f06943cf402b8752004c677805f091627ac6ba8afa801f1e343d5800f075200cc01b80e50eb600cc02f8da1006e039464687a0801f0ea4032802b00ae003c654867880af00cc02b4065805601941d48763034a14a40078069103e14a467d4069995201aa007c5290b52109c057884d009601a40078341170e36a2035c1450a8501a625c8427109a012c05a80e080cb00cc0158057828a0192015c02b0f19006602f800516620c7c00c830e806f017c001800509723744633834115aa2df46ed402b80561eac0028c7f0066000c59b879c80571d8c3bc802b00d2119c0268337095200ac02b86c3006e2b0c3ce4069875200ae034802b052e01344be402b80ae01a414b897d00262d1c024874d005601ac03b86a30d42174c20281d90d4e122c1a140778e9a01ac0e780770c5218ac6f68b0b0c5d01de48c874d00d6073c25d8077149a24946f68b0b126901de3a684fb03b201fa035c4bb0e26196438a840519f21c643418b0a80570a5c4be80490e9a132c46481fb00563234353402b852e2d1c35d84f5005618a4585862f19f20fec0358c268057246414b8b4712fa1aec07384f500922c2c1ac892d00560ccc1fd85b710c60e4a034c05700d21c5c25d862d007e3072034c06909761aec0268c1c80d301a4646807711e213a402784bb00f21d3458e8b49049206440ae838f05ca08d42b98dcd18c229bc09540798e2e073c4b7839b124501de38d88f5123a249418b8c5480d3367c48c84f5009e01f2032c09700c706940cd405b9bda1eb202bc77900ae016c02ec281012d016e00789eb0f4d015e17b83a90f55011e01987aa80571a9467c892c804f1e3400a80270ec631cc02380ad0046009c023876300ee0054050874d0056000c00285b919f61f4466e808b065e071c50d8c9a808f0054013804718e61de2023c063002a009c3b18047131e005402d8114808f00544de802700860a74023837b1b2e366419d822514ce1d8a023c0ab0ec500ae14e819914c612cc2c1802b14e1009e00a80470142015c3a680270fad015e00a804701421d8c02b80650e9a0174115824d002a02843a6809d01ea1bc46a586ea80bb005402380a100ca015c01180690f02063c2dc87bf1bba0172034c015008e02840328057004609c43c0406580460054278804700be2d6c02b809d022a1d8a02bc0150ec6011c1bc80a8808f015c023802917420054011876309e201940348773053a0c243b7406980ca2ed41008ba1002a2d7426580bf0e9901962ad8bb480af011c0cc8b9b002a0a744af8bb5040200a45d0876300ae1efc2fe87cf1926159a02bc29d12be2d7402b874c808f1f5c00a829d12be1d8c02380691aaa019403c804513a2165c0978c630d8501e63b7877b181a17a2032c773008a165c032406996ba272c3a68045195203543b940478fae005414e895f0ec6011c2538597022a15842fa405d8bfa1f7460687a480af17f467b8780804f03cc5da40238f1a015c01180150ec602843a68005004e02743bc82270109009e25d818f18d22e740ab823f00b9008e02b802318e60052011c0150066008c46280230eda005414e895f0046009c531812f10662c542fa4027804e005414e895f0046015c3b18069099613d45f988e511ce26e44b383230e0101a630b88e5181a22f2011c07900ae0054019802303322ed453184b319da08040978b9b017a1d340758c6312e21ba408881cb03a2222c05b8a70804701e400a8057053a01b44af80690e9a0224041829d12be00cc0368227029606d413581b3029228940e6815f0c62080c011859c811300cc414884f10961814113814b036a30c4011818102fe080c0b2859c810700cc443407d806623c457e862c80f3005402b8027053a01e40cc8bb514c60804097895f017a01f4631874d12e206c40e881cb173613d40878083011221fc57e860c811333b42598a71016e1b72041c1d115561df203ec74d19521d5a03cc057004e005414e895f00d201e43a687630ef6089c512864880f30054034874d053a) (ReplayFast.packedGroup 6 0x1dda038c0ab019a015c013805f0006001450c8a4b062601dc5ba80bd00e21e02066c057004e017c0028063897a018a055c00300ae009c02f80050f0604d4525876f165a02ea051c135165902260e580bc80af028c02f8003002a34ac02b811f024206e40938af3032a033a02bc1350029013602684bd00ae018e53580ba80b3008434f405780be331a01bc02d055e021425c803700ad00be3f584bb091e007c05189a11ba62a244b28da3019900b66af80b1005e018c02c89b7005a00cc0138023001220bc43383d1079625d43088d35139a1d32017c02f0626016c02c89b7005a357c1ea803309960284058874d0a12009c38988831a3e211a02dc02f00b6018c4db8d5f060a0acc1f4852b07a202c4011406389d6122c1d58acd156a018c0168c9101420eac24584eb156a0224566854d087610bc22c82ff1abe02c41ef8008811300b42a6848b09d6016414b82e080b326dc6af800f01621d8a017c48b0756360a016c4cb005a357c05180b1004e0222016c48b07aa004c55f802d00122c9c09a81ed00b100b61d5848b002626a417582ed12d6357c019802d07ba00bc22f845b147d0226019893280c70c1402d402f8996004c24583ab140602aa016c01318161fbc176848b05d602246af8abf07aa308c27889cd00660a5c62f896b149a2aec1e884bb06aa11d46698cd1088e03ac016802f1842143c03f806306ae07d2075c441088e145a073c0e10015036e06d81f681cb03844af40e381c617042df84950b79038e07185cb09321722071c49b092d038614e80e081b7086c10c80da81c311ec06fc19d0029018e29383eb00c600cc1ec40dd826a369454540d99a56275c09440d5826a34ac05e812b15162fb4104816e819f002405a8b8b0412033c695846102de2a2a067c0b5171608240048d2b03ca077c08c8117052a04a40d08ce6819b2ec45fc82948197272400440c997ce0022063ca9307e2151a060c0a309d6002408e848d03ce09bc3f289dd177e312a05fc225158e25840e5820109fa153c6324089957e022420883d1159902f609a89b2805300a400440bb826a37e40b3801102420184108818f024d011600a800909b60114011409598b62ef404a8d8119c5025614d804d003e002c2478b4d02b60254099859f17c60c6c05240b7801e1d8a003cc5b002204d45f180b7000a001c01f804900c2019457a818d029e054414a8a8b04c607bc2158568816f37e40b3856f00c1016602c8ce6816b067400440b19bf2067204ecce702f2027450a4045814600e2015c42109ea00cc1ca8d9307ce0f742348a80801f043400a802700662314007810d002a011401980270056351c38b40af87e60e941d08bba815b0284211408986322e0404440ab806626a415e8a0506de30a41948c6f1aa102a623d805f15b1027e0ef8169187101e600b8078813b11cc062409b83b62652047c0330c59023666f8ca300dd022e0198ba681130af44d482ed0a5501de03b876e80af13d450180571b250216000800316f101fe08f8bb1141600c203ec529012d01e60b7811e80ef03a43ba403d88d600f200ec48f003901ce352895f0c5901c60e58c6a803b00745848997076e207200ec01d063a0c6440e886080df00cc21e406b80662cda034c0330af90196349800880330dc400c406388ba27fa030cbd50011003e086800e804f009c00440238046002202ec03301c9005600a800880b70a7427589f280ab12d411e40098ec619bc01080470f8619bc01087ab001203a402a829900ba016c3a6405d80aa0e2a02dc38d0f6d01563e18009001e015402d805d00c2018c07484f30ce9018e1e38a4701d219cc27685290172173a030c0650cc50176010805b80d60156004800f09aa002402d8055004219d40308b2f0736128c02e865480c319d46a0867680b70024074800f09e6015400480210cea0f1c25c8a4707060fec02d866d14fa19ca02dc2d514322a941634055801203a400784f30cde1eac3ea800f00120154074805b00c213b456d82010fa2060c29182bb0fad018600780e9038208043e98b3f05a60aa4167405b801e0024074806109da016c3bc406180aa00241be87d90efa10b43f0405b95b608145c9818516650156004800f00aa03a403440558012003c0748dad0ef10026679800880a713dc4d08d7d15b608140c4400980121a94004869f001e15ac1c882dd0a0e2b144e2834d05b20fb402989ec80131eac004800f035e018402d820b0ad613cc096809f02fa01543a6405b8f86018c6ab806300c2016c0d28799001e06940d7806f00e601c4190407380e201e43a64071845a101c038406380c2016c14c8009001e06bc03980631102294453686270e9a33ac5a24063801e06bc3c08a6d14a21d3467a8a4f0bf9018602d8009001e37dc0d184a480b7016c3d5405580c201543d2405b8f86016c00480630fba355c3dc40638fae13343db405b8f3a29d429d800e8013016c3d5800f001212cc25084f70532264c0318aaf15522dc40e581b71596161457884d114c9018e3ce84b3001e264c10084a115561f346f8843680b7018c3ce8077001e01f449181af00b61d343ac8a3d149e17ba03ec7a900b60a2c3a6405b80b61e9a03bc077001e1f0c1c5874d013e293c05d407780ee122c2834077801e15ac14b8077113a003c14b856b00ee06b43a6809f00f3)) (q (ReplayFast.packedGroup 6 0xcc0158848802700fc002ccf3004602643db8023000a02ec3a687d11a961f5a002c02300f2008c002803917960134509801f0ec6004c285822514cd004e01180130072008c27a804d003e2fd40168bcb1426006414e8089005e0494241805b036e159420c801c80b709f4026803b17962b1c052855f035601a4043402f80462fd401c84f5003e00b4044820515d20a740058005141e04a2016c02d12c203f4053822503fe3394032401f809a00645e58d2b003e123c02d802f02460a5409881bb1b5d01e62c880268047008c3ce402b9a5613e40038011026a03545f6807f03ca020200bcd2b01922f2c00b804d0af2016c0b7813100f2046c23b81bb1715008e011802b053a008433780710be900ae011802b001a17d2015c023001200ac02e864680570a7c50c805d0bd9008e14f80070056008c01387631796021404a895d114d025614f800712ba35bc50c408589f2013c0038033015a02e43f94023808200ac01188e310020214025c04b0161021614f8d731431008e015874d179613e4027829f0066008c05687b6805700ac04f82330f6d00ae054851b013a028c3eb8303010a00ac04a80088147028c020809d0f2902a602087d517961e32051c30319e5027604e809f80821e3204ec0070ef208b427c804f017205243b1815d17da2c9a01ec03d0145020e002800880ef2c5424e88590a72215a035cc8101ae01ba032ca23024d018609a8af502562fe458140478362072c023814680af061c0ca8294808f05745454041808e001c0d780330ee2009c00380410ee600cc3b8801100c6070a023c0330f5633cc0d780470022009a023c05d0082018c4de85f11036089c64581cb029205740b18a8b0ec50106020819d0082015c023810d198628640108d59015219ba02bc0570082011c14e80610022008466b866700061d0a030c5910081015e02080070b221dba020c1af00d5009602b80410049015e5a5806a807f001c0414025801206646768bb5004a2f2c1048cdd017900965a5800900da009401384dd004e001c019888700660a745288072807b00cc5758068807732040844025803600ec3b180250073001c3bc402592ba17d200dcbb514c6066428c8209004a118a003c0e100c2002c01f8057000e006c01c8135007a31ea030c011007101262368473011500f6030809c800f001c23d80d30195001e01c8489091a034c247847908ee006c62d803d000200fc02480b7032206340a7809f018603340328a8b000e2d545b181cb0402281c03b80c501be06c437d88cf11aa22e40b688d6818b11e429782b9018901de03b805e81bf06c407240cd816e063404f803d012d030e0998bff0235027e23c84770072316c695809f052902de57a8038803700e400d80b7007e033205bc0390036037c07380c3016d039e06a8038816f00e405b80b08187030c02b40df8072316c0f581ef01be0a52072c33105fa1ff43e3880281bf00e40c68af481b7079406a40b78072006c62d8061026a2bd40c6814f052a07bc08d4039801200e405b4003800626ea066c00301cd032e00180ca8193000c5714073800601ca015c0030055022e001808a80fb000c03e40538006014a05cc003017102f600183068073000c01c40bb80062d7205ac00306b502be00189ca8157000c27940a780060712052c00316e1028e0018ac88143000c5a240998006357204ac00310a102260018c568103000c68e407780062482038c00315b1018e001893880bf000c64c405d8006039202dc0031511015e00189e8809b000c4d0404580060e52005c003001500f625e804d0089003600680030b55008e18b82c1178100761d680ae800f001c0044019805a15da007c00301ca0322002c9650007000c007879c8007000c0078c1e80070074001800515461f32002c01d0032017c00280a30175006601180710006007402f8a4b05aa03a400c877319aa00845e080a70cc602ac2f4400f806e00cc1bc800f00ae017c001878d1a1a1de45258062801f00f402b805f000a003c3b1805b014a167c0b3405b8046008402b800f0ec600f43378005070e017c0b580ba807b008c050803d0132017c0028015004219ac05580ba807b00643db802301fe1f5c58e818f19e5008e3d58057012e00660118019007a0de402d80570fae1e346868d1103e61f4a01ec023006f164400a401d80ba1d8a00cc02300be00dc00a84b9003202540028a45063a015c02f80bd164e02d42198b61007a0072038c0570f19017602b810d00ba01ae0198063804e1eaa02ec10d0029008e3ce802300be018c02e80a10ff61d5202ec0e90e9201743608d09014e015c00180a50f9621341898027154628643a54063804603a43a4805d0d823424001800500c60e8c551874b05aa0a941cf875103da01ac0388b57036601dc1128bd680e3017c044406b80061d440f6874900be02840358089036501ae112822919c61cfa031c0e91a121d240e78b57022605746048225166a0562011c07100be008c3cb803301bd008e038805700be000c00280e9010201ac06680231496018c3b840cd81d200140018057010201ac3d4805f09e22d6c6548770810302043c440ab817a04d406d407180ae017c0018005004e2a8c05580e9019a01c43c482530eda2864593831302ba2dd44f7879480e303340018057004e2a8c02f80711496) (q (ReplayFast.packedGroup 5 0x384005813515ea01d467340018012003c00880e1001604d40008af516aa08041038ce7000603740e581b10f19000e5078d8d08e63162000c0070012003c0088061007200045a58009001e2f9c1df8011026a01f40018017165200d45b180930122139400a870301c61bfc35888da802f0384008800b026a005c0288bdb16aa2a2c09489d703be07e200bc0e1014204d45f3801100620fdc17a8abd08e22bd45aa821f04f205bc54580b300cd002600480190f1900360068009003222f2006c0390026003c00682f7002e004404b813501c2002c57a8b550006081c010801519ce01d434840178026003c00682f7012e000c003801101c201840388058801f34ac0088135002e0352006c799001e0034230400f801e22f200cc0150071003e3cc804b101232a401c4003801e033c0558003035e003a00bcce703be03645aa4015800200545aa820115ea05f4023400f8002005457a8b5502fa080400788c50002011c00a400f800e221a001c001002a000c00b87848007003c00180170f0d000e00c80170f2603840088003002e2b7c3a040198002237400bc00100ba00545f68011013604d40048bb719ce015c06c81268027000400a400f80c6000400880148013000406d8014800b00dc000c0410f1a001427c8bcb1ba6000405a800500020a740048a630332010c0018b59000200145e58dd30012298c0cc829d0006003c640806f01a20fec104806b158e164c0e5812f00860154196833f00f62d4c5cd80af002604440028025000e1d6c17e88530c0e20ac16a8076802700140008055001206645e58a63053a000c0078c8100de01ac563832d07f6072c097803302220bf4423400f808628da000cdd3041200145e584f90076004c014800914c606640008017010e06ac0078b9b09ca13645b4858908ae011200bc4f9007900060028053000a12cc14e8c49002600240148dd3040a2f2c27c8081002e121c041801b19fa00042c2806f081a275400e85ac802f001414e8c490026002453180251a49004e06a8dd30412001410281df0311003e238846d085e01ba002c00f19620012007c00f000a004c5f38026802700140098ac7044a0504094817d029600e2009c209040a00145e5801300120b0c14a876309f2072c0f181e1018e005c046804909c2044409784b105e6022c229805e802f0854002400f807e001400380330026003c5cd8d7b14b1004e5f38005800a00cc02088c5000a00cc49680330032013c0098005053a24ac00f80170046002200fc033009e0a7400f802380da01ca00fc66f00662f2c4988933018224bc05f8b38803301040028033118a004c002808f12ba) (ReplayFast.packedGroup 0 0x28013001a001c000805d00060a4c147817717b5000e00080090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20208 : (runProg 6 (evenMask 217) (s20208,get4 s20208 0) p20208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h54 h57 h68 h75 h83 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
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
  have u16 := (R (R (R (R Z6273 u11 11) u54 54) u75 75) u118 118)
  have u80 := (R (R (R (R Z6274 u11 11) u54 54) u75 75) u118 118)
  have u64 := (R (R (R (R Z6275 u11 11) u54 54) u75 75) u118 118)
  have u128 := (R (R (R (R Z6276 u11 11) u54 54) u75 75) u118 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s20208 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7439 u54 54) u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1360,Z2309,Z6945⟩,⟨⟨(R Z347 u67 67),Z7651,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1607 96),(R u113 Z2518 113),Z7086⟩,⟨⟨Z724,Z7746,Z724,Z724⟩,Z1900,Z2978,(R (R Z7243 u54 54) u118 118)⟩,⟨Z1163,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3222,(R (R Z7342 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z7480 u54 54) u118 118),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u96 Z1457 96),Z2338,(R (R Z6996 u54 54) u118 118)⟩,⟨⟨(R u65 Z450 65),Z7670,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1723,Z2669,Z7137⟩,⟨⟨(R Z933 u81 81),Z7775,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1959,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z7267 u54 54) u118 118)⟩,⟨(R u96 Z1235 96),Z2164,Z3758,(R (R Z7359 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7528,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1508,(R u112 Z2385 112),Z7018⟩,⟨⟨(R u68 Z605 68),Z7696,(R u68 Z605 68),(R u68 Z605 68)⟩,(R u3 Z1772 3),Z2787,(R (R Z7182 u11 11) u75 75)⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z7799,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,Z2014,Z3086,(R (R Z7296 u11 11) u75 75)⟩,⟨(R Z1301 u81 81),Z2187,Z5400,(R (R Z7377 u11 11) u75 75)⟩⟩,⟨⟨⟨Z294,Z7549,Z294,Z294⟩,(R u96 Z1557 96),(R u112 Z2435 112),(R (R Z7054 u11 11) u75 75)⟩,⟨⟨Z669,Z7717,Z669,Z669⟩,(R u68 Z1851 68),(R (R Z2890 u118 118) u128 128),(R (R Z7210 u54 54) u118 118)⟩,⟨Z1100,(R u48 Z2032 48),Z3152,(R (R Z7313 u11 11) u75 75)⟩,⟨Z1339,(R u48 Z2243 48),(R (R Z6912 u54 54) u118 118),(R (R Z7396 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7448 u54 54) u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u83 Z1397 83),Z2315,Z6973⟩,⟨⟨(R Z352 u67 67),Z7656,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1643 96),(R u113 Z2552 113),Z7107⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z7752,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1918,Z2989,Z7250⟩,⟨(R u83 Z1181 83),Z2121,(R Z3260 u128 128),(R (R Z7346 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z183 68),Z7503,(R u68 Z183 68),(R u68 Z183 68)⟩,Z1484,Z2342,Z7001⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R (R Z7678 u54 54) u118 118),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,Z1749,(R Z2675 u115 115),(R (R Z7147 u54 54) u118 118)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z7781,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R Z1974 u118 118),Z3035,(R (R Z7273 u54 54) u118 118)⟩,⟨(R u96 Z1242 96),Z2169,Z3875,(R (R Z7363 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7534 u54 54) u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1512,(R u112 Z2389 112),(R (R Z7027 u54 54) u118 118)⟩,⟨⟨Z628,Z7702,Z628,Z628⟩,Z1796,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7186 u11 11) u75 75)⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z7812,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,Z2018,(R Z3103 u128 128),(R (R Z7300 u11 11) u75 75)⟩,⟨(R Z1306 u81 81),Z2217,Z5771,(R (R Z7381 u11 11) u75 75)⟩⟩,⟨⟨⟨Z298,Z7635,Z298,Z298⟩,Z1570,(R u112 Z2472 112),(R (R Z7060 u11 11) u75 75)⟩,⟨⟨(R Z697 u16 16),(R (R Z7725 u54 54) u118 118),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1856,(R u113 Z2924 113),Z7229⟩,⟨Z1126,(R u112 Z2061 112),Z3156,(R (R Z7318 u11 11) u75 75)⟩,⟨Z1343,(R u112 Z2273 112),(R (R Z6920 u11 11) u75 75),(R (R Z7406 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7454,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u96 Z1440 96),Z2329,Z6983⟩,⟨⟨(R u68 Z391 68),Z7660,(R u68 Z391 68),(R u68 Z391 68)⟩,(R u96 Z1649 96),(R Z2574 u118 118),Z7118⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z7762 u54 54) u118 118),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,Z1923,Z2994,Z7256⟩,⟨(R u83 Z1187 83),Z2133,Z3339,(R (R Z7350 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z7514,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,Z1498,Z2346,Z7007⟩,⟨⟨Z492,Z7683,Z492,Z492⟩,Z1753,(R Z2679 u115 115),(R (R Z7173 u11 11) u75 75)⟩,⟨⟨(R u83 Z1016 83),(R (R Z7789 u54 54) u118 118),(R u83 Z1016 83),(R u83 Z1016 83)⟩,Z1990,(R Z3047 u115 115),Z7280⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2176,Z4676,(R (R Z7368 u11 11) u75 75)⟩⟩,⟨⟨⟨Z276,Z7539,Z276,Z276⟩,Z1517,(R u48 Z2411 48),Z7032⟩,⟨⟨Z648,(R (R Z7707 u54 54) u118 118),Z648,Z648⟩,(R (R Z1817 u67 67) u115 115),Z2833,Z7193⟩,⟨⟨Z1082,Z7829,Z1082,Z1082⟩,Z2022,Z3121,(R (R Z7304 u11 11) u75 75)⟩,⟨Z1316,Z2227,Z6890,(R (R (R (R Z7388 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨(R u3 Z317 3),Z7640,(R u3 Z317 3),(R u3 Z317 3)⟩,(R u96 Z1599 96),(R u112 Z2478 112),(R (R Z7064 u11 11) u75 75)⟩,⟨⟨Z705,(R (R Z7736 u54 54) u118 118),Z705,Z705⟩,(R u68 Z1863 68),(R u113 Z2933 113),Z7234⟩,⟨Z1138,(R u112 Z2070 112),Z3190,(R (R Z7334 u11 11) u75 75)⟩,⟨Z1352,(R u112 Z2280 112),(R (R Z6924 u11 11) u75 75),Z7425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7460,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1450 96),Z2333,Z6988⟩,⟨⟨(R u65 Z437 65),Z7666,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2647,Z7124⟩,⟨⟨Z929,(R (R Z7771 u54 54) u118 118),Z929,Z929⟩,Z1951,Z2998,Z7261⟩,⟨(R u83 Z1193 83),Z2144,Z3460,(R (R Z7354 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z7524,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,Z1502,(R u112 Z2375 112),Z7012⟩,⟨⟨Z506,Z7689,Z506,Z506⟩,Z1761,(R u113 Z2724 113),(R (R Z7178 u11 11) u75 75)⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z7794,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,Z2007,Z3054,Z7289⟩,⟨Z1283,Z2182,Z5120,(R (R Z7373 u11 11) u75 75)⟩⟩,⟨⟨⟨Z289,Z7544,Z289,Z289⟩,(R u96 Z1547 96),(R u112 Z2431 112),Z7044⟩,⟨⟨Z665,Z7711,Z665,Z665⟩,Z1846,(R Z2838 u115 115),Z7201⟩,⟨⟨(R Z1093 u81 81),(R (R Z7848 u54 54) u118 118),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2026,Z3139,(R (R Z7309 u11 11) u75 75)⟩,⟨Z1327,(R Z2238 u75 75),Z6900,(R (R Z7392 u11 11) u75 75)⟩⟩,⟨⟨⟨Z334,Z7644,Z334,Z334⟩,(R u96 Z1603 96),(R u113 Z2508 113),(R (R Z7077 u54 54) u118 118)⟩,⟨⟨(R Z718 u80 80),Z7740,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R u113 Z2939 113),Z7239⟩,⟨(R Z1146 u118 118),Z2083,(R (R Z3206 u118 118) u128 128),(R (R (R (R Z7338 u11 11) u54 54) u75 75) u118 118)⟩,⟨Z1356,(R u112 Z2287 112),(R (R Z6929 u11 11) u75 75),Z7435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7443,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1364,Z2312,Z6948⟩,⟨⟨(R Z348 u67 67),Z7652,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1608 96),(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7091⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z7747,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,Z1901,Z2984,Z7245⟩,⟨Z1164,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3248,(R (R Z7343 u11 11) u75 75)⟩⟩,⟨⟨⟨(R (R (R (R u3 Z113 3) u4 4) u11 11) u19 19),(R (R Z7481 u54 54) u118 118),(R (R (R (R u3 Z113 3) u4 4) u11 11) u19 19),(R (R (R (R u3 Z113 3) u4 4) u11 11) u19 19)⟩,(R u96 Z1458 96),Z2339,Z6997⟩,⟨⟨(R u65 Z452 65),Z7671,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z2670,Z7138⟩,⟨⟨(R Z934 u81 81),(R (R Z7777 u54 54) u118 118),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1963,(R (R (R Z3023 u51 51) u57 57) u187 187),Z7268⟩,⟨(R u96 Z1236 96),Z2165,Z3759,(R (R Z7360 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7529,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1509,(R u112 Z2386 112),Z7020⟩,⟨⟨(R u68 Z606 68),Z7697,(R u68 Z606 68),(R u68 Z606 68)⟩,(R u3 Z1774 3),Z2797,(R (R (R (R Z7183 u11 11) u54 54) u75 75) u118 118)⟩,⟨⟨(R u68 Z1029 68),Z7804,(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2015,Z3092,(R (R Z7297 u11 11) u75 75)⟩,⟨(R Z1302 u81 81),Z2188,Z5494,(R (R (R (R Z7378 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z295,Z7551,Z295,Z295⟩,(R u96 Z1558 96),(R u112 Z2436 112),(R (R Z7056 u11 11) u75 75)⟩,⟨⟨Z670,(R (R Z7718 u54 54) u118 118),Z670,Z670⟩,Z1852,(R Z2891 u128 128),Z7212⟩,⟨Z1101,(R u48 Z2041 48),Z3153,(R (R (R (R Z7315 u11 11) u54 54) u75 75) u118 118)⟩,⟨Z1340,(R u48 Z2247 48),Z6916,(R (R Z7397 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z7449,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,(R u83 Z1401 83),Z2326,Z6975⟩,⟨⟨(R u68 Z380 68),Z7657,(R u68 Z380 68),(R u68 Z380 68)⟩,(R u96 Z1644 96),(R u113 Z2556 113),Z7114⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z7753,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1919,Z2990,(R (R Z7252 u54 54) u118 118)⟩,⟨Z1184,Z2122,(R Z3261 u128 128),(R (R Z7347 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z184 68),Z7504,(R u68 Z184 68),(R u68 Z184 68)⟩,Z1485,Z2343,Z7002⟩,⟨⟨Z486,(R (R Z7679 u54 54) u118 118),Z486,Z486⟩,Z1750,(R Z2676 u115 115),Z7162⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R Z7782 u54 54) u118 118),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R Z1976 u118 118),Z3037,Z7274⟩,⟨(R u96 Z1244 96),Z2170,Z3878,(R (R (R (R Z7365 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7535,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1514,(R u112 Z2390 112),(R (R Z7028 u54 54) u118 118)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z7704,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,(R Z1812 u115 115),Z2816,(R (R Z7187 u11 11) u75 75)⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z7814,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,Z2019,(R Z3104 u128 128),(R (R Z7301 u11 11) u75 75)⟩,⟨Z1307,Z2218,Z5847,(R (R Z7382 u11 11) u75 75)⟩⟩,⟨⟨⟨Z299,Z7636,Z299,Z299⟩,(R u32 Z1577 32),(R u112 Z2473 112),(R (R Z7061 u11 11) u75 75)⟩,⟨⟨Z702,(R (R Z7726 u54 54) u118 118),Z702,Z702⟩,(R u68 Z1857 68),(R u113 Z2927 113),Z7230⟩,⟨Z1127,(R u112 Z2064 112),Z3157,(R (R Z7319 u11 11) u75 75)⟩,⟨Z1347,(R u112 Z2274 112),(R (R Z6921 u11 11) u75 75),Z7410⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7456 u54 54) u118 118),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u96 Z1444 96),Z2330,Z6984⟩,⟨⟨(R u68 Z392 68),(R (R Z7662 u54 54) u118 118),(R u68 Z392 68),(R u68 Z392 68)⟩,(R u96 Z1652 96),Z2628,Z7119⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z7765,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,Z1924,Z2995,Z7257⟩,⟨Z1190,Z2134,Z3340,(R (R Z7351 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R (R Z7517 u54 54) u118 118),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,Z1499,Z2347,Z7008⟩,⟨⟨Z497,Z7684,Z497,Z497⟩,Z1756,(R u113 Z2718 113),(R (R Z7174 u11 11) u75 75)⟩,⟨⟨(R u83 Z1017 83),(R (R Z7790 u54 54) u118 118),(R u83 Z1017 83),(R u83 Z1017 83)⟩,Z1993,(R Z3049 u115 115),(R (R Z7283 u54 54) u118 118)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2177,Z4755,(R (R Z7369 u11 11) u75 75)⟩⟩,⟨⟨⟨Z277,Z7540,Z277,Z277⟩,Z1518,(R u112 Z2428 112),Z7033⟩,⟨⟨Z651,Z7708,Z651,Z651⟩,Z1818,(R Z2834 u115 115),Z7194⟩,⟨⟨Z1083,(R (R Z7833 u54 54) u118 118),Z1083,Z1083⟩,Z2023,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7305 u11 11) u75 75)⟩,⟨Z1317,Z2229,Z6892,(R (R (R (R Z7389 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨(R u3 Z318 3),Z7641,(R u3 Z318 3),(R u3 Z318 3)⟩,(R u96 Z1600 96),(R u112 Z2481 112),(R (R Z7065 u11 11) u75 75)⟩,⟨⟨Z707,Z7737,Z707,Z707⟩,(R u68 Z1864 68),(R u113 Z2934 113),Z7235⟩,⟨(R Z1143 u118 118),(R u112 Z2071 112),Z3191,(R (R Z7335 u11 11) u75 75)⟩,⟨Z1353,(R u112 Z2281 112),(R (R Z6925 u11 11) u75 75),(R (R Z7429 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z7463 u54 54) u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1451 96),Z2334,Z6991⟩,⟨⟨(R u65 Z440 65),Z7667,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2648,Z7126⟩,⟨⟨(R Z930 u81 81),Z7772,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1954,Z2999,Z7262⟩,⟨Z1198,Z2145,Z3462,(R (R Z7355 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7525,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1503,(R u112 Z2376 112),Z7014⟩,⟨⟨Z507,Z7690,Z507,Z507⟩,Z1762,(R u113 Z2725 113),(R (R Z7179 u11 11) u75 75)⟩,⟨⟨(R u83 Z1022 83),Z7795,(R u83 Z1022 83),(R u83 Z1022 83)⟩,Z2009,Z3080,Z7291⟩,⟨Z1284,Z2184,Z5267,(R (R Z7374 u11 11) u75 75)⟩⟩,⟨⟨⟨Z290,Z7545,Z290,Z290⟩,(R u96 Z1548 96),(R u112 Z2432 112),Z7049⟩,⟨⟨Z666,Z7712,Z666,Z666⟩,Z1847,(R Z2839 u115 115),Z7205⟩,⟨⟨(R Z1094 u81 81),Z7851,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2027,Z3141,(R (R Z7310 u11 11) u75 75)⟩,⟨Z1335,(R Z2239 u75 75),(R (R Z6901 u11 11) u75 75),(R (R Z7393 u11 11) u75 75)⟩⟩,⟨⟨⟨Z335,Z7645,Z335,Z335⟩,(R u96 Z1604 96),(R u113 Z2509 113),Z7081⟩,⟨⟨(R Z719 u80 80),Z7741,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z2946,Z7240⟩,⟨(R Z1147 u118 118),Z2084,(R (R Z3208 u118 118) u128 128),(R (R Z7339 u11 11) u75 75)⟩,⟨Z1357,Z2295,(R (R Z6930 u11 11) u75 75),Z7436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z7445,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u83 Z1388 83),Z2313,Z6950⟩,⟨⟨(R Z349 u67 67),Z7653,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1627 32),(R u113 Z2550 113),Z7093⟩,⟨⟨Z764,(R (R Z7749 u54 54) u118 118),Z764,Z764⟩,Z1905,Z2985,Z7247⟩,⟨(R u83 Z1175 83),Z2110,Z3251,(R (R Z7344 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z7482 u54 54) u118 118),(R u68 Z179 68),(R u68 Z179 68)⟩,Z1466,Z2340,Z6999⟩,⟨⟨(R Z455 u75 75),Z7672,(R Z455 u75 75),(R Z455 u75 75)⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z2673,(R (R Z7140 u54 54) u118 118)⟩,⟨⟨(R u83 Z967 83),Z7779,(R u83 Z967 83),(R u83 Z967 83)⟩,Z1968,(R (R (R Z3025 u51 51) u57 57) u187 187),Z7270⟩,⟨(R u96 Z1238 96),Z2167,Z3764,(R (R Z7361 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7530,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1510,(R u112 Z2387 112),Z7021⟩,⟨⟨(R (R Z614 u75 75) u80 80),(R (R Z7700 u54 54) u118 118),(R (R Z614 u75 75) u80 80),(R (R Z614 u75 75) u80 80)⟩,(R u3 Z1783 3),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7184 u11 11) u75 75)⟩,⟨⟨Z1042,(R (R Z7809 u54 54) u118 118),Z1042,Z1042⟩,Z2016,Z3093,(R (R Z7298 u11 11) u75 75)⟩,⟨(R Z1304 u81 81),Z2189,Z5738,(R (R Z7379 u11 11) u75 75)⟩⟩,⟨⟨⟨Z296,Z7633,Z296,Z296⟩,(R u96 Z1559 96),(R u112 Z2437 112),(R (R Z7057 u11 11) u75 75)⟩,⟨⟨Z671,(R (R Z7723 u54 54) u118 118),Z671,Z671⟩,(R u68 Z1853 68),(R (R Z2892 u118 118) u128 128),Z7227⟩,⟨Z1103,(R u48 Z2044 48),Z3154,(R (R Z7316 u11 11) u75 75)⟩,⟨Z1341,(R u48 Z2248 48),(R (R Z6917 u11 11) u75 75),Z7403⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z7452,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u83 Z1404 83),Z2327,Z6979⟩,⟨⟨(R u68 Z385 68),Z7658,(R u68 Z385 68),(R u68 Z385 68)⟩,(R u96 Z1645 96),(R u113 Z2557 113),Z7116⟩,⟨⟨Z883,(R (R Z7759 u54 54) u118 118),Z883,Z883⟩,Z1920,Z2991,Z7253⟩,⟨(R u83 Z1185 83),Z2130,(R Z3262 u128 128),(R (R (R (R Z7348 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z7507 u54 54) u118 118),(R u68 Z185 68),(R u68 Z185 68)⟩,Z1486,Z2344,(R (R Z7004 u54 54) u118 118)⟩,⟨⟨Z489,(R (R Z7680 u54 54) u118 118),Z489,Z489⟩,Z1751,(R Z2677 u115 115),Z7167⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R Z7787 u54 54) u118 118),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,Z1977,Z3044,Z7275⟩,⟨(R u96 Z1245 96),Z2171,Z3881,(R (R Z7366 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7536,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1515,(R u48 Z2402 48),(R (R Z7029 u54 54) u118 118)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z7705,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,(R (R Z1814 u67 67) u115 115),Z2823,Z7190⟩,⟨⟨Z1070,Z7817,Z1070,Z1070⟩,Z2020,Z3105,(R (R (R (R Z7302 u11 11) u54 54) u75 75) u118 118)⟩,⟨Z1312,Z2223,Z5865,(R (R (R (R Z7383 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z300,(R (R Z7638 u54 54) u118 118),Z300,Z300⟩,(R u32 Z1578 32),(R u112 Z2474 112),(R (R Z7062 u11 11) u75 75)⟩,⟨⟨Z703,Z7729,Z703,Z703⟩,(R u68 Z1859 68),(R u113 Z2928 113),Z7231⟩,⟨Z1129,(R u112 Z2065 112),Z3158,(R (R Z7332 u11 11) u75 75)⟩,⟨Z1348,(R u112 Z2275 112),(R (R Z6922 u11 11) u75 75),Z7423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7457,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1445 96),Z2331,Z6985⟩,⟨⟨(R u68 Z398 68),Z7663,(R u68 Z398 68),(R u68 Z398 68)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2645,Z7120⟩,⟨⟨Z922,Z7768,Z922,Z922⟩,Z1925,Z2996,Z7258⟩,⟨(R u83 Z1191 83),Z2135,Z3452,(R (R Z7352 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z7521,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,Z1500,(R u48 Z2361 48),Z7009⟩,⟨⟨Z502,Z7686,Z502,Z502⟩,Z1759,(R u113 Z2719 113),(R (R Z7176 u11 11) u75 75)⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),Z7791,(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,Z1996,(R Z3050 u115 115),(R (R Z7284 u54 54) u118 118)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z2179,Z5096,(R (R Z7370 u11 11) u75 75)⟩⟩,⟨⟨⟨Z284,Z7542,Z284,Z284⟩,(R u32 Z1535 32),(R u112 Z2429 112),(R (R Z7037 u11 11) u75 75)⟩,⟨⟨Z657,Z7709,Z657,Z657⟩,Z1821,(R Z2835 u115 115),(R (R Z7197 u54 54) u118 118)⟩,⟨⟨(R Z1089 u81 81),(R (R Z7844 u54 54) u118 118),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2024,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7306 u11 11) u75 75)⟩,⟨Z1321,Z2232,Z6897,(R (R (R (R Z7390 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z329,Z7642,Z329,Z329⟩,(R u96 Z1601 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7066 u11 11) u75 75)⟩,⟨⟨Z714,Z7738,Z714,Z714⟩,Z1865,(R u113 Z2936 113),Z7237⟩,⟨(R Z1144 u118 118),(R u112 Z2073 112),Z3194,(R (R Z7336 u11 11) u75 75)⟩,⟨Z1354,(R u112 Z2285 112),(R (R (R (R Z6927 u11 11) u54 54) u75 75) u118 118),Z7433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R Z7469 u54 54) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1452 96),Z2335,Z6993⟩,⟨⟨(R u65 Z441 65),(R (R Z7668 u54 54) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u113 (R u65 Z1705 65) 113),(R (R (R Z2652 u50 50) u51 51) u180 180),Z7127⟩,⟨⟨(R Z931 u81 81),Z7773,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1955,Z3018,Z7263⟩,⟨(R u96 Z1229 96),Z2146,Z3614,(R (R (R (R Z7357 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7526 u54 54) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1505,(R u112 Z2377 112),Z7015⟩,⟨⟨Z509,(R (R Z7692 u54 54) u118 118),Z509,Z509⟩,Z1763,(R u113 Z2726 113),(R (R Z7180 u11 11) u75 75)⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z7796,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,Z2010,Z3081,(R (R Z7293 u11 11) u75 75)⟩,⟨Z1293,Z2185,Z5375,(R (R Z7375 u11 11) u75 75)⟩⟩,⟨⟨⟨Z291,(R (R Z7547 u54 54) u118 118),Z291,Z291⟩,(R u96 Z1549 96),(R u112 Z2433 112),Z7052⟩,⟨⟨Z667,(R (R Z7713 u54 54) u118 118),Z667,Z667⟩,(R u68 Z1848 68),Z2872,Z7206⟩,⟨Z1095,Z2028,Z3146,(R (R Z7311 u11 11) u75 75)⟩,⟨Z1337,(R Z2240 u75 75),Z6906,(R (R Z7394 u11 11) u75 75)⟩⟩,⟨⟨⟨Z336,(R (R Z7647 u54 54) u118 118),Z336,Z336⟩,(R u96 Z1605 96),(R u113 Z2515 113),Z7084⟩,⟨⟨(R Z720 u80 80),(R (R Z7743 u54 54) u118 118),(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R Z2968 u50 50) u57 57) u186 186),Z7241⟩,⟨Z1148,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z3210 u118 118) u128 128),(R (R Z7340 u11 11) u75 75)⟩,⟨Z1358,Z2301,(R (R Z6931 u11 11) u75 75),Z7437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z7446,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u83 Z1395 83),Z2314,Z6951⟩,⟨⟨(R Z351 u67 67),(R (R Z7655 u54 54) u118 118),(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u113 Z2551 113),Z7094⟩,⟨⟨Z765,Z7750,Z765,Z765⟩,Z1911,Z2988,Z7248⟩,⟨(R u83 Z1180 83),Z2112,(R Z3258 u128 128),(R (R Z7345 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z180 68),Z7502,(R u68 Z180 68),(R u68 Z180 68)⟩,Z1483,Z2341,Z7000⟩,⟨⟨Z459,(R (R Z7673 u54 54) u118 118),Z459,Z459⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z2674,Z7142⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z7780,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,(R Z1971 u118 118),Z3031,Z7271⟩,⟨(R u96 Z1241 96),Z2168,Z3874,(R (R Z7362 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7531,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1511,(R u112 Z2388 112),(R (R Z7022 u54 54) u118 118)⟩,⟨⟨Z618,Z7701,Z618,Z618⟩,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7185 u11 11) u75 75)⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z7810 u54 54) u118 118),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,Z2017,(R Z3101 u128 128),(R (R Z7299 u11 11) u75 75)⟩,⟨(R Z1305 u81 81),Z2203,Z5770,(R (R Z7380 u11 11) u75 75)⟩⟩,⟨⟨⟨Z297,Z7634,Z297,Z297⟩,(R u96 Z1561 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7058 u11 11) u75 75)⟩,⟨⟨Z676,(R (R Z7724 u54 54) u118 118),Z676,Z676⟩,(R u68 Z1854 68),(R u113 Z2921 113),Z7228⟩,⟨Z1122,(R u112 Z2058 112),Z3155,(R (R Z7317 u11 11) u75 75)⟩,⟨Z1342,(R u112 Z2269 112),(R (R Z6918 u11 11) u75 75),Z7404⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z7453,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1409 u75 75),Z2328,Z6981⟩,⟨⟨(R u68 Z386 68),Z7659,(R u68 Z386 68),(R u68 Z386 68)⟩,(R u96 Z1648 96),(R u113 Z2558 113),Z7117⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z7761 u54 54) u118 118),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,Z1922,Z2993,Z7254⟩,⟨(R u83 Z1186 83),Z2131,Z3337,(R (R Z7349 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z186 68),Z7513,(R u68 Z186 68),(R u68 Z186 68)⟩,Z1497,Z2345,Z7005⟩,⟨⟨Z491,(R (R Z7681 u54 54) u118 118),Z491,Z491⟩,Z1752,(R Z2678 u115 115),Z7171⟩,⟨⟨Z989,(R (R Z7788 u54 54) u118 118),Z989,Z989⟩,Z1989,(R Z3046 u115 115),Z7277⟩,⟨Z1254,Z2172,Z4536,(R (R Z7367 u11 11) u75 75)⟩⟩,⟨⟨⟨Z247,Z7537,Z247,Z247⟩,Z1516,(R u48 Z2408 48),(R (R Z7030 u54 54) u118 118)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7706,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,(R (R Z1815 u67 67) u115 115),Z2827,Z7191⟩,⟨⟨Z1071,(R (R Z7826 u54 54) u118 118),Z1071,Z1071⟩,Z2021,Z3109,(R (R Z7303 u11 11) u75 75)⟩,⟨Z1315,Z2226,(R (R Z6885 u11 11) u75 75),(R (R Z7387 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u3 Z305 3),Z7639,(R u3 Z305 3),(R u3 Z305 3)⟩,(R u32 Z1582 32),(R u112 Z2477 112),(R (R (R (R Z7063 u11 11) u54 54) u75 75) u118 118)⟩,⟨⟨Z704,Z7733,Z704,Z704⟩,(R u68 Z1860 68),(R u113 Z2930 113),(R (R Z7233 u54 54) u118 118)⟩,⟨Z1133,(R u112 Z2067 112),(R (R Z3184 u54 54) u64 64),(R (R Z7333 u11 11) u75 75)⟩,⟨Z1350,(R u112 Z2279 112),(R (R Z6923 u11 11) u75 75),Z7424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7459,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1446 96),Z2332,(R (R Z6987 u54 54) u118 118)⟩,⟨⟨(R Z403 u80 80),Z7665,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),Z2646,(R (R Z7123 u54 54) u118 118)⟩,⟨⟨Z924,Z7769,Z924,Z924⟩,Z1931,Z2997,(R (R Z7260 u54 54) u118 118)⟩,⟨(R u83 Z1192 83),Z2136,Z3456,(R (R Z7353 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z7522,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,Z1501,(R u48 Z2364 48),(R (R Z7011 u54 54) u118 118)⟩,⟨⟨Z503,Z7688,Z503,Z503⟩,Z1760,(R u113 Z2720 113),(R (R Z7177 u11 11) u75 75)⟩,⟨⟨(R u83 Z1019 83),Z7793,(R u83 Z1019 83),(R u83 Z1019 83)⟩,Z2004,(R Z3051 u115 115),(R (R Z7286 u54 54) u118 118)⟩,⟨Z1281,Z2180,Z5119,(R (R (R (R Z7372 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z288,Z7543,Z288,Z288⟩,(R u96 Z1546 96),(R u112 Z2430 112),Z7043⟩,⟨⟨Z660,Z7710,Z660,Z660⟩,Z1845,(R Z2836 u115 115),Z7198⟩,⟨⟨(R Z1091 u81 81),(R (R Z7845 u54 54) u118 118),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2025,Z3134,(R (R Z7308 u11 11) u75 75)⟩,⟨Z1324,(R Z2237 u75 75),Z6899,(R (R (R (R Z7391 u11 11) u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z330,Z7643,Z330,Z330⟩,(R u96 Z1602 96),(R u113 Z2507 113),(R (R Z7067 u11 11) u75 75)⟩,⟨⟨Z715,Z7739,Z715,Z715⟩,Z1871,(R u113 Z2937 113),Z7238⟩,⟨(R Z1145 u118 118),(R u112 Z2074 112),(R (R Z3205 u118 118) u128 128),(R (R Z7337 u11 11) u75 75)⟩,⟨Z1355,(R u112 Z2286 112),(R (R Z6928 u11 11) u75 75),Z7434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z7479 u54 54) u118 118),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1456 96),Z2336,Z6994⟩,⟨⟨(R u65 Z449 65),Z7669,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1712,Z2667,(R (R Z7132 u54 54) u118 118)⟩,⟨⟨(R Z932 u81 81),Z7774,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1957,(R (R (R Z3020 u51 51) u57 57) u187 187),Z7265⟩,⟨(R u96 Z1232 96),Z2156,Z3619,(R (R Z7358 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7527,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1507,(R u112 Z2378 112),(R (R Z7017 u54 54) u118 118)⟩,⟨⟨Z510,Z7694,Z510,Z510⟩,Z1765,(R Z2731 u118 118),(R (R Z7181 u11 11) u75 75)⟩,⟨⟨(R u83 Z1024 83),(R (R Z7798 u54 54) u118 118),(R u83 Z1024 83),(R u83 Z1024 83)⟩,Z2013,Z3082,(R (R Z7295 u11 11) u75 75)⟩,⟨Z1296,Z2186,Z5399,(R (R Z7376 u11 11) u75 75)⟩⟩,⟨⟨⟨Z293,Z7548,Z293,Z293⟩,(R u96 Z1556 96),(R u112 Z2434 112),(R (R Z7053 u11 11) u75 75)⟩,⟨⟨Z668,Z7715,Z668,Z668⟩,Z1850,Z2885,Z7208⟩,⟨Z1096,Z2029,Z3151,(R (R Z7312 u11 11) u75 75)⟩,⟨Z1338,(R Z2241 u75 75),Z6910,(R (R Z7395 u11 11) u75 75)⟩⟩,⟨⟨⟨Z346,Z7649,Z346,Z346⟩,(R u96 Z1606 96),(R u113 Z2516 113),Z7085⟩,⟨⟨(R Z723 u80 80),Z7744,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1899,(R (R (R Z2970 u50 50) u57 57) u186 186),Z7242⟩,⟨Z1152,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3211,(R (R Z7341 u11 11) u75 75)⟩,⟨Z1359,Z2303,(R (R Z6941 u54 54) u118 118),Z7438⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20208 ok20208)

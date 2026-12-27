import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s41357 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 8781397866791225835556) (lf 1204357)) (node (lf 12819226767) (lf 9150666024534118629430) (lf 12819226767) (lf 12819226767)) (node (lf 49483258363979) (lf 1157533967831318578) (lf 49483258363979) (lf 49483258363979)) (node (lf 1810593) (lf 97866064740366) (lf 1810593) (lf 1810593))) (node (node (lf 927837191354318991) (lf 9371909843336049639448) (lf 7748524321546269409330) (lf 927837191354318991)) (node (lf 99517816152213) (lf 9298276018015710412876) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465169) (lf 666610811518697480) (lf 5436465169) (lf 5436465169)) (node (lf 7584211049) (lf 8781695092272004923406) (lf 7584211049) (lf 7584211049))) (node (node (lf 87421711769747) (lf 9150422822457658785832) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001394393267) (lf 111061479538696) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510330671253) (lf 945847186716147720) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050661371822262) (lf 8781541973183208931348) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125906229502117) (lf 9298086850338686091310) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 1157562553120800788) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 84671790792716) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099734106334) (lf 130855172161606) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 581671) (lf 3383707) (lf 8781541981979301953572) (lf 581671)) (node (lf 11879702697) (lf 8043744288718243676218) (lf 11879702697) (lf 11879702697)) (node (lf 6241755205) (lf 1157562556342026308) (lf 6241755205) (lf 6241755205)) (node (lf 15369543845) (lf 9002704740385986658318) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 7748524331441874059332) (lf 12013756563)) (node (lf 31339772796967) (lf 9372062995410194464846) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 747678904554258440) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 111060607123476) (lf 16443662515) (lf 16443662515))) (node (node (lf 85835946946058649289785356) (lf 8855419032465845207080) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 1157532865769537548) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 909834881834975240) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 111061009776666) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384489) (lf 7822257255745224917044) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 13557309514) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241869909) (lf 7453232280287582666764) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 134155988795496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 41784394776589) (lf 1144052856904466556) (lf 7453367402570055188518) (lf 41784394776589)) (node (lf 102816619602099) (lf 9298077857433082495048) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028331806795) (lf 1157562556744679498) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789159081) (lf 9002758783581515202574) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516339626131) (lf 7527028273677414498334) (lf 9224480030123436720196) (lf 99516339626131)) (node (lf 855785096552530086) (lf 9298276023513268551766) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8929206034056162730178) (lf 13288128520) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68177573347380) (lf 7231862348601457147924) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 8117414157133615890572) (lf 9371765739143089799212) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 1157522970298957838) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 1071967769371164680) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140467) (lf 135250937036836) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1044931881915957412) (lf 9150539922645040398388) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5839118407) (lf 1157522971104264218) (lf 5839118407) (lf 5839118407)) (node (lf 14832738461) (lf 9002893890470824935436) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 7453232287984164061210) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7527046286980976582788) (lf 9298275985030361579536) (lf 8560235097389424853030) (lf 7527046286980976582788)) (node (lf 33538661834789) (lf 9150512914241415659596) (lf 33538661834789) (lf 33538661834789)) (node (lf 131406606491851) (lf 639588113840177160) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574799) (lf 7748524301755060109326) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 7379472340983537303592) (lf 9224317903835385970762) (lf 1253401)) (node (lf 16711622839) (lf 141301337702433) (lf 16711622839) (lf 16711622839)) (node (lf 51132995510293) (lf 1098962979258581000) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827109511255) (lf 7231925398996240449556) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319069) (lf 9150666019036560490540) (lf 1319069) (lf 1319069)) (node (lf 12819226783) (lf 17248190484) (lf 12819226783) (lf 12819226783)) (node (lf 51133398278219) (lf 78074720927756) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 127555295051826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684992677) (lf 8855337975369133785142) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485861384) (lf 1157552658589745188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967070879) (lf 5682263785514463297550) (lf 14967070879) (lf 14967070879)) (node (lf 3457353) (lf 7453376403172240179226) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 10000375941) (lf 3375481) (lf 7305712384087305895972) (lf 10000375941)) (node (lf 131404458746023) (lf 9372080996614564446262) (lf 131404458746023) (lf 131404458746023)) (node (lf 120410416455883) (lf 1157540564901183538) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105553) (lf 115458251046926) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072140) (lf 9372026936926361485336) (lf 9224263847445717893170) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 8043744299713359953998) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 747675606019325960) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 9003083042754686468110) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073885339) (lf 8855337967672552390696) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 141302814277640) (lf 105015911276699) (lf 105015911276699)) (node (lf 8117540287063797563540) (lf 1107976775717404680) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2039929) (lf 8781559987581718446100) (lf 2039929) (lf 2039929))) (node (node (lf 1026915284316102788) (lf 8855401021365870575662) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1614019) (lf 11140382753) (lf 1614019) (lf 1614019)) (node (lf 138003676356763) (lf 107761535320076) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881518900173848766) (lf 115462277578826) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4899282953) (lf 963877534721294388) (lf 8560199067492894195748) (lf 4899282953)) (node (lf 11879686289) (lf 9371909862027747311674) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 1157540566243360838) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 6567779558648170446862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 9371846795140289593372) (lf 9076689904751377694788) (lf 1220629)) (node (lf 65425170161715) (lf 9150666041026793046100) (lf 65425170161715) (lf 65425170161715)) (node (lf 49483795300435) (lf 909808493555515400) (lf 49483795300435) (lf 49483795300435)) (node (lf 16846315731) (lf 134150351650836) (lf 16846315731) (lf 16846315731))) (node (node (lf 86322065875085) (lf 9150666016837537234984) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 1157552656979132428) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 1098986069003108360) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812229816) (lf 134150754304026) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727649128485) (lf 7600977391653600460852) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 17248878696) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820749) (lf 9002758782482003574796) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 135255903092846) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293082253) (lf 7527082309176361648144) (lf 9076680881059448520742) (lf 95118293082253)) (node (lf 102816619585683) (lf 9298113886230101524552) (lf 102816619585683) (lf 102816619585683)) (node (lf 61029271330891) (lf 1157560358258262098) (lf 61029271330891) (lf 61029271330891)) (node (lf 1080992018976014504) (lf 7748434229762512535566) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117108257235077) (lf 9150404802561591132190) (lf 9002956972751445442630) (lf 117108257235077)) (node (lf 1107989974287311014) (lf 9298239996915272777818) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8929206034056095482002) (lf 15972810760) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 8560027921910960783380) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613844549646) (lf 8043699245025388494892) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341883) (lf 909815644944941070) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1071972167417741320) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 108862791794726) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12550791341) (lf 9150566944242804670516) (lf 12550791341) (lf 12550791341)) (node (lf 113263121064130) (lf 1157540563290570778) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087631) (lf 9002902897670079692812) (lf 6376087631) (lf 6376087631)) (node (lf 3522847) (lf 7305712378589747757082) (lf 3522847) (lf 3522847)))) (node (node (node (lf 25840603766799) (lf 6641602569237720039448) (lf 8781695105466144456742) (lf 25840603766799)) (node (lf 64324987412501) (lf 9150539935839179931724) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609439662223) (lf 738667307118723080) (lf 122609439662223) (lf 122609439662223)) (node (lf 69276749652046) (lf 9224263827654508593166) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 119309428007061) (lf 7527082322370501181480) (lf 9003083080138081812562) (lf 119309428007061)) (node (lf 12416524441) (lf 78067540279304) (lf 12416524441) (lf 12416524441)) (node (lf 102762974726248130400518164) (lf 882795691481792520) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69277286588502) (lf 8560090972305744085012) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 29140078370853) (lf 9372062976718496792620) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 1157516373631746068) (lf 1564861) (lf 1564861)) (node (lf 67626072694859) (lf 8559928838321111941132) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606779068) (lf 137450899849266) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103915460010125) (lf 9150503894947532996662) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1157562554194542628) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587343) (lf 7231790287708884205582) (lf 17114587343) (lf 17114587343)) (node (lf 3457357) (lf 9002902905366661087258) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221666949) (lf 3473785) (lf 7748515306650433257508) (lf 13221666949)) (node (lf 3288719377) (lf 9371864826031473524794) (lf 3288719377) (lf 3288719377)) (node (lf 119860593516738) (lf 1157560356110778418) (lf 119860593516738) (lf 119860593516738)) (node (lf 1876163) (lf 135249460641806) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 9371657643955939688476) (lf 9224281861844227407922) (lf 114908697059469)) (node (lf 134702322458773) (lf 9371909873022863589454) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448525) (lf 909805195020582920) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804368) (lf 9224470993237368012814) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 120409073868947) (lf 9150503887250951602216) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824091) (lf 1157506477490077708) (lf 12550824091) (lf 12550824091)) (node (lf 9003002018649834291348) (lf 909824986230177800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445950943288) (lf 9003083046053221351444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 30239724216359) (lf 9372026949020989390894) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 11946696754) (lf 1613893) (lf 1613893)) (node (lf 138003407790235) (lf 127552744914956) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056889) (lf 135253487173706) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926082057) (lf 1144026468625399884) (lf 8560235096289913225252) (lf 40134926082057)) (node (lf 16174686353) (lf 9371927876426256826426) (lf 16174686353) (lf 16174686353)) (node (lf 121509793800333) (lf 1157559257941311558) (lf 121509793800333) (lf 121509793800333)) (node (lf 65978214719528) (lf 7748371179367729233934) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 46732801187861) (lf 8855419025868775440412) (lf 8560235113882099269700) (lf 46732801187861)) (node (lf 11437512781245968695334) (lf 9372081013107238862932) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 120410953392339) (lf 1098959680723648520) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 6567734525950431543316) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730843) (lf 9372062974519473537064) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107357) (lf 1157562552583929868) (lf 12685107357) (lf 12685107357)) (node (lf 1108004270019068102) (lf 945864778902454280) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827377979483) (lf 97867541135396) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101716168335525) (lf 9150503893848021368884) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 16375619700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853205) (lf 7305712370893166362636) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 137455463252086) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112710479093893) (lf 7600977371862391160848) (lf 9002902911963730853926) (lf 112710479093893)) (node (lf 837769598330101906) (lf 9150566955237920948296) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912858300615) (lf 1157560359734657128) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533741) (lf 7453367389375915655182) (lf 8389533741) (lf 8389533741))) (node (node (lf 117110136348821) (lf 9371864810638310735902) (lf 9224416980828165046342) (lf 117110136348821)) (node (lf 8120639543) (lf 9372081016405773746266) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369429) (lf 738675003700232200) (lf 48933972369429) (lf 48933972369429)) (node (lf 134705544077493) (lf 7231871355800711905300) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 999903581619609754) (lf 8855392013067104190508) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341855) (lf 1157552657113350158) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 1071984262045827080) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 130853024677926) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1523884) (lf 9372026952319524274228) (lf 1523884) (lf 1523884)) (node (lf 44535120453701) (lf 1157560354500165658) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523604055) (lf 8560235083095773691916) (lf 8523604055) (lf 8523604055)) (node (lf 3359031) (lf 8781451904489196240922) (lf 3359031) (lf 3359031)))) (node (node (node (lf 351306061715734543) (lf 8855247886883911794712) (lf 9076897053841562697766) (lf 351306061715734543)) (node (lf 93091568025198314593337364) (lf 9298122895628379537484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191291231262545068174) (lf 891789696731021320) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 9002920913168100835342) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118759605141657) (lf 8043600163634562908200) (lf 118759605141657) (lf 118759605141657)) (node (lf 1531963) (lf 2105352) (lf 1531963) (lf 1531963)) (node (lf 134705007206611) (lf 1044925280483049480) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672243) (lf 7305793440084505690132) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3490021413) (lf 9371765740242601426990) (lf 3490021413) (lf 3490021413)) (node (lf 2105535) (lf 1157533965818052628) (lf 2105535) (lf 2105535)) (node (lf 104576584825608357357895706) (lf 9224011624975863758860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243728991) (lf 127556503011396) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 11879702695) (lf 9371873831031705026614) (lf 11879702695) (lf 11879702695)) (node (lf 8560262142083443769540) (lf 1157536166049300518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827037) (lf 8559955861018387841038) (lf 1827037) (lf 1827037)) (node (lf 3359063) (lf 9002920919765170602010) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 319497) (lf 3391869) (lf 9224254832549881741348) (lf 319497)) (node (lf 3288670225) (lf 9150512904345811009594) (lf 3288670225) (lf 3288670225)) (node (lf 42336231399437) (lf 1157552660737228868) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241477) (lf 7231817309306648477710) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845490254913676) (lf 9371720694350722990108) (lf 9224317890641246437426) (lf 936845490254913676)) (node (lf 9002839869819446395028) (lf 9150666037728258162766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 1098956382188716040) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 91269397528596) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 981886983818403986) (lf 9298086847040151207976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227824150620029082) (lf 1157515273583230988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 65426781003847) (lf 1098976173398310920) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554793) (lf 91269800181786) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100067236446375) (lf 7822239241346715402292) (lf 100067236446375) (lf 100067236446375)) (node (lf 5637734469) (lf 17248583748) (lf 5637734469) (lf 5637734469)) (node (lf 9224371956933029609626) (lf 6125057699778824273932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 134154512400466) (lf 2105593) (lf 2105593)))) (node (node (node (lf 42333143965709) (lf 1117024662070427760) (lf 9224443983734231646244) (lf 42333143965709)) (node (lf 31889461510195) (lf 9298276008120105762874) (lf 31889461510195) (lf 31889461510195)) (node (lf 990904631520952460) (lf 1157552661139882058) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132506789388457) (lf 6567788565847425204238) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46182978256917) (lf 9372026939125384740892) (lf 9224317900536851087428) (lf 46182978256917)) (node (lf 135802102669479) (lf 9371927891819419615318) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605361377491) (lf 11006148616) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 8781343814799604269076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6936696433977169445004) (lf 8855247897879028072492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091061) (lf 17248141326) (lf 16980091061) (lf 16980091061)) (node (lf 5973401685) (lf 1107994367903711240) (lf 5973401685) (lf 5973401685)) (node (lf 69277555056730) (lf 115459727441956) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 128104984289445) (lf 8855364995867386429492) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 16778535034) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 8781451896792614846476) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 8781388854094412939290) (lf 3424537) (lf 3424537)))) (node (node (node (lf 918820095555379332) (lf 9298113855443775946768) (lf 8781559997477323096102) (lf 918820095555379332)) (node (lf 1089973376620322962) (lf 9372062992111659581512) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 114912858267791) (lf 1157562559160598638) (lf 114912858267791) (lf 114912858267791)) (node (lf 8322416684) (lf 9002893891570336563214) (lf 8322416684) (lf 8322416684))) (node (node (lf 7822230220957885309074) (lf 9298239963929923944478) (lf 9224480031222948347974) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 9372081032898448162936) (lf 8120639513) (lf 8120639513)) (node (lf 64327135158341) (lf 891797393312530440) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150688575524852891828) (lf 8560036929110215540756) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 270365) (lf 8855419034664868462636) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 1157560353694859278) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 1126030756914511880) (lf 16711885001) (lf 16711885001)) (node (lf 8389615733) (lf 107764085456946) (lf 8389615733) (lf 8389615733))) (node (node (lf 4094009381) (lf 7527109351664846848054) (lf 4094009381) (lf 4094009381)) (node (lf 57730333745221) (lf 1157532867380150308) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523603999) (lf 9224416948942327840780) (lf 8523603999) (lf 8523603999)) (node (lf 3440961) (lf 7305793443383040573466) (lf 3440961) (lf 3440961)))) (node (node (node (lf 113811198828687) (lf 9150503878454858579992) (lf 8560172053591711318066) (lf 113811198828687)) (node (lf 134702591025331) (lf 9298140910026889052236) (lf 134702591025331) (lf 134702591025331)) (node (lf 8781650092016033906830) (lf 1071933684510195720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957436039342) (lf 8781596013080202592270) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 50029859676187) (lf 7379535391378320605224) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091610) (lf 141299189956616) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134704470319253) (lf 801731996492808200) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310421687) (lf 9076680871163843870740) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517145063557) (lf 9298077843139431333934) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105533) (lf 1157552657516003348) (lf 2105533) (lf 2105533)) (node (lf 138003542139083) (lf 7231790286609372577804) (lf 138003542139083) (lf 138003542139083)) (node (lf 69826975227967) (lf 137452107808836) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 131403519221927) (lf 8855419040162426601526) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044953874766045382) (lf 1157559255793827878) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1826977) (lf 9224038647673139658766) (lf 1826977) (lf 1826977)) (node (lf 3408225) (lf 7231871364596804927524) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1597573) (lf 3539297) (lf 9002758795676143108132) (lf 1597573)) (node (lf 16040583343) (lf 9372026953419035902006) (lf 16040583343) (lf 16040583343)) (node (lf 5235114059) (lf 909824992068845618) (lf 5235114059) (lf 5235114059)) (node (lf 1777873) (lf 107761669537806) (lf 1777873) (lf 1777873))) (node (node (lf 113261375897743) (lf 8855419023669752184856) (lf 8560181060790966075442) (lf 113261375897743)) (node (lf 134702322573477) (lf 9372062994310682837068) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 9529573384) (lf 5436448841) (lf 5436448841)) (node (lf 7584211025) (lf 9003056021156922195982) (lf 7584211025) (lf 7584211025))) (node (node (lf 102815008792731) (lf 9297996775047603634216) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 141300800765960) (lf 12685107355) (lf 12685107355)) (node (lf 134705007206549) (lf 1044926379994693640) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117028513516011702) (lf 9002902902068126203924) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125905692565637) (lf 8855392014166615818286) (lf 125905692565637) (lf 125905692565637)) (node (lf 2105521) (lf 10805788698) (lf 2105521) (lf 2105521)) (node (lf 122610245066907) (lf 90169349013516) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099734106302) (lf 134153707094086) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1179981587828293640) (lf 3441023) (lf 9002902910864219226148) (lf 1179981587828293640)) (node (lf 11879702673) (lf 8855401027962940342330) (lf 11879702673) (lf 11879702673)) (node (lf 5167947789) (lf 909835981346619425) (lf 5167947789) (lf 5167947789)) (node (lf 1099005867796758692) (lf 9076491716680959082510) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14161240211) (lf 9371765730346996776988) (lf 8560181070686570725444) (lf 14161240211)) (node (lf 65424767508531) (lf 9372081009808703979598) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948497) (lf 801722100888010760) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 115458653700116) (lf 16846348531) (lf 16846348531))) (node (node (lf 85837127663781805736280084) (lf 9150566937645734903848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 1157536164304470028) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 945863679390810120) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238713) (lf 115459056353306) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 22542605918217) (lf 9297996781644673400884) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 17248632906) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241869901) (lf 7748380185467472363532) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 41784394874893) (lf 6641530507245635469328) (lf 7748515307749944885286) (lf 41784394874893)) (node (lf 100617462112403) (lf 9371864833728054919240) (lf 100617462112403) (lf 100617462112403)) (node (lf 52232104534087) (lf 1157552661676752978) (lf 52232104534087) (lf 52232104534087)) (node (lf 136904835670185) (lf 7231925395697705566222) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525670547) (lf 9371720695450234617886) (lf 7748542346939895201862) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 9372062999808240975958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8043744303020015894674) (lf 13556596744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320629) (lf 7305649324896429572116) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 52228882915343) (lf 9371783753541599313964) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 882794047180668942) (lf 4228341815) (lf 4228341815)) (node (lf 8120901717) (lf 1098989367538040840) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 137449960325156) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1044936279962468516) (lf 9298113875234985246772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 47284235075655) (lf 1157532866709061658) (lf 47284235075655) (lf 47284235075655)) (node (lf 16980353181) (lf 7748524300655548481548) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 7748380193164053757978) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171471) (lf 9372062961325334003728) (lf 8781596026274342125606) (lf 1171471)) (node (lf 64325524299827) (lf 9298086866831360507980) (lf 64325524299827) (lf 64325524299827)) (node (lf 122609439694991) (lf 666609712007053320) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574767) (lf 8560181040999756775438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330573028833030774804) (lf 7822194198753371848744) (lf 9076897073632771997770) (lf 10330573028833030774804)) (node (lf 12416622761) (lf 141302814277665) (lf 12416622761) (lf 12416622761)) (node (lf 64327135043605) (lf 1125984577425457160) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511223) (lf 7305712375291212873748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319065) (lf 9298239971626505338924) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 725164212334313492) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978123) (lf 7231763265011608305676) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067049149) (lf 130853829984306) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11611185293) (lf 9150485880549023481910) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 1157555957124677668) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038159) (lf 6051198666989325418510) (lf 14967038159) (lf 14967038159)) (node (lf 3490121) (lf 7748524308352129875994) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 11074117765) (lf 3408249) (lf 7748434241857140441124) (lf 11074117765)) (node (lf 131403384938639) (lf 8855337977568157040698) (lf 131403384938639) (lf 131403384938639)) (node (lf 981897982156300482) (lf 1157552659529269298) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1712289) (lf 127552879132686) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849072136) (lf 9372062965723380514840) (lf 7748542335944778924082) (lf 82209907429036952849072136)) (node (lf 134702591025301) (lf 8855401038958056620110) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436416017) (lf 801718802353078280) (lf 5436416017) (lf 5436416017)) (node (lf 7584161873) (lf 9076870019049658892302) (lf 7584161873) (lf 7584161873))) (node (node (lf 102815008776339) (lf 9371846801737359360040) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528610995) (lf 141303619682312) (lf 138001528610995) (lf 138001528610995)) (node (lf 9003002018649834406036) (lf 1125991174495322120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440393833) (lf 9002920916466635718676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1026919682362613892) (lf 9150548926545760272430) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630403) (lf 11141390374) (lf 1630403) (lf 1630403)) (node (lf 138003407855819) (lf 108861046964236) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 127556905664586) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 963877534855512118) (lf 9002920925262728740900) (lf 22541666230281)) (node (lf 16174686381) (lf 8855419042361449857082) (lf 16174686381) (lf 16174686381)) (node (lf 121509793849541) (lf 1157552660871446598) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129453998121) (lf 7231862345302922264590) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004497941) (lf 7822338307344378200092) (lf 9224263857341322543172) (lf 29139004497941)) (node (lf 65424633258023) (lf 9298239993616737894484) (lf 65424633258023) (lf 65424633258023)) (node (lf 5772050515) (lf 945837291111350280) (lf 5772050515) (lf 5772050515)) (node (lf 16846315699) (lf 135249863294996) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506572230805) (lf 9298239969427482083368) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107741) (lf 1157555955514064908) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 1107993268392067080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 135250265948186) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112224777) (lf 7822338320538517733428) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 17248927854) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369941) (lf 9076545758776975998988) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 137454926381166) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112710479126669) (lf 7822230214356251344912) (lf 9224254833649393369126) (lf 112710479126669)) (node (lf 133603213631667) (lf 8855401035659521736776) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028197556239) (lf 1157562557281550418) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117020815994978472) (lf 8781451897892126474254) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117110136316053) (lf 9371765731446508404766) (lf 9076743949046417866822) (lf 117110136316053)) (node (lf 1107989974220161190) (lf 9372026973210245202010) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 16375513096) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 9002749779680795328532) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 105014032031887) (lf 9150503889449974857772) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 1157536164438687758) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 1098993765584617480) (lf 14564384981) (lf 14564384981)) (node (lf 138005018534075) (lf 111061815083046) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12483674284) (lf 9298140896832749518900) (lf 12483674284) (lf 12483674284)) (node (lf 117661167575234) (lf 1157552657918656538) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604059) (lf 9076689873965052117004) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 7453286331179692605466) (lf 3522857) (lf 3522857)))) (node (node (node (lf 43432789811215) (lf 7822194189957278826520) (lf 9003056034351061729318) (lf 43432789811215)) (node (lf 64325524299813) (lf 9298113888429124780108) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405532684431) (lf 747674506507681800) (lf 131405532684431) (lf 131405532684431)) (node (lf 69276749652014) (lf 7748542316153569624078) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 101165808427156) (lf 8855247895680004816936) (lf 101165808427156) (lf 101165808427156)) (node (lf 16711622825) (lf 141296773742600) (lf 16711622825) (lf 16711622825)) (node (lf 119311307530437) (lf 891802890870751240) (lf 119311307530437) (lf 119311307530437)) (node (lf 69277286588470) (lf 8781451901190661357588) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 28590255439909) (lf 9372080991117006307372) (lf 28590255439909) (lf 28590255439909)) (node (lf 1564857) (lf 801729254290505748) (lf 1564857) (lf 1564857)) (node (lf 50033349713947) (lf 8781289767206029213708) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609204125884) (lf 108864805060676) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 846773498580074636) (lf 9371864823832450269238) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107668906183) (lf 1157522971909570598) (lf 128107668906183) (lf 128107668906183)) (node (lf 14966972575) (lf 7305577264003856629774) (lf 14966972575) (lf 14966972575)) (node (lf 3359055) (lf 9076689881661633511450) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13221798021) (lf 3506553) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 7583703087) (lf 7896134307331279798330) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 1157533969039278148) (lf 1679437) (lf 1679437)) (node (lf 1990851) (lf 137448483930126) (lf 1990851) (lf 1990851))) (node (node (lf 792721505079378060) (lf 7527028272577902870556) (lf 8560235103986494619698) (lf 792721505079378060)) (node (lf 6936804533563976614036) (lf 8855419053356566134862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027448521) (lf 945833992576417800) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731804336) (lf 9224480000436622770190) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 837756402579759250) (lf 9298077839840896450600) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856947) (lf 17248124940) (lf 16845856947) (lf 16845856947)) (node (lf 1761367) (lf 945853783786012680) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 9224470996535902896148) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691323431) (lf 9298276001523035996206) (lf 3691323431) (lf 3691323431)) (node (lf 46734412161093) (lf 17248436274) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675210) (lf 134149814779916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 137452510462026) (lf 1056881) (lf 1056881)))) (node (node (node (lf 324281165013975049) (lf 963883583041880142) (lf 8781596025174830497828) (lf 324281165013975049)) (node (lf 8855234388183685070992) (lf 9150666026733141884986) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 990906280989769924) (lf 1157560357452955718) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 61579698176040) (lf 8560027918612425900046) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 28589181566997) (lf 9298140883638609985564) (lf 8781596042767016542276) (lf 28589181566997)) (node (lf 11437512784544570728486) (lf 8855419057754612645974) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 118211795902611) (lf 1107966880112607240) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 7305604288900155785236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914386137229) (lf 9372080988917983051816) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091067) (lf 725160913396727822) (lf 16980091067) (lf 16980091067)) (node (lf 1108007568621101254) (lf 1044943972181000200) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979451) (lf 107763145932836) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 128104447402149) (lf 9298077846437966217268) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 17248977012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832853197) (lf 7453286323483111211020) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 7305649328194964455450) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112711552835717) (lf 7822338300747308433424) (lf 9224263840848648126502) (lf 112711552835717)) (node (lf 1089973376620331187) (lf 9298239987019668127816) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131405666967755) (lf 1157562558757945448) (lf 131405666967755) (lf 131405666967755)) (node (lf 7583932461) (lf 7748515294555805351950) (lf 7583932461) (lf 7583932461))) (node (node (lf 117110136283269) (lf 8855392005370522796062) (lf 9003083073541012045894) (lf 117110136283269)) (node (lf 3825639449) (lf 9298276037806919712880) (lf 3825639449) (lf 3825639449)) (node (lf 51132995625029) (lf 747682203089190920) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 7305658332095684329492) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140627843104910) (lf 9150539918246993887276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 1157555955648282638) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 1099005860212703240) (lf 14564368585) (lf 14564368585)) (node (lf 1135045111048782010) (lf 134151559610406) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1523886) (lf 9372062981116543303732) (lf 1523886) (lf 1523886)) (node (lf 57729259987013) (lf 1157562553523453978) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 9002956940865608237068) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 9002812833374113513498) (lf 3359035) (lf 3359035)))) (node (node (node (lf 96217938927759) (lf 9297969744653746339864) (lf 7305793456577180106802) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 9371909871923351961676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781587041621250719886) (lf 909804095508938760) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773255855) (lf 9076707889463073259534) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878685320454292) (lf 8855256902879259574312) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 67624059232307) (lf 91262015512584) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510330785941) (lf 1098968476816801800) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775538391) (lf 7453367392674450538516) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517413531813) (lf 7600977388355065577518) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 1157536164841340948) (lf 1548473) (lf 1548473)) (node (lf 121510733439179) (lf 81373255860236) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243663455) (lf 130855037943876) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11879702671) (lf 9371900852629469298742) (lf 11879702671) (lf 11879702671)) (node (lf 972891882211819716) (lf 1157540564095877158) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1827033) (lf 8781316789903305113614) (lf 1827033) (lf 1827033)) (node (lf 3490135) (lf 9003056027753991962650) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 581641) (lf 3416479) (lf 7453376408669798318116) (lf 581641)) (node (lf 7583703081) (lf 9298086856935755857978) (lf 7583703081) (lf 7583703081)) (node (lf 6241755211) (lf 1157555959272161348) (lf 6241755211) (lf 6241755211)) (node (lf 15638241445) (lf 7305604285601620901902) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403094675) (lf 7527082315773431414812) (lf 9003056040948131495986) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 9298239990318203011150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948557) (lf 1125977980355592200) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 97866467393556) (lf 16577896691) (lf 16577896691))) (node (node (lf 981886983952621714) (lf 8855392010868080934952) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124085) (lf 1157516373094875148) (lf 4094124085) (lf 4094124085)) (node (lf 12618104422856315822150) (lf 1107983372787269640) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775554745) (lf 97866870046746) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11678318759) (lf 8855256909476329340980) (lf 11678318759) (lf 11678318759)) (node (lf 5637767237) (lf 13288128545) (lf 5637767237) (lf 5637767237)) (node (lf 9224362949183415074970) (lf 6567788564747913576460) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105585) (lf 135254024044626) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42334217707533) (lf 1135039060579942512) (lf 9224480012531250675748) (lf 42334217707533)) (node (lf 3624304691) (lf 9372062984415078187066) (lf 3624304691) (lf 3624304691)) (node (lf 990906280989720716) (lf 1157555959674814538) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136904835899593) (lf 7453232281387094294542) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 86321931657363) (lf 9298275991627431346204) (lf 9076843027138708570180) (lf 86321931657363)) (node (lf 105015642841255) (lf 9150666042126304673878) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410953375891) (lf 11140382728) (lf 120410953375891) (lf 120410953375891)) (node (lf 68177774944340) (lf 9002704743684521541652) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 8117288054694580748428) (lf 9150395803058917769260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 738678859104550926) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 1126008766681628680) (lf 5973401673) (lf 5973401673)) (node (lf 69277555056698) (lf 127554355527716) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 128105521160357) (lf 9298086853637220974644) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834058006599) (lf 17249026170) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 9002812825677532119052) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 9002749782979330211866) (lf 3473689) (lf 3473689)))) (node (node (node (lf 918828891648401540) (lf 9371909838938003128336) (lf 9002920926362240368678) (lf 918828891648401540)) (node (lf 1482805) (lf 9372081006510169096264) (lf 1482805) (lf 1482805)) (node (lf 122609439695047) (lf 1157560360539963508) (lf 122609439695047) (lf 122609439695047)) (node (lf 7516815404) (lf 9076680867865308987406) (lf 7516815404) (lf 7516815404))) (node (node (lf 7822230218758660702340) (lf 9372026940224896368670) (lf 8781596046065551425610) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 17247248392) (lf 12416639157) (lf 12416639157)) (node (lf 46734814781461) (lf 945840589646282760) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298262528114529304756) (lf 9002758786880050085908) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 270361) (lf 9150566939844758159404) (lf 270361) (lf 270361)) (node (lf 12819292335) (lf 1125977980355747854) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 1126034055449444360) (lf 14564270233) (lf 14564270233)) (node (lf 8389615709) (lf 108863597101106) (lf 8389615709) (lf 8389615709))) (node (node (lf 3020201997) (lf 7822257256844736544822) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 1157533966891794468) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070935) (lf 9076870017950147264524) (lf 14967070935) (lf 14967070935)) (node (lf 3506497) (lf 7453367395972985421850) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95668115996815) (lf 9371864807339775852568) (lf 8781532982476628590642) (lf 95668115996815)) (node (lf 103915996995749) (lf 9150666036628746534988) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465229) (lf 1098955282677071880) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788145326) (lf 9002956941965119864846) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 50031738724379) (lf 7600896320263237877800) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104750433446281242) (lf 141300398063624) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 134704738771141) (lf 882796790993436680) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 9224254823753788719124) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229469349) (lf 9371864819434403758126) (lf 125906229469349) (lf 125906229469349)) (node (lf 1515697) (lf 1157555956050935828) (lf 1515697) (lf 1515697)) (node (lf 121510733373595) (lf 7305577262904345001996) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 111063962566726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819226791) (lf 9150566945342316298294) (lf 12819226791) (lf 12819226791)) (node (lf 1044953874766045380) (lf 1157560355305472038) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810649) (lf 84671925010446) (lf 1810649) (lf 1810649)) (node (lf 3440993) (lf 7305658340891777351716) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1597587) (lf 3482023) (lf 9076545771971115532324) (lf 1597587)) (node (lf 16040452239) (lf 9298276005921082507318) (lf 16040452239) (lf 16040452239)) (node (lf 6040420427) (lf 1157536166854606898) (lf 6040420427) (lf 6040420427)) (node (lf 2105561) (lf 108861181181966) (lf 2105561) (lf 2105561))) (node (node (lf 1187857) (lf 9298140881439586730008) (lf 8781541989675883348018) (lf 1187857)) (node (lf 134702322573461) (lf 9372081008709192351820) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965261) (lf 693632409685573640) (lf 7583965261) (lf 7583965261)) (node (lf 7584210993) (lf 9076842997451894620174) (lf 7584210993) (lf 7584210993))) (node (node (lf 102814874558611) (lf 9371783751342576058408) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845873339) (lf 115459526115336) (lf 16845873339) (lf 16845873339)) (node (lf 134704470204565) (lf 1071947978161569800) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050661371592886) (lf 7748542319452104507412) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 810742502202318980) (lf 9371900848231422787630) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105505) (lf 11007172644) (lf 2105505) (lf 2105505)) (node (lf 138003676356811) (lf 91268860657676) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 135253218738246) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1677860873) (lf 3506559) (lf 9224263839749136498724) (lf 1677860873)) (node (lf 16174686383) (lf 9150548933142830039098) (lf 16174686383) (lf 16174686383)) (node (lf 100344237589254090412032012) (lf 909835985037639750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 9224065669270903930894) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 8043618171436002656284) (lf 8781541999571487998020) (lf 14161436819)) (node (lf 65424767508519) (lf 8855419056655101018196) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 882786895388639240) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 127553281785876) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280076) (lf 9298140890235679752232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 945844441829752844) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 1044942872669356040) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360920) (lf 127553684439066) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727112241189) (lf 7822320306140008218676) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 14094180434) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369947) (lf 8560036924712169029644) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 137454523727976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95117487743109) (lf 7822122127965194256400) (lf 8560172046994641551398) (lf 95117487743109)) (node (lf 102816485367955) (lf 9298086864632337252424) (lf 102816485367955) (lf 102816485367955)) (node (lf 61028197556295) (lf 1157555960211685458) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621449416) (lf 7305712371992677990414) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 117110136283283) (lf 7527082316872943042590) (lf 9224281872839343685702) (lf 117110136283283)) (node (lf 1107989974287311026) (lf 9372081014206750490710) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8929188018558074372242) (lf 14093533192) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 7453223277486374420500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613844549658) (lf 7527172396562072010796) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228341807) (lf 1157532865903755278) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 1126010965704917000) (lf 5973385241) (lf 5973385241)) (node (lf 140204578857179) (lf 97867675353126) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1044936280432255142) (lf 9371900851529957670964) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 118211393167559) (lf 1157533966220705818) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298154428528259072156) (lf 8560181039900245147660) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490077) (lf 8560036932408750424090) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2080514063) (lf 9372080975723843518480) (lf 9002956955159259398182) (lf 2080514063)) (node (lf 29140480991253) (lf 8043735291414593568844) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717199) (lf 9395339272) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 8781541969884674048014) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330573028833030774792) (lf 8855211866882985787432) (lf 9224471026222716846154) (lf 10330573028833030774792)) (node (lf 12416622745) (lf 141303619682337) (lf 12416622745) (lf 12416622745)) (node (lf 102762089264516544363790356) (lf 747687700647411720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440148023) (lf 7453286327881157722132) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319057) (lf 9372026947921477763116) (lf 1319057) (lf 1319057)) (node (lf 17114325151) (lf 738678859507204116) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905995) (lf 7305550241306580729868) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975708) (lf 134152364916786) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12684992653) (lf 9371846809433940754486) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125765) (lf 1157559255659610148) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587351) (lf 6124985643284297842702) (lf 17114587351) (lf 17114587351)) (node (lf 3539273) (lf 8560181047596826542106) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13221601413) (lf 3424633) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 8781505959783715618958) (lf 8043699252721969889338) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113263389532354) (lf 1157555958064201778) (lf 113263389532354) (lf 113263389532354)) (node (lf 9445732885817342951584) (lf 130851414065166) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849055752) (lf 9372080980121890029592) (lf 8560199075189475590194) (lf 82209907429036952849055752)) (node (lf 103915996881045) (lf 9150548944137946316878) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965201) (lf 882783596853706760) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 9224443971639603740686) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407194820755) (lf 7896125290236420390952) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325083) (lf 141303753916424) (lf 12819325083) (lf 12819325083)) (node (lf 9002984002601856041108) (lf 882803388063301640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528440393785) (lf 8781596016378737475604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1026919682631049348) (lf 8855419035764380090414) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663171) (lf 11141128230) (lf 1663171) (lf 1663171)) (node (lf 120410684874907) (lf 111060070252556) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056895) (lf 130855440597066) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852274697) (lf 1144021519950659638) (lf 9076707901557701165092) (lf 40133852274697)) (node (lf 11879653521) (lf 9150566947541339553850) (lf 11879653521) (lf 11879653521)) (node (lf 112713566560397) (lf 1157555959406379078) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 7305649321597894688782) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46731190542357) (lf 9371864809538799108124) (lf 7748542345840383574084) (lf 46731190542357)) (node (lf 65425170161703) (lf 9372026969911710318676) (lf 65425170161703) (lf 65425170161703)) (node (lf 6040485971) (lf 1044916484389896200) (lf 6040485971) (lf 6040485971)) (node (lf 16309182643) (lf 137448886583316) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386186381) (lf 9372026945722454507560) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107381) (lf 1157559254048997388) (lf 12685107381) (lf 12685107381)) (node (lf 999917878962176198) (lf 1126007667169984520) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854496202495295672) (lf 137449289236506) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 89464347826477860678565896) (lf 8043699249423435006004) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125907840311429) (lf 16375513121) (lf 125907840311429) (lf 125907840311429)) (node (lf 8389369933) (lf 9224119711366920847372) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 135256305746036) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552868493) (lf 8855247882485865283600) (lf 7748524314949199642662) (lf 112711552868493)) (node (lf 133602945163411) (lf 9298122893429356281928) (lf 133602945163411) (lf 133602945163411)) (node (lf 61028197523471) (lf 1157555961688080488) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621220008) (lf 9002812826777043746830) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 99516339626117) (lf 9371783745845017919518) (lf 9224317901636362715206) (lf 99516339626117)) (node (lf 3825655861) (lf 9298276025712291807322) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 16509747208) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461525) (lf 9224110708565712601108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 122606218076303) (lf 9371864818334892130348) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 945844441963970574) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 1108000964973576200) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513306) (lf 115459861659686) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12483674284) (lf 9371927873127721943092) (lf 12483674284) (lf 12483674284)) (node (lf 117661570228418) (lf 1157555956453589018) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 9224263826554996965388) (lf 6376087583) (lf 6376087583)) (node (lf 3375413) (lf 7748434236359582302234) (lf 3375413) (lf 3375413)))) (node (node (node (lf 43433863553039) (lf 7527082313574408159256) (lf 9076843010646034153510) (lf 43433863553039)) (node (lf 64325524299797) (lf 9371900864724097204300) (lf 64325524299797) (lf 64325524299797)) (node (lf 131406606491791) (lf 801717702841434120) (lf 131406606491791) (lf 131406606491791)) (node (lf 61580100878382) (lf 8560199055398266290190) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 118757994471572) (lf 7379517376979811090472) (lf 118757994471572) (lf 118757994471572)) (node (lf 16711622809) (lf 141297176444936) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771155) (lf 909817289648668680) (lf 134704738771155) (lf 134704738771155)) (node (lf 65978684325942) (lf 9002812830075578630164) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 2953117733) (lf 7822230230848925761582) (lf 2953117733) (lf 2953117733)) (node (lf 1564849) (lf 1157522970701611028) (lf 1564849) (lf 1564849)) (node (lf 67626072694811) (lf 9002650696090946486284) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 111063828348996) (lf 2089087) (lf 2089087))) (node (node (lf 1433647) (lf 7896134305132256542774) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1157532867514368038) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587295) (lf 7453151216593801478158) (lf 17114587295) (lf 17114587295)) (node (lf 3457359) (lf 9224263834251578359834) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 882795696851353733) (lf 3539321) (lf 8781532974780047196196) (lf 882795696851353733)) (node (lf 3288703017) (lf 8043708259921224646714) (lf 3288703017) (lf 3288703017)) (node (lf 5436448843) (lf 1157536168062566468) (lf 5436448843) (lf 5436448843)) (node (lf 16242213058) (lf 6051225688587089690638) (lf 16242213058) (lf 16242213058))) (node (node (lf 7674638256168252850316) (lf 6641602571436743295004) (lf 8781596032871411892274) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 9298140911126400680014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948559) (lf 1044913185854963720) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 84672327663636) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 981871590655615122) (lf 9371864816135868874792) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001260109979) (lf 1157509776025010188) (lf 138001260109979) (lf 138001260109979)) (node (lf 48934106587207) (lf 1044932977064558600) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 9224480003735157653524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29689901285415) (lf 9372080992216517935150) (lf 29689901285415) (lf 29689901285415)) (node (lf 46184589230149) (lf 13153894433) (lf 46184589230149) (lf 46184589230149)) (node (lf 8191345281055680184474) (lf 137448349712396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105599) (lf 127557442535506) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1155085) (lf 981902379597906006) (lf 9002956954059747770404) (lf 1155085)) (node (lf 1466419) (lf 9298239979323086733370) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 1157562556476244038) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 65977744687144) (lf 9002749776382260445198) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 46181367611413) (lf 9371927859933582409756) (lf 9002956971651933814852) (lf 46181367611413)) (node (lf 101717107957927) (lf 9150566962934502342742) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605361361107) (lf 1125981278890524680) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867061) (lf 7453178241490100633620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121506572181645) (lf 7527082324569524437036) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1157506477624295438) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568553951430) (lf 1071965570347876360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727731871803) (lf 108862657576996) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128104984289447) (lf 9371864822732938641460) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 17248993398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353243) (lf 7748434228663000907788) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 7453223280784909303834) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112711552966797) (lf 9298077826646756917264) (lf 7748542329347709157414) (lf 112711552966797)) (node (lf 1089971177462849682) (lf 9372026963314640552008) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912858300559) (lf 1157559260625666158) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389238829) (lf 8560172033800502018062) (lf 8389238829) (lf 8389238829))) (node (node (lf 6641530511650192507012) (lf 9298140884738121613342) (lf 9076870049835984470086) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 9372063014101892137072) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045651) (lf 801725399422943240) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513076) (lf 7453232284685629177876) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 999903581619609742) (lf 9298113870836938735660) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325103) (lf 1098966829294845966) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 1126027458379579400) (lf 16711885013) (lf 16711885013)) (node (lf 1144052310303523002) (lf 135251071254566) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1417261) (lf 9372080995515052818484) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 1157522971775352868) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604047) (lf 9003056020057410568204) (lf 8523604047) (lf 8523604047)) (node (lf 3375425) (lf 9076599809669085937690) (lf 3375425) (lf 3375425)))) (node (node (node (lf 113810124972175) (lf 7527091320773662916632) (lf 7453367409167124955186) (lf 113810124972175)) (node (lf 101716973740197) (lf 8855419052257054507084) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092566125297806) (lf 945832893064773640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654084813006) (lf 9224281842053018107918) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 1269787) (lf 9150404808059149271080) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 91268122460168) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704470319301) (lf 1107975676205760520) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538359) (lf 7748515297854340235284) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95119098552453) (lf 8043699246124900122670) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548465) (lf 1157540562887917588) (lf 1548465) (lf 1548465)) (node (lf 138003542139091) (lf 6124985642184786214924) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243663423) (lf 134153572876356) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 16040468655) (lf 8855401025763917086774) (lf 16040468655) (lf 16040468655)) (node (lf 1044949476249747652) (lf 1157552658723962918) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1827025) (lf 9002677718788222386190) (lf 1827025) (lf 1827025)) (node (lf 3391835) (lf 9003083049351756234778) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 319503) (lf 3506557) (lf 7748524313849688014884) (lf 319503)) (node (lf 7583703057) (lf 9371873833230728282170) (lf 7583703057) (lf 7583703057)) (node (lf 5167996941) (lf 1157559257807093828) (lf 5167996941) (lf 5167996941)) (node (lf 16443547845) (lf 7748326143371455447054) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013707411) (lf 8855247889082935050268) (lf 9003083062545895768114) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 9372026966613175435342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 9932275720) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 107762072190996) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286173) (lf 8855401018067335692328) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 1157522970164740108) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748167) (lf 1125997771565187080) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 107762474844186) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12215189671) (lf 9297978767246163886132) (lf 12215189671) (lf 12215189671)) (node (lf 117111747322053) (lf 13288611910) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956382669815962) (lf 7231871351402665394188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 137453047332946) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 1144046259834699888) (lf 7305712385186817523750) (lf 42334217805837)) (node (lf 3892740147) (lf 9372080998813587701818) (lf 3892740147) (lf 3892740147)) (node (lf 1695823) (lf 1157559258209747018) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 7748380186566983991310) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516071190675) (lf 9372062967922403770396) (lf 9224416979728653418564) (lf 99516071190675)) (node (lf 135801968418983) (lf 9298239994716249522262) (lf 135801968418983) (lf 135801968418983)) (node (lf 133605092909203) (lf 11945787400) (lf 133605092909203) (lf 133605092909203)) (node (lf 68177774944308) (lf 9224065672569438814228) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 8117414157133615939732) (lf 9297969755648862617644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091053) (lf 1157515273717448718) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 945866977925742600) (lf 8120901719) (lf 8120901719)) (node (lf 68177976049722) (lf 130852890460196) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 828759099802173604) (lf 8043735278220454035508) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5302198343) (lf 1157515274522755098) (lf 5302198343) (lf 5302198343)) (node (lf 14832803997) (lf 7305793435686459179020) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 9224110711864247484442) (lf 3490073) (lf 3490073)))) (node (node (node (lf 918828892453732493) (lf 9298239956233342550032) (lf 9076707902657212792870) (lf 918828892453732493)) (node (lf 31339638579237) (lf 7822347340931912024140) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717255) (lf 1157562559563251828) (lf 131405532717255) (lf 131405532717255)) (node (lf 8322121772) (lf 9224254820455253835790) (lf 8322121772) (lf 8322121772))) (node (node (lf 7822230220957683957892) (lf 9298275992726942973982) (lf 9002956974950468698186) (lf 7822230220957683957892)) (node (lf 12416639145) (lf 141300398063649) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158293) (lf 1044919782924828680) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040562678857908) (lf 9076545763175022510100) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270353) (lf 9298140892434703007788) (lf 270353) (lf 270353)) (node (lf 12819292319) (lf 1157562552718147598) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 1126035154961088520) (lf 16711884953) (lf 16711884953)) (node (lf 8389615677) (lf 111062620389426) (lf 8389615677) (lf 8389615677))) (node (node (lf 11879686309) (lf 8043618185729653817398) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877828) (lf 1157536165915082788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967070927) (lf 9224443970540092112908) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 7748515301152875118618) (lf 3522881) (lf 3522881)))) (node (node (node (lf 113260302041231) (lf 9150539907251877609496) (lf 9002893911361545863218) (lf 113260302041231)) (node (lf 103915996995733) (lf 9298239989218691383372) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465225) (lf 1107962482066030600) (lf 5436465225) (lf 5436465225)) (node (lf 139654017433774) (lf 9076743918260092289038) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 50031738740763) (lf 8043618178033072422952) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107379) (lf 108860308766728) (lf 12685107379) (lf 12685107379)) (node (lf 119311307415701) (lf 891803990382395400) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310192311) (lf 7453376399873705295892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905424130181) (lf 7822347324439237607470) (lf 125905424130181) (lf 125905424130181)) (node (lf 1515681) (lf 1157559254585868308) (lf 1515681) (lf 1515681)) (node (lf 138003542139035) (lf 7453151215494289850380) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711701987074490430) (lf 115462009143366) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11745419407) (lf 9298140897932261146678) (lf 11745419407) (lf 11745419407)) (node (lf 1663051) (lf 1157562554328760358) (lf 1663051) (lf 1663051)) (node (lf 1810641) (lf 90169483231246) (lf 1810641) (lf 1810641)) (node (lf 3473761) (lf 7453232293481722200100) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 13020315780) (lf 3506545) (lf 9224119724561060380708) (lf 13020315780)) (node (lf 105015105872015) (lf 9372062982216054931510) (lf 105015105872015) (lf 105015105872015)) (node (lf 6040436811) (lf 945853789087875122) (lf 6040436811) (lf 6040436811)) (node (lf 1777825) (lf 111060204470286) (lf 1777825) (lf 1777825))) (node (node (lf 9346855575561) (lf 9298239960631389061144) (lf 9002902918560800620594) (lf 9346855575561)) (node (lf 101716973625493) (lf 8855392031758801862734) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448785) (lf 738668406630367240) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913489) (lf 9224416950041839468558) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120407060603027) (lf 8043681228427855724584) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325107) (lf 141301337702408) (lf 12819325107) (lf 12819325107)) (node (lf 9003002018649834406084) (lf 1098969576328445960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280234678) (lf 8560199058696801173524) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1026919682631073957) (lf 8043744282121173909550) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9445588753034933305504) (lf 17248321572) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 122610245001371) (lf 97865930522636) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099197104318) (lf 137452242026566) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4899151881) (lf 918841537642201128) (lf 7748542328248197529636) (lf 4899151881)) (node (lf 11879686313) (lf 9298122885732774887482) (lf 11879686313) (lf 11879686313)) (node (lf 114912724082885) (lf 1157536168196784198) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642313) (lf 6125057700878335901710) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 945853788618653843) (lf 9371783744745506291740) (lf 9002902928456405270596) (lf 945853788618653843)) (node (lf 34638307680295) (lf 9298140914424935563348) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033618231379) (lf 891794094777597960) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 130851816718356) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736230924) (lf 9371927866530652176424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 1157540562351046668) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 1071964470836232200) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 130852219371546) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57727112241161) (lf 9298059832039456702516) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 17248698450) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241869853) (lf 8781397853597086302220) (lf 6241869853) (lf 6241869853)) (node (lf 3358983) (lf 134156391448686) (lf 3358983) (lf 3358983)))) (node (node (node (lf 112709673787525) (lf 6641584550441164013584) (lf 9002893904764476096550) (lf 112709673787525)) (node (lf 133602810945683) (lf 9371873840927309676616) (lf 133602810945683) (lf 133602810945683)) (node (lf 43435743043599) (lf 1157559258746617938) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621449384) (lf 7453286324582622838798) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 99516339658901) (lf 7822230222052832739358) (lf 8560235114981610897478) (lf 99516339658901)) (node (lf 1107986675685277862) (lf 9150666044325327929434) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8929206032956583854226) (lf 15570108424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 134706483601589) (lf 7748371182666264117268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664369572614550798350) (lf 7600977387255553949740) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 1157533965415399438) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 1044950569250865160) (lf 8120901705) (lf 8120901705)) (node (lf 140204578857147) (lf 107763280150566) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1044936280432255140) (lf 8855419039062914973748) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 963883583378350274) (lf 1157536165243994138) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087639) (lf 8781541968785162420236) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 9224119719063502241818) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5301739535) (lf 6346382606463792283672) (lf 9224317884044176670758) (lf 5301739535)) (node (lf 64324987412517) (lf 8855392030659290234956) (lf 64324987412517) (lf 64324987412517)) (node (lf 131406606491847) (lf 693631310173929480) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 9002902898769591320590) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84628054252200188107194376) (lf 7895990182247599030312) (lf 9003056058540317540434) (lf 84628054252200188107194376)) (node (lf 16711622837) (lf 141296639508488) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400632852) (lf 801730896981164040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 7748434233061047418900) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 9298276000423524368428) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 1157515274120101908) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626341195859) (lf 7748272099076415275020) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153060609606975676) (lf 135251876560946) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 97318390243469) (lf 8043699250522946633782) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 1157560355171254308) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967038111) (lf 6567707501054132387854) (lf 14967038111) (lf 14967038111)) (node (lf 3391821) (lf 8781541976481743814682) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11074183301) (lf 3449251) (lf 7453367401470543560740) (lf 11074183301)) (node (lf 3288719405) (lf 9298077849736501100602) (lf 3288719405) (lf 3288719405)) (node (lf 119860459299010) (lf 1157559256599134258) (lf 119860459299010) (lf 119860459299010)) (node (lf 1990885) (lf 134149948997646) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015053) (lf 7822131141761518780444) (lf 8781560004074392862770) (lf 97316511015053)) (node (lf 134702859460773) (lf 9298122896727891165262) (lf 134702859460773) (lf 134702859460773)) (node (lf 4132435506966810918928) (lf 891790796242665480) (lf 4132435506966810918928) (lf 4132435506966810918928)) (node (lf 132507192074417) (lf 9076897040647423164430) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120409073901723) (lf 8855355982071061905448) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 141304022384648) (lf 16845889723) (lf 16845889723)) (node (lf 9003002017000365523092) (lf 891810587452260360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943320) (lf 9003056024455457079316) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1368103) (lf 9298239972726016966702) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 17248337958) (lf 1728707) (lf 1728707)) (node (lf 138003407855771) (lf 115458116829196) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 134153975529546) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926016521) (lf 963877535123947578) (lf 9224281854147646013476) (lf 40134926016521)) (node (lf 16174686377) (lf 9298140900131284402234) (lf 16174686377) (lf 16174686377)) (node (lf 121509793849485) (lf 1098987171535028294) (lf 121509793849485) (lf 121509793849485)) (node (lf 65978214719560) (lf 7453223274187839537166) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 46732801155093) (lf 8855401011470265925660) (lf 9224281871739832057924) (lf 46732801155093)) (node (lf 11437260579666835947558) (lf 9298276022413756923988) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6040502355) (lf 1071938082556772360) (lf 6040502355) (lf 6040502355)) (node (lf 9224480056519836713138) (lf 6051225691885624573972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572230797) (lf 9298275998224501112872) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107373) (lf 1157560353560641548) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568621101266) (lf 909835981346619400) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056315) (lf 91270471270436) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824421) (lf 8855355988668131672116) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 16375881844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369885) (lf 7231925394598193938444) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 137455329034356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 95118293049477) (lf 9371765723749927010320) (lf 8560181054193896308774) (lf 95118293049477)) (node (lf 133603213598867) (lf 8855419050058031251528) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929432590) (lf 1157559260223012968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533773) (lf 7305793436785970806798) (lf 8389533773) (lf 8389533773))) (node (node (lf 117108525670533) (lf 9298077834343338311710) (lf 9003056051943247773766) (lf 117108525670533)) (node (lf 3825655849) (lf 9372063002007264231514) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610195) (lf 16778215432) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461493) (lf 6567788569145960087572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 999887088878043278) (lf 7896134299634698403884) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228243487) (lf 1157540562485264398) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 1126015363751493640) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513274) (lf 127554489745446) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1425580) (lf 9298239976024551850036) (lf 1425580) (lf 1425580)) (node (lf 1646665) (lf 1157559254988521498) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 7748542315054057996300) (lf 6376054863) (lf 6376054863)) (node (lf 3506485) (lf 8560090975604278968346) (lf 3506485) (lf 3506485)))) (node (node (node (lf 3154370575) (lf 7822230218754297856024) (lf 9224416963235979001894) (lf 3154370575)) (node (lf 64324987297813) (lf 8855401037858544992332) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297862) (lf 882782497342062600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69276682272814) (lf 8781559984283183562766) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 972878685320454292) (lf 7527091329569755938856) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9150418326558640242840) (lf 1318920) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510330785989) (lf 945846087204503560) (lf 121510330785989) (lf 121510330785989)) (node (lf 69277219209270) (lf 9224173758960495902740) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 3489988645) (lf 9150404811357684154414) (lf 3489988645) (lf 3489988645)) (node (lf 1564833) (lf 1157532866306408468) (lf 1564833) (lf 1564833)) (node (lf 67626072629275) (lf 9076437672385918910476) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243729007) (lf 115461874925636) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 61026049777679) (lf 9150512902146787754038) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 1157533967026012198) (lf 128107668906181) (lf 128107668906181)) (node (lf 106390194915959185433296928) (lf 7748299121773691174926) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391829) (lf 7748542322750639390746) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 122889) (lf 3375485) (lf 9002893903664964468772) (lf 122889)) (node (lf 3288702993) (lf 8855364999165921312826) (lf 3288702993) (lf 3288702993)) (node (lf 5167996997) (lf 1157540566109143108) (lf 5167996997) (lf 5167996997)) (node (lf 16443580645) (lf 6567734522651896659982) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845490254913678) (lf 7822194192156302082076) (lf 9002956961756329164850) (lf 936845490254913678)) (node (lf 9002857885867424759956) (lf 9371927887421373104206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448465) (lf 1071934784021839880) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 90169885884436) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 981886983952629915) (lf 7896134297435675148328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 738678858970333196) (lf 16845856923) (lf 16845856923)) (node (lf 65427317907539) (lf 1071954575231434760) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955257345633878072) (lf 90170288537626) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100617059377319) (lf 7527091336166825705524) (lf 100617059377319) (lf 100617059377319)) (node (lf 5100863557) (lf 13154394180) (lf 5100863557) (lf 5100863557)) (node (lf 9224371956933029675162) (lf 9002704739286475030540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 130855977467986) (lf 2105597) (lf 2105597)))) (node (node (node (lf 24740957921293) (lf 1080983770423492698) (lf 9224317882944665042980) (lf 24740957921293)) (node (lf 32439284441139) (lf 9372026955618059157562) (lf 32439284441139) (lf 32439284441139)) (node (lf 990906280989769868) (lf 1157540566511796298) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789388489) (lf 9224110705267177717774) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46182978224149) (lf 9298239962830412316700) (lf 9076743947946906239044) (lf 46182978224149)) (node (lf 135802102669491) (lf 9298140915524447191126) (lf 135802102669491) (lf 135802102669491)) (node (lf 133604958691475) (lf 10334978056) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528305913909) (lf 8559982885914686996500) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121508719730837) (lf 7822230229749414133804) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685058205) (lf 10805690382) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 1098987168514752520) (lf 1777753) (lf 1777753)) (node (lf 69827243499579) (lf 111061680865316) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 128105521160359) (lf 7822347327737772490804) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 16778215457) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832853149) (lf 8560090967907697573900) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 7748371185964799000602) (lf 3408153) (lf 3408153)))) (node (node (node (lf 774704907479523460) (lf 9371864802941729341456) (lf 8560199068592405823526) (lf 774704907479523460)) (node (lf 1089973376486105234) (lf 9298276015816687157320) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 131405666967751) (lf 1157560360137310318) (lf 131405666967751) (lf 131405666967751)) (node (lf 8322416716) (lf 8781532962685419290638) (lf 8322416716) (lf 8322416716))) (node (node (lf 7822122132367603810436) (lf 9371927861033094037534) (lf 9224444002425929318470) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 9372081028500401651824) (lf 8120639529) (lf 8120639529)) (node (lf 51132995624981) (lf 882790193923571720) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618382004) (lf 7748380189865518874644) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 270367) (lf 9371909854331165917228) (lf 270367) (lf 270367)) (node (lf 12819325087) (lf 1157559254183215118) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 1099009158747635720) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 137450094542886) (lf 2072701) (lf 2072701))) (node (node (lf 3288702989) (lf 7379535399074901999670) (lf 3288702989) (lf 3288702989)) (node (lf 57729259986953) (lf 882795697723179044) (lf 57729259986953) (lf 57729259986953)) (node (lf 6375989279) (lf 9076842996352382992396) (lf 6375989279) (lf 6375989279)) (node (lf 3408193) (lf 9224173762259030786074) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113811198713999) (lf 9371765728147973521432) (lf 7748515314347014651954) (lf 113811198713999)) (node (lf 101716973740181) (lf 9150566957436944203852) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092566125265038) (lf 1044912086343319560) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654084812974) (lf 8560235084195285319694) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 32437673631771) (lf 9371765736944066543656) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 141298384551944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 117112149942421) (lf 1125990074983677960) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775308983) (lf 8781532965983954173972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125905692598437) (lf 9150503890549486485550) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548449) (lf 1044923634168954900) (lf 1548449) (lf 1548449)) (node (lf 121510733439131) (lf 6567707499954620760076) (lf 121510733439131) (lf 121510733439131)) (node (lf 69826975227999) (lf 135253084520516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97318524477583) (lf 9298122883533751631926) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044953874296258756) (lf 1157555957258895398) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2105567) (lf 9076464695083194810382) (lf 2105567) (lf 2105567)) (node (lf 3375457) (lf 9224470999834437779482) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 581647) (lf 3359103) (lf 8560181053094384680996) (lf 581647)) (node (lf 11879702701) (lf 8855392020763685584954) (lf 11879702701) (lf 11879702701)) (node (lf 5436448837) (lf 1157560357318737988) (lf 5436448837) (lf 5436448837)) (node (lf 16443547813) (lf 8781343811501069385742) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 9297969746852769595420) (lf 7453376426261984362564) (lf 14161191059)) (node (lf 1499191) (lf 9298276019115222040654) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 738671705165299720) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 108861583835156) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944730714125) (lf 9371909852132142661672) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 882794047046451212) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415315) (lf 891820483057057800) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 108861986488346) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12215238823) (lf 9371765743541136310324) (lf 12215238823) (lf 12215238823)) (node (lf 125907840344261) (lf 17248600134) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810525) (lf 7305658327697637818380) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 130857453863016) (lf 3449251) (lf 3449251)))) (node (node (node (lf 41783321034765) (lf 1135043458626453624) (lf 7305793449980110340134) (lf 41783321034765)) (node (lf 3892756531) (lf 8855355999663247949896) (lf 3892756531) (lf 3892756531)) (node (lf 44535523139655) (lf 1157560357721391178) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108474212521) (lf 8560036925811680657422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108257235091) (lf 9372080982320913285148) (lf 9003083072441500418116) (lf 117108257235091)) (node (lf 135802505322663) (lf 9372026971011221946454) (lf 135802505322663) (lf 135802505322663)) (node (lf 133605361344659) (lf 13153894408) (lf 133605361344659) (lf 133605361344659)) (node (lf 65978550091828) (lf 6125057704176870785044) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 8117414157133615939724) (lf 9150404810258172526636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 1157516373229092878) (lf 16980091037) (lf 16980091037)) (node (lf 5973401625) (lf 1044946171204288520) (lf 5973401625) (lf 5973401625)) (node (lf 69277487677498) (lf 134151425392676) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 8560118009301034123428) (lf 8855392017465150701620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839069255) (lf 1157516374034399258) (lf 5839069255) (lf 5839069255)) (node (lf 16980353229) (lf 7748515293456293724172) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 7305658335394219212826) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828892453707908) (lf 9372026932528314974224) (lf 9224281855247157641254) (lf 918828892453707908)) (node (lf 64325255864371) (lf 8855365009061525962828) (lf 64325255864371) (lf 64325255864371)) (node (lf 113813078204559) (lf 1157562559697469558) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 7453376396575170412558) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 9372080983420424912926) (lf 9076743951245441122378) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 141300800765985) (lf 12416639129) (lf 12416639129)) (node (lf 48933972254741) (lf 1071941381091704840) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 9224119715764967358484) (lf 2023543) (lf 2023543))) (node (node (lf 1319071) (lf 9371927868729675431980) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 10805739540) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 5460875833932270125068) (lf 1794139) (lf 1794139)) (node (lf 8389566525) (lf 115460666966066) (lf 8389566525) (lf 8389566525))) (node (node (lf 11879686285) (lf 9297996782744185028662) (lf 11879686285) (lf 11879686285)) (node (lf 99135754527527676485877768) (lf 1157540563961659428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114587355) (lf 81373390077966) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 9224254827052323602458) (lf 3547567) (lf 3547567)))) (node (node (node (lf 113261375783055) (lf 9298113859841822457880) (lf 7453376416366379712562) (lf 113261375783055)) (node (lf 134702859460787) (lf 9372026965513663807564) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965263) (lf 1125976880843948040) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 9224317870850037137422) (lf 1974385) (lf 1974385))) (node (node (lf 49480036745243) (lf 8855274917277769089064) (lf 49480036745243) (lf 49480036745243)) (node (lf 103916399648923) (lf 141300532297736) (lf 103916399648923) (lf 103916399648923)) (node (lf 134705007206597) (lf 909818389160312840) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050661371822294) (lf 8560181044298291658772) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 99517413499013) (lf 7896134300734210031662) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105529) (lf 1157560354097512468) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 8559955859918876213260) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889967) (lf 127556637229126) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 16040452263) (lf 9371927874227233570870) (lf 16040452263) (lf 16040452263)) (node (lf 50033081294923) (lf 1157532868319674418) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 91268994875406) (lf 2105565) (lf 2105565)) (node (lf 3490145) (lf 7748380198661611896868) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p41357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c0268098a3af1e643cd8646a3ab1a7c30a47bf8f4a1efa8e9c055238547462d7832b0249473e5bf870b16f1473639a8bd2a39704f48e4c0a1000d471e8a9880aa38b0e5c60e51c38bfe0e141bc8141013604fa8e0c37906e2228418c51b78d5246da8dfc6ab062a028412c51bd986a111462c51098c3e1a848844a778f361e6453b864f158d46ee20c8404a3731824302800d07f546de3cb87950e9a163c45051b58146001a8d9c26f02e146c63ca85e90c194656113817323290d2e29e879105a20d2c37283670e2a46043ec51af87160f328d1c499234546b61b885f702a546ae0828006a34305842db91a0a35305841988353070d469e30d818aa34b1a7430a51a3873a0fca8d0c5dd0c19467e2a9850aa31b0e2424985dd16ce463430684090aa60eda34cc79b093e1a6258fcb1f16420e1a8cec6a30589466e3cd869896cf16c42d983b696cb2d9c5b28386a333026c06a47d78fae0d9a8cbc6810cd94636249918d0c1946560cf81bca3270e241da519182e6071a8c7c69b0e0146361f28470a3170e2c00351898d4e095a8c3c6a30dfd46163d28802a307065c16051818f3e20322d0c5ef0f86206c3fc44e58b42171c272517f82c2170402a813e89cb14e425385ef09ca1fe481bc81b0fdd1ffe3d187ff0bdd207e410881ea05f40dc2b5902ea2fb15643954bd797b22f5c1c3517b8c320ed28bcc30b05761aac12c51778c861cb28bac227066a05cc58bcb19162e0e1a8b9c16322ba18141c351718d4618528b7c173066a0a528b6c335044e0e1a8b5c621086503ae0b180eaa2d30e741fd51678b7e1daa8b2c2870362062a8a8c38922a1458e2ab915ca2c31aac30a515f82c6156c078515d82c603c28adc38d082145663bf87068fa720843e951578626074a8aac3ff08490f1e1c583c68efb1e343be515390361f0a8a8c4f7098d453e1c483e7078d45360f18056a297187c30a51498d4e18528a3c09d000d451641087f08fd720843f55143852206324bdc79b0f2e1e544ca89910c9e25ea480c5ff0bee0294050859691ff0e0c1bc8013001a07aa04ac609070a0e0c026809491f31e6c3cc890111f2189c47f51218d4a44828a0c43d080d27ee3cd879913f544ee3cb8795227544a600e8b4e914322843cd87950cee081488a5125888e101a891c69d0da52f06007800693ff1e6c3cc862b0c5a28024fdc62b0c5a2aea4f8c6a90c2926763cd87950ce922863cb8795133a1d443a6860f0c261a7435186a90d5622844f88c0f182230245ff84d9095a12ac47885130a32103c6008413072a0f3c1e549f185e24492450c2f1114230248898c48914322844b7d123172522861788bab06e2063c1bf82c31192228425784ab099625bc208843d12e2137411f8b6d00220ed41e7801d07862d0422f8c0092e308fc607496f847e23c6602856b1781232611f8c1091430de4178818f0bfe0e14478840f082210b409f88c9114208fc5e048c98f321e544fd86e113fd22863cd879907060dc44b886e11402228433180f912de232403c820c92e31e542fb838506e2228c07c8151119523c6178879b0f2e1e54478912d0dc2280c4f88a090cca25c40e48b1d8ca22502478c5130c1217dc23783cb07ce23c48898bc091e3063c1bf8383038a2c7461e8c4f161615ac0d388f0963b1e6458e89fb0ad6444c6024b1d8f2a1c2c3708c390ad627fa4cec7970f2a157c58e899d2252450c307874f0626183c60491410c2e187c6058bd5034a1e643cb816f095a096c26586d6a28744a44ce85ff0bee2c742ca838d0abe185434e86ab228330246078bff227f1364256513d88260e6a894c5ff0bee2c742ca913f071a267489e855f031e0e0c1b886150d461aac3a58c1103a6083425785130a3244a4600513f963a267489e855f031e1e6c3cb879507060dfc1bc860f0c42187430c874f037e0c4c6068bd5052a303c6058681034a23ac893892aa27b1e5c3ca8c0922771aac189874ea2730e34006842d076d44de0088006a26b034c899c0c5000d44c628984aea25f1ad411e51278d7212b24cecb1d224e1a74351874b133a2e9a896c79b0f321e545038a010cc227ba895c3e70c8926762ff85f70b2a157c4ce8c5b031e0dc41c6838303a6083425785130a3230c4894c45f07992676891818f046a0dc41bf82c30abe1e643cb823b133a12b2893cb1d0bfe17dc2ca838d0abe1e643cb87950e9e0bc430a823f053e0aac3808c490f321e5c11e84ad04b6132c36b8c5b222213645f38621183d2c760c787970f2a1aa42c5874f05e20c4c8908b1d224b444c5da512385562ed2878c021184d2c76602838f0abe2c7460290f1080e10f41e64b1d871e157c25d8405083a2c742028417220e2ffa890c7990f2a0dfc1b8911f85821c024cec6b70d7228124cdc0af16f9265e3cd8797132e266c327899ca23b1074202511b8c0a17fc00780130a21446608f80b8a22f00740108b46a22b007459c5113855608fa888c2670479443e134823ca21b104c202510b8dca2a82884c7990f2e0a0c36a5107801a001a882c4170809440e3cc87950a4e1bfa880c7990f2a1bfc29390f4a1ff06840ca50fd83b6107487dc11f008543e629686fea1ef194c32a8ac8a1eb00845cf50f38f361e540ff8676a1e330346028c0121df111420350ed87060dfc0cb81bea1d7182430283c507e1) (ReplayFast.packedGroup 6 0xe0c1bc91d911ef07ac47b51d98f2a1e5c542879b14fe18141c2837f001203cc43d802b163b215c02288f695ff00ac5844a078f321e54541879b14fe281c48a8a118c522ea2503c34b13e70e0c1bf81c686971e543cb8a850f3629fc47b81e3069527963cc87970c0a17fc36a81ad0d3e14224bdc0a5000d0d2e3cc879515061e6c53f86050bfe0e141c1837f06f20d2c3128629122a25ec4f2817502e605dc4da89f3028222b40e280f310f643cc0558a038d022dea4f9c7990f2a2a0c3cd8a7f0c5224543138a4310621894304860507060dfc1fd81c5076e141434090f318a927963ca879b14fe1e5c47b8a8492f71e543cc8a830f3629fc1a58629122a1e5c54286b512f626d2427c609070a0e0c04c434b909e186c3cc879b0c8e1e541a589b50f2e2a143cd8a7f12f705cc47bc6511299228e30d879b0f3206cc323434b8f321e543cb825b109e186c3cd8a7f0c120e141c1837f06e223dc88486d50d361a7c32386450366026416188570192057410e83cf04b61e5c3cc81ad09961e543cd8a7f150a19444a68325150618142fb8395114608dc50881c912f60d2c53984ab0a560f9c60b48a3899630444518c08933f0aac06448f78f321e545418797150a1ad4427861b0f36191c0d98877961600645fc484f8f321e545418797150a1e6c53f8651129a213c30f8181189e1ad44da484f8f2a1e5c54287991506213c62786b50eb21acc62988770d521aac3518c431816314411d88a38dca12aa43bc7970f2a1d3c1788313047a302a427c7950f2e2a143cc91091816213c36a86d304b6132c4518c4309ea21da451c7970f2a08f425682f10e6a1d3c629484f8f2a1e5c3cc86050bfe0e141bf8379109e26d40d688a30a0a05045bc88ad015603cc43d48a3899621de1cd8c18909f1a7c621879510620a445bc86c723d629b426d8c18905b028c28547cb8f321e545418797150a0dfc1bc86b10d6a1acc4da8a6d053a02a406880cb115a21ec0ac85af0656049c2a482d901ce1eae3e1881b0f6d1b7657f8afb07a62c2210dc8050fc106b636e860f0dad050e00981c681931e6c3cb87951412280c58e87950f36280c3cb8a0923ce1e543cc8a07019221dc16c815b0f5627942a3879b140620b40a1804d109e08748f187ad0f3e1ee40724143905a1e543cc8a070f2e28240a186b5133e032443b82d90f36280c3d589e50c4e151c24486090bfe0e0c1bc843b03d60e440b3817307c223dc3f2821b035a1e943e541438f2a1e6450380c910ee0b643cd8a030f562794313854709121e5c504878b0c1217fc38b864f102227ac3d087e1105a0f840a18391087520b63ca80c910ee1eac4f2802d23b2213a064c0c91059050e01a87950f36280c3cc8a070f562794313854709121e2c16c8717101a1e7c0a1815b0f5a228c024884f043a02320a1c0350f2a1e6c5018799140e1eac4f286270a8e1e5c50481430c9e213c02689ea919718141c2837f01dd20b63ca879b14061e6450387ab13ca189c3cb8a09105a27cc35988cb128223fc58e4941876a45ec30e8c4e91971e544f985ff0c121e543cb8a090f36280c3d589e50c9e27ac21d80350f32281c313882d0c0a0e141bf8651128201340298055109e228c46582d905aa21dc4cf8007017a03ba8f6c79b0f32185c32247ab8f2a1e6c501879714121eac8f351eb8f321e5c1bf83790c3a1b7436983b70d4200440098292a3d3027c8eec009000d1eae3ca879b1406477447b87ab0f2e2824302837f0ca225048ec884f005647ba8f2c053000d47763ca8799140e1e6c5018797141220b430486050bfe19448f8894123b2213c8ee843b07f600d402980550c4a228c46589f323ca050c35886b50a2244cc4cf51e58f2a1e64503882d0c0a0e141bf854910ee47ac07941438f2e1e54504832b0b5e1e6c501848d043a05743cc8a070f160e140a148cb8f2e1e54504832b0b5e1e6c501848d043a05743cc8a070f160e14359854302871c5c405880d0f3a1e7c3e187ad0ff6049404485ef01ea050c03191ad119547763ca879b14061e5c5048651128247c43cc8a070f1618142ff838506fe0de41c8839d13e61acc2a185ab23ca189438b880b0f3a1fbc27480a901e621dc05691dca3cb1e5c3ca8a09073a27cc3cc8a070d660e7c3cd8a030ca225041c1837f038e07140b9819f0dba313c34081ff18a91eae3ca8799140e1e6c501879714121824302838306fe1eac312862911ee0fec0e386510c9e18844a089eb02e60e744cf86dd0d6a2c2a3d5c7950f32281c3cd8a030f2e282430485ff0ca2193c4a089eb23e247b48f4843b006a013402a884f1146057410e85af0656478c3d5879d0f86049409391e50a92032443b51f18f2a1e64503860506fe0b648f7d15d10ed47b63ca8799140e27cc2a1879714121acc3cd8a030c9e27ac32889410f160e0c1bc8717101a1e7c3d68b0923b22c2c4278617043a1b748f181eb02e6191a8f1c035009a213c0ae91e281931e544168605070a0dfc07980c923d702fc00351e98f2a1e6c501879714120e748f3c64f13d5479607a87950f32281c3cd8a030f2e28243c586090c0a17fc1c283790152144409e86b111461c5c08f880d0ca2193c3cf894113d61eb421d804d109e08748f1c48d0119478634d852ea3bf15bc61b51dd914601540a051db903620628ecc609070a)) (q (ReplayFast.packedGroup 6 0x441c005829313a21ad44cd86a522060fcc52a86dd10f6185c8e3d20d1861266e3cc87970c0a17fc4cd8509035904063ca879b107a0dc42fb838502a248b407a86df0f322b548b9888905b215240ad80350f2e2b5c3c58101014622e44cd85af06561ac409291c70e2548b60049206957f1e543cd9173111220f43cc8abf0e021a6c352899b0012001c04d922e93371e5c3ca879b15ae1e6456a86050bfe0dfc1bc82970a16266a55fc0c9222a1e543cc879b15aa1e5c56b883d06fe0de4918800700160024006922d05261b944e88abf0d6a48ca91bc8b90b5e02ac8f087ab01c548d63ec8366a46718142fb838507060dfc1b881550a6606740cf81c700f20f2431f89e5176548c63ca87990f362b5430285f7070a0dc45da86e5157e14bc0518150a45f17dc1c2837102a104062ff838506f2040409e522d98221e6c3ca837f06f2002c004829317ce2dfc13289d0a4570dfc1bc8295013a0a72913cbf917ca068c58552218a220a744cdcaad1336274288acb8f24424452912c6190c8948869118b8f0f361e5441e87992442002c0f1800703a2489c30d86450c2a06341f38247244a470422f811122b5489e5788b8f0f361e541c1837f1752071491352298f361e5433b5227834e24b2912cba30c1217fc5cc8433082e0ac2911d0f5171d48865788b8f0f361e541c1837f037a2e1c0d1892c8b5b16b42f7521f82b6039c04687b9101e1eb290ec15b0f7b204c3d187bd01c5486e2b78acaa43302a43ca87990f362b548b9888905b215240ad80350f2e2b5c5d980e30d661ad43db8aad13a21e7406887c323c222e290bc61b0c89485641087d0a42718141c2837f001203ca2d0c5a102494846409920f90021ef2906cb0b07aa3072445c62b1115482e3cd8795041619da904cc2b1872111462652078136001a8f0c32b024d464604f84c490630b5438b46dd90621b7460983d718312a0e3cd87951506189c8f04a838f361e545418a5495ff0e0c1bf91908f5f18a457f47a180d617bc04487fd0f421eba902c8210f8d480e30285f7013e14b2900c011076d47fe17a823ea3fb1e643ca869b0dfe47ee28984aa915b18142fb852f115947de30f86d4a3e70dfc1b882c094db0e0c1bc805903d522b65368bb486970d2c4564a6d8f361e643ca8a6ca32b0efc1cc434b87120d2a456c2b1115a47b48f988310c0a18241f9919490631b741ed8830a3e722b48f686050c120fcc1588afb182630641eb9194a3db181430483f323d946563cd87970f2a296c3278a54915b465430b879b0f3219141e7838b23e62e62388c79b0f2e1e5438888ad15ad47ce30b87990f2e47cc36a91350da547ce158869d0d3e47dc148841723e647e61c1837903d61c4446851f78f321e5c0d691f589960e628f9c0090bfe17dc003809b0b2e103c5d151f18f321e5c35082850da947be003809b0b2d45ce1c1837106f20dfc8b9519585620e0c1bf837906e245cc8ca51e18c5a24b28ecc61f03154656304860507f60e2c3cc87970bee0e0c1bf8b1d038e0a4430f81ad0daa0f2c27c91e0963b182430283fb0f321e5c3ca87cb0c9e2b6452d888d006324cc313803092170f6c4854adb983e105c61f4a838c52242a445c02f1611220644586e5110129ce3cb87950f322b643cd8ad70c1218141fd8a5b0c4e00b45844a6d922a193c56a8a078dca2afa48ac7990f2e1e5456c86e5158923de2f7871723021fea468c7970f2a1e6c56b838306f207ac456c65312d51c463cd87950e2120c61ea8c2a8f971e6c3cc864d0f2a2b54444892d14aa18b4018c03116111c46327865512c90ac63ca88310f96001c15880a9122a23dc35891e3006a281c31287990f2a2a0c3cb8a850f1618142fb838506e2026c04f815111a2055c4a688ad0b5e0cac09387c30f3a202c38b87110a7a1b7c2978a72929b1e643cb80c3018206b243dc79b0f32182430283f30c890d2e28291ea8563281c47b86170f361e6432387cb06961e543cd8a7f0f2e2a14328894d1062001c50388f70c2e0de41c191e30f3218242ff838506fe0ac435080a10daa04f41218059012e06f40fe91948563245450388f70c2e1ac41a587950f2e0de41c187cb0c4a20c43cc8a830f1618142fb838506fe0a4c4da86d513ca1a6c34f83b307ce14ac0de80f314e6063c43d853d02b61c5c40488130f521e8c3e887bd1486032437280e317ce09941584a4386fe0dc4162491586961e543e588310f322a0c1bf837905b20b54168887b136a032400380bd04860a4a47bc7950f9620c447b9147122a0d2c3ca8797150a1e6454186050bfe0dfc1bc829d1196142c4da887b14da266e35a899a922b23dc3ca87cb106225ea47bc7990f2a2a0c3cb8a8506960dfc1bc8295136a1ad45d948578c2e191a3e5c34b0f2a1e5c542879b14fe0e0c1bc88f7122a281c312834b0f321e545418797150a1e6c53f878b0c0a0e141bf803500121f2c56d80f30ca221ec4a6854905b2011438b8857102a0874246808d0f4a1eca48ac7950f2e2a143cd8a7f23c62c743cc879515060e141bf860523c60024079887b001a281c8ec89150f2e2a143cd8a7f005a290c31f8651129a013c45691ef136a279435a80ab16f947be1bc834b0f2a20c41bf8293053a479e3508614a3c70e0c1a587950f2e2a143cd8a7f06f223da8ecc34b0f2a1e5c542879b14fe) (q (ReplayFast.packedGroup 6 0x17fc0808379070a1e543cd820f117205048e1883d07060842388cbc7083a2c52212c6050bee0f2429640d38f321e5c30486050bfe0e941fd85090a0e034c30b86d48423001c00781ea841f08443ca879b02020de41c1820f03d625940ed8b86868f18841da43258e220ac2107c20f0f3a1f0c3cb87950f362b5c2d7815902021e6456a8609070a0e0c04c885f064a2ab43e386b10d6a27443d491e1006e25940b9834714aa1f2c0658424868f04043ca879b0c120e0c1c2809910be1e5c56b85af02b2083c3ce87c30f8e1ac43cc8ad50d6a27443d491e10072478c1928aad0c0a0d1c8b447a98f361e541928aad0c120e0c1c281010132217c3e186050bfe0dfc05487a901e614443f788888f8f1e6c3ca820f0f3a0c94556860907060e14080809910be20643e1879715ae0cac2d7878b0c0a0dfc3b087c7015203cc44480ab13a21ea41a383fb0fdf0e7415880390e222b9c0b9802b12591ea63ca879b070a0dfc30280a901e6222405589d10c120e0c080809910be29543e587a902e600dc4b247c78e5e1e543cd860907060e14080809910be1e5c56b832b0b5e05642ff85f723c2048c01c80f523c610ec1ce8a55084a141427b8597188e15b456544258f2a1e6c3048383070a040404c885f0c0a0dfc0798aed005a2222192c7950f3618241c183850202026442f87ef0f861e5c56b85af02b21e6456a85ff0d66150c21291e109d200e41c88324884b1e6c3ca8605070a0dfc05480ad08491ea63ca879b0c120e0c1c281010132217c3cb8ad7065616bc0ac860506fe049c57380a9005a10960798888868f228c3ca879b0c120e0c1c281010132217c107879d0fce1f0c3cb8ad7065616bc0ac85ff0bee0d1c1c8839d056200e424381251636109407a88a107fa2cc42cc921a868f1e543cd860907060e14080809910be17fc5898039064b10ec8f1420f8f2e1e543cd8ad702b204043cc8ad50f16182430285ff070a0e0c3db880b041e27448b988890a920b6407280e3015202b404c8aad10be00ac016892d14aa0d1c0b989650f520fec19285108f530e744c843478f160e0c1bf8379053a071c192c6b10c4a1c5a107c7950f321e6c56a87b7041e45cc444421182022c4a107c2d502b2152405580e282031e5c3ca879b15ae1e6456a803522e622240ad854905b2083c4e8923704221e543cd810111b645cc444815b107a17fc1c28379157e04f407a91ab064a001c51b8817020e0d1c3d48acb0f8e17340a24abf8f2e1e543cd8ad70f322b5410789d10d6a084441e8007129a2eca192c7970f2a1e6c56b879915aa083c4e886b5064a084441e878b2356001c51b81071596169439a8760953b187436a49918caa0ac210bc0f92399083e3ca879b042220f410791150bae001c0528243042d215e5e5870b17a11e7e8e78b7c8baf1e643ca82bd0d4e1c022d6c83d000d083e88a879b0f320dfc1bc820f0b5a228c42b82948b5b083c108837f06f22afc2d682950c42078c0c445ada22a1e6c3ca820f0c12264430283f9033a2afc08088db0f322b548b9888905b215240ad879715ae1e2c1bf83710d62187416286df0d361bfc38986d3078a20341ce8a9d0f3e0ac42eb847b0ff616b255fc20f1322182430283fa932345cc3e5420f8f2a1e6c4c8820f0f2e2b5c55f8aad0b56486255fc7950f36084441e91329323083c0d0825b052205bc5c3421793220322107c7950f3644541bf837905260a5c451861f02e61ac44b28217041e03243e88991140f1e643ca918e93231e543cc879b15aa18142fb8bb50a5e281a3e8c7990f2e13d41a7c69f0da5083e3cb87950f362b5c194810111b644543cc8ad522e6222416c854902b61e2c1bf8371041d085e3cb87950f362b5c4b283290202236c88a879915aa45cc44482d90a92056c41e878b0c1218141bf837107f6295436e83c9042e083e0cb8991069e083c1b387d90f3e203438986df0589085e3cb87950f362b5c194810111b644543cc8ad522e6222416c854902b61e2c064819f069a0abc42f8217005a0d9c07287d90643203c3dc42af8c120e141c18077012d08463ca879b22e622241c1837f06f2002c004800d064248340e3861713ca0a4c3ca87990f362b548b988890016002400683210d620b642a4878b07060dfc90681c70c4a1c5c406879f0fb220243d487d10c2e279408088db222a063c11a821101920d3415743218f2e1e543cd8ad70f322b5430285ff06fe0de491041018f361e5441e8101157e001c00487950f3620f40808abf000e0034005917311121e5c56b879915aa18142ff837f06f20c849104abf8bee0e141b880a102a10c8655f81010d42442435887950f321e6c56a917311120b642a4878b0bee0e141c1837f06e2000490681c70c4a1c5c405880d0f3a1e7c3e187d9042209640a887950f3645cc444815b006a1e5c56b80f50206474445c4211a22a1e543cc879b15aa45cc44482d902b61e5c56b878b0482065c51b899106420d141b38211041e217c0228964a41b45cc3cd87990f96215c8dc4abf82021a8488491730f361e5441e87990f2e18142ff838306fe06b436a86170c3a1424052920d000d04061bf8371157e0404162520da372071c3e5499b97ca2df41328c0e82031e543cd917311121e5c56b883d0f322b5430486050bee0e141bf837906e205449168101000e) (ReplayFast.packedGroup 6 0x2fe3cb879506fe0dc405f44858f3203e4018834b8f36191207cc7970f2a1e6456c810106961e5c3ca879915b20e141bf80bd0c0a03cc446854905b20de42ff80f9028200d409e80310d622104080878b0c120fec1fc91b907221f44003810701422b4438786df0d361c4c36986ff10160e741e2881b150a2a8c3f38485102f168c8aa47c590ca1ebe3d7893281f31e543cb879915b20404304860501f20fec1a546d782e60a4a272c7c512d504861c2860506fe139207cc7950f2e048452d81010f2e1e543cc80f915b104863ca87970242275445f80bd0f322b6408083850c1218141bf80f307f2223407d800d0dae017c57f8a1112651b5e3e88031017a1e643cb87950bfe17dc1ce842d15621b4c056869d16ea2e045b985930ad22b42090c7970f2a22fc05e83850c0a0dfc09084e581e62232090c0310f321e5c12d86d50d361a8405e89e50fa206b43ca8ad9020202ac5bc862714b60e744538a8480631e5c3ca88410f320dfc1b8860f0c3e185c09086d70062139400380a509661bfc05fc2c5017d139630f86170dae00c427247c58f2e1e54080865315091b5e30e8889119900c63cb87950f322b64080838306fe46e49098a5b111a071c01844e582420de405e837f0c3e1e5c3cc81ad052602943ca83b59082001a090c6170c3a02f43cb87950f322b6408086090c0a17fc2848ab1018a189c1fd8a5a818b2de460c84db188502f63cb87950f322b6408086090c0a02f409080c50c3a185c1f8834b94b603e63138ba8818b02f409087970f2a21043048605018a0fe452d86dd0a0a00441da40c5817a04843ca879701522104080879b0f321e2c30285ff0bee0e0c1bf91ed07221f44282801115621b4c10b869d0d36191c29581bd158a47bc56884a715c2139434190f3188902fe4488a08817b02f41a586090bfe02fc282843a817f02f43cc88890f2e1b4c8f8869f0d361c3a05ec34b0d621e5c3ca879910820024026886501f210b4003809f013a1c3c34d87c3017e1b5c05e8a73111902fe04e809f0e1e1b7c05487970f2a1e6456c878b018a02fc4ea888d05aa152490e87128f871a6c093c6170c2903e63ca87970696015445f800910821f0c91680f9024d1f0e3cc87970c1217fc14884330a0a06b207cc7970f2a2104003861723e21e5c3ca8799070a17fc2fb8371013e16540a88ad111be03e438788631791049e08087970f2a1e6456c8841070a17fc2fb838306fe0dc4003809f0b2a054456888df01f2049c5e547a382021e5c3ca86090c0a0e0c1bf81c707f224cc3cec88b14b5085e30f9142824f18a40e3893282430e2c35880fb245a002405480350f2e1e543c585ff0bee0e141bc8371000e253404f809d02a204844b58899065605642d781270f8a1e8c40e87610e5e0c642cb8216824304043cb87950ca222fc387869b02411c3e3cb87950f322b6430285f706fe0dc429782c5158a220406441218f2e1e541b885f7070a0544080865111be1e6456c80a901f600d438086ff23e6144c0908ba6842307f404141218dbe0c9c0ac86b10f16084409087c30f3a43cc40588b90c4a1c3c2a191fc842303e425740fb84220c941c588ad01920dfc1b880fb116a236c162869b102d236e30e87990f2e1a8405086d30756001a46bc1010f2e1e543288037117d22b610888ad0fa2233619288b58c1217fc21d47d18c3a1f42456c29f140e181410881010bee14bc44886510f321e544b4895711031b945da48638d3647f426586d28b5b026c5e0421181f60e2c1c183790b5a026c108485b82b60b642a480e324221c5a3f7c81d10021f122d6c88901f60e2c3cd87990c1218142ff85f7070a0dfc2d691090fde47cc0648a07116a001c05188ad01de2ed429791e3087623340b988810c8e1e5430483850706026443188d710b5218e3cc87950dca24c4431802b15e122063cc87951101235e08087990f2a2b0c3d7891e919b0e2c3cc8797035a0e741e548b582fe004c4f248ad814622b23f7c0fb0b5a4424444838b11461fbc15888b5000e028c45388c38d36185245ac605070a0dfc009817501e62c72453c1010c0a17dc1bf83710a5e0b1432780c9112324545da47efa21222241c587990f2e182430285ff0bee0dfc1b8843b0fa2185434d852f058a0f2c0ce839d02e606b207dc38b06f20dc407d889106321a843f78817064922461c5869d102e1a741c587ef0649205e30485ff08761f1e30e861481f717fc1bc8385027e1e5c3ca885f102e48bc07e8bd301f622fc45a8735114d03f63e388b5114e03f444840fb8716217c40b80fb03a6074408087950c1217fc1c2838306f20dc421b81eb22b61f2422e91ad041a228c45c87c78f8e233407c8a3091732f343408bca81f717fc1bc8385027e04043cb87950562103c45c864f01f61c4245cc1010f2e1e5432788be81f72b4407d8a3c91130e0c1bc861f03d5217e3cb87950d3a1d3a40bc5ff0bee165c34f881703a120f61c5861490332ca45e5811f16f1205e1c587efa29616b23e4c38b08be10423d2c7a50f91085e3cb879512d6230c4af821712851f2e08087990f2a28ec31489048f8f03ec07b88d68f531a0408045ad87060de40f5420f97ea31441558c0a82031ea43ca879b0c120e1408085ff06f2083c45c81410b5a004421d45ad8f2a1e6c080820f1172470c2d647a9864a)))) (q (q (ReplayFast.packedGroup 6 0xb22036c7970f2a1e6456c83850c0a0dfc078888d0a920b6403640e18d4a2202046cafb00622c2c3cb87950c0a17fc583850709b22ac2036c1010f2a1e5c3048383070a025c432848d043a018400780a90f322b64070921f00da1894313862914e6296c3d8893280db1e543cb860907060e1404b886500c2003c0288b0900da0f9c01cc0350f2e1e5442086090bfe1f6421d88bf00722a12036c79b0f32485a030c7970f2a0e14304838300c2025c432406180a200c43cb87950f322b6442083850c0a17fc1bf837901e6223403680350016023452d806115da2df4015893301f20f9c2888b6f1562136435b8b750426275207cc03116fa1e5c3ca879915b218142ff838306fe0de43cf81c50bae0a5c4ea86b71562142c042c6a5220501863cb8795006a023452d838506fe1814079888d010a0144018879915b204042ff880b117e02b4558851107ce01843d7408d8f2a1e5c1c2837f0c0a03cc44680310f322b64080802d011a2c2c07c8aec80db1e543cb838506fe1814079888d02ce00c408085ff06f2050405d88bf015a02ac55889d50a2218840368037007225ac5428173073a24cc8eb879c80db0e443cb87950f322b64080837f06e22b9c046802b14b624cc1ce91750649014601887970f2a21041c286090c0a17fc1c1837f06f2025c432805108fe01b40798141111a22fc05d80ad01562ac44ea850b042725ec14b406d8fca1e6c3ca87970c120e0c1c2809710ca084c3d184e50c321e643d986470bee11dc0368197103a480c04e8705017d20763ca879708fe0ed23f2c21321e61ece27287950f2e18241c18385012e21943d186190f361e641bf81bd0c8d084e23f87950f2e182442086050f660fe44518213000d1ece02887950f2e18241c18385012e21943cc8ad90202296c31387b316a22c240438b288f67139431080bc89cb01443ca87970c121e6c3cc860507e6139452d92170db911fe028847f0022003c272c6090f2e1e542ff843b11a22a1223fc0510f2a1e5c3048383070a025c43286050bfe0dfc1bc80f30282223445f84e5002619ec05dcb1115da021c59a40518f2e1e541c285f706e201440aa88de80a301443048383070a025c01887970f2a210430285ff06fe02ec004847f07c2001c1f9809f0426296c07885070dba037c451922a88ff1e5c3ca860907060e1404b88650f3617dc2388aa300d62d2c5a384450cea2d4a1f0c42d00b102ee3cb879500a222fc01a860907060e1404b88650f322b64080860506fe03cc44680bb09ca0e440468a5b07c200ac4998061166a2dc423f802116f643cc5b443e18f2a1e5c3048383070a025c4328051117e139430281010f322b6401a837f01e622341c8808d14b60fe430c80bb0f362bb40308646811b1524246821d02ba189c016808d07c21ecc3ef87e489cb1e543cb838506fe1814079888d006218242ff83f30a22296c558802d015a2bb205dc0310f2e1e543048605001a002c1f9834b238e296a028c7970f2a210405d8051000d129e1c285f706e20552028c051009e139205dc7970f2a02ec52d860907060e1404b8865103a00c43cb8795070a18142ff85f706fe0de4079813d111a028c083802d0a1614b45688b071562129c562481d82021e5c3ca879915b2296c313879b2406027c04e8ba90e1e2204307864481771e5c3ca88410c1218141f9800d103a001c05d888d0f2a1e5c3048383070a025c432803502020874246879915b2152430283f3001a202c16c921f005624cc2fb881d07f218640619203013e027410991390e1e1c140cb847100d92076302860907e600345b0880b80621e5c3ca8841070a18142ff837f06f202a4079813d111a001c05180a1233e0a5c403cab1015e2752030c0a900621e5c3ca837f06f222fc05680ab156227541ce829d02e601823d8c0350f2e1e543cc8ad9006221043ec88bf11ae00e44b58a8502e60e744ea87b115621adc5be47d9a386001a3d8c0db2386037a33dc0310f2e1e541c285ff06fe0de40548141053a169e45f80ab13a912165bc829d04de275223fc7970f2a18242fb865f089a11dc55140f980621e5c3ca86050bfe0e4427180f8869700c43cb87950f322b6430285ff06fe0de414e8511068b275435b8ab084271e643ca837f06e2027c04e920305821c1438740f98a222ac2036c7970f2a2a8c08089950cca1e5c3ca8aa30f36265433d806d16a5034e40388010f61022610e848d011102f63cc834a806312143cb879510821824302880b00620fcc1d083a523d500c640584850f2e1e543cc8ad90d620e141bf80bd0c0a03cc44682d901f218943c585490e2e203440787d90ff6056c018810107060de407d83e723ae002c4f28293037a1a842eb86d301a611fc4488a090482065c51e899504260d141b3831f063a22fc027896a88ff04043cb87950f160f142588aa315a211fc2e485ef0b4e168c45f80511509202e24287970f2a1e6405e860501f200c442085ff103a0f9c8eb880b11121a8436985090966001a444c031017a279407c87970f2a210430285f706fe0de41b8829303660b0450391d50a5d202e3ca8797006221043cc91e71015207624287970f2a1e643028031108218242fb83f30fa214b440e86a10daa22044488a090486001a440c7990f2a1bfa40ec6050bee14b43cc8795101702fc3f3c69b0dfd) (q (ReplayFast.packedGroup 6 0x23cc47a862711d91ee60108bf68f671e643ca8a8312611ec63b7866e8f5f2a443318a8a841f0dfc1b882c3041e03223d6cc5b18921f4460f47a3956e1ccc55c479f8dce1cfa3cecad3125618b452947378f2e03244ee873113bd1cd639b873500551c5e3888a970e662a52388c7970f2a285450e873114351c3e3cb82b1141e1cc450646cd882e2f0a362c02117f91a361fe87110ade12da33dd0f117e1169e1e9839689cb107459544b7883a2cc2242c6670cca040223fc01d17e10fde2b7840487eb29e453a865112910ed6158879b0f2e297c33089470ca2298a1a5c6c50d9a18521a2c0cf0676037a192c5df0f11084e33586290dd505e61fa860307ed050619f8768824312642d9860c81e71e4c34640f182c6055206fc1610281036606f800101b1039e16f8030817f17c42fa8436811b15342f184930c1901ae00791a680a3099c1378ee280731a7c1c7809f09f2131a018c55101dd00ae3ca8797070a0dfc30280f1111a00e440787b90c120e0c05f809910ca01ac539879915b2152416c815d0f3600c449986470056186c33d80e680631e543cb860907060e1405f809910ca01ac1bf860501e2223453980510f322b643c5854905b2189401c880f101a1c5436f8717108217dc1b880f3114600c416480071412470c44888bf0a5e027c04640f38c120e0c1c280990bee0dfc1bc8371037a07f40cf807b058a0544188808983d6072a018c0310f2e1e543cc8ad902f2446c1a240398f2a1e5c3048383070a02fc04c886500d60404246821d02ba014403185ff0f5a022c044802b126610ec542832523f205d401c40bf80d61e5c3ca879915b221043c583850c1218141bf80bf01e602a4003809d013e03c4446815b05b2152438786df0426296c1fd86250241084e3cb87950f322b642a482d902b604043c5862702431ef438a40f38f2e1e54079808d117d03ce018837f06f21e543cb860500d617fc2888ab10f322b6407986b713aa0a5c1c280bf1082472a079c031176502fe035800b00120d2a05ec6a30e9d023603580310f2e1e5430285ff0a222ac45b080ad024101ae03580310f2e1e543cc8ad9070a182430285ff07060dfc1bc800d002600440a08099053a03cc45f886513aa22340558b7d15da1adc0168ab1074a296a035c7970f2a2104003806b00d218643ca879b0f320dfc1bc8371011a027404f809b24061c3c44087050c8e1a8c8c1831903a502365b087970f2a0e14302837f01520234079888d017a2ac4056880b117d02f601886050bfe142c25b80a50966220405f408d80d6186405e406b975201ac3cb87950f322b6408086090c0a189c1fc8a5a80d71e5c3ca884100d6001c035821302021e5c3ca879915b2023452d86270062210430285ff014a0274242850b068d01ae009806a842704043cb87950f322b640468a5b0c4e00c442086050bfe1e7c0098621068e001c10985ad1059084e08087970f2a1e6456c8a5b0c4e0144420837f06f20dc410991c106322fd40fe8615233a067a109cbcb181601443cb8795147a0bd462988a117ea03e60fe81d2811b1e5c3ca879915b22104080806b00262ea43148933011a001c01887970f2a21041c286050bfe0dfc1bc82130b5a028c07780f9052e142c403888c84270dfc1c181c500a20ee43cb8795070a18142fb8371076a02a40a880f111be22340ab8213078a08421dac0310f2e1e541c286050bfe0dfc1bc80f301f204f414b85a7111902363ca87970f322b640808ba90c5224cc01883850c0a17fc1bc808d014a028404e88cb0a1603e409e888d156202b445f408d8f2a1e5c0358013076901ae3cb87950f322b64420810107060dfc0e389330c5212143cf8011228d01a63cd879900c30f9c912405196720e14302837f01e21e543cb860907060e1402884e508fe025c43283e700c200c430285ff0bee0dfc1bc8371111a01ac046850700561e744998295037a175c0aa852f11be22440348a09032e2652035c7970f2a22343ca87970c120e0c1c2805109ca025c43285f706fe0dc40aa88df00d201ac4ca8aa3078a03844488af1141200ac164819712651e763ca879713aa2234030805109ca11fc1f3834b015218943cc8ad90f162ac435b885a869700c43cb8795070a18142ff837f06f20a74079834b0a2227544468b7d015e2ac223fc7970f2a0e14302837f0f3a11fa3cfc031189e2f843cb879506fe0de414a8c0b04ce27523cec0610f2e1e543cc8ad902020e14304838306fe025c0e387c489cb139408087970f2a1e6456c8a5b0c4e1e7458444858062313c5f087970f2a0dfc1bc84848f3b04043cb879514b612243cc8ad90a8e01441dc862707be1f8c400881300c200c43cd878b06fe0de432286190f3a0a741a5883113a91e763cc879b00a2191430c87970f2a21041e5810114b6122456c85470772189c1ef87e1100a1eec01883850c0a17dc1bf83710152055446f8157011a149c58580f1161a223438680e689cb1e5c3ca8a5b070a1824302838306fe025c432802d08ff03c4446406d96ae2d443858b5880c301b43ca87970c120e0c1c2809710ca057403080a900a20ee430285f706fe0dc40788155111a237c0168a5b04260f14551806b1671084e3cb87950f322b642a482d900620dfc1b88ac50ba62ecc07187b510421fc428d86df0e1624545d48a091146) (ReplayFast.packedGroup 6 0x1f8c50a8a4b13ea2a0c18c81d303a207f423b841114b2291c1c7896e948f181430483f1148d29661c7838306fe0dc425f82c50c2a29640ce49f58fc62854525806d071e1ef430485f70d5a185452a8477081a27d4523cba91466291c52dc76f1769291e3cc879502022a843138a4694ab07f452d819a949743d45fa8bfb0f531dbc3d44a15942a43d403687e30c121ef42fb846f150a29145478a4b003e2d42525ca4b0f321e54304860502022a8431383f9148d285687a806d0fc618243de85f708de2a141c7872f014a28ec52a8a8f142a2a463408ba8951f24b42228b4a94271e5c3ca8a8f14261ccc5484a858f321e54304860517ea2fec5f8876f088a0404550870b0c4e2fe452387d107e12a0e1c787bd0c1217dc4ef8a4508ed29ce52287e494b70e0c1bf81fd039e29660bb81c694ab0e14304838303fa01fc0e58007147b011404c4a3b814a1ab41c786050bfe17dc18885990a661322036c83100da1f8c51e8a3b0c0a17dc29587bd0c1229340e981fd08ee292c3ca8101152211343408b50949b0e342fb87bd0c120bc452284770822157c39f8a4b8ede28da522c37f06e20b145184a3da1ea2fec3b7820e94771f8c30285f70a561cbc2ff859312d720c44b54a37803e2d624b5c6090f7a17dc23788df088a2e8a41ac5ff0bee1cbc2c986050a5625945f8844511bd1f9600f8b528fc71ef45d5406d906220d43f28a29071a01b430a86050bee14ac39787bd0c121f8c0e981fd08ee25ac519c44d16711f8e1c6872f0f7a18242ff85f707060de4188859722b6103c23b89f503fa1f8c0e7819f02ee0924512d1e503d501b641a87e5145218142fb852b0e5e1ef430486a11466074c0fe847710621cbc512806d089a25aa519c7bd0c1217fc2fb83110496165c8ad8477146307f40cf4a298c0a17dc29587bd0c1211bc41885ff0bee1cbc2c9879511be1e8c2228311187e247c3b78ab88fcb18142fb852b21ea0e0c1bf8bf517f625943b78a250fca1c2c0df910917f120d630285f70a5643d43de879b0f2e18245fb8c4d18ae24c4512870b18aa1a8441a861d07e2306c1e98a4d1496193c1cb4835906a289e1c68614944b1cbc3cc87970f2a17fc2fb8ac115861ccc3988a25156a28861888596906b1ef4622872f0bfe17dc2c98c3b0f4624cc2b48b53106a07f430a824b033d287650588a0943708fc39a84ae8f731ef43dc4a1997b616b45b84717862e02f63cb879501791c4638887350e2d2856080879b0f2e285250bc759189d1c5e3cb87950e2d083e0808681041d285650b87331535284660682ab18ad278e6168c33185630d44f1876f0201251e05085ff06fe0de41b88119000e0b24027894704a1283e3cc87950c0a17dc1bf8371058214b43824a0d8d722b02505c7970f2a0c5c4c487509413099c0b549fb8f361e64304860507060dfc0de83f30c99262e4c58b5893ef44d414e495f8d4e43e23ded0f30f2a1e6c33b82050f7a00744af49f58c1218141cf83f093df1e643ca89ef221603224f7c6e10dce27ba4f6c3850c120e0c04b49e38d0230b24f0c70b0dd9277e2c6841093bb18242ff899f83c610ea4cac7970f2a26462c5874c931700745fd49898b222282479c6b51335203e40787b30cc223ca420c841152124c64988c56930f182430283a107e125fe0318371070608342fb860908ee18142958865111211343d748fb8b221d32479c80f0f321e5c479873311f618a450c4943986a250c62f496592ca2fea4a7c79b0f2e2a2c5478651129d248e3cc892292df23fc00349578e623172496c957125a30b2491c891120f248c313890692d71e5c3ca85ff0bee2a4454788df0e66165c1888a1292cb2fbc28c8bf292bf007c5f7495788961134613494d8eb230c24a3c0cd01bd250e28c8c4a926717dc304806308ee31646168c3b1262111c46f4931985a1464622492d888e30ea493c04503d5247e48f91df1791247e2b68569178d24763cc879502022b3c3148926923317fc2fb85990146164a48ac80716b91cde39b87350f2e032439b873313f924163cd879702022b243998a2a91eb105c60c48f3923218ac52248ed8d66246a473c7590e791f8e3cd87950fc62f2c621856d130e2ae43318ab291bf1e5c3ca8a8f15221cc454447a38f2e1e543d1873514521cc451348db8ad62a2246bc76f0ada1cfa468c76f0e7d233632782b0917f0f3c0d0864c916b15bc20347a38f2e1e543d18a20915b0bc411f48a7a3fe2f1244cc56d095d22463cd8799149e2b1c3168920911b00845c7488986e20dfc161879718b22fdc62b8c0d188a0aac28c80c913ee220639884ae90cb0dc41bf82c3185a30d46198bef0fe23002405c37106fe0b0c064880b0ede1b1242dc10f010520c65cf883117691ebe3cd87950f5e25fa420c9ed0dc62a32406c79b0f322aec37189f48fc71ecc3f18663101920c628c8ba6901b1e6c406482d8a121b4a40ec96f171d203e3d9879b0f321e7439988f9146618b4505479d8f361e643cb879c901b24744fd8a4a8f671e643ca810115061ecc3158a588fc71e6c3cc87e2901700845fd480786e20dfc1618b53167e2d645a087f18ede267a3f2c7990f2a04045618629123d1f8e4c588e70c5226223f0c6e3047d1f6614f823e8f8b146425747bb8f361e643dd89ff13c218a44f147bda22e2cfa3ddc79b0f32))) (q (ReplayFast.packedGroup 6 0x14ac1c6880d08ee2a12406c6c5101a1f9489d8c01106b28c407c8833853e22b2295c6c5101a1f943de8c332276300430285f70a5618242378a4515062d1a3f2c7bd0c1217dc41a838d1066222423b84110abe2a24362888900da203489d884f053e1f94456879b0f321e5c3ca874f03a6183c0cb8646909f22242fb86090f7a11dc302852b109d222641a86c5227601b440681fd146203e40e7829f05e222242af88c90f8a253a444c38d11461e5c3ca838306f21d34207860f10f610b40f5483580da203430285f70a561b1489d87bd0f361e643cb87950c1217fc2378a4510662a3c41a8595062e1d3c0e9860f0c8e065c427c7e3146d20d63de880d0d8a44ec5228833151e18242fb846f0f2e1e543a88317149520ce40689f50d89203630285f70a561b1489d87bd0c120dfc1b882c3106630b46008c3317de0aac45080c9141611bc3f1912d0cc21b84406483390661b1489d881d106a26245c74835a2761e5c3ca875105e20c5c450823f17d520ce362872f004227ba418c9cf0cc226ea3f8c3850c120e0c3f846c58d8a2e7a3d7cb0f002e2d72362c6c51062286c03688a30f5e1ef43cc87950c1218142fb838306f20dc40fe80f9039e0c6429686ff0c1e184c43d883308de07ac21691070222103a419c1fd042201fc0859107109d20c64af86c590661b14444883517761ef41c685f70c1211dc208855f114e18142958831149a28cc50948a7988a24c42574835922e1ef441a85ff0bee164c302852b12d5222603686c5114617dc30487bd106611dc2ff838306f222241c6840d0822165c4808311144a0742444c5f70f7a0e142ff83710b2620d451488db062202840aa811a906b17fc2fb85930c0a14ac62b893316a51b163de88330d8a245441a897e8d8b20cc3de8371070608342fb860908ee17fc362838d082228840e94833870a18241c18833071a22343f8c1fd146203e452281cf04921fc40038a3d00f520d6010896490671ef430485f708de1b1407c8211148a1fc61c285f706e2261a362c5ff0bee164c30487bd08de1814295883311121b141b8837f058620d44538445187e1fc460248a78c0a17dc295883111bd20ce2ff85f70b2618243de846f0c0a14ac3dc88a71286310446d91bd062220cc4a381d0914f17dc30487bd08de008441a406d8f321e5c3ca806d1432229c89d86a918021d3c17889910fb21c024c8c7bd00da286445387950f2e1aa43a6858b2276300430485f708de43d45f78605186629145a385331505229e3de806d186a28641c790f517de1e643ca86090bee285423b8b4713c6175c3528c010e020a7c4c889df114d26464c88c26942b286487a806d17de278c3528a1494331e643ca86050bee28644078a1900da29545a385f70c121ef423b8c29148e30043028c330a562a0c1c68a858822157c41884ae95071e5c3ca8c27125a1f8c14f823f05e221043a84a1980da29545a385f70c121ef423b8c29148e30043cc87950bfe30d44f18a83071a10442af8597095e12b428986ff0e0a1a6c14f8c31047613741338a189507309c4968a738ad2101a4f1c06d0f7a278a52ad0f500da2fbc518829f148e300445680f8948f01b43de90f517de44ec2eb89e2930f0c440a847118422286a036c06d0e221a944c39121142a286e00f8b38942b0e3c50a4991925a08fc39a8406930f01b42eb92228e2301b43cc87950c0a17dc388880f8d4643e2388c6050bee14b438847e5803e2d02388cba900da26443f287bd148e1c445dd806d0f321e5437f86130bee18243de8477081a1c1414f860f0f5e18141c18379172608fc17881d303a2065c407823b07e2261c12d842d031607aa388c7950f321c142fb860908ee1ebc2ff8593151e286c178871117751f963de87e5148f01b43d7899103fa28c40e982f11435216e1c6885b0821286e14f823f1725283e3cc87950e020a7c50d499180da257e50787af8f321e5430285f712bd01b63cb87950f5e295403686a9132101b652a8a470f5e01b487a837906e22ff4541831903a607f448b4a558f7a1ebc1c68a730822157c52a87e5150a2a262268b4f0f8a2d62542ca4714e629542fb86050a562a1451b4a55948e2952539c7bd148e17dc304847714ab29149114a1594aa18523d7c06d21ea1ef43cb87950c1218142fb846f13de285452387af148a2a3c48b86a90e9a157c5398533150b0dfc1b882c50fc5245e00f8b5c8f5f291c50a90f500da27bc30487bd0bee11bc3cb87950c0a14ac5228a8f122e1ebc18b87510abe290c3f18a73880e30fa3d7c06d0f7a43d44f78a15148e291454787af189230fc5e88a598ad6101a3d7c06d0c121ef42fb846f21ea27bc50a8a47148a2a3c48b87950f2e17fc2ca875105e2181429587e3053e1ebc28c894f847e30223d7c7af0392253a525c5f70bfe1654302852b06fe0dc416288310fc62a246248c3f0ad62f4248bc6050bee14ac3cd879918be314c4a187e3151a1ebc5458629032e245a46dc6090bee11bc62091bd11b5291e036913b1775236e2fb85ff0b2a18142958c411896250c46d8bd2942b43d403689ef0f7a31644fac7bd227629ca4f7c6090f7a17dc23787970f2a18141bf837117ee2fec5f88bfd088a44ec16187e30a561aa44b7c74d1083157c20347e393de1e643ca884080db1ef430485f706f20dc4397806d071e) (q (ReplayFast.packedGroup 6 0x14ba5a3c6810c652cfe0fc81b503352ce6178887a966b005c7014b318d3a049a011c0230f4d2c7626584ac96370f8c1e44b0f87ce0f22583c1a302d92bfe00d8cba95e3100c332865a95db008479a4823a302208a570c6ab15850ab600c8cea854b0ab4152846e8fdb1fb43fc4ad987ce0f2a56bc4cb09552b562098ad189960eda565c41708052b162a7872895870e2430c8614825704ac00a4abf8eda1d3a55dc2f1053e096255cc55f08092ade1fd85f50a5d2ad60d0818895633fa400f8e20955b0a7c0d0819c95470f6c66c4aa18e161afa54bc7570cb92a561808256951f0b741624a8d882e2a2e2b5840495130a240d891d8950b09a411d488d8c422232541c49d012d2956146818c949b06c41624a4b83f2291e0d7819a948b10c41db4a3d883a28ee0438040946712545194a3791b60f22519c22f233528a620b84db073528960d5816c94370a7c0cf4a19903628562038a138a262452508c56b22820f22505c3c914130f3c1cb49fb88d60f224fac33d0ed527be132823a93c713742554991879e261e21e83c892ff136c255496b84ce08ea4b2c017198d257e0d081ed033525361c48006928f0e244a1c69d0f8d25061c5888892670f3c1e449318eae19fc32b492d8c420eda48bc62100260eda48ac43d235d237e20b839a91b710f420148c98d560c54453c0a104ad2236009818c91131a748a5487b813604a408c4865883a100a427c417072d208612d8170903715ac25748058a0a1874405480387122502400c2e322d91ff616e91828ff71e648bb47158f221c52092c1590249048e0ac81228ef71e343bd47138f221c4a071c15b01c503960ad80e48ec31e3c3b047f390021fca3f6c8050fd91fa640287e88feb206c3fa40239042008a2f7c8030bdd1fe63fe85ee8fef1fec2f747db8ff217ba3d3c7f70bdd0d9e3ed836680471e9c01148318712441a0a2c1570289051e0ab814681170574045414982ae0522078c5e701e10d160278344864b1e54192480f8f3245f20a0c79702810f8600683e08063058c018434780260d1a10bc00f042d202e1c492008fc70e248f547df871e46423eec38916cd1f562a991a28f7b002c8a647b9871245ea3cfc79722cd1e26171916e8f0f003c8b2409982ca0262049c1650125025e0b28096827b058409e43b387120eca09dc161027504e60b08138827f058409f440d871a10320aac15f02a905460af81508d2f1e6c34b46958f361a52349c79b0d251a463cd869087630e241d843b787120eda262c38f0989130e1c784c289830e3c26043af87120eba1e5c38b07950f261c583c8898f0e3c26344c9871e1322076c16301d903be0b180ee88170e34205440f871a103a3b5c7970ed51cb63cc872c8f0b1e543c4472b8f321caa394c7990e511c9e3cc87268e4b1e64392414f82be053a0a9c15f02a51e0e3ca87868f031e543c247698f2a1e0a3b3c7950f011d963cb87688e231e5c3b346c58f2e1d92073c16301cd14ae19d917e88f30f3c31744738eae1d4a237c3670bde46143ee44118faa0d9a1e6c3670fbe1f721c2c38b08d60f32070c23f0f3e12ba05ec4790bea11ca036cb9f0a5601b43ca86c50d4a1e5c3a6858b0c121ef42fb846f227644841b88385017a0c5c0a8871080db14ac36286a5071e01b43de879b0f2e18242fb837f06f203846168c3508221f0c30a8c310c3618643dc8bdb00561f8c5f785d718020a54405826708ee20c23f1c6a52201104607086c50822175c600806d11462f6c6138c350a561a941c787970c1217fc1bf83790f86185461882950c321ee413384331826105c4d9441181c21b1429586a522022fba070c6c50a561a9403680e1071e1ef430485ff0bee0de41b887e30f86185430d86192446175c405847713be10342088319087612ec8f281d090170e3c30285ff07060de41b881fd01f2073c18c81eb014616349168511098d1fc63cb8c5917c6306c62a8b7b0eb2138c13789c28fc71b1444685d700da228c30487bd0bee11bc295838f14360de41b880f904221fc408583188d8b14ac1c7806d0f2e1e5436286a90e9a18542af858b0c321f8c613910518251fc61c1837903fa001c0e7892700fd1f8e29586c5236e1e543cb86a90e9a162c39789ef227618243de85f708de157c302837f06e214cc1628a31101e2a3c3f18b59224a30fa362c52b00da1ef43628c2d186a30cc3b7802b0f7221ec3e8894c8d8b202c1bf8371058a01b4362884f0a560e3c2fb86090f7a1fc423b840d0706228c1bc880b06e2277c18c81d103d610b443d861700a60754208819d0342001c25d8bab177621943b787e3005611343ac8b5690cb30445f38a0918b5213e405837f06e20b142fb86090f7a1fc423b86050a66203c54787e31769203e2fb860908ee315c5a9892d0fc5202e29586ad014a17dc30487bd0fe211dc1c7806d0c0a17fc30a86190c2e202c206843b0a6613148ee8510901701b430b852b0d5a02943f886c511460e3c1c286050bfe17dc1bf837906e228ec12b829d0a6605548c880d10992044c2cc47f18d8a14ac1c787f08d8b14ac1c7806d0f7a1b146168c35186621943b786ad005618543dcc61712991b163dc86c5103a202a406ca1117ed1f963b78c408d8b14ac1c7806d0d5a185430d861913f514ae3cc87950c0a17dc362880f0f7a18242fb87e51852) (ReplayFast.packedGroup 6 0x1b842978abc8f4b1e942f74b218f2e1e643cd848915a620ec1e7879d0c4a20fc30a869f0cae104c45e8adb0e1630f420b8c1c959f1cbc3cd879706f20dc405180a512320c644b4cac90e6a28d241fc08500d9159e12d869b0da9122624483cf0c4e159c34087590c9e01b441f896918ae0f2421e84010e62440c1e54acd946e01b24b4c8db133920fe036838b107e48a487982050c2a1a6c4ad483f80da0e2c4618c548d8f1dbc37445678912189c39783cf0c4a1e643cb86090bfe17dc1c1837f107e4a642b381d50d02194c540843324de050c26589690b262b342b48c450d76311c8798615037e1b1c0c64969899618242ff87970f322a0421987d10d76315491490f3040a256e5fc801d16ad159e31286810cba104c20b841d0ace22f60a183b28acf1e5c3cc896718362c841c1837f03c64a82244c489182a0f6c581448995be189c244872f079e18943cc87950f1618242ff85f7180a19443ad875d0eb2193c4ad8c3d0f6625a415887d124de10dc61b8593099600d402a8acf117a15b42b381250956454c29d87da980b1a0461d86270e5e0f3c31287990f2e17fc2fb929924de132c35d8c3d0fa2164c566873502860ecc209865d03aa4a8c0c6910904b608f460252a387060dfc950d0f3037d050e1c1837f028549be1c4926e92b71cbc3cc85ff0bee1cc43288759187a1f4461b859312b623fc58e9192a53f1a8c297529d97da2284610529b97f2228462e5299879e1e643cb879d0c56189c497529784de05ba94ac1712366099c5bc809d18154a4e0b68bdc930b26144c18c1ca25f01b44e6c38b23b9260e4c18c1709ba2dba38bc06d010a17fc2fb85930e2e16524e4c7990f2e1e544e489cb225e2732948c5ff0bee12c42c94b5da1e6081451ccbfd003a2d72516c29f04b6095248ec74f0e9a0c542ca48fd8e1630f23e5c8fd0f961cd448e4903800201b41c585ff06f20dc48d58319013a04f247ec79b0f321e5c47e87350e6228d451c8629120523f63cb8905145a18a4492873311f928b63cc8797159a1ccc5165269858649a242bc857179d4a3e30285f7014a14ba4cac6a9132908e61cd84d917be08e4604528d89b20e6a945d1af0972456a944c79b0f2a117433a528783424a160ea816ca5070b140ce4b2b96561dbc597528188260e5a93fc4d9095549f630285ff0962141a93dc1a1034a066c5f9527989b212a293bc4d9073245342545275814a1322939c4190805476e8ed87daa4e315a4257498f8cc2263a11cc267047149be1c1837f068e071a936c31703a549ae62184d9189d26164c18c4709b62df24c1c4d909c62dd24bec79b0f2a26144c1866112f949a640e8736a4cf0f2c932c6fb24b1498e5f28c0f13de2df2930cc490ede312a92fc31103a549761bf8379052627925c0cb810ede2dfa92dcc530ede3142897c733225d496630285f706fe0dc416286ad0a5d495e3988406984f30e461383d318292c260d281a103362fda57bd2571612069457b5257834606ac5fa485f989e217c62952558ce61e12929c2e10e5504ee09d813f066e036a928c0130765493e0db819ca49b089434a524b85d203ba924c5530a960f1a5a2c6810cb52d0e5a18b450c19491e00c8cbea48b1b8c31852438d52163c920c0a3098d48fe828923d8036341a91dc70b0c6148e61e78648a46f020c03e923384460262918c0191a4548be00c8cd6a44b090c0c24a1b83da286a911c3cf079548867df801b19a5487e3b091db0fad487620b8c34a4370a7c0ce52198a9614442f88532a42f06cc0ce520d802e3322901c6430db1480631081d5031a096c2098655125a132c36051fd8c36185255ac1d5156947e60108dbca36b0e3c8da51f382a2020a8f8c0191a6d47be19a821f070d47b68be8d48a3d7006466251e5804243228f1c021218d47861e4854d0a5d440e28986e8964f1d543a785b522052c965938b25070d477e3858634a3af006468751d1855606528e7c2ab0475473638586bca2eb004c3109175045e0ecc8e5c49b2335471e300860b02c205942198058a387136476d51bd883a105c6ce4a958d5609ec54a51b79e8e13647a951ad84561a528d3c0211825468e00c8d12a33b00646984cdd87aa33728c8c3db1981463e0109185803233028c1c495079146060d9819aa2ff418c00c8d48a2fb0f6c427517b85c607128bbc28304a928662b58a18a2eb004c3108699045e08ac0c4517383760a248ec516f899645b62af84aca2d3005c67e51678016001a8b2c4e311bd4556255914d879e144c1e5514b8e121b4a8a1c4030ca619b2899c0a504b144b61f38986a24b132c46f4b7180362dc2890c6a9098e131428e8beea22f115c58d51158ea61d3c1af8324a2171d543a683330ed5441e0cb864ca2070ce43b5510185c21ca287cc45721eb0fa41e450f1814a095a716d01d0597006c67742c785960dac1634c35880a157c26384cb073530ce30c83e7076530c620b8b9e985b027c27984c698570f3c51b4c2980424282609c01b1a0130065e284c697df15d42c0860c97b700341d94bd38ea61dac1b48784979b18741d94bc989ea13145e2c001076d2f0e35484c8973f2b2c21e8a0a970f005c64f4b71802e38b25b4c44508052d9e24d869495af0f9c56c83c9087a2b5c2014b59892a1a5256bc6190a26104c56b83ae96a7006c65c4b4f8c06))))) (q (q (q (ReplayFast.packedGroup 6 0x165a23cc8370abe1dc430787970f2a17fc2fb883b0b2e1d3c4c482f100da11e441f8619110616b460448838c36186411f829f110612bc2568513115e4a6c0ce863f079522be88884d917b1220e623911117bd20fe41f823f047a0a7c4418c4917e6310c623819d0d02068491d48838f361e643cb84af095a220c34081010dce316c89386b715a5220e6278c51224e1b9c015483f982230246058c0f095e1a043858513244618ba23cc617107e30446048c0b095e1a04289810107961b8423c483f8f321e5c11f823d053e096c0d684cb095a31245f98c43033a1a040d09245020120ee4128bba906f1e643ca860f0dfe144c2af8771106d20e622f8210906f12bc5d348258c1e1e5c3ca88fa8ffb0284188811a8ee326545dd8771104a1dbc01587590ffa2eca412c06d010a2ed23fec7710c2e1dbc54881008fcf1634207477180da4a245d546ed808e0262371c42d08191b7621d840e8daf315c0428c448d9b144c1e144a98f361e5c51f865114810c9e28c84aa818f031c03641038d561e5c3ca85ff0bee2472063c3cf018e040c1938a3718810c9e6208413069e2f6c25b4103864e20f435186ab02060f3c1bf837121e60b0c40e84a88b5b303c93b8bfe8acf078c0058188895318943cd87990f2e18242ff838306fe281450087bb0ca2193c0df893f13d2078c21b432787160f3c1bf8371064e185489d869d0d46303462a8c5709522fdc40682c3114227fc93684b583da4742254c6090bee0f2c1e4851308ea2784244c29f14610c9e244832702060f3c4c3879b0f321a042ff85f7232e18c40f681a124da066c4508595177e2fcc2b58ac689130e2c08183cf18761a044c383cb0a2618543518c3f232e18c437681ed034206440cd8bf0864f0e2c4f84103891201b41c581030abe189c0808327018e2eea193c7970f2a18543a8913b0d3a1a8c1788317064e22845fd448980da0f3c1e483cb071610940cf92650c29109630485f721e607f423a43278e161b8c4b84109a45a1422081c627018e0f3c31281090f3a195c20988bd069e040c203843d07921b72081c625079e1e7420988bd0f361e5c5648c27182a0e4c55583cb0a2612c40818c36821318b431383cf0c4a04242098655084a031c1a7806d07160c9a1a7cc41082e3082193c34f082e185434e86a3064e30721a7c6150d3a1a8c61e83278e162b6a084c405018e310431383cf0c1217fc08484330ace132c1938c3d0fa212b461b432789961e643ca86b10e161ad461f86a30e021bfc2898327095230da193c79b0f2e1e541bf8379096213dc3a889c704820a5a084c0c7188218b431383cf0c4a1e6c3cc879714ea243c45e8c27182a0f2c2898103186e1aa404284b10da623f461f41038f321e5c25492790996448c61e40c7879e1e6c3cc87970c1217fc2fb872f0912040408187310eb2031c0848327086629d42c984b5080a0d3c61e44b58f3618242ff84330bee29d42c981010f321e5426584b525221bfc53786e10736307a193c5670b5a0c9c26583910fa21b3428984a9080a30da366c1010f361e643ca8ab30dc21f9c25687ac8b5b1cbc2ff85f70b261f4419345678c1217fc8c983af001a10da193c405187904263cd87990c1217fc5638a7b123210dc4188432818f040c3ac848902021cc439783cf0f361e642098655018e2b1c4b0810911fe0eca084c5ff0bee164c3cc879b107218543cd8799096a1a7c1938aa8818f040c32a84130eb2122408087310e5e0f3c312879b0bfe17dc1bc83710c5a109406380f50b3220dc48289590632072491486150d4e1a8456d876f18a9031e31283cf0912104c08186550c5a10943ac81010f321e5c06385d50ee22b6c2d684170212159c61e45ad8202495c60a41098c4a0f3c24484130206195431684250202031c3b88adb0b421d643cc87970c0a17fc20b8c27187a05c41c580850d362f7436985ad0a11031e31283cf0912104c08186550c5a10942d086cd0a8e120c3ad878b0fb6031c8a981088d9b2b7420b8ade8b431b345e344258f360ecc47f88bd11c904262ff872f0bee0f3c244810102061cc43ad875d0c5a04242c987590c4a1e643cb8425082e309c61e869f0da64a441e544258bfe17dc2c981010f361e643cb8795182a307420e869f0da6049494886ff115e1b8456d4109882618943cd8923116222f40928423083a3052063c1030eb6151c3c584830ffe18b432a84130eb2122408087310e5e0f3c312879b0c0a17fc2fb80c70212164c49188bd15b61b842978ab2821318b40818655082612240808731079e18943cd85ff071e028c21281091246256445e8adb0dc61b844fc8ab324b2131c1a28006884b18b420981030eb2122408087310e661cbc1e786250f361e643cb88f9120a22f456d86e1144612e494886d3143e0c9e1c98c1c818f204c39785ff0bee1b7c38982d905a20b54063883f0b25031e3cd837f06f2248c4828959110627e44e380c704821b5a081c48902021cbc1e786250f361e643cb87950f1617fc2fb83710f3a2b4c41d85471642164c56487350b96247c51a80f50cae196420984830b46075445e8bf90dbe0c9c45b810311b2109437f87050d4e1ff40e7432782b20c9c01e85a0884b1e2c30485f702ae0d443ff87a7104a48143be81470cbe018c23a842497f31e6c3cb85f702021e64569860515b6) (q (ReplayFast.packedGroup 6 0x2f7460a879b0f3223ec4a2cc3d0c4619341e783970caa24fe0b886b9073123ee0848c150c1217fc219843d0f361e6430b8c3911f61954499c90f14f618b41cb48fb821230541948bdd00da1e643cb817104b606b4265893307310fc626c83988653042430d861f0c4211e41948c390d0223ec61c8c3d182a1e6c3cc87970c1218142ff8ad30f3a1c2c1f88c3f010a30dc28384d9155523ee0848621182a18242ff916b0c3e30f430d8c390d0224fc2118b230c1e1e6c3cc87970f2a19543ac8c410e9a23ec084861b1872187c61e86210c1e1e6c3cc87950e161ad43598c3f0dfe49f44df818112a124fe3cd87990c5629ec48786b30c5a0e52194c609021217fc8b5861b0c3e188423c860f0f361e643cb87950652313c60c8417056224443d78c510ede314c3a6892314fa29ec3b886e124fa29ba491c7950f2e183c3a6855f0cc21002488c1090c36482420147af8c1e1e543cc86ff0a26188430d8c190c3e0214621926b09550ca630f862102121e6c3cc87970bfe17dc3408329082e307403688fd15a61c2c56d80850f5e305c61085930ad22b2247ec37f07060dc420b862106f2107458f861f183a04243cd87990caa1d641a787af15b61c2c47dc1e312c11ebe3ca87970c1e1d342af87990dfe021428984af182d0ca634081010c1204242ff916b0c36187c310860f0f361e643ca878b0c0a18ac53d890f05ae18b451f83f10f5e2b9447d8a670a8616ac1948c5b0e261bfc40990eb14be175422087fe86530b5c3b78779168a0ca410a921e91f7307445fc4cb07291ebe3cd879914f618142ff870b0ee21acc2838085072a307a3b8c79b0f3229ec3598a668c571e6c3cc879714fa244c3148a8089cb04a402f447988f2315c2728c590f321e5430786ff0a26042461d806d24e21b5a272c7950c1e04243cb87170e9911e63b88c4d0c1e1e6c3cc87970f2a18ac310861d17c63154385847909ca19543ac864f18b22584318874f03922c22272c62b021230ec23c84e5001a1dc4626862117c6187462a8611239a09bc1338b7b228e303223cc771189a18ac30e8c550e161e643cb8479073e1ebc62c87592532295a3d7c1091876183c3cb879515721d3223cc771189a18ac30e8c550e1618845f1860f0f361e643cb87951502244453d875908f22c22315c771189a042461d879b0f321e5c30485ff183610cc20b87af0c3e31543858a81122229ec328862b12960e540c086b913611ebe0848c3b1836105c30485ff08661dc4626879b0f321e5c5f1862311be0e5c2659299035a096c0b8816f0ca218b453d44a9895225123b8c61918361e6c3cc864d079e04244278c3a88f3194462c894b03921d3a084c109251201b2084c109175508e6315816c82131dc423c810903aa1ebc11c87590caa22f4623861d11f6305a11cc7af0212075423c872f0ee2183c3cc879500564984380829f11fa311c49186810ca6310c30c861b182e01b40e888bf05e208e2491c479021224760ea891c91fb1e643ca860f08f21cbc3b887af0056498438086ff02120754358861d0c2e187c45e86810cae104c0e7840d21da43ac3ce47af8212075423c87af0d0223f448ec6570826074420782f10abe1cf247ec4790f5e1a04080876f021207543ac8655107e316c30e8c1f11f701b41cb81cf079e07b41e488e5887a465a41fc68102021cc444147af88f2042430787990f2a1ebc30b88e50ca21d64080876f0e6220fc62d48f98012451a472c47900561dbc2ff87af0c2e18143b886190a0e04243cd879711ca316c60f84d91556194c1cd48e580da1ebc30b8bb30c1e11e43ca87990dfe144c5078619117e49fc5ff48bf8c1e1e543cc86ff0212075423c872f0ee217fc2fb85d7117e0744510915a91b300ac3cd8797131e260245fc61b0f361e641c1837f078a06f432647af8212075423c81d10f5e00ac3b78c51106f183c3ca87990dfe144c1788a0f18160c4439e856d17951ebe30787990f2a1944080876f0e6220fc628410988f220dc41d87af08f21dc441b81010d0200ac3ac88bd10760ac430787950f32042437f85130c2218242ff86190c2e307421d897f16fa00245079147181d22f66218617188d20de3b88479106e22f462186810cb619642098759188e187c5ef840d087a19b40b681ed24f522f63b88479106e1cbc30285ff0bee0e0c1bf837906e2186430b861b0a0e305c6238bdf0eb219742098423081e2c948d981710b2e2dd412d88af801204a404d80dc906f042441b847911061cc432e48838c1e1e543cc883fa2621bfa41bc60f0f2a1e6408486ff0a26104c207855f095d042623c8771106e104c207872f106e20ec930876f0bfe17dc2af85970212316c3ac883f0c32307c93b806c907f31443408658821318443cc87970c0a17fc30e861f183e2f9c2118171165e096c08481ac90770404327802a906f1e6c3cc85ad0ede00ac3ac87af0c32185c30d8c1d17ca05b445f83968f5f040434087990f2e1ebc30e861f18322f840b8839b104b096c26581ac8f5f04040158681142d16b65a28c510cba185c3ac8c5a88f311e48ad806d08be1e543cb860f0e9a1eba23cc7710c1e20dc23c85ad104a028462f883b17d20c440e8825703aa208241dcc4b0f361e6430285ff0c42187c30d8c210a0e317462984d90d021c2c55445ad88f21dc42ff85f72276) (ReplayFast.packedGroup 6 0x17440ab835117ce1c544048815103e0f343bd81d90b59086e08486090bfe0e7c219402f876a00ac23c834f0cc606a4084879b0f321e5c30485f70c9a00bc54f892f1326295c23a807711162182017c79b0f3219341da8479069e1a0419481090c221e5c30485ff005e290421983ad075218740038803149248ac35b89a6805f11e41a7868115c60ed401586630d0606a403683b902121e2c2a3802f0436248c62984010ee6158c3fc402f8f2e18242ff85f707ba0f7c1c8843314c625e4489847500ee00bc42a434f876a06a403683b906520424307879b0f321e5c3ca86090bfe2b4c54d892b05ae0d3c36f86ff078a1934529879d0a8e30e438a88110436108453e84330c3a0ffa210c483082e0f721a7c60902121e5c3cd83b503522a6c3cc8ad3005601b419484790bfe108430e8617086629f456d876f0dc20d3c55e891b21d6105c3ce8c18884304243cd879707060de41ff8a7d090a108401a841d03d62f740ed8962890b1e5c3cc879b15a600ac084862315b6193437083c5157910863cb879b12561e64569802b0c3210841d183c515562af42ea86e117ce06ac58644218c3200ac30787970f2a1e741e58b2924b620c447b874c87ff04243cd87970c1217fc21b8433073e0ea401a86190f3a175455543b5835201b419484790212183c3cd87990c1217fc21084330fca20fc311864d076a04041ff888114f6243c52f83c514de1b845f38b0d034612145fd488182122b6c3b788ed069d0ffe3cd87990f2a18142ff86ff010a0f142838a9914be2a1c20b86b318390ed61e78609021217fc219860f0f321e5c3ca86050c9e0ac433183ff0dfe02141e2850712e60ed45308a5d03921acc3a7888318b90ffe328864f0c1204242ff8433056223341ff8c5d184224fc5f443ff8c1e1e5c3ca83fe907f1f9430481090bfe108421984790c2e20fc340864f05622204448c92324b5220623c883f0d02185c3278609021217fc210843305621ac4036860f0f321e5c3ca86ff010a1c5c28988bd0e9a2204629483f907e1f940d488ec907f040430b87e50c1204242ff8421086606a403684790f361e6441f925b11222336084876f0e622b6c200483f8202185c30481090bfe10cc3cd85f7010a164c41f8c1918a6105c3988a74907f17fc08485f7010a164c30787950f321bfc080860908661e6c41f8731112330841a78932907f1e6c4488a928fcb01b408484790fca02144758c3718821d6461e8617107e30e2448c3c511211f9623c8109187e233430b8c390d0204043f2891b8c2e1e543cb860f0e9e11e40848c390352465c0f6819b17e20c5c45048cd82120ca45ee8421182a1e6c3cc8944884301b419481090f361e6430c861d084223345ee8c39187a1d6462088eb187e1c2c4a8892891d71e543cb860f0e9a157c08487990dfe021428984af186d233621081010c3a06a40368479119a220c4768c5c91071dbc3988c5b010a220c62348cd88f20ca403681a90c32187421088cd0eb223b45f4919703da18443cd87990c0a17fc0cd8bfd034a24a491d86b30d6a317c48d88eb010a44d428548ed8f2a1e5c307896e919b0424307879b0f2e1e541bf837917c2313c3ac8c530e9e44ec18b8c0b052a22841338bf513721216212819a8843187430c81a9021211e430787970f2a1a043278c39189e1d6462983ff8e9a157c20041a980da11e421e842112c206a4466839f079106a64b084210c3a06a423c8485087a01b419488ed235e0f241cf83a7074625c41ff88f712f90ffe307879b0f2e1e543a6895707fe29dc4c681fd244e1acc552495782021e6c3b8895714e925f6308800692e318443cd890f07fe248447b800691db2584210861d0c3211e40d4844b087a01b4194879b0f322cf45a88b5707920e8c4768aea92c3108423c81a9087a01b43cd8797005619848d783c9073e0e9c53e83ff159223dc8c548fb963206ac57348f78212183c3cb87950bfe17dc25d89190b2a04443a745d58f2e1e643cd8ad3189e2ca441886b72456273a210c4210c1210f4036860507f60f22210c609021217fc21981a900da0ca423c879b0f32189430b864d079e1754466844b08821124242843d07060dfc1bc83710842213c5eb44218c1204242ff84330f3623dc210890f1236105c47d48f7909e183c3cb8795183a1d6461091af24fa1d32210c79b0c1218142ff85f711ee299c4be8417084123de3cd87990f1616ac47d841714f61dc416b854315ca23da47dcc1d0ee21ae446cc65502e117562258485087a1e6c3cb86090c0a17fc2fb802b11b219844958a7d082e2f64210cb4315f6068c0fe8bec835311e421e806d06520424308860f0f361e643cb87950c1217fc2fb837f06f22b7c5ee88fb005619842ea8ad312560f241e789510866305453e8423164606a461c8617187a2c0c0d18bf1033a107c55586b709b2138c4e78c3716e60a54915922d0482131c3a78598883f04248fa8c1483531e6c3cb8609021217fc2198a7d083e10843cc8ad305ae18940d4862323ea1ac43cb87990f362b4c015878b155606b42a1825b0ffe17bc40987130ef205c40ec83cc92a3042430c8c3903562c0a47dc10906522f7421e806d08f21e6c3cc88fb0c32187461c8c3d0d020f241d18b0311db06ac476892891f711e408486090bfe10cc47d88cd8cc2233247dc1090652))) (q (ReplayFast.packedGroup 6 0x17fc39785f70b2605ec5d1806d07161e6c3cc87970f161a040808905158e2b243b787730eea1d743ac875b095a150c003863312060b5c25788b10e26144c0ac8813102a46bc3ff83cd087a105410c848e855f2e8c15783290c1217fc21b8ba3080a076420e84ad069f00bc26587e310162cb426e8b1086530e0c1bf837906e2447459242af8c1217fc21b8ba30f361e5c1c1837f06f20dc42b48c43164a1074158873114fa1a042018c45087a267210dc417182d06fe21e9131235d05ee3cd879907060dfc8dc800b14a2293c0e38629120d042645681d281ef28bc07b88b2805f04240bd879b0f2a00bc33a81bf169611ac905867a837f00bc084817b21e611fa0bdc1bf0f2a183c3cb874f02f61e6c3ca802f16ba19da0dfc17b0f361e540178677040a43cc1a78a3882f705ec08486090bfe1cbc0df916b0016078c15781d0837f0e0c01790f306fe05ec0df81bd001200041d6821b0e5e1e6c3ca8677040a01b433a81090c1e1e643cb86050bfe17dc1b8815506520f14326862308421c040428717058214243fe81ad123e09042a383fe88431e543cd802f0cea01b41e290f30212183c30285ff0bee0dfc1b882c90a5e108412a82590da216b61888599098d10861bf837105921e6c3cc864d06f2207414987bb17c22de46058265132d0ca60bd81bf001200041d6821b0e5e00bc879806d0212183c3cc87950c0a17fc2fb837f06f20dc437f83cb059246e430b8511053a131412a8593103a0ca42b4899717be311c1338c0886531e6c3cb89e713fa193c4fc41bf875a086c397802f21e60424308860f0f321e541c1837f06e20abc210800706521bfc1648737103a028412980a52456247c30b83ff037e151e3e588f486531844003872f0842086c157802f21e60dfc1b88329251e49a2194c60f005e43cc3088007065201b40848085123e1e6c3ca802f096f450433a43ad8e5e086c0bd800d055e00bc879838306fe18640df879b0f2a19dc10283ad17ea12a600e8b50875b1cbc21087ca855f05ec3cd8795005e19dc30881c900be240c003421b805e43cc1c1837f0c1204242ff84330c3206fc10d83a9075a1cbc036879b0f2a19dc308860f0f2e108400383cb06520abc0e487cb1796200c5f08af70ade1d6449242af805e18440bd80070f361e5433b867503a2240c1578056890b027c8a8447987060dfc8dc81c70f650f7e1ef8a7a884304243088919000d0ffe3cb82b114f21ccc387417b8f2a183c3cb817b0e9e0d3e18b88a1005e43cc5c7417b869e05ea1fac79b0f2e0fd21a7c34f0f2a1e6c0178675087a1a34203434f869e05ec25b81d90c3a0ffc20e8b2c87ff076430e8759083a0ffc008809b083f462c03643ff86e20de41bf8383162e07ac3cd8797053a2c4413783dd927a194c4e7434f8c4205ec0ecc38306fe0de41b8841d082e2c7a0bdc7950f3600bc46d8674805f1824302802f02f618fc0ec862107f50ca63cc87950c0a17dc1bf83710146028488f852e83b305ec017863f13e505ee01781a102120ca40bd81d502ee4a4a0bdc02f021218242ff838306fe05ec219916b0c3207640df417b82120ca461d802f03420d3c591817b17ba0ed60ed816c82f70424310861f0c3605ec60a8c3d1872108c34083b4869f01b401781090c1217dc1c1837f039e0f2423a842500ee016c00581bc86530ca430d8619005e06841c1837f06f20dc403683c9087a0d3c0e781ed07ba0ffc5eb914302d90ffe20b8acc87bb18645658c1a869f0ca430d802f00da0f240d0838306fe07540de834f02da2f8a1a7c43d0212186430b81a1084a0d3c5658c1c869f186c30c834f06fe0de41c1837102da2f5a1a7c609021217fc30c8433082e0ac41ee8663069d0f7630481090bfe1864219861b0c2e18443cd879706fe0de41da8a7d13ee1dc21a7c4170f321e5c4bc89770d66237a194c34f0c3e0ca21a7c02f021218242ff83290c4245ac0bd834f189a313c60c841712220ac41da87af11210d3e017832902f6182408485ff22d605dc310834f07ba306c20b83b507be189c25443df8f321e5c540865112950f761a7802f065205ec30481090bfe45ac0be81770c4218443cd87990f2e18141c1837f06f20dc4340806d076a105c20e88fd163e273c56986b7000e017c55580c30a210ed63cd87990f2e29f453d86b5135d0d3e30481090bfe0ca48b5862118aa1e6c60e8b0b0d02105c1ed8a3e865327cc01741d9821201b41e48425039d06a62b584ac8207302c2eb925a805f0424307879b0f3211e419483b500560d3c340802f0826194c0d4864d17c230e420b841d18322ca430e800d189e0ec426591b30d822de412d826709ee302c6218103013a095c629883724b506a61a7802f0ca611e41da802b0d0206a419481d9082e10741ee8be118322ca430e8c4f252a46cc8978b7887bb105c30c861717b2307457d841711da30840b88b070ede099c5f68c1f0bae2ffa0ecc3cf069e00bc3298479076a1a040d4806d0652042430787990f2e2f7461c86190c2e305461e841f073205c48d984d90d6e2dcc61b8a9f078a1f7a017c479069e1a04084879b0f3200bc61c86190c9a282460a402f88f20ed4015834f0cc61a0434281a900da0ca4084860f0f321e5c3ca878b0c1217dc017821b14c625e44898a8108ea0f1403c82d70dfe29c446786e10a7a) (q (ReplayFast.packedGroup 6 0x51c34f8bb280a723fc30485ff00a610ea1efc4130cb90c569448084843718cc55a865a820302141c6810084331e643cb84ab104a08ea062d1af0abe44c2042c085177601b41c583f504320ffc06242198c1217fc063c437001a10ca062c3f5174600bc3cc87970c0a17fc2fb80c7001a00240058509018a165410c821b224618142ff8509130a311c5e7856b14c9086e30285ff0a121e643cb837f06f21ac44c1829d14d60c5453442198f2e1e542ff85f7018a16543a883f5018e002c004800d010a2e8c01784170b42086c94e8bd90ad608640e4913b033e49745ff829f12d63072062c3f5018e003430285ff001214240058ba3005e1e6c3cb80c5119227944c281d9082e2dbc60e8bff04d20d3e4df864f138507663cc879714d629a447989aa818f0fd4036802f0f361e64304860507060de406381d903d623fc0ba864707f611fc1e441d987ea031c158806d07162e8c01781d9069e076c30a81d1062e1d2c10c83df083e2ef42b58bde87bf1e6c3cc83de883f00bc036838b0c2a1a7489d81d1062e47043518ba3083e15ac5df88a310ad0d3e158879912960d3c20fc06d071600bc89d861503a2302435182f10fc231221a7c79912960ac45d1806d071600bc89d861503a21a8c17883170e9608642b588f10fc22f420ecc38306fe0de41b88b2500da0e2c5d1802f0c2a074418b874b083e2c52063c06d174600bc3cd879707060dfc1bc8371083a0764592806911fe004c0a1834f165223ec06384210caa194c495442191c20e94471441f8ad608621fac41f174601b41c5802f0c1218142ff8421086e2c4c1fa841d0146026c23c83b7234a142a23ccb61174e0ac43cc86050bfe14245cc897f09b6144c53484790dc22ed2247c09700ad109626e84ac884301b41c5802f0c0a17fc1bf837906e244ec5c983f5236a48b45d38b610c2a105493686a30d3a46bc21282c51766142c14b881d09ba09a44cc43f5a27601b41bf8371114210845c791af08f20b141fa447f887a100c5d144798f321e548c3442180da0e2c20ac02f0c0a17dc1ff929f0c29050e034814287ff00bc4f843f5884a067a1d6c26909ba270a194c31703a1031601787990f2e18142ff837f06f20a74149869d018a20b218ac6b513550b5e3278651126905ee4d5864f137d051e036802f107903163cb87950b1e0c543a8408582f618242ff806d018a01a4219802f0f361e641c1837f0c8e1cbc5d185f705621dbc16b81bd028e2b6c0ec80850b26086c2b481e30431051e16b817b0c1217fc03680c500d210cc158876f0e5e17dc0a383f50b260214586801917f5051e16b817b0c1217fc03680c500d210cc15887750ee6197c017879b0f3219145d187970f160e0c1b885630ade1cc453e8a810cc61a0c330897914c6083403c83c500c6233c5388157028e14f43d242d782f618242ff806d018a01a421982b10ede00bc3cd87990c8a0f3c5d188a305ae213c5ec42b190760ac210cc79b0f2e08644a4895d0c9e256216bc2d7018a228c0bd86090bfe01b4034843317460dfc1bc832907ea105c56d80850bae086c5ff83ad183a0a5413389c887eb1e6c15883f507fe29d40e4866312e90b5e03680c500d200bc3cd87990c8a0f3c5d1856905ae02144278c1685af01b40628069005e1e6c3cc8645079e0b5a194c5ff00da0314034802f0f361e6432283cf0e5e17dc2c9808505af2b6c1cb8c1e843307543cd879721ee0fd20bdc7990f3600bc0628647070601b41bf817b037a01a410c90f3183505ee06288a302f608660628ba3005e1e6c3cc8645079e213a0bdc0c500da01a457d801917d9031603680c5010a05ec01780c7094a2e8c3cc879704320b5c3d68c5b082e1a7c45f86d285af0864062817b0f520b5c036838b005e43cc91482050c2a1a7c4ad42d7843203140bd802f018e2e8c3cc879718aa1f4434f86d31836132c20b8394855f004c0c442198eb200ac03680c5010a05ec5d18219055e1a043b78acf0cae107456d883116550abe03680c502f600bc06384a50e5e17fc2fb86d70e1618d48e686bb0342096c26582af181a029435685ad04ad0abe12d802f04d2099c5bd8be3001e062a10cc02f018e01b4042838b0f361e541bf837121e648a410286150cea1ab4161898b00561e643cb870b140a295c37383c5158105ee03680c5010a314410c8c4f0eb200ac3b7817a843301b4062838b020300bc8ea40c5855e04046218219174615a4036802f037e12b40628413082e132c4058c18818b310c0368ba3005e06fc256841309960edc062421980da46e40068009079630645bc851312fd05ee62690f324522fd410284a8820305ec0808218837f06fc200417b805e031c15785ff0e5e17dc2c98ba30c120e0c1bf800d001605ec23c8433038e15a4398821b0c55086610c832905ad0eb601787990f2e218a194cba300da00bc19484ad099612bc28991af087a10042098417076e306a194c79b0f2a19d421e840717450b5e5d1879b0f2a12dc6224219974615a45d34101805e031c1578ba300da0e2c3cd87970c0a0dfc10c85690e6a247c340922d02022dd43988a3514a60c448dc8c09235603bc45b823d0156221a10cc02f018e0abc2ff872f0bee164c036838b0f361e5c0bd82190d02001c0808905159249841788759188e281c14f8249129d086601780c7055e) (ReplayFast.packedGroup 6 0xc540f1842d0fe2261404a40f7810a051c01581d306e20de4036819f04960c6414f81cf03360c5430285ff07060dfc47f805302ea1f9c0f580092426011407b82970a1626143f886af0dbe02561bf8379052e2eec0ec9262805701b418a8085028e0e34304860507060de40fe8095000e03ec35686a10d4e00ac081810103a1040e036831503fa02140a3838d012a001c07d86ad0d421a9c01586090bfe17dc1258311033a165c0a186dc80572eec3cb86050bfe0dfc1bc800d0012002c2838985053a1fc408187590056270c3b78b8104de2f9a081cb57002e2c2a07dc06d010a051c1c68095000e0c545dd879b0f2e18142ff837f06f203ec36f869b0d4a040c00680090016484c2838297130a1fc40ec8c4713360d3c23f41d98f361e643cb878b0eb200ac4e18aab155e21fc3ba86810d0a0b540ad85490e2a20541e6826b04c62f52081c14701f61a9434d81fd00da02141c68095000e27b45dd87990f2e18142ff837f06f2040c1fa829507fe00440a180690a16067493283cb0742123c3ac83dd083e2a0435b81d8883f1e6c3cc8797083e1adc569865312cd0f763cd879707ba26ca247c37f06f20a545ab8b2d189e2c2c5f2899b010e06ac42343ff81f601b4042838d012a001c017879b0f321e5430486050bfe10ec20683ff0e0a0f2c0cb864707f5107e3cd879712aa194c55543ff828e0dfc08183f5005e1e6c3cc83830df60f140ce8645038d0fd60a386a50d362eec3cd87970c1218142ff88a30026003c88d83fb087626141e5851307ea1d644aa8aab0ca629aa1facc4716fa25fc60e4103828e1824302838306f2040647f81eb114605d41fd9267033903ee04a837f06e20b140ce80fb00da02140a3838d000e050c18a8bbb005e1e6c3cc86050bfe0e0c1bf83790d5e4a2c08082970a22040c00581c70fe219141e284c30abe163420482b10ede316c6088bd1075b0bd4473410380da050c04286090bfe0e0c1bc837108761f9c18c81d102ea07aa080c0850c1217fc1c1837906e2003c00481eb087607443f3831881f701b4042838d012a001c017810101f60034004925c81f70c5407d8bab14b62eea080c10100da02141c68095000e0c5430486050bfe228c005801301f610ec1fd840f0796157c28984af24c2311207bc009009e12da04ac6050bee0fd425281030a5e040c00081fd00da0c5404281470c1217fc1bf837906e20f2c1e780950392093c18c89030222103c162819d034227b402b843b00d22ea45a38baa812b01b41e591af091e040c1fa84a5000207f404281470f321e5c2ff85f706fe0dc40e883ff0d5e02542af85970812041c162819d13da29b40b98b1d035902561fa8103083e12940a386af010a074424781fd094e01b418a8bbb0f2e0e0c1bc840f075a02548e984b7022e07ac45188b90ada03dc46a43ff805612940a38bbb0f2e17fc350809d01422404465824d048e467c3d187370dce2f445bf856d07fd123e0a38bbb0eb2123c3508bb2891f040c1fa84a5000207f40368bbb062a021430285ff0bee0dfc1b8848f0abe165c088810703a214bc16291af0796067420483cf03420ac439989ed14da228c2a3448f82060fd400081fd00da0214304838306fe0dc4207854305e2072448182c5033a068424784a50bee181429783cb079e051c3578bbb062a18242ff80fb08761cc4034854797522d1c62b80e11819150e0a38085081e0fd4081841f094a1abc0fe84a700da0c545dd879b07060de40e8809523a6045c25b81eb01f6228c3998731165628ac45288b91032047c50144b7810a00bc1f081e324b9107e252806d062a02142ff85f706f20dc404d83190b2e074420781d508262eac20f8b451751107e25285f70c0a14bc1e583cf00d20e5c5cc4103828e2eec34d81030eb22eca1efcbbb0eb212940008085005e18142ff837f06f20a5c28583df17ca266c20f841308fe44e459684a983b605c223fc4a5183a26141cd441f8c0a17fc28580011776021401785f70562103c1db87330b2e04444c289a087bf01b418a8c55005e107c0c64103828e1a6c2eb83f5094a000403683150f2e18142ff837f06f2040c62a83df013603bc5be82970a161084083811103a211e44cd841f83c6107c5968413084624b460e4479938621cc056889e88430dfc0a3869b06f2175c14b8b7d00da0c5462a8001177602143cb840f08260ffc39a841f1336270c43989a3015a240c44f441f805e228c0c68c4f03aa2d121ffcaa7139602bc44243df981e12945dd87970bfe17dc1bc837106322f3c2cb856d05ea28ba081c5d707ea129404285ff0bee0de41b8810301360c642cb81d1081e07541ef43ad8f361e5c4b441038056051c34d85d707ea129400081fd00da0c543cd87970c0a17fc1bf8379052e142c05d8c0d16da0ffc26e826f15562f5434088a3020502ee30285ff094a142c03683150f2e02ec1d68b7a817701b4017879b0f2e18241c1837f06f20dc41ff826904ce2d94451818d16f2078c3408097017621721ffc6050bfe1294285879b0f2e270c4e7898509ba1a040348b7887eb01b40a383f50d4a2e9a1fac14717761e5c1bf837906e20fd4624869f0d5a027c051829718b630445bf831917a21d6413482f513450fd618a8bab177600bc3cd87990f521dbc015883b0eb20fd4621864500d20f3c1cb8c1687eb)))) (q (q (ReplayFast.packedGroup 6 0x1cd23f2c1d103a607840ee87e383f602123f0ce4b1c8a111472347d183660b840ce47cb8392460239ac1b3039e074490b826303f60b6c39a456783c6159a1ffc49507fe073c0ee919a8acf073c0e882190acd1eee1dd84ae8f6717c421d47af86c60d640e947ad8ab215541a347a986b60d4c0e947a586c618a23d1c7510eaa1a743b5479d8026188436e818d03120744196870e8f370ccc0e847998bd21e5e1af87808ee31dc420647958cea1e2e33e822523351e262ed80950a9a152c1a3477b811a178c1a3854b01291dc60098621125a103c92885530bba16c424980948eb7103439bd15b0df70f248d785d78bb6175a368c419072d159e00581e30ace1b4437d818c8e6b0cb404247338eb21b0238bd1db0ec11c4e2b484ac8df70cb437d470f83a2073c1aa86fb84420212373c5c101bd1b862de80de8dbb063417181888daf0f6c1cb46d183c6002c2b382e303191a3624f86968cf7082c0cf4663a1060f5483c46518b72025221cc49108e910d621c85fd086918d62f487828c570f541cb46298bd24952313c5dd0bc61322306c1fd0ac7158c07c46098b162f0a302c1d3065e073a2ffc1f1045e066a2fbc1ff039d175e2a681028bab112c20345d183fe49b22d6c30503a1168621583e5012916560e985638336073c1a982dd096d151e0e984b7039d150e1ae85178bce055226ac35702a9133e2f585ed0cf912de113832f0109129e16e8084891f138c1cc447f8366192a23cc16502be10860fe807a883f141c10b8508882b1ab426243ff892a19c4112869687eb07fc0cf43df893e1a421eec5e7029d0f362a583c38bc602521d0c6770cfa28cc0cd43878d56095a087c3570bc2043c0a843838452249a1bfc28304a50de6355825486e3026411181ce869f1bdc88043498a9e1caa18ac2eb0ff50b562f2835f0dfa1e02012c025007d0ac619e8764853708c404c429980120352135c55d0e59098e30d818684bf0fbc325424b8b16103a10cc1cf06aa0742107c5b30b72131a0ecc05f00b208a404b415381ba035c172915c828f06dc15c819c805700ac8f7414380564482090c02b17dd040e0158120811b00ac04641018056463207dc02b234103de0158800819300ac8d4409580561832042c02b070d01b614d8373053101a619b8297014204f2017c519078500ae042802b132a2e9c015802f010a0e3430a86a3176a0324015802f010a0e3430a869d00da0c54397879b0f32025462a929b00d21d2c0e881d303aa07b407b885f0c8e228c0d0816d17c903de0428b45082623942064069805600bc042838d0c2a1a74036831518aa456c207843d082601a462780ef968a07540e780bb83da465a034c02b005e02141c686150d3a01b43cd87990c8a01a41e791c4812b00bc042838d0056185450e806d012a02ec5f580ef01f2117c3a5915a81df025405d8b41002e2be205dc06d062a2eac05d82f101de1354267879700561e543a8855f00da0c5404281d303da0744064802f071a18543cc878b0bee0e0c1b884af01ee144c28b8153041a46bc07d843d0636097c89386b70cda19bc46e86830d0a0d240ab846e81f700ac34e80950f321e5411d829f0dce1b940ce878913a503be3cb802b0f2a02ec178916d0ea102ee042802b071a105405d809506e20dfc015802f010a0e3430a86a3058a03bc3a5915b01f610f450e8b8f033e07b411f86e70cdd03ee0368315175503be0368315175600ac0368085071a03bc20a91ae81df1e5c01587950ea2157c0e981ed087a08fc33786e7095d032601580850f2e1e542c883170ea102ee3cc8797047a12ac35b8a0c812b0214015838d005e4582029c55f087a456a015c147010a0e342ff85f707060dc40368315005602543568053041a073c0e9925f049e165c077840e80a7051c04a86ad010a01b41c685ff0bee117c8ad840d1202165c003831100a6074204ac02b012a03ec064806d017601a41c1802f0f361e641bf8647037a2eec18a837101ee083440381cf003a27745fd876f056103de0368085018b117c062915a8177032404a84a5028e03ec35780bb00562eec04287990f2e083c92d868101ee1ccc398823d104a12b2064c095094a051c07d86af06fe00ac1b882c301762eec03683150f321e5c62b880d17ee03248898733140a1b8410c40fb828e1a6c5dd80fb0eb2040207dc0fb020300ac43b40fb80562eec0368315010a0e0c1b880fb03aa1974209840f081a157c22f88e7041a0bc40e940fb805601b418a808517760e0c1b881d1039e0bc410688e708be157c8ad40bb805602ec5f540f7923a196205dc01915f102560368085012a117c0a3928b174d0256015806d062a02141c6838306f20dc410681cf03a60c6404a80bb0fce03be0298006817700ac8948bf2812b028c5d3402b810a051c5dd838d0f2e18142ff837f06f20dc401581d3033e092c18c80f7000e46ac52180a301361a6c14b850b01de02546048c4716ea1d641348478812b02140a3802b039e074c036819f04960e3407b800706e20de418c80a3021620e40888095070607ac451819b14861bec1e583cf0c0a0dfc04d80ef0bfe1a6c285829703420c541ef8421017630345a38c0a812b01b4015819f028e02140e9824b071a03dc0038a4306e20de418c8111081e18141bf809b01de17fc051869b0a160a5c36f829f039e) (q (ReplayFast.packedGroup 6 0x75453a819d2202066c1ad82c506f629ec1e483e90c7e025c02e85bd0b86270c32a89aa94af295c6fa82651c9929ee1e2864d092a19c434a494982de252452b8e4c94f30e44311839114ea29c65388a77882a070c2d8851094e30294307825512ba0d4c15a8a630c02182c538463f8a4618fa53ac51d07d60f2a538c5230a3a18fe59b80948c77183c29383cb235e238431d863f07d61c0c37f819b057e19cc2f4863508ea092c217858b0a22130231ec60f033a067c31e87030e021494537c3630f0529b62da86c494d707fc3024a69814a070c90c84c694c70bf453181f10109299e1ea8c9494cb125c23b4a6385fa073c0ef8084934f1db4380495792ae378c71a82690c1e269c3998e36946702945194a6184ce236252ecb491cde296e0ff859494af099c1378de694a3099c51b4a4f9c1226244f44a4591be391a316c16f073218b435f4a4383fe455a51bca3702dd290630787030e0215442f2852c947f104c51cd16d081d28de0d0921b047528d61c8862294670af412a4987930e1092517c223041928ae6ff8a238032320a510c61123d1287e0108e04943b029412a49958c1e26542c5915b11b617a423b4a178a3a0f2a507c40f0fce092c2af8e151c6e239c17882f512ba38a2506c0211cbd282613788d8940f087c1064a058b6216e42074401882e1002501ce0f09b238224eec4cb16aa138c4ee4a01813e377a4ffc00901b527f62298429081927e62ed853293ef0c4c4ae49f39c12162c70948a7a3f6229a1e6c58b04960f348ad49ed8b6202524f4c8df1c0d229e91183988a1f0c44453450d8a1e17ec28649e7862e1d5246cc39b11b21b023ddc569082e10043dd839693cb0f4c1cc49df8ad244124eec16302c2036459949d38d7e2726289829f13631c2438149a78efe26524d1c29f0eda1c1a4d0c1e50b592676217809493370bd411e499988ba1d6a4cbcdef09c639ea4cac58b049610bc8854993a2ba457c2a883c6931f03548b180dc931b45b48ad498b89b2136c6fa4989895a261e1cd855f0826103a4c2c4e304de0e6c20980b9236604740ea805e9307077c0fa81ce9303004c900485d86a621722f7c47d0bdd207e310881e8f130e243c4477b87121dea2d0c3e30b4125162488944927f1a7c49f44a78142129a4bec1fb03350dc647683708b2b16540cf425f8c32097a4bcc1f1148d01a6060806892ef18745e4481788f6205a38ac5490e291d862d7876092eb187400885052325070e35692748383070c1bd81c0908f007c42342478002091a272c00909c91836306867a88ff186c23f49738d4645621bfc6a106fd25c60ff867c92670d64499496f86ba23c218ac559062909ae176826a8f5b0e243d6434f8a9e0d3a14dc4a3053510560528414856316fc15849698ab6492a4b1c6ad22652586310925092bb1ab487843458b7a0d120a0c5c30281256e1ed83988fc706740cf81b1035e1f8a4acc39b0826103c4abc8df1c5d254619e894f8b761d924a5c1ff1d1125260b7826704ca37d24a2c5fd0c06124c1d983b10c3a142a49fc4f5098a00048c9459d85fa23322cdc59d0be2166a49ac6a10db124ce3a4892f8bbe1e0a38ac2d90e291ede81b87b6925b0dbc1be82c48c531d4c3a886a30c5124ae3528527099124a6232915a8ddf1dbc37749278c2e1c64322492383fe066a48fc6170e32191a48ec5690809246e0ea81d08f8307b40e942f98f821f4c17c44118d3a1d520a4d20502910ace208921505652466216800d0dc6103c41281010765244616d82c8921f14644f149078b16092c26085b9120b20ec04a4903843e07aa480c5b7027923fe8fd91ae91f723ec76584db202d23f614e825291f7136426e8ec091ef0bf40e847ff91c21ffa47ac5db0a5923ce0fe819a91e3179c0a845ef8a76173c2f748ed84520262475c5570a0d13fe27d84ff0129238e10281d291c30f2c24991ae91bb03b42a885570981236e207849122b5129e188800f0502094412b860f24be07440c5821f06b607842534025804a02d246ac31103a1233e1c689de919b08040f980849197003452248c9814222fe12b82db04b122f613288b982e208f40ea82f103a122de1f29192879b1244354820f0d522f0c1e684c69167149c8d7434787120d1a458c369061e1ebc3d148a587ce186432448a383da1ec2450c77f0ce9227e14191d891230bc411e488b83fe19e2443c4db095922160b2815f08be01f2441c7190da922063ac865c828b048c0a292050f811d86195876090ef185c38c864a90c707540b848618d42095242fc2e305b60672013c0b7004e0e6242ec08505fe0b1242bc1130d8716dc06f45358c8e19242ac82e70d861ca4353829681e7087424680f28a6314d42f9853090ab0b7411081970389211e00e9168907f15b4256483b8aa6152c1e548398e0e1c04290872c848f183c123818c83d317c42fe847483cf079c0f48084906f0d7c2f286fd0f0920b6103807b06ba067a412c45f0819207e1c583c50ef649442dc83468d1b1a348c186968d331a648c1919a903b0f248d7854d07f52066232840c902b153c39248138942025a408c4950d2120360ce835b05b600aa403c6210315200e0f181d090031c443b585f10b6a1e143aa47ff87f60f2a3f0c7e10ffe112c226907e8fff423c22390848ff716d43b247f185be067239ac1f10392) (ReplayFast.packedGroup 6 0x6c5524ab5813a28e455780a10036332c5338cb6956706844794aa788262a9a557c01b19852aae0ea8aa986260742552ccbf193a28a466142cb814a0b2c7be82cb014a2a4e00d8cc4950700044c24933882603ba3cfc4e307350f863cf875285970f8430e82cb1ed60b2c04e898909b63a7a165c3e112660b2a51ac3d70356242211cc2390cb5228615e87028f17185c3bf878b114124ce30e8617146a456c206841315262a942af8f711ee62d1434081d5095e07444998a82954b28d420684291537185c1028983233619e2549ca77081a104c04e85a71d4928d630e843d08ca28d47b9861d0c2e02843078f711e3a1a048cb81ed0cd21db454184af113200842af8f791e8e1d54124819e9507183c28985191eee1bfc3838709057a18c40d28f46946b027430b8465087a2a0451a8ea507a6465c5a381ed034206940cd8e98946b027475343e1859602741f08a9b153e103c2af8a8308ca10f40008a35154a429c86790d3095a132c5498aa7879e0ec2552ca711d3d2a7e216862295370f8430c8f6b013a2a047818a9989b22622549d197168e07b40d081a50356066c68343e1813a0f8451cc01b19390f861f08a391523006c6654a3989ba188c2168a3895071b8c31143e187c22a0a543c205039d2a0e30c8a79803632fa1f0ca81013a262426c8ea8859702941f0901d014a0b2a1f0c3e114f21874806809d1d862a0626d898894f30f8430e861714f23cca53dc36102a129e604e8a7909b63a5a53cc9e51e7529de26d898c87c302741f08a351e663cfc74b842d14e3103c534c55f08490f8630c8f33013a186447d8f3f130e3a5a018c0a51c120f84018861d1c0500c601880a1013a37ec7038e0f1bbe299e26e81a887c302947048031013a0f844f44a0387a605b42d388f78ca618ca018c0310c3a380c0528e09013a26241f0c4db1bbd00c6533809d0062028400083e106e6280a1f0c8f707c1299e47b80a5013a02840188e03085a0004371894514c607621f0c0310142027400083e11407265c025805f085a380a1f0ca63053a299c1f081650452280a533c0311c05280e3078a67010a280c1294a63827a01545314a67860e0212025c13d0096298e2db840e91ef079447b499780ae016c2e0813c848b09144b68996949f06940d18c94948b04a406b484f909e0254228840c944317f42dc81d8941f183c183825914070d6c0e949f9a2b610342ed85b30b2d26f622d884e9013015c541805e80632024018484b8036320a404c9bd109618448ee880893e70b944cac55122b92026404899493bb05840b28056938b0f4c53349c1865a258a4deca03132926de20685dd0b2d26960da8084866b0af40cc424580da091442f81d1066a0a724cec5fd08ed26564ca8e0e932f027442f8294932b37f412d88d892db0cd419681d09097029404f806c8dfb0d6c0154031945600c430886fd23d2280a411c52908e91bf61c886231012199c37e8a791046277452b884b112207424acc36d06f606d494148099012399c2718dea929310cc0ec484b83be25241b5884a92af0d8c380494983ca077c11d8085053e07ec0cf48c794d607fc4c1819f03a621be1a98084909f10a44ce480980362022425c1e50476021414f924e904739342718de6901332042718c988dfb38d42718de28ccf262c4cb4031949e2884018466186a60d4231fc36906ea0dcc16281c7033918ee307863a8bb30cc409e45cd8bfa07a440e40318062293c5158a790bb237f452b85cc8c77147441d84c48bb328ac52780310722188c53a863f0bb2295c1c8839b082625240b881a10c75176659d89590eb610242ec463f872229c2018ca4f144200c231ec3d5109d17665078e348a23105c5b443c3a2b6236c1e14031945600c4527435186aa067a0a4c5f10be61442073c5fd0c061442018c03101ce295c2ec40e781ce18f2018c0310722183c052895d04aa0ad453b83530c0e298a018c60f0062180c2f9854b029237f452b835108ee1984263863f0b99198652b84bb22b6173231fc4a50b1629b44e18e0f0eb227ca1a8c0310a9615440a48dfd14ae153430183910c4621bc4d28b3f012e212c0168c82829300c4303860f014a257412a82b506a6298a018c3910c7e00c41a8863d14ae052429985f10bea17942f18511138a26dc3308667137e49344b6463d9c6a378c71482690d821d6446f8e37132a38ba1a8c031072218fc31180e706a214cc2f285e30cea18e40ce45cd91be23647384351853e295c29985db0bc6456c31e40e79c6a378c714826904760a7c1fa4031872218fc311862500620d446fe80e70b99176646c8e0e8293236474440e794ae149436f860f0a86039c1a786fd029217f41078477081a27a20a4c3910a22231c43789c1138a1c542ec814886a30e4431f86230c4a197c4ab835107e91df61b0815486a3295c1c8829f0a86039c1a88511140a18f611d8a4486a31bf4463886f138a17643be40318722188c31280a3097612cc0a383dd0062208c4ac8a57137a231c43783510b9b18f44ca89e886a3173436f834f0dfa27044e2871502930d440a48808904700044ab8e0f130a28023bec6df069e1bf44e089c50e2a0d44411877c92af255c714463f8c1e28cc4fc8a688c77075452b819b14ea18ec307863f235e238453d805d14fb088c04b4a7b81f613042de85108c7f))) (q (ReplayFast.packedGroup 6 0x844c38b24963328e426d89e516312d565aa80a11bf6158c78c4b559e8a158c7004b518ac63a625a5d09b01423fca5a4c35702a12d0e0ed91b2963f108c1cd4ae3963e2b8c30d8b52968304e41988b3d867607421f0c61f0c1e16441948317081e07841f043ad8ada0eb258fcb1f167a00843108f470ac6007c7014b3d80422cf242dc8e3040a119442d4b3d95c6007c59dcf2f0ac637f2597cebf0ac6378a58fc02115c62c645a9861f07a60fc458f4b2d80ee2b7600f802115b92cae115919a965307fc0bbc1cf02ee066a571cae30c3a007c0108adf164b383c2b18f5295c7007c0108ae3164a158c7a98a611e8d2c967078a611c052b8e30b8ae316462c942b189dd1e8d2c964ee8e0296473d3c2b18e0a963f3d4c2b18b1d803e383a581c77f03fe0e82571c077003e2b766b085631b092b2626e911894cb00845324a9f846a29f607a80a694cb3b642b18df0946b007c6fd49dd87a6176621183968753157c1d4840e889b099c25443bf83fe29ac0e7819b044e07aa03bc0770c3a188430c801f07722a7c1df4077963e028c04f844d03c6200c03b842f839e10bc2ec8a62889b2c7c4ee80a51eb22c7c04f844d13ba02941dc801f0472158c51a8b03004222f47fc4a358042411a4eecb1f13ba027c0f1842f0146200c2ec81cf14c601de0f181cf013e10bc05188030bb21ef411182190c360294000856300ee456c2c5831906e625b40e2818493bb2c7c2268a6513ba28d4209809f014a0ee47b2801f0472158c3cf80211d9d29964ee8a3508262a443cf8a91013e00841dc801f0472158c56f8ebe93bb277400f83b904720efc2328205009a01fa4eec1cf040a28ba060c0c113ba0832060c1e30002088c11087bd018206124eec00103c627744bc8809018204cc0c281b10109298e3de822303c600044044a0980ee29f24fec4e31411236627188d892674a140e749098b22456a226c93313fa185c30f83b914c628d4214869114ca404c80a8681089a158c7fc8179038233a41eb81a7121111364fe89330c3e299480a86172026298c51a844d109529964fe861f14c628d420989330b4e185c30f8f3a94c7187c4998add2022185c30f8add20620ee400f8b23077d24ce4fe861f163e24cc51ac09f0772103c20683bf14c615fc0318a6492672b2458e89fd0c2e187c1dc84290d2228bc2b181c102f23dcc3408a35197d1136226893295932c7c04f861f15ba2b8c564804a9647104c2d34b2184ca05ba58fca2f0ac62b748d34b1d8c2e2c6600d8cc693fb0ee400f89fd04712c5e00d8cbc9307260c30b861f03fe2a0a217c001085e103c2db805e95370bc4239c55f08e61b023a4c46511c608148ad87490cf927f64fe8a9a945f007c42542498002078c4ee80a104920bf44cb87e3145d2c5678e80a11eb12c460f6926c95bb2c443108add14f12c4e0108f4696232b741dc801f077e10b453c4b0d9d2e0274798416b83aa05aa585c09b01423a6a463c8c703fe2c260cf82dd03352c0e7608adf1dc129b6536915a95f708b45414af79d5202747b24add95ee2b744c6861f15212bde00f8add15ee0f4c1f8843d0c3e383c2328fa7232e2d1c0f681a103362be60108f5295ef2b7430f861b1f421364256855f081e104c3158cc695bb0ee400f8adc95d70ae40cf4add877e2b8c56e4ae7834a2d1a572c3d31a292b8e30b8413072e0f541e98cc68ac711e40fe856314612b765a983bf082600c400d8add1996298626c8a6095bb4a3468c4acf85e2238a54dc46515352b361e98cf0931b13644c64a6d91c608140878082877f08e41df8a6d1593185c2068a93013e298c03b808f1506006c5714a838336067c16e81c694db0efc11c80311506006c2068465087a103c2af8ac9159a2b3c536809f1a8e344c6a59111232e0bc43e04a6d881a1194207855f15922b3422a8a6300ee023c34b8a6d1a962b7468c4a6d80da103c2af8ac9159a29b4133823b053e067c571c021197529b66898d171a2a328c125826f14da347456dc7590d02273a566c6191a46343469480a30496444466b82f51a592a0e566801b15062b6c04f8d4b15bf099c45c4adb95b6352c56eccb10146092c1328ce11336356a56dc001130a3272541cd131a32027c5418ca2959f35246ab8d170146092c1338cdf13363562566c40f0abe006c564ccf319de339c051824b19a20eb467b43bf84721034232843d081e157c56486170c3a2b3479983bf003634946938b47232e06840d281ed033633ea1dfc3bf095d2b3656482390c2e2d4c00d840d087a119466383d31992465c5a381ed034206940cd8cba959308e420684651592115400d840d087a103c2af80010c1e332425684cb095e144c28c8cbf0c320ec41e783f90ab2008466391970d022d1c0f6866903421db40cd86ff1a112b26207855f227e2a4211cc84b1c09041e11c839680970004207840d14c6125c04b81d906ea041c0254aa584ca266a531c001154a016e02d80590676298a563c2f501c12b0613480b6954b0004207810700b1299e17a911085971d644e14031814a00c41658aa514ce185c30e8f7d013a3dec5608e9f1ed62af47bf4ac19a3e28a46534abd89b6256a533c0a51efa027405082cb1ef63a7c78f8a671f052ae62b58886954b02945528a9291ef289447b8396956b0f542474aa5813a00c41658ab50c3a) (q (ReplayFast.packedGroup 6 0x2a5e1e58b97235d01de5bb8076872b12ac25685130abe0f2c20783cf08260e52531c2f1100509260f18803039e086412441058c3e04140508ebb09b2298c5b1861b1d6e26643ad8eb9087a28fa531c8df091d041630f8eed09b23ac40828de7110a12b4247855f0ad2105c54b8eee820b187c7768b6b0c363ba40318ba71dca26643ad8eeb020a10f45318d76957f1d5c55f4bf197e23f2404e8eb297eb18c44c44bf3937a16142bc884e97e3026c0508ee2952f183c18b83290ea6075454b4bef968a2f840b488b897db238c102846b0216020a531c42301dd26f68ad89bd081d04160f18803020a073a51fca3f01dd04160828a6297d70a7c12d823a97d3026c7104be788ba2664305881c8183078c10c80c1039d221622f88850eb51ef622e8999081a1804305816102ca1ef421d404b937a012a5ddc4db22aa2eea5f0cb470c624552463c16917c10efe00088c7238e0efa5f2c1a1168d1e2e22e8999235e182c2fc860713f21e2c2974bdf88262d12318c4cb0d022d1c318816f07261c2412d8bdf0cad2f8e2658681232e03bc0f68393039e18bc0ea8be18e1219645efc75703592f763ad8bdb8b2a2f6621e80ba9117231c22e83810d32222a5ebc3db17ab06ac5a34bd1884623c60ed8b44870b11ac4718385040a020c1ab88f0976304dc06c4a6d88ca29b24c1c031118e0efc4c18c2e972f0f3c21e862f0cd21c243b686fe972b1c0c5bec35f0c691bee20486fa8e6f0fac28ac5210795106e502890480ef37c4412845f0e6d00c620d80310c42145403b8b739eb202947b7407780ee106c01886210a2a3db458a856b16e6059c212898696e73d6404e8e9c96af3a8457b8a651d292d5679c80a51e612b765be80a516ad28e65d88e9a806301dc1dc8a3916aa02940508f391e6e3c5c2b58407080a111c20b841d00622b725aaca3908363cc251cc41b07722e5c1c88a39172a02945be8b73003e00c45a18d8e94732e5c30e839107722d545e88bd517ae15ac00f8031084a43f451c4bd797aa2e5c30e8b5517a201dc1dc8f8f04de137400f9119006236325eacb970c3a2d545e8809d00ee0f047504bd18142027403b8f291d2a3c8413784dd02e212b40ea856915523cb25aacb970c3a01dc20d86191ec22d541e08f5c96ab106c7b28bb11d364a5c0d2801f16a92ec604d8f1a975b0b843964ba9a126027c7744b978a2a29e25bacb750146029478d4515975214545ca80a5151a2a4a5cac41b162d2dee7b286171ec12d5e5be809f1d35145620d8b56891f123c04e80a11d69123e7e5809b1dc910fe21f80a3014a3f2a21fd08b01423fba20dc41b087e2dec31080771e6e123c4c38b610c32443c17881d303da3cec00f8dfd040a145479e4a9b9e72028c78b49c9861e074a487c60f221510fe20d8077087e188448783c11e6d243e21f841b091e01dc5ca86210836123c4c38f1701363a5c2128a9b0ad23d0a21fcb970782106c247860f087e261c26e8269084a2a6c48784ab0d7e08ec2b489c921812e5e03b841b0ff22e5a54dc26909ba183c2128a9b221d2e5e03b848f1ed92e567b687f98c423cda3f4c7e90ff12ab6556823a96f7123c53c4b799ede027c74e46939e9a027c74c441b95be106a28ac445232d13a674c809b1e31110e0ed8124887f3c7404d8e9c883722f4247807716f61a4c30e8f8f16f215ac2038405095a10fc221841b103614542749037175a2ec43ed4693891e2dec34980771eda3c742b58407080a12b421f84430836206c28a84e9206e2e5c5ca87da96f72dec04f8b7296f32de4349c09b16f517fe2ff8692918f231c1df4bcf8c3e3e3a5e5c61f17933e6404f8ea8978f3e3c30f8f3697872f0c30d861f1f412f0e79d86171e7d2efe79b861b1f152ef65de8f290c3e3c5a5dec0a317012eee26d8398976b3e540518f2497673e240518f2096df05640ad80b28e2b1c5490880e496a32d4404f8b6e877b0ef41cb4bab9d42027c7c44b999d4a026c79243c18ad6101c1e0881a971f3a8404d8f2096c33a5c04f8f3896a33a54597c0f501462dba532c4d90351123e5328ba9082e169c8b2848e94cb2ea420b801f165e186c532809f0b4e123c5d38b8e94cb169c5324b2f97522e64597809f174e2a4a597cba91732007c0108b2f16a229845b048d984d223625d4c02117512ab65568b20975301dc00f8e070ac63d2a5d3c4d911bd2e8e44888029733123c5c9c4170b4d2cb65148e98891f007c0108b250c2e2c8a03bc0770042007c5968a790c422cea03bcb93003e008430f861b00ee2c8c5a88b2507a6123a5c9cb2d16a52e3e30d8f9497033ce430f8f9896ff2dfc81a862121692dfe30f861d20212df67af809d1d452cb603b80a5162e01dc596801f0042076c5a8826502e12d4604f8b5114012dee74e861d1d512de6794861d1e392dd679180a11ebd2dce7cc861d1edd2dbe751809b1e4501de03b8a9296db363c0528d8696d3363c04f8d7296cb17ac0a84b619bde158c76b40438846076c0214987930e2d76310861d1e7d261e799861f1ee901de4c3807714f218845a94ae38efe1d5256ecd830c42362251ccd930c3a362203bcae3013a261c03b8a790c3a2b745ae801f004228e4592826f15912b8e5718b1696bb2b8c5abc01f00422d524c3cae3130e027458b4b1989b6136457b49879632185c51c84db003e) (ReplayFast.packedGroup 6 0x23fc7ad4a3984d2408a4fec01d1ccd23fe01f803111fe22f479a48ff807e00c430f8f8309c609a488c8ba31b1504162258aca80970694590403f8096041401f88d394721e2e04e80a11d2900fe025810515ba03d401f809d0f163a9430b8b57110a377c00b8c9c8f1700fc04e810518623a8404e810516be22146ef89991d4e00745ee8e98807f012c0828add007e3d8430b8af714ca3d74442806f9c02005c65e403f872200fc0b386250c4603d4025810515ba12945c88c311eba22143c58e0100de3d8a082c1051675053e00b8d10820b2eec08280a5029e221431ac6351c11053e0258c3102d1041607a80a9014e012c01f810513fa2dea082c4a500962e446188169110a26647008a6300df00745ee8f44807f01bc01f804b161a2b745858f1b013a0412037c0f5009600fc56e8b0d0c3e2bdc30d84a5072229945b6809d16ae14347528b5f110a26646ef8ea70d022214025803f15ba2c3430f8b190c3623fc21e845b08a2053c34888d300de465a5b6c04b007e2b74586861f16320e547ae403f807e2cee0258bbb16e9223e7b180a11e4d092679080a11eb9019678b80a11e6100fe054804b072203d40328bc30d62138c44784a5151a029c2868bbf11fe221422e845b029e2c8c30d8e0b0c36138c07a80a9049236445a0803e9647222c6fe488f96aa186c077cf61014a3e52032cbbb01dd00fe08f8423007e01944474a9f802e330a16cc01d1e9503be0258b5505b2138c02580ef11be05a2077c4e30152012c1c888850f7a298c6088f5f174a09243ad80ef16d9298e7b180a51f2d0b665aa861f170202947b241699eba02947c4404b953e012c16c81691732185c56f83bf9e52026c754416980960b640b48c31171d05a616c816901362d7c1c88a9f02ce1894311804b16a2298c4cc8ea682d30e4454f81670c4a188c02582d916a20efc793816914c63c821dfc04b17062a7c0b382d907220e144cc83bf1bf600742744a9f80960b645a887ab0c3e2a7c04d88d91d512a7e02582d916a21eac30f88d91e511eae74b809b1e2d18d600b8cc485b322f416c43d986c619cc31a42d99776012c54d861b176a0b645de431f9e4e028c7cb42d984d2138c88780b9016e0f641cd895b0d7e1b0418f85af05b2108c07287ab02490e4e29383ca809730c402541918152129454f40bb9a86005c738404b83220e4c02580bb0c36259459140bb81762b7c592cb3b1117005c65c40bb910a2c9405d842f802e332a05dc61712c9012e1c98885009603d41c8862501761ac431187bd085e23644454b69910a309a445c3910f7a2f845b48c0d01df108c07740bb83220e4c1c8888b0176187c3de8bae817702ec1c886250c4603d444284a50f16309a083c42303b6041a05dc3910c4a188c05d8a63914e2fbc45c841304b6298c206488b8c4a06441c9804b01ea1a4c5e58b2911152f2e3498be117962f3a5f0cf97013e3a9a5e7c3910c4a188c5b088b904b62f745e7809f17492f3e11a80a716be30443ad8a63887a2f8a0c8c19114c60e4c4428adf170a186c5e3419187220e4c53186b10c4a188c3de888500962f3c26c8191003a38325e7c8851401298e1c98a63110a2f1c30b8c1e978f00747054a63872622145318bc70c3e307a5e3c3910c4a188c25280f50f160e443128623110a2e140d2801d17ea38325c2c01d1bf9298e1c988850096280600e8a00885f03042174a01940238220c8c4ab0a260f2c8d783cf087a2d1c8cb81ed032204221c9c04b17560e4c0b38bc711b31364453439380962eac1c88f3715be3e3c30b88d91f163d2c1df8f8d17c21a044538bef09960e4c45c862f04b6231a46ccbab0c2e3e2c0d28be102ef3e3400e83851c0d012e07a839101522ffc5e78885185e138c13491190096186c21788d902ee30340f6843d14c6465c6b4801718ed298e07a80a9110a0e443de842f09c609a488c8d6b002e31e2217c1e3085e200a46cc8d91776298c6d148d989c63042025c4e304d2446435880a901ea08d41c888d9014e188c4428b851b0629d4025875a985f2f3c5ff8c2f02ce187c1c887bd17862ebe5d78f5317ba3e9a617cbcf17fe22f405d4b25964a185c7054c27a41a383205dcf2f17862e143ad89990b2a10f405d8f3c98230e6c1cc8413079e30442074bcf979e138c13491191836298c6c64c1d85e2443a5e7cbcf18352ffe07a82350152029c3078c2709c609a488c8c1d0c362a1414f82ab185e00744cd8bfe985f3e2c6c68f9103c6149c38381cf235e19cc0f6843d232e3e32613cc1d02ce187c5e38c21910a307e00e8e0e983b007460d8885117a37f260dc8bd1e6d2ffe4428b371c222ffc7094c19970a266479e4c17865a0a5a0f7c1ef232d30568d7843d1595304625d83ca94c7298c8874c0fa12a02747864c0d8c362fb68d783c9081a153424c83fa870b2fb41c24c0b8846359a4c8c991168d18b6271826f0c5930260d58b2081df10f40774c0592da217c1494bff8a4e241a5fec265194d11a62348459012918c62948469235d05a60b383910c4a188c20b81071172237c0b48630920f46bc470860f120d0f661ec84df0731241e22d890697f7388400b8ce0955b09945564bf98bce01f208ec11d01712fde23391ae972f16442074b7782c60ddc0b0837d052a03624f3c7a50b22279a5b5c6cf0e9d2d8e73286811cc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef604e8e988e973a9c04e8f628c173cac0508f66872b3cac04d8eaa8703310c775809b1fa1042626984cd08dd03060848bbb02122c140608381183200fc5138b0d0c163d041ca8f430deb15b459d460b807e00148b8869b1e863cfc303c56d227d0e060848bbb01821eaa1bec96d026e281406c40c182122c14060888506fa2e445dd803f0702090c04e8ea50722129407a803f0702090c5f6843d000a27e404e8ea7232e07b40cd81a1168e0f6c64e4381807e00041c887bd144e1d2c40691810366182c303924d033a062c323838105221bd4880478b83c229523a5c39101ea00fc5138bed08a21d2c0f6843d110a1ef43c58cc7110a005c705478ba32e309a3a5c59503a6073c302836f0c020c644cf874b081d0df61be8bbb0f150df65dd837c972337fc29ac01719750df61be84e8870320340d983770a6a062a1becbbb007e00045c8880d230206cc1b783810c160df40ce81ff0d2a289c32386f505892e4662288d307222f9c5cc8b9118812c160608109160a30fc6258c49094a28a401f8001189a2e64406918103662ffc30585f90c0e11e4926819d0c8e11d48d786f70a5d31368be8c44989704240608b05187e312451484e8989304240608b05151a30fe7a58bbb000200fc6018cc317ca2e447c58ba110192f967c68ba114b52c066a08b0114b52e4601f800107b62f945c8421b8d02086a139c69b187d05de2b684248183042413980c102ed2cce7b4809d1d5903064428bbb16660302623cb29013600746fd4b33813a2ca600e8dde818300fc5138bbb110a0e443de80011666030400e8e011ac22ca42118e1107361a6c26c8e0e966700fc0008b33084600741cd8de713162ca434d8df69667007459985671abd310e04e80a11d7130fe38c86d893f311744cc91af0c2a27e42fc8607253d30ee09781d882ef05dc084827317762e3c20b8c3b09b20efc61f8c42988b327404d8cb6988706fc2b48f2d01363ab2620cea701363c9a61fc005111130ee0bb81091776237c5c74191803a381a0bbc27302122a3401f8191187605dc61ecc031f2615b441f82f513360eb426588d10e7a096c7c78f910eae1a6c36d4c3b832200fc6018005000245c45948f9098073d7404e8ea08323136c0d481910fe720fc7c941918322136c0d480a901ea129401f80050722185444486ab0a1a300c2b384351b662d04211811f11551f3e35380a68ebb3fc404d8f0a897b078c0c64273897a2c1460c87ab097a2c340848b0507720e547a1856d075a0bd441f899b23fe2264070873f0e7a133416687730eba09cc28d87f30f9d0e5601f80050c2a1a7479f84d907292fae4fc91ae960b12f40848b051e6d2d3638c86fe960b105c0df856b0f5512f65dd8109987612f45f581091e7200fc0008f95160a221400b8e3d169a203261dcbeb23d5090e00081b3033a090c0c54c39802e38f261bc719031a254636c89510da930be1f48694985702144668c15861a072a582cb05101a3402608c303181b07940e54c078d4a289a5ffc1b312452fd67a28bef803232f25f5c4bf09792f8e13487328933126440e4bbf9e32006465b44bd821212f4618803f00022e847c58cc300323d2c406d1810366062c4068188977b217c0154bb39eaa2e9600c8ccc96fb1c0c37f8b7d235d12f66188f368213042425e8adc82132f8c5f58ba5007e2ecc0d08625072204245f38bbf110a2f0a084c03f176606845de8bef07ea07fc14f810897df47b486d4bbd8d022d1c5de83db1a792e965318f4d17de2e944cc917e97df2e943ad8885087a07bc7044bbd807e000420b8bbc97d712f45b04be3897e12f404f803f000a3a8420b8b51080a15bc4f88eac97bb0d643c24bdb8b7e10ea5d9c001031606240ce819b1722217c121835b17652f3e3ab914a9767301c01546358db61b4c1738348897b12f45d9863508be0f241e78397082620925e5c01d1c112f0e6a480171cf12efe5a383cf07b60f245828bda848f093412381e10fc52ef6615821a976712f4531cc311f11263650284c0897b2ecc4c68bbd007e001430a84bd235e11745314bbd976628fe0528a3e976712fc5de8c3117652ef601f80050c2a1aa425e869f182a3e4c7c78baf84d2266a5d1c29f23fd2e460c58beb03392d5e3ab8b569653444c15582f10476074c12d81ed21fe062a51fcc311eb926364c684bf807e289c25e84bf0796103c1e79280931b1a044c68a3f16512d5e12d86da96770bd44684b29807e2a5e0028614947f1aa425e869f079646bc1e7843d072e0e64334841709c6438c3b790e4931b1a942938a969307381447fc017198100fe018803f11fe2bdc74f809b1e3e260c7bf86171f0613645328b56930700c401f898d0722189431186b1147e3dec4c18031007e28fc7bd8391131a18943118f3511fe2bdc7c08bf50356330251fc031007e23fc57b8e9f01362a3478f498d806200fc47f8af71d3e026c78f861f1f0629947bd84d90c363dfc4c6843d147e3e045948b3a95ef3df404f8e9e91ff00c401f88ff15ee2e0e0508f1e95ef2bdc018803f170322f47ad4b7b94523dea57bc031007e3d6c79a8031007e23fc30f8f8304d22db426d8ba315ed2db678f80a31ef923fe01888ff007e02947be84db03522d5e4c48f7a9307260c59dca6d1e922c2e00e8e0495ef2c7c6c54acb907e3e1a47fc03f0062) (q (ReplayFast.packedGroup 6 0x1d2a05ac15b01692e865c88bb714aa136c01f89df1e6e2e842b38b1f1b192ede45e8a5497232a0452a4b5f8a961c0a5adc18b031a06c40f34b57857e081c0cf4b19963e36c2537c19f0e021c0c2f28a6e94ab29540708af98036311252ac07101c225fa500c64b045e1a524bfcf1f01363a7a332c01b19ed181e3328632849b007473440e192fe181c070860b01ea0934500497f81c23d5c010860781c201c47c340e181c2181c2b6803f000a221c2568899163214644618a5481c32be44bf8607007e038257cc56d227e25fc57c860681c315b417a80e1095a08fc2658b33003e0a7c34d8a311c212be617a823f003e0a7c5188e0e92ff2d5c57c82f50ada00fc070897f1ea92be62b6913f15f12d5e010860695f32be4303497f8d362d5c256473d8d361c64369460781ea0934038873d12fe181c81e807123ad181e038803f000a181c5ad88c31f052d6e17a8f8522263d2239ec24d00e21cf47ad4b5789962cce5ab823c8e7b01c42b682f5166600fc89f84ad099608f47c1873d04b61d5c36d869b1f092d5e5ab873c92ff0fd453581ff12fe074a500c1fd0c0a2802599c8d11f01280607c8a3112ff0d4c18c47bd802e329a3a5d1950955182e00f8e12849b001401f91490f7a00fc126874b12fe08d40388f851f22182c5658fa892ff1d2c11a8a8114a91d2e500803f0f7a093403880a1013a08d44bf874b091e3af45f88ac718851d2e04e82351d3e300c3a58acb888a2962563c44514e5093600283f5049a1852531c56d2189280611a897f11a625fc11a803f14022c643508a26940308d441f8b3292ff0284038897f1706006c65b497f940214644bf4a0189b601c456547bd94021ef404e8071147f008474f47bd8f7a28065408a0109b601c40108f870e263dea50fc7131e95285600e8a1e9403028426d8f19107e3d5a4fcc0211f0d279e4f3926c926717943b347758d361c645be477389420fea344c1a124711a1e0f6893286cb0d943c2446f8d0e1a243ba877308dd261622f8a76925b1e2c3c380848fe7451428d47798ad2285493846f58ad244fa300c56b20bd17e600b8cce897f494c36c43778f0a1d3207ecbcf0cad03060508f1880e301c425f80fc80e303f430080f500e203040b3803f000217e456386f506ee289c44286a1049e074c0e8821f041a0da40f589851f3117e607e80c10bf21bd207ec0fd147e1de23c6c26f0e651de65318005007e1bd48b08c310c0201c426d87f28deb1bd430047778bca1e0a3aed28503951bd603880a914f9180607e837716e917e601f8a27049a093c0ce928703a10dde5dd807082c323cc0d08b2081fb030445e807180e203f42528adc81fb01c456e8377151a03f4038803f133e300c4c4801d1632001430a88850d42380207ec07115ba01c41bb8a8d180600fc41e80f513f21d2c2fc8a5513122c6434e8beb1666116c2b68b910ede1d9c468860102c2057c178859701f917e60388a8d180600fc41e869b163226221bbc07111a50dbe1bb809d06dd0dde6f3809b1c2d0dbe0508de08213117c8d7407180e230c45d5888502122804349410980e203046188bab007e001430a8109097e08d436f85f9165e2d447cb8a3704ce1bd439782f50ede2e44468836f06ee05840af855f0ed20c6407e46f59f3a1a745e44109800a18545a8810905ea058c34d91111791058e7cd809f1d55042600281091f36027c4f88f148213001435291711f3901c60b180f50eba1294060803f000a2a3403882ab14c247fc30a810918421a745f5845f085f007470941099f1e1a747c9407182c62a3407a875d094a030401f80050f1a298437a8615125a2624217869d17d62ee421e845f1eae030437a8a370b2a098412e81ed0cda19bc3c986830d0a1ddc3bc810902ae05740388b5a885f00fc0608163151a1e3453080050c2a24b4442842f1c1d24b67c7869d18791e360b18a8d01ea1d7401f80050c2a1e34496869d16be3e9c5ff8f5096bf1294563c03f13f124b607a84a517d611747d5856d158d1e365f28f4a82c7058c6188b8f110a311a0b1c16309d22ffc1df4163807e001430a869d02c517e652d892d07e9058e3ae86df018213a46188b8f0bf231044c48a370996096c130825d0f1a2e440b1816101b22d7a5c8c75b0b2a2dde21e88a28f1b1b7c2fc8c4117721d6c2ca843d03da19bc336878d0eee1de43418685176e04222fcc99908ba0dbc2fc878112e11d765bb8a8d0eba3e443ae8b9117cf005c66649f9800a27e25c8c8851c212dde3ae83948f9f0fac39086448ebb030401f80050c2a1a6c3ae8a8d0f9e29846108f8e8f9f1d7401f80050c2a1a8c06087cf04ce2ffc4cd8f568f9f1d74546803f000a185434d84a5046a3e3c4c4869b1ea6132c07a869b0182059c01f80050f9e27e45bb875b0b2a10f40f68b911f4e2ec68cb8fa0972316540fd81f10eb6114422d8bb08ebb00fc00286150d361a8c0608b9117ce29843ae8885003a2fa25f3c0c1037e29845f64b91807e001430a869b0d462f9c0df8b91153200fc00286150d360efa5d8c1470e6e4574042809512da2ec25c8cb9117fe1d720dfc569037d2f9e5f68bff17cd06fe20b81be97ff29440604bed9e26026c7fb4be997d237d25cacb950dfd2f9e7e3809b1dbd2e4676a809b1f812c1638c89270c9608bc5ac4a559ece0274755499f9e8a) (ReplayFast.packedGroup 6 0x328c6738cf304d2327a651d0f31a3209bc65150f384ce09946584ae38d462b8a878c49107da0eca876c69f09ea057a875c37305c604fa0afc15f0989314612c82550cc20cb404246cd8d9a13120afc15f18a13b8e0af8ee2977b057c5de41f582be07d2328c15f0ca1408e0af9022859b057c166422582be0892817c15f205d0f0e0af83c298ab057c62a46fd82be1bf262bc15f18ad21be0af886e920b057c4824fdb82be3f6a427c15f109d2f3e0af8bce96b7057c5ad492d82be24b2123c15f048d20360af880c94b7057c52d4c2b82be30aa2b3c15f0acd1bee0af86fa88d3057c234441b82be106a5f9c15f17e5241e0af8906879b057c1e6499982be266227fc15f09fd1f8e0af87e29233057c48c459d82be1672253c15f094d079e0af81e690bb057c42e47e582be1f92466c15f1199175e0af85d6903f057c40f473582be1cd22a3c15f0a8d1c3e0af870e896f057c25b478982be1e223bdc15f0ef51e760af879c8b43057c2d0475b82be1d6a2cac15f0b291dc60af87708057057c015414382be050a090c15f0241040e0af8102811b057c046410182be0402872c15f236103de0af80f6812b057c04a408582be02124f6c15f235e177447084c50c7627b2871c04d11d943161c4861d11850abe31082aea183111445a43ab80020eaa5c5c6ad09f20a1436d4b37813a2dea577c6a30e05057e0af8b3682cb099c0b7415f82ca057c2108b8b00322bba857c6ab06260962847c31312c5225e2098960912b068c0b74867912a219c057889687570eac263507985e2239a833c3e70f71411e1c59160a06f0aac4b54b37966e005c577502fa046232c45b8094a04713f42808094a03b1a9c12a501785d6403611381c49fef1a848bb4ff38ede19a27f8c5b90a153fbe0d8819c9fc306c413a88069fbf178c29749358a0a187449a4fdb9f82067c1b080849f970a0c30f893499a31ab4052835719a1270615e89c114653f1e2ef81c29f871c443b585750b76379a395c72b069215542624fc1833a08840cf4fbd83f2066c11786789f6f1c443fd8eb90ec93ed633b84670f013c563c283250bca070a5e6c5510aae1312531c1b300d5152e1168098859b152c2dd809484e30b3411b82708a1314245e6850a8feb0c041c347db8fb63f8453190c28fb71f6c866856f1fc51f6e2b585691fd915c63ed87f50ae13c4e30b864a9e1b0eec2274eef86a60b22775c621031103fe2b580fe9dc723340fe82c10592167404e827d23113b3e0f181ca9d9716f42854ec1848202946f380d10231037e19b80de9d7b0cdc3704eb989e2316a4cac2df132921be16d886e948f07dc52346fd85b62aa437e9156827f035406d85bd027d3ade1c280069d6b1a8412b4eb380323512101ce1d1cd615bc73f41f5840607d2758ceb11d6615ac2b690ae9d6742e42b790ac9d633f7c7ee85691fb53a267448fbd1f6e15a47da4e89a05e15bc2b690269cdf0aec0a84e4d8c1a12544798695036a1a42482c90508ed392e18381fb03a5201e00988069c8b41042118da09c7b00040c646018c02419c7e1856f20a91806300856d0ad23f02300c6011f8d379e35680a5098d0f0e50283c29b671254338924c881316cc20485989b0f16cc2cc4d838506187c0c34d179a2e166a488c9631222257259ecb3d0225357e6ad9043208e13747684d5b9ab6470c76b4d5b89c6136c8324d598fba165a298d1e10a61345e2cb85b308190126114804903d53366050811319a30d7412c4b6583c2074250ec07b16ca01fa34bc6ad1439128e25186969933170c09f4c778d4e1aac3b44c5f8622072a62ec30706261e0262dc69f098d08961ad8225010931662ac87248787152c1e14c578b62152c2ed809498a331448c94c5591b646c48ad4c5385b60b8436a4c51876e175c2634c4f834205ba626c5e308e919468c983b30a961942625c3e923061912624c42d0765279e4f38908988f0a448ec4c4391b6170421d4c4180f2046a5adc00b16b527c61c689f0987f0e348b04bcf8c362f3a441c61711051cf630b873c8f17003c3c54c3d871e27c2519c6a5146524fe30e893e92ef1a7c4bb49bd85c606f2427c84f0b0e26f2613c1290225213e4de857b109d2a3e51888f301f211e41a98a8e87ff0ffc33b41f583ea0212610c22f0d31306616a83a0979300646974aeb994e003c675447983fa11e45758bc88457081423281cf0cf2103411591ca97ff127c8d649a591e611e45ab81b71349203630d880c97e30e345984beda2ba17ec09f4bcf800620325e4c8f303fa2d5c2a34b91871a45c25bdc38d000d220e34d888281c32f245e780e11722136c51483271f21038603880e112fe2f3c5bd4a77887a29da060c0c11e892fae7b080a11e492e0e5c18f5a97d3007c6ff4be5802e33625e7ca81179303840388af912fd2a46010897e94cb3d6c04e8e9e81c329945e48a91151a038401f8005064e13645e7460d88f218325e7d1a51f1d2f2601f80e115222a3400291711f212a46070803f000a46945328a9915212e8623c81fd01f223cc0e7830f036e12da532c07101c200fc0028bc91ef629945d04bc981c201c401f800515322e868d28f8281fb1a0407e862e9723038401f8a55800a45c2070c0e100e23e1c124c01b199d03860708ba114aa136c5c8871304912ee60108f44816b056405a4bb789b6))) (q (ReplayFast.packedGroup 6 0x41a46c2921f88320ef61de8402a0d30e3c7a683891e8e136c74c9069099622bc12d828505223d1445c8f2ea34f028435383112371407e2fa901ea28b0c4412850ed8ba6152c25083b2a06b0dcc0f2919480af04a402b4e9787ce186432287cf0e3a21a253dc45b08a2004481191a70b420eda524c1d10ea216fc4fa465187ce194244bc3cf112d28f603e8a7b00fd21fe30e90ec8b1f0e3c2c7800690b3076c51e451786c2145a3dbc7b71d523dd426d8f988f6f0b4c75184e31edd139e79f8f3104d23a5a169c4dd09b23a72071d1450f6902be05782d309ce1edc071402d949221fc016885895cb06ac572466387120e2c3314d0584ca09bc7b243d587120e2c68283d4a03f11843ca4acda06a3a6a1ead21b159a0f6c1ea901ea43733a480981a71ff146de1ae8084a0d346dc7a64d05a43641a4682521b834606946a84eed8312061c00782969dcf099c35e4ee19dce3bb426c8ee0a43316fc3b247438e861fea296c5f50c0614b262cc427012908be62c872509d6464a0dec64b045e06f2410c75710414856051801116f5484e27a8c5aa02f114458d46d98522085c62390170db148467fb92531f95257e12a8777a402258a380c95f232d0d66381870106b21dda900c32d0cc23f04900429982520a62905c4c9098e482629184ef012912de04e80110c420a0425b8254a40b10ac213845b0b42145404a478d89ba1e32900c85f0109446e34f87432235208641086daa2970f8c04a44938926128403e50f188aa1032328c61907960f248788619238d119e1e58fdf07910eae2f580790ef9056624d865082af187427a869f075e0eac8c940ff82b2055c07f445788ce115a504c5b90129125e24b8a088b7b16f42834861850a218271ec60f033a062c0cd914b031129067f7828104ae09544c78979019109ae1358a4098ef027c66248a18ade44123b4c35306ba044a396d15106c2044a1d0c20907420d7c0cf436387162f02192c1b1057206620cbc1ff064a0d8c63b8fef032e1e0c3bb87690be60af445092170e5a187c1418e3d1fed065e18983631fde07fc63b8325032e09ec4bc8084867b112c8cb419784a6095c0cb9200864b0d8c7f7821f010a0cf40e4802b18ee094c15e83250ea61da27f7c2b51fdd48060009224a3f74314561826aa37f1aac8df51f5800247be29391ed899213148d788e10bba16c441d809490df0cb443751e18bba124404a51db83ba1ebc04251d98ab21ca2617c64b185e191a8e9c22106f60db42a351c78bc619421c9c3e707252c1638c86170d362e541e28b04979f186c5e78614896f0d4c0c6818b05ba12da5afc55516bd47164a28b1aa38709a48e751c180e2462a8dfc3132373095c3d48258a3632b6458783e70bc6469a8d5c5eb119d0cc608d811506621b9a64cc6a10c3a1b6c1c48011013a3ad406e8333235632628d4c4230c55450e22592728f530b6c0e981d10f5200aa623c00f188d071617481c4916322c48a151a780220ecc8c984912045207e1e483cb0922207a89ac69d1079337603d913501052a8e55183d319b92a8e5518fe489ab045426a81188b1f490c2c78329062e0d1408c519583a2073c18683032329468618b88e2a33f169c1cb83db1a61461e307858d230e13228cac1f1010946462bb8c2ca31b13dc92151899f22149c7bd413b8276035a60cc1ff18320fd24f9c9f301ad461e307858d0786131a4f6c60f13da13225b5c58b098d0906307824116d5460e0e183c31bcd45fe20e8880a2ef028412b88c9005545b635591bf0dfa143a409c223102545ae11782dd0109458e3bf86768b9711f42e5515985d206f2185c30b0eaa0d7c12c51558c06153c1e58476a257177423a50e386320d540e7479ba06a3a62388c711067a1e6a786c61d0d3e300244dc3630f01210e42180ab007a00dc424484390ce210c01d889a978b13bc562886b0bf617c41e28bc518021a942994bc589de21ac56283c50bfa17ec30c83f8958b0ec41d780010c1e131a435c4c10986183c5e248698c3244ac45282eb0fbf2b1456c40f38a9a0252069c3330109022e07980d301151ee61978731861e021238bc69f09f21f7a2aec3ef0f7102c64618780815702ac43480ad126d02ae05880ab10d50bb6176855d22b9174e24e90e28b97173c78645a58f1e16942e587310e2d05162e98144811712340455151865a0d540424351831a062c1288351096d3bae009819b033a201c775914b86b62ef25fbd0f914ea02542918bf68e1f07743878184a28f13ac04a5143921249b42c883170c5144fe4bc808522770c343f24fe18f3a07844bc8e4b1fc2021289ac4970a9544ce2ac912f89260252894c529235d41a683481ab2001449e67c8d0704ce3392891cf8f1e6e099c7ae512184ce332a88fcf671e82099c7d6511b89621b6a884cd0d07a6343a572c1a519f60f4c67e4acd99d62b3467446638cc634345728d0e8cc7198c84dc3d707b641ca81ac2ab1d553b1e7b591911efd23ee7a48f550a323d3222bc45701291fbe47d9011206a138c76341238fde048a787c579081d3ba675d82651fa5087610e826504de426a10ecf0f04ce3ba2045c21d01150a5e1ba837b052d057e04f801109ee057a881d1af11c2177404a50ff8bc2179c0e150fd8622096259ec303167943de0ef81f1039519ae340866a867f170c19f813ca1e7) (q (ReplayFast.packedGroup 6 0x5ae0b5826708fa405432ac23b053e17260cf819d03da06844c891968b5706043078001202e1d6c22d92050836103c1d883e5078a15e407d8b9523f603620b5c16b08fb2b7c23e40778302186401880771dfd151600c8cc688fb060430e86191f42060430e8f53034a11f459083bf830218741df45099e52028c7cc447d834a060430e847d1f32027c5908ea8890f060430e80311f0511f60c0861d00623e0c50c8f8f133222143ad8fa71c1e10f40f744738c1e11cc256416b83021874018816b04ce3e0a0b5c1810c3a00c47c1823b22220a7c178819d03a206840b543dd87ba3f7209ec3c5027a178c21c43dd94b608d40c0861d0c3218840188aad146e099c23e821d1e22158c52b83dd0b2a07b40c0861d232e3c421eec1810c3a10f4225875b1e150cfe6f982d7802e32ba09ec18100020ec41e483cb107612cc2848a0503d102b64df889d015a21c2024c1810c4200fc19f82d7137e273c4d788710b561e3c32a815b0a8a24e419d8049027a04e4480884d006a2f144e384870fd226e216bc1810c4200fc30787930d0a1a0c408864f05ae26ac436833b009216ac0ad8545027a04e44808849006a13045e289ad0a5626a41ee85c90f422312408c793067e270c4d988730ca616a40ad8545127a0cec09e8139120200d45e289cb13761fa62e487e9102d0f7e1ef88110791405652d920d202905ee26e89e30d82144c1e5839f074605ea80ac5631c193c260c0842513c6157c289840f073e0f2a780c0311e123c044428df29fbb060430e88bd1db6099c30c8ed90e5a328266bcd0317f3005c71f497392e6144c4f141818302495c01f8b7f802e32fa4d8c56b0ba9200e26e87008d1b405430f90be830300fc2b18f47136249444d8803f0302492c92c8fdc8303335c025803f130e2dfc04f924b23ea09a466b862524ba0ff401f8031000a00047998f6b1d6e3dcc340910f05e2074c40181d103e610d46c481810d1a10744d74b7f99ae26c492e803f0062001400090a116fe404475b90b317f20bc440181d11b7e48be0ea9226a3eb26c49284cd7807e47d430d8f33136200fc5b9803f136247d430b8f7516f209bc45c49b1a4b6497450c89b119ae069491b803f245d48de04d80a124962c8492a4cd7936249749309263246e335c9255237807e026c78e4cd7807e109494b91b30ad2068c0ea923719ad498e8fa8617007e3dd2930ca1924b926c6930803f0c1e2c5478e89870136492c1698a8504d2470c255829f0d7e3ddc28989b0a4c3497401f803114323daa92ec03f24b9496601f925924bb496c4428f6ca4b700fc0188f6aa4b300fc0188f6b143200fc5bc4fdd8136027c7ee5257807e380a380c4ab0a260f2c8d783cf087a1c045a35255a4a200fc0189073110a41d401f8a1916292f7e0ea8bdea4a300fc5b94165834a0592925c03f1d39396600b8e58a46f0ca4696520186ae01ea8fac03f1ee1478691587e297f32dcc8878b788a5746bc5fc8a3c8423036c06c809b0a55043e8ad8211021e03e2500ca010c89476e1bd837303d646c687181d093e727cc06e51558ae60252497c41711be0e5c26583cf124d0d7e38c8b4d0e060d7c49746db84ce1cb22aac6d50db615549295109a40209624cbc68f0c8d1e0e3c186a30f0905461ae81508447087c1118996a137074c4d088cca05f1c6430b891f0c96127c1f9472d835605ba1a6c36d0e5902c61c680b0828b0d340a247158d621c52057c545015d15662ac915490cf07848ed40ab8156219a387c37b0e1d3b8e84d910899b30d6c771498d801240ba091c32b0245117622e898c9933141464c430986123362496c00f1259402630b90088533026c14c40578012015a8a2c0a122892d3634d8b4c9e1b13d47864b6b8d522daa8c3c619236143f605090fc926b0a1449a4c49801a3122204c5dd08112d9617e8b648487186c12147cf8c2e1f3a139c61704e51d0e1998742a26f1a948fa50878b6647822f6c0a3230d0d962f68364925b25e449646d38e321a6c30b86d3067209ca804c1b70e46191a1bbc389226d0c2e355830b06ed3c0e000865089270004041807d09263c0c919452d8a5a315a682c2050105124e2499236960f127491942ef83b62c1a0e3c1c703820b740cf406d80da0bba3e6c49508e91d8629080948e2b3b8426e84e320ed0bbe0e082ee89470aac38a405188fa421c0289008846308c425143bb9a0a3a6a18dcd350d0234ca17bc5cf077509c618d834304e208dc3e687d305ed048e3b085af024549160d28f7e9e0712741d94ec39eca0aac7d64a399e320aac795447d88fa09941338f0288fb28e476143bb8a760eec23e87f38fe61e9a5eecd6b0846395a519c5e517b91d3e3a985df0e9d24c690d8d25034a33ea2bcc5dd0af2114404a49278e7a24c44934789a416160c04a477b8ee2109c21587890ef6456a3bbca33057a1dda921c5db0a6617ec2cc5239a11e1bf44fb51778622497c8bb81d0a4570afc15c808493e727cc262476b84f209fc04245c3867e170c01c876aa38f162c20551338002471c1e5498d871a1a942938615120e2e548998573131944ce293845b22660f2a914c49b2359489e20e8b44a44b0f3c5a346578d02195a911c6a5099141a61c78f4d07123d1c1c58f490e960e3c7a683891e8e0e347a59069151a3c62834c3891e8e0e2c7a4838d1e96) (ReplayFast.packedGroup 6 0xc489c8c490dc6019650285530093118c04a403f815600c400083c92252168404a87dd081500c60c086210c32012479d803100920604310821f00ca2d5409082cb00621d6c21e888500920604310821f16aa05ac01f89871bfa200c0f7821c843f06040248621043e3ce40908049030218840b58031007e261c542910f02f60bc479782ab03a63d040f68527122a465a090c121009206043108f3c843f08d40b580a90092060430e862109ce05ac02481810c42087c0248b5d0301087e11e82f109ba2a8410f86c108e61d6481d40318092060431080311e69048602481810c4200c479a899900920604310812100ca0b2c5aa421d809206043108f2e824305ac02481810c3a188452d836f02423cfc54d8f2f09ba470c3898a851e8208747a1412194b608d40c0911702d602a4024861d0c4200fc1c08f391e5e139c4c3824513362a148878f4305560bc40908ae31e810e0650c836f933201243fc818082d701240c0862100622d843d58f3502d63cf44cc82cb94323cda0b5c1810c4201245b08b0d0c3a3cfc0188f350f56186479d816b14323cbc79b88850eb610f40f78dfc84df005c714424587ca285a10fc60f04d2137454289d313c5087614f897282f709a432a416b8302000432a86810e021adc35c84cb0c5e2a9c32b4049809205ac018817b14c90766230809482f701240b5803102f607647ad821d009200c410f8f49034a4a5a10fc21d006201240528f7d09ba0604137861d0c32188452d85630bfe09147c08e050d0226c421289bf07523dea10ec049090d076602481810c3200c47bf417b806205ac0248b82829f08b450e40ef81de053c4a986b912cd053e35b86b512a903be49e893b0d6624da03bc01d1e8901260248a5b0002001475b805b9456007429a404980ee027402480ef02d6016c00e88d31bbe28644428c0280b7053c02481a50302187400c817b079210f494b805b1f4d05ee9128cc880b71a1c8cb4049809205ac060804902d63d140c0861d009203bc02d817b013a03d42528a191daa10948d98aab0c0105ee50c905a80b701240c0861d1ea601240b5899f0092221402d80ef084a15b47ab414f8092060430c8f4f029e22140c08619178d053e0c086191f1603bc0b581810c3228645f540ef80ee02940248f4d00ee02948f540ab87ca145203bc04902d63d140b58bee80b7060430e86210c1e02748ab8aa90626087c106836906d60d6c47e4049830218743078621048a16540f881fb00b60dbc388804900ee0e040c0861907be05ac7cb8add02d6060430c826f01de2b6c7ce4077830218743078621048a16540f881fb00b60dbc3888049000202748e2856302f607b4055875b08b6106c03b814f05ae060430e8fa71f5609bc26e82ca829f1d6c21e81810c3a18640618f091761030e8cb8ea480ef1d6c21e83fd03da060430c861d0186053c784919700ed053e8cb8e828187060430e8f0112961e3474640ab815628640c0861d1f261e347c740ab94323a8202dc17b01ea060402d80a901560e7c1f183e5018605ac56e816b14323d7207dc2e90fe1030e2b1859503f607c40c086210c3a091430c80010eb616ac207863f0af203ec04281d923b502ae02d804902f603d42ca81fb03e20604310861d048a1864307800107960f242f180ab202e16ac20d863f08ce1e941d880850bf610b437d910b23b502ae2b1859502f6012402d83cb000206041e485e308720ec424b80c300b202ac21e816b080e04f2055c16b03021864055814f212a36d484581db244d053e2b5813d829e391a056c0ad213215bc84540ad8ad615b484840aba12615ac846405b809229f40bd404982f603d42ca81fb03e20604052809f0092405c3ad845d077e158c0c086190c42000404b863f010a476c216805a8093027c052817b0b2a07ec0c086210c3a09142b1861907be05ac09e91af07922c6c4598523097612cc28e839f102618fc3c2809501561c442e283bb030204f405280f50c320f7c7b1860f013e06041e491af097623741cf84b3009102ae307809f11ba029425280f502d6060430e861900021d343aa85c3039207640558ba9043a210c6db40ab9d3602ac0ed8db90d02076c056826f1b7504f604f8181027a0f2c470839f074644ac43543bf830218743ad845d0b16092c3d2842b121d0e060c0861d1f310dbe554831304a60ad415e9115010a1d8c4fa417b8b2a07b40c0861907be05ac1df83dd07020dbc447826f0b2a07b40c086210c3a09142b1816b08fa385c8cb843d089605ec3ad843e88fb0604310861d048a028c137816b03021cb40bd8d1286df0f742ca81ed0ac605ac1b7438187ba16540f6856302d611f41b7c36f0702465c21e844b0eb6123a23ec3dd0302188430e82450b2a07b41df861907be09bc05280a103021cb40bd8cda87bb05ac0c0861917d50efe0c0861902d618741ee83bf16950f767fa80a121390efe0b581810c3a465c21e83c9079e2d1c0d58ce1014234620b5c16b08fa063c1ee80a9077e05ac0c0861d00621a0c7c147a1833e2c24541836d05891a0e23e859503da063c1ee8a5b0ac61a0c0b5809f030218743f488110f4210f41e483cf1f4e28645a381ab1a85204686e8e7b067a43a23f4c47d0b2a07b452d81810c3a1a0c0b5875b087a1e868cb8fa682d705ac341c47d030218642b189651c15)))) (q (q (ReplayFast.packedGroup 6 0x2a0a315cf1d112a3c8478f84170c5632da44ac8951e392aae02282fd03951d3e34f89be86f31d3c1bc892294130e2c59849f3812a0fa44e940fd879e104c07e4935a44a2b8a422c5270ee91cf6352801109ee121426289f30a4a28221f6c6a50c3213d442286d30e7a0fbc1f69219126a30042da80f286b31a9c1ac825886bf0d7c2644241871e27dc1208960927f2f9470d46fd8dfa42ba2a4d10d076d128e2a484a2882b105449f47f98c3a14143fc880a93ff247456a8712927f1ab427b8aab0909105605286ad120213dc242820f082a148c2cc484589ea055c49f83af0bb6361a204c3e70c3213d44228b0f08120eba165c29f059512ee3559161006212ea44dc89b13fd2b8e56d83ca95bb10645cf4adb8a2649c2568c51924e12b166f38aaba4861052553c07124392a5620c8c348dfb1bf453ec00522c11bf635583130dfa095a532c4cb0abe379a4e9c9d307952586857803122c122566188f209073099c44a4197833e1a9c0cb8838903f207c4b04a4187120dba519c7190d36186456c8a331896051c29481b512ae13fc3694a33961e066c6d988a4843b45e410e436f86de45224abd22b010a255c0cf4a2b8d4e0af41d44a13833606740f6829f0f62284c37742138342066c0ce81ed053e084a50bc8810eb2104c56886c092ef0e243e14211802614141088916926b24d449f8977169a177c08142938da60a4c1394a098b6e16624ffc93512ee091484391ae9137149c291851d0c3a13d444d886d012927b654a808493a711a41e4495f8d5a257a4e7c5270ae5272e0098650938f187c2b349c38d4a47ba4dfc6171079247e0cd924d123d26ee28c89e0937315d475c49b3881e236c5ed44378d5210ec21b84f509d631548854491892228224d7c085036a0b22079c5db01e526b6222927293572cac33b44698a3a11a22f4c5e90ecd26a62f1809493273d1c4c8c01d1c05261e0c88f4a92e715a42b78fcc92cf1a9426383c324451be62f486f8912f225c5a34955961e1c1e21e8a728dff1bfc5d6870692a734046a381a519dd114e1ba820c83b3114c0ec494f8666253a22ac61d09ea25dc04683ae80931154024490192a6004448084f7013e148c1d883b707c60f14307920b012a16dc06b4953802213dc04f83b70c1e1312401c901100515ce35680a523d9142e2f885f30a15102e2b98bc50815252e0008031076524f62068101081d240627583e5109a18ec1d74803a02e24043ca845b100524ee7c88f8b0e163e3a376c22d093a1bb249cc6ad014a46e2158c2b10eca0ce444649379cf239fc3b78e7c81631ebc058493589ea1a7c26049318992130c34f81489233223436e8c16922b10b405192150661243e3408dc491fb23f4291851d102e11441e292090f2a2b1247ecb1b0a46147440b88fc9203405c47ec795081523760b588d3801a2dea462c00b16f522ae7258084913b3e3c3ac8f929137187434f86350b7e16d4786488f8d023fca439c5fd0c06142c43648718ea628cc3a6486d87c60ebc2488b1a90d7442c5198bd28ec314a43b0485387ce18645004815a02e153c04a85e30a522c3c40a45d7876e175c8c9484d800200c48c94849902e13bc8e3912f076521161f38156902326644084843947a0264919836d23e5205e2158c588af310342bc840e9027103420784510f2920462938a3290072f1404a44bb8626096412b8b27053e12ea3fcc41312391fd63108c3c8fe31a940af4797842206323aac8e10eaa0f2a3c7c93124361e3c0d590448df31be43cb47e9803a3d5a320c64118411eae14e8254865b096419682548f4b00747ff47998bbe407a3cac57f22a91e163cc879481af035c3c280dc8f33226c3c0867906da472a3c7c1a324351e1617289928ec7005c672475587d602523a5c0191a9d02261ad835306da0da404441af835e06c4042428f835e06c430f8b5b051e0212380c3e713f5121e2438505126a027414282ed13fd1bae8ef914d13c11aee20b865c8d731a841418fcb1fee095c13987231ddd1ade7c184d91ef90ace1428eb4807b2e34159403ba3263fc41d94037806e211401d88aa806f00dc01e88528d6b1aac4b18241164d1ace356838b043e1852313c0310c1e189a015c1f3040200ac8a881d08d2f43fc5a446878cee19e42f487808d0700746b640f78062183c17e80f68c7f07c417e80848c031dbc33545c59b12105c6c645c3801e29022d5c03113d9154e12b825912220b6c29ac369053914562bf8573228e1052273c0211b1512ee3b682ca896700846e440d581b6035441d85bc883700c420d44978062183c263861704ae1d0c1dd421d8ed60872180c01d004235920c0c0a506d20dd41808180891f02947e183390fe9121e1428c9888e7146444c42d585aa11ca0fcc0851f7a07e40cd916b1f6911f615e83f488e71e648d7443f9bce028c4b1895d02323b0475e441b8a4e27b21efc4d90e950f763c787910d750efe018860f141e45da1ddc0a50d5a131434b81ad05c21bdc39543a9a2120952069c35501a50e8e172802a804b047c01241218dc61154090414f86da053a1cfcd31002e39821c0c61f23a90de6018860f057a317407bc1cd01ee095a1b7c2bd043d0b2e38586ea843f3f04018860f18a2217c12a421d8fea0de40f7c2b50109060635582590ea6095c19c82db010905ae01889188243) (q (ReplayFast.packedGroup 6 0x1aa41c787c300320e3c6878a950e9a31c25d4cb8b23392e7e133853a971701940e38b8b173e2ea4010801906ee15ac40d851315b234dc2128ca697532e545c54b9f971600840328b9517922b648c385130032350c4f18ca8972b1a745614b8b80422e2c03281c7151a006450c8d1e971b00646944b8b804201947b68b83179223645c2c0191a852e0e30b913517912d760108f6a969f273463e4b4d80ca20525a4c02123ad2c3600c8d1096172684398909a9607163c6984ac5994e31c418b926d06c20ca23bed1871e0914ee29d823a8b4709945908193047515c618b877d24d914ee0c9816e890700248da43a389b6120a1b0c00910f6309c29d855f06c212b41d184cb1489120e1cd83990956120c256453b915e45bc43d44838b8e168c29d84830ae1046e42b811a94ab45c468d477d90f6309c2c4877c946b00c452a49f78896100a4e4c01d190526ee7058e1113c2383a49fc0390e2e125c1598285223521ae3548ac2902b006466146b58d6a2572408c6a913ed11c624a84708ec307d43a9c9c90109130630c83ae886f0f9c508424b86260e1a046c6a90b160004018824b22b610dc21584c1011a464a3a4c02123390406006810118911bfe38487048c8b0384799454984660e3459885488af300c489942ad803a3802119c6ff04650196010857900ca2214156457980ca2e12119c8170af1023e04781df0465179604f83cc886f109c2dc858b086d16162f2910a80cb008432280648a93180c2fd899910a6205456c40658a92161458587491022019401888311efe1d847c0406595621d245c891d70ea621ac21686e322723124878806490d742943b090a28ea70e34070875290232c2c3a48585156226ec0188811127e21aa408c8111f0126ee2c28ab1071a46944dd91f102ca28d46e24a6f80122dea2c2c54914de2c2c562858500322a6468f4585801a10b430c8584958b0e3459891f094df0e34598854915622b143518ac314de41cc853844d1b7929be5378a9905de34da570c4d9163d2b16558838d1662475c00c8d39206e34da558cc3f155300c48df4a6f953237222c2d0f10b0928d692283b4937736c441a90828b0b103c78783b30b0a0fbc04a493f80320ddc6538d330096343a435cdbd214620d60d283b4902300646998bd118e11d860d28ec7168d1d4e00c874d9a720aac11d91dd17f91bfe22d85258b0a456a0a4c52502921302322c8850c57063c02d44bb96d61824354858b1256148c25d45498912151e8ce848f803a2214704430b93e200c430485230b1624ac5b5838d06160d2c2474489891227c225dc86b0b761d4c408874c891300c41e6447d803a39921d2c01d1cc50cd62658548857f0f3c017429b834a4a1455441cd814a2e2c01c82b306661fea0e3cbbf066a191419a829b097618ac5df8a41074a07fc49183f5057e071c1ba8227063207321d2c4bb074a2efc19a84f51e4211f479289bb1c4a387c70e8c85035624d223ec4bb074a2efc19a84f5127e3c821d2c335053612ec3158bbf0c8a1a9427a8409048a149c4598a5b11c21bfc0f490e4866b0cd41f68bbf0c560a6c23e8835074911f630c8a3315b2461c3288b0f10e600343b08a5b084207a21f6c3350c5618645df829b09760e4c1f687f108fa0e944798a3103420a7c590896b1d7511f67d98fbb1d5e09a400f823b0912385219ac62b177e0a6c25d83350a8e11f478d45478c323c6c35382bd14de151c38e82bd14560674000809d062a00ea19acbbf053612ec19a8f1a8a8f1a6c5ae429b8536151a4ddc01719c6336c4b18cde927f3a2470a85d51f7122560fe87a0853722541d28bbf106a0a6a44ac62b177e12ec4dd464589ea0e9214dc29b0a8f2efc27a8dfb002e32da27ac8f303fa225214dcbbf0c5612ec4dd829b074b28d449f42e78e524404173825485372efc31584bb13763c844798a310c1a06dc14d83a51fae3f247e88ac71f990e960fe82bb0a8d0a6e51881fd13762a3c30c838905762b1427a897b143a0e942759101001a0a6c322442191e628c422c854b12de10824ddca5b161e2b642f1856316c211d42048b4e897718ac5df84bb1e422e3478b838922e211e43518ac300622d244dd8947160629445a649bb961a3f2225dcb8d1e2e18ac5df84bb128e08d45478ab08977251c5c184bb1f923f547e98fcd15c23f3c4dd829f003e28c470b4ae197422c3225dc31315c203e425d4b83894a158c91c8b83003e3f225c6cf170c562efc7908b8d14821a8c5618b03071245c42b189471e4a3c6c5a682670caa3c9a5a6c0311c423fd42258b4d10ca47746cb4b8d977e18ac78b89470ac62d845c68a5117f52e362b18f1b0977251c1c48bfb1e4a12ec7954b839c3a48e470b4b6190d22b6458784950bc6296c23a4b5d8e3229ba5adc3cf17a913d627a8ac48813102444d4b4d9dd228da5a5d1172412050a369c4cb0da527060d0875c92c7112c539475d91a20bc43ae4335814a0af44e0847d12c60d64183871f010a18fc0da833496930af485746419832248c1fa81ff0796190416a867695f710840fe8afb11e52ac65288ab081ef0aec15a81ff124603dc0fc49f78aea30b21bcc1ff0f41090661e80310d520c4c4fb908f22f2090410e86cf1e2a07c41bc4b2788ae3ef224bc28509f2125a586c01f1c2d2b8e627892295ab024451e4895829e) (ReplayFast.packedGroup 6 0xb7616e89ae8f2f24f41d94789801e1e5a0a7c221029d088e1ba8222892700c424945c3813a170a1a6c36b06990ba617490ea859b17c416646458c8a2a6a185c9990615084610882168e1f026c522463f83f618fa2dfc4eb24110ac62df82b08db3163448a45598be6156231dc3750e1d18de052893e881710ac2054607871e25ea1c0c38f070114b604d8c26896312c42964589806218ea2c1c031141d145e04e886085670274159404382ce010a1a8c21f06a1128e30d8c36892b187c36c42d185a2128a22ac0a30f1105667ab811307fa05640e3856f08d611548a088b288ab0bd42b78f5111a23d520acc0a302b20fa634f858923da0d1628e89f282b33cbc56f8f52822718dc067811302b23d847d2889b07fa0d140e382f512ca38cc8888e82868b028c1bb89651c662ab46f84113868a033c0ac83e90a4e3e942898e0b1f3e3e8c089844b14361ec21f4c3fd072746bc47084750be61ffa1a2ca5b02b3033c66b41498f9a2c3a096c3e70c320564619412b90d2214c5ac837b0e51033e31b805b07fa033c1c98a5b08a9033e1fe80cf038e296c095812c825f38444688e0c825b30c4701412b82561a942fc856f025e01ba095c3fd025a149c8f788b311c2027c095412d96fe04b40828faa825b15bc096812f85ea48344688be6825b04147b1412b908a44ac0a48474819f028c4e18a75025a183c34f860718960e3c05180070256148c2c191af0bd6130c49880cf022904b605189c312b20e3c0038a7523da148c09583e9092a0f24303843d0e4621041c780a3000e316c01c84d5002a0d1409680850cc207ec0e5412b825602540978014892b0fa41e484950b2a19340fd8517036e2cf404246378c6e257c66b49fba1fa45dc1ad925e8a6b226c29a891092bf1ab4052838f1386257c4fd80f781ee18524fdc0a512be0a7c2b989c30a263e94089cf9f0dde3e8a066c6ad014a0e3c188850f077e47243fe81130962050419b80cd0c6a0a72338d12d116918de02d83fd014a270c4af82d50c6e11543384637814a257c53a89c30ae61ab43a786070c6d19c6052895f053e15cc28989c307fa19c40e386390ae6144c052895f053e270c2fc856f220a3dcc3778f768ce302944af82bb0d5a45da31cce131c1a1bbc70845b593f638da166c5b5059a379a31bc637078a18e433891068c73066c33b8639107918de1e486750c6e20f23c4c7890aee482a4fdc01719ed25263b18e2691db333400b8e1082570e3c91680a3012a15dc09546078e524404927458f966a32fa2c4c0a30b1104ae003812b09a916262bb8eb888ab2b64587852303d210e423a849508aa21a224fc5f5129104be05185f1025e15dc26a446b87163adc23589fb040a19e403f81cf093e0114476445988b22c6a25ac043072b006465c41638146163a021c5890042181c0218019198232744e68c6506ee041c65f40438086181c0d28395146a058c88982f1096a074a3a6c0212185181e0258394874700c454b43958042010c1d18123072a02945f743959ebe00c482343858ee6148c51e429b80323322021c02105361d340218065070a071c93681ed0c0e069445e8a3523a20e52303c8bd17310e1631580430e9a2d3414d8ac5034a181c00c8b03070a3322581c031000a3e04471917105e2444c7c246078ad603840188001066a101c21e84af0a263dac51a83c71eee0f3c30391d0904315ac410429b80ca010c3a68b4d1606069414d81c7250a0ca214dc0430e9a2d342b58b0301c200c4000833500320a6c6864b0397d62b162b580e11ee22086018800106691d562b58335866a12b23a6c3a30b461d341bb8b308e9b491c010858900321d3466089cd020e31923a6c3a30d7700642d18c9c8b13010c2a243a3a37e2fba19dca8b038d07ce00c8c6c80a328640e3404f8c46411a021c021009e010c02881f31e062bdc1328031000a45c48e78f8483e7013c02180510b462de40388af680a3013c021802100a22dcc78181239eb602947be405180a201c47ad4051814a01c47be404f8042010c02780e1248d013e781918480870084027837700861d34028858f024600645cf4123969a010c3a6804f00a20ca418b926d03aa0d8400c87551a5234dc079cadd18f5010e3a6804f01520ddc07980210d3a26fc358804300322c0a021c32903aa03d439780191a3e1aec5628123008503ce032802117050146010862b0e9a013c194926d22da475c4e68903065249b418b8b3d067601e408c83c9235e15f4079404f80421d34315831711c649b42c4804f0c320e248b881f3172a014474f89ef05562e2a028cb0f16b221a2027c5890e9a0ca4936862b062e01941d1804f22da01421d1c32903aa163c34e89bf0745014601080510a751d56133817087470e8c01086170d3a168c778841711be19742658820874703d43978021213e430c77e8c2518460e8a2c4c74d0b122e5419481d522da3a6c00c91b31a31162601085888e2b3b8438a84db212d16263a6832924da18ac18b916d23ae013e1c58007002a013c2c48119022615f403c8755079203ce1f480f293e7148c4f94ba980422f225c5d1711f092cc600c8c9c8b1316240a681148e9b1d344358b8b0e9a46fc1c4801916622ea23a6c021169a1d3461892469753344c5cfcb9f1a951d365a68ba91ed646fc3a680191a1e2e7c69b474da37e))) (q (ReplayFast.packedGroup 6 0x10f43d8823f053e13e228ac45d13320d2c70944f98b923a12261c45d025e130a081c38b0d4a040c01886148987130c02d4453839e07441aa845321c5130e22e8999009e0d2c1fd82e1241a16540f6875b087a130c3d585f88987465c7d144bb89761ec48cb90ba8977465c85e43fba26e1a94293845d1332013c40688b307962df4470855907f5083e22e89990146083a22ec4c30df511467c78a851d4106067f784f8809f013c09781810df5070e80b88fd0a2a070a0c0c04f098604be47e8803019f0f2c8d7845b0b4101de0468608809f01dc4e78077009e06044cc80cf1272460c178855f025d033e0c080cf1c250c2e4cc834a85b3114487a4181809e01dc052818105b2040c00e8f5485b30604067804f133201dc49c918305e2157c3f488d10d3108764998fc70ecd060603b80f78d5a02941d482b5127218fc2ca40cf809e0c2c03b404f819e381c16c80cf00ee117402786ad014a0ea41c5877701ed013e31c80a50d5a0ea48bc82b5009e2fdc59f857503020212027c04f208e1624052821c88bb033c703845d05b3033c16c445d80ee033c1dc8573231201dc2b986ad014a0ea441b829f0a26033c7c686ef1f2630f418986b480ef033c03b899908ba12ec71d80cf1332064225dca5b00ed117603b80cf002e2664661407780de01dc70680772419083e2c687e70eb6236c22d845c80ef083c6fe820f00ee1bec51184bb226e384225dc7a11bfe284c55681a11bbe05bc13384bb1c1d1e8600083cd1c251bee0678e06897700e438b86fb0a3a204a107c077041e12ec00e87a1226e3d023d0c7a10f563cba3d0c001079a3d0a107c01d00ee130c10791371eaa1e8442bc85703da1ec421e88cf22b63c642af8b3a90af074c0e782f103aa234488881710abe3d4c13280391d311e8600083cd1ead083e03b8001098644dc3d087ab0eb6114422d820f0d3e447c51b47ab8b2a2ddc3ad47a180ee130c00083cd0eb6114422d820f0d3e29447d744c3819e2a7a22ec4d50b82241404a851d0985083e8f6851d1026083c04a4169923605b203bc45d1c0211740b4807688bb05a422e87639bfa00743b14699803a3d4222ec7a108ba16660388e0288bb1e840b485990fd20074051809f1d322a9478c41038a4e1a94495845d098a15fc20683c72492040a0b4c1690d321eaa424d1d90c8d1eae5bd84a500e22dca34cc6990f4201c479947a196f605a234cc1690b322dec34c84a5155a2d4417a809f00622ab48888ea90d871a7c513469980e23de20b4c0cf130e05a425dc0cf1e6d05a606784a5231605a406784a5155a2eaa1a5c58b0d520e2c41e841b0062241c5b58871069612ea33ac0fb22b918e679b80431e951666244918b019e01c47b640e78bfa039c2cc8de68b7f0b243d54553814a1ab42a9454384d2400a1bccebf04ce3b6a0a1c2450d52027c27b8379028505560aa854306d23f6a29ac5670062001a25fc3f7038d0fd605286ad1fee0a0c30f895d06a60b241b98fb718a50b5688286ef0abe144c89284c28597062c806818c80d70a1c035424191920a72089c7a107e9033e315805b02260b2c05289c30482016c067811311360b2c05289c305aa1ab41d4829f0ae6144c31c84bf1eee04147d444bf897e17e228bc2bb056a13e2089c11324720b2a089c05b05961ab405283a9056a0aec08984f992f2021413d82fd12b912fe3778c311ee50cce18884a70ffa2d9442b411387fa0b5402d82cb0d5a02941d4829f0ae6144c4e180cf02260ccc0e389bb097e3ec47d4856f0ba912fe4f08fa70dde3eba199c2cb00b6033c3568573014a0ea42a189c3056a033216ac2cb00b615cc28e80a5019e12fc16a821d843a26e459342d5814a270c35683a90ae6147492982b505760b5427c837504fe1a644ae8333035a13c433a44f9938607e225fc05b05961ab405283a9056a0aec067838b097e45842df8623149627b225fc38b05961ab402d80a50752270c07b4497810a09ec12b428589f21c5c28e86ad092e145c14284be887f10741fb43f58d5a0c4428790fd06122444464835b1d9e14d2184c6ad0622143c1fa8911087e09ec36183088f430c443d0891119a214b23d0c4a707eb1ab418890fd011224421bcc901090a421c58d42cb87160b2c35488ed00b60b2c067837907ea30c43fa8e0287eb25941fa88491dd6207c0d083cf168e48321fac3a107ea2934491437980b60b2c06783790f42226c42447a180de1e8448c45bf987a445c01885ab0b7e050a3d0c8610f4207b419e920c90c330f42c485ab00622d2c311437980b6033c48a889b06f230c472a437991360de44308f70922b033c7b080cf00b625947198a511d050b2e1c582cb0d4a23b620d86148597016c06788ed122a01bc49e83811c260b2c74786410eb23a2c34086570cb2105c4c08e5a859719047078e0d0b921dbc165493d990645f448c889b1c0524666fe8a511c1d245647680cf1c1523b600b805b019e245400b88ed199e1904664888f8896223a48ac0cf198d21860828f9e819f033c02d861b0716203489b82e10d5a1852170d2170366066c1ad861b12b20b1417081ff185d033e31280cf10d62126618858e8ceb115c33a44bb933212ea39ec09f0e79065e15e8196908b188448c47cd89d621221a8cfef06a1128e34d84a28e2b0e4438a4571813615c20e6c4970399) (q (ReplayFast.packedGroup 6 0x3b408986ad014a023c44d855305fa0c1c2df837b0d2e013c418824508b2482c04c855f228201f2076c2c50ae5039e02787010255033640a8f4a811f0d74023c0af014a1ab4027838b008e29d48f68523068a17f423591bf011e03348b3820f0c360fd418482e6819b011c02780af0d5a02948f683450bfa148c0fb82c701ce2eca047c38b015e1ab4023804f014a47b41a285fd0a4647742798c2d232216dc163823104aa096413b830700560dc450e4047808e039c5d24047808e02bc2b9808f01ce03341078f54819b15cc16290051dba4124836862d20e1011e07380af014a011c1c591dd070a15cc16286ad174a41740769048811f02bc05286ad009e0a1423591bf0ae6181c09782c5002a070406681570bfa13c416686350776160c13c876b0d2200ac047412f815e02948df83f5050625740528ff706a60602073c0af014a1ab4027838b025e459c17f818f08d615cc1c2851d0a460c241a5838b025e0e140578b65014a459c17f818f061204e402385730a46147428991bf04821ab41fa872501ce0254166814302b222747908ea11276047c45d4143814a1ab40a181599b2235cc6c9815909c628b455042ff8482013c05780a5071604bc8b386ad08d6011c2b983850a3a148c107830905fe0d2e30d83450bfa0d6c173c2e710850bfe05291bf06120fd40738843087a0bfc82b8cff1c8a1b5a17fc34b05fe1dbc45a86690d023f12107c523009e02bc052838b22ce1ab40fe86b3041e1084737808286b7029427886b88697050c6d342ff828636b2173c3c505ce2802120d247025e02bc7a385170d65083e7f783a9148e217415d8496825f02bc023820f025e30c440a412f841e02bc0238573025e013c1a281f70bfa148c61882c71e95083e92380af0ae604bc027834505fe07de35683110a1e083c8c881f704810bfe0578573009e04bc1a285fd0a463d1c163c04f015e181c0fe86b311e639bc03d82bb05ba2aac2a5412f815e011c16380a5237e04bc0c780cd038e02bc02380a5237e205445082e18032333a10ec27904a904be05782c51e5e013c0578047058e02948df82c5019a04bc0e0846b043a0b8482b845d19fe06ac485412f878a04ba170c0af008e02948df82c5019a071c7ab856f080e10f409783c8808f013c30386ad08be10348ad893913f615fc34b8a3d0106011c58342c7858e013c05780a5237e11ac35691ed031e02943568513019a0b840e340cd8d5a0c4448888c919a20332170cf6d1ef23dcc2b7876f0dde2aec39f42c7815e029435691ed015e3d1c162c04f03fa1acc4798afb150625bc1138c5e846326544b780d904ee0b241b6835b013201ea0fbc0a50aee0bfc098811882b336444f08d9282af013c28e852308d22b5404a412f825e013a0a7c1f7029e066a0a1c4190736299420240af809e050c057815717e9050e0a180af17dd050e057804f08d63d140fe8a31081212e4584812b058a19841c140af815e2e94057804f0286055c7aa4143815e013c1c58f551e8223cc25c81a123d22c8475540ed952a36aa057c04f08d6050c0958159031e0b1c118861b187a0fec1a5804f08d6186c61e8a7507160e1407682ab0476444c12d8455086a02bc22882e10146006465f8cc905aa333a170c36505c2105c17a89eb0ede3c9a057c34b086a1ac41078365015e108c2e240af809e129443a839b072e02bc1e7859f13a508c60ac804f08d6050c09582ab069612d411d911304623e4c89182f5041e0fb2118c4b522260aac11d8231041e0fa46188f3287d30064890423198620d920acc04f08d6050c1a5812b02b2055c1f4415982860d2c027846b0256056414f8a3107d10566027846b02860d2c0958625047e08ec1788231097a05641c1c1fd11e628c458481cb03420b140ea81e5105a05b41c184f9a3823cca25ec04f02860d2c31284b902b305647a544b983fa28c458480890589115600584bc825721ac0954231809e0e2c3548ba10c2a1d3c2d5837910220d120a1c14304620aac027846b003208fc1788cc71992333c3e0860086cb3de417a8f1c8463013c2048143009e11ac7a88f570ede3d3c1c586810c0207b4334843d010601fc1b2823108aa3cbc1c28e9909723d4c44d8f4700e2459c65d8d850987108c36b44b98eb209a48e64455809e11ac7a886810ede0e2c22a8f4710ae01c45e88f4b000e361420b804714fd11561ae8cbb18123a62204c15711290d7604f83768617342c1fb8cd282af07f44798a3116120b14330835d1d9e33720a1c1430d52013c235911305e200640e881d31992055c6634143809e158c18586a902862a9c7a54143809e158c7a78f47028632ec74c8c090fea3cba014c70b0d0248ec014862e82af07540f686810cd62afc32c412b809e29d422c83e715b204ac20484550972055a204c4090257013c53a812a86f30de41328542825711640958b0e88bb41643b7905e87f724cc2f491ae87d33d1c6188f4a870b027c5e0434b910a013a170cfaf150a3ab2107c0a307d2013a097c51d0709040e0d0922481ef10641fb404f80b603dc22e8103009e130c1078dfa809f130c70084c3009e04bc17a8e11222637fa097c4c30a29013e261845d13320d2c107812f07f6013c7118e250f56387a027c06f098611744cc834b025e0fec70684c3009e0b8428a82f508ba130c2ca875b03da) (ReplayFast.packedGroup 6 0xf9489883ca87d3116c80b840f066216842bc42ff9e722a3c1e283c719da0bfc1e3c45f0f920aa42af83e522620f1a1e2cb5319d62dc45a98ceb151e00647fd43c3a31600c48c988b7119618c48a543bb96a63cd2137c26f19cd0e4e80b83e71e062b64587885308b615642978095102e28cc2bd84c11d9613521c1c0191e5d0dc61c791e8863b1cf420a42cd859a0c721b6c42921e10da6051858d12cd0d9630e86c286b7028c2c688cf0fce236c23b85f12356178c36c8115087604a449843539146497a1a7c40f22b6236c3d98476869711142004345896a3cba19dc41114910c76229890303d6074c1b68318861333b417fc0191ff90b9e2fd85f30b250b361b48375041a1812163c5dd133a165a162c6ff0d79096656182590d5d0aa6206915b0b0e205a151c3c3099107360ea81cc850b0124292415f8c3a1a7c0af42598c3a180c1f787211401091626e8be284830e34916423195d6001a10ec2b704390736209888082af18dc0e6408f811e055c2b180171bbe302470541c3801a10c461d408f82ae009c0e180cd14a20e2c0478aad196218748b8415782ae070a0fbc203038d070e61880b31e8d05260d583db168e3a9a059cc31004e11e42c7408f955a070a013c0cd004e2b5c0478051019a006402187791ab9023e028801907fa03340288027011e02cc0e385a304063272059c2f52225023e0218d550096286465a820319c501460288f55004e023c328800d00a2033411a80b3002e07dc25c814883ef009c04783fd02c105264aa8e928167009c0478051019a0ff44aa81611ab9023e0478051016641b40d58027019a0ff41c586db164241c476e861d0a0a00444058413240e0cea059c0b300a2023c00b80cd046a10243bc8e92816708d40138051011e294400b84090716250c747408f80a20ff46848027019a286455681c7040632ca028c02700a22c3c21e8149019a023c5398f56811f2ab4013814900a2461c75689550199014604780b300a22c840d58f4e80a3023c0a48027019a1de41fe838b1dbe00449038050811f2ab41188149004e033411a808f08121de46fc4149917a07dc1338149019908c600b80b283ef07dc01380cd0462023c76d42318716250a0fbcaad004e0ff40b08a510166009c11a8409128e055c00b8df482af023c06640b382ae03340fb826516422dbc11d823d02e2068414f82a30552085418e819d15ea342c3eb92350e26266c8a9832109ae13440728443016507de0668027011e070e3bc8cb482af055c1328a371975055e01380cd011e328452889471961023e1fe820300a1009e01380cd011e055c00c8071008635742b485a3196646ec5a7415780320aac06689ef0ef201c40218cb5139a2b7463f408fa48e009e047802700e203341c588a709b63a648ee8add1b0905261fe8a19038e218c194408f9e8e009e6188a5b004e023c0668a5102920ff411a8a19155a071c00b81571dee3bec77c8de90ad2284c0fe89c082af0e2c91684b91cba04bc6b141499742282472c408f804e34ac0478a5b1a4d023e066838b14a234a430b91a51a5a15a450981a10baa1d740fe8c8c804f023c0a4815700e203341c5917d004e3b648ee8add1b49055e0478f468293023c6188cfa82730e2c8ee8a5b195d023e61882350812033404783fd1432071c00b8a5b1caa28941c981d50a260ca49388e5c811f08d42048c8d027231bc52d808f1a4d04e611a840914b604e406683fd07162ab450c81c7002e48b46f44139819a0ff41c58c8d1a4e26c409c922d038d009e13284db004d050e6938bbb195d04e65568ca4819b011c79c80998272011c0a1809908d6296c61c4099819a011c0ab8f4d01322b6458783e707fa011c0b081491462116472688531d2e0d3c38c846682932b6458785e3230e18641f380471bde10e40a4847504ca130403088730d961c6436483fb126e27544da864f13a1058630c838b174245c45048b60819b011c06681571862011c2b18e5282af005c0a1c09907fa011c6808157230e32ac0b0804714b6352456c8b0f0bc6144c30c91870716052423a806110e61c2451991a51a9a1b1c6a74099813204e600c81c28133011c04c8d0103ee011c04c9061008e418c68081ab18121b6c76b906522fa48944ba90428133296c0e18047041e04e404c84f502c2080c7514139827230c40a1413987fa011c09c80711edd083e00b81c28407026c1bb41c3808e331204cc3fd008e0e2c73b8e7918121b6c6f78e7b0022187428291a5076e104c04c81c306ed07de2358c3882af011c1fe8d011a4601c40ab813883872ab459741818606072a0abc0470716055c6498161195648b40c04157808e296c6a4844b02ae49cc63a4143808e0e2c69190432022005c72988f303422c8477a922d028504e661881388303011c0accadd18e9055e1c591dd008e2ab46554139838e011c6919043202204e485880171ca62e845188ba3217104e602381ab0272050e1da8dbe8273011c1c591dd18123bd2073c4dd01cd04be20e891c825723340e941138136036c2de919881db15a48dd40678082019c43240e784d22a8203ec047235e01f40a68530819b30c482140af89b620fa04cc9f704061012047c41d13ed013e82b8cff12b64102023c0470d4a106c41e4047815e011c0e180e70c0e004c07680cd015e011c303801301ce))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0b08f35000247047998dfd14b6011c0a4838301862e1c10181c71e6e26c479e410180621b8c2168101081d0586033841502c222e41328f6b01c22bda20ac06702c2105445c826507b325fc1ec8af6884320840fb4415800200c43cb842d0826058452d841517e2108400b8d651cca23c473144219a6a31c44788d32882b058447f8a511ccd0e7e7b991971ee105860b080012382380c0b0800123822dfa0b0c005006245c401381491c0e0524018800522e2009c54f4149a02e1d6c11983e50af1019e0338b228187296c05480bb808a3cf2033c06701760e7c0a48161128e030c16bca57146d030e3ad843d0b2a07b44cc8aad01860b5a204c0171aa50fb673b91971cf1052605d839f00ce22f42ca81f103f62dec3ad8999002a26845f980850ab22d641f68e9d133232740a48ea4873f02ec204839f082a381a1cfc39f082b058409d439f928e005c1cf440980ce02ec20484151bda29446fa8a090275105620a8a09083603345dd8e02883729447384415808e063c0478c911ca239ac55e8e6c881302ec0338a370812282400b8ca28813099400b813b19510e7e5288d428177019c45e87bd1bd502ce13284a880cf02cc0088067230e251c5bd813b14a202ea09dc18f011d019e0598067073e00445bd8f7b00222dec10181c70ad604ec52884091ccd04ee0088b7b0406071c2b5813b00223e0c204c61d066904ee5bd81c704ce2b8c4d88f80816702cc4c1838b23ba358400b8c648167019c059813b0b1e10244cc841514a2383c5f88e0b17a2383220aca51002e26646658bf1198e2f446644409953e32445288e711412130c736413b9ed623fc7308e5f1532399c5f88c8f0986398a059c0b31305019e0338047079a3dea033c409006a20443548047082a019c8c6801109ee1214262813b0b022f34299406788121aa40238067243a393a033c41d03b6019a20ac41507fa011c61e841b0efe07fc4b891630c4e11c220dc0471c0a3e048a18f6a882b1aa4242855f22391026023838f23ba362a202c0310002011c1db894b09d612841fc43fb96a6011481040f996a6406a041c08301f1049e34f838f024d0fd632d81a1079e185c33f864887d728ac7cd43d990423dea1e3c03114f90f16222886484171adc7b54151808a40ca086c0452071020e105867b12521194041810d099e05421ddd0e1019a42621d7c011066903e607c8b7a8727199481243838706402a1b7ca931b850d165288cb086130bd411f89a30e7d0b76424864884b3187412c40f988ca082c07c881884b313ec1d741ef8c3209640cdc6030e3a0fbc500414f8036333207cc07f0dda066a022cb5308023ce40a784b51646197c022814f062603e4797414f8cbe053c59141b787160dba0a7c395036e01141dd8885038e07bc79b83fb07ea07f40a788f31462284458482bb010a287417e84a1181a152a0f7c1b7008a0eec7978a4109ea116456c8853161e153c7ef41b7872a011418883bb068a06dc8038ebf1ff20fd47fe91a703a640140f68308836f01140db85b503de0b7479b41ef8142165472588d50eb607c45de83ab228a2cf40f74345808a0eec1a28949200e02841e3883107b23ff21a2c045036e2c8a184ca770f610bfe22f88dd108509be26d8b1e836f07f492f404585fe01120bdc3cd02420232022c34504de0d141dd8045036e05ec0668309078a1024643430994121fbc18488df19d10c26066801714121fbc4538e2a82f70d143b183bb036e03340228345080a251c0bd8017193e33c48798cf309ba1afc54284ab15421c2414f851315de33d20bdcde31c6605ec71a41b7868a0eec0228415061206dc1c9838319da3b148148abd201d0e4e2ca875b03da10f41c9919720610e4e8cb8ec91776404a0dbcf3705b216543ad81fb03e20e4c5f989a107d61564042924d036d10561a283bb008a0c244a38161082a33c48798654882b058400b8e2f1c6610462ca8bd90eb505862a481608813378c7158abd1c650f1600b83c4880b0ff430c8ad9161e178c23a8a0910e50c26184806512910d16022856306890cc603c8330808b2d4c0228401808e3cd217fc047077501165918f311e860eec02288851d12071c1c182ff080210141e2801907e910167628887201d100617a87d914610e0e066902685ff01141dd8885038e3a247a182ff09ea0e0a1ecc12f1b310bfe17a843705fe2ebc76243838ef20c2217fc437205623444bb902c808b3cc41dd82ff019a0f641e282ff07760f64022838287eb277c7fc404581ea0fd40668401008a0b7616e8963190d0b7600b8e2b1452378a022c1fd14620a7c02282dc878b327c5148ce885bb0f14541404583fa2c2460888f3146226944ac82dd185620b402284f8880303341fdd01914523b321fac0150716191400343d985fe0eec1ec800d106200c47a189ff01990f6665c8383019a3d0c1ec812f18d10f6600b8dfd019a07f447984590a961c1c03f43c5915a43da17fc3c505fe0f6476290271776403a1ecc3d907d3221402d43d9980a0e4c3ad859507b207c40fd8563109e40d42fd8559107602146d98765035a0fa4357883d0c460fb61f581b7836e19321f4d22b0a421c121c9c01509f10bfe17f83c507d2409c71887a50b2a0e4c3ad81ed11ca40c21f4c2ff078a016c79b901711ba16543ad845b07560fa42af857b012a) (q (ReplayFast.packedGroup 6 0x4a414c82df131d0966619906710d202fc24d9022841f15a41d7420b8be6118415441f18d4e2b0a0dac38f0d3e1f1a09dc4011e7100ce0198dfd111600ce09d803302bb011c11c413b803e04ea0adc5f5087504ee0198017008e3302019c03304163822061c38b036900ce09d803302b6082c061815d03e22b44709415d84160574703413b841638140ae820b0276381c3bc8e128277082c0618e050066038451586ab215e0c4c52186fd070e4454367813a8417296c061815d153e0414906415d82ba382400f820b133205747be420b82ba382400f815d0186082c7be8071006605741f5420b82ba3e5c019815d15623e743d58f7c83e303845158e1082bb05740dbca2f133238144cc88fe82bb28bc06180e1006628ac0ae8f8502b6057401980c3036e3e0435080e11f0e27ec8dc8f1f05e2235a0dbc15b02ba3e04061803307223e1c105839b082620fc2068f1f087a0d4a0aec0c3036e0384019815d11b23eb20dbc033018603840db815d8d4205720dbc15b036d07be2af840e836f030c46c8fa70f563eba0aec3a9056a165431f91b882b7030c01980e1237d051e8ad840d0f32109c3c240c3945e030a063cc7f11f232d2061c15b1c0a056c06180c71ca600cc5218e5d13321de472840c782ba00cc52080c70c81030e0ad8e03006629040a3820f0185051e0ad81471c1200cc5208e0d1c26382c7088c830f5606ac49a8e06836b2aa48b04147828e380a063c3e708ce19441f390f9133217ec41d80c70981056e52d88ff0066056c520858e82b706d40db80c31ede056c0da81b703e2030e58783e715b2030c2f1843904b214ba0dbc033036e06d40ad803303de07c485c90b3215a42dc509844b0baa06843d88eb102da07b40ea8c5e83e33dcc7bc89631ed907be0da815b03de3e6c7c48f951f2e223c7ce41ef836a056c0f78fa91f22258c7d841ef836a056c0f78fab0ef23e320f7c38b006607bc00691c9038e286454f41ef83de284c0d083b512c636320f7cd95199e21647c941b582b606d40f881ef041f0b640198619161e0f9c52084670ab228020f8c1b7006507be7bb8f790f563dca0dac1b50b2a1d6c0f6843d073d06d60198595036a289c018821f23720ad431f41b58eb6183c3508a7b11ba005c64e8ccb168631920adc0331486056a0aeca430065056e0a38b7e82770e2c09d4147928e00cc520838902771aac189916112c2445401882bb10020ce41c34139887a1b3203bc4ef0b1601dc2c287cc80a30f5c5ea403380a2212c0194051803e00ce591803300a2381209bc51f205d03c634f82a318b5023e1c680e123b9019e08088d280a300cc47f40358ab60fe2019c06f00ce00d4019808f01e204dc70981390716063c52e80510f86056a09bc08f14ba296c0c780511cae28cc09b40f1806604ec52e408f811e03c4709865f0272056c30b815d028e1a6c38c8b0518960f2448f83cf036a0e64369895682bb009c703415b94a22eec038838b083637d407691dd1ad903c604780f10273011c0668e6a81e3197c0788137027228cc3ba8adb1ca104e60138e51230e2ab46f641378186380a078c18f1cba39d4061897700a1023e023813b1cd639d46488e6d14a22ab47388ded011e050c728408f8c3a141410181c705ea15b459988d10d3639ca019c03313323832019c08f0066011c704838b1776294409c87ab01e20df43e18df481e301c45dd8df714de35bc5288e8f0eb6116c2ca81f103f60b646d990090f9e021404a896d026e281406c85d9079e0f2c28980f111322cf4711413994a22eec3ad859500e237e47488a6f0c2e35c46d9842303b60e5c344816c8067011c2ca875b03da10f401991971ced00ce3ad843d0b2a07b470981391c1609741ed81ab02ba056c019413995d2097464a408f9332011c0478e57202e04e41f38ad91586214c0f786f308cd04e64cc88dd1ad6076c64b8a251d01041e56c8ac30de6214a047ce031332011c80b8429202e23742ca875b03da07ec0f8843d08b6023c3d58107015643149028675012a103c502857b0b6e476c042896d01b20b5a083d1971d09023e8cb8e86806b019c01a808f020e005c0388ccf160203345dd80ed02723192083c067006a005c6678cc312c60332047c08f0b1d00d61078107011e019c01a8017068b266466440358b1e01c42fc87ab006a0d141be8a6f002e31f21a2cbbb002e0e2c1a287c3196500d60388b7b006a00541be80170f5633321bec75b08b616540f881fb05b21cdc0a38675012a0df40424107811e041a12eca37114e097413084d3099a19b4337879308dd041e08380170821041e00b8106828706ac1ed88f6820f266420a81431a4e01c40838a6f18f1041e6a881071a4d10563ad843d0b2a07b48cb8cc6811f019c20a808f15b22c3c2f185130c32011c52d80c308ea25dc4368c4b004e132c38484ab0776436c36390de811f10540338017085a296c0c7808f1a8110b60c7808f1a8a34fc2e48aad053e32a48ff81f6882b011c4cc9017082a10a630c83e715b22c3c500845b0a9e14bc3798a26882326640238d470822352220ac0171332105430e84290eb629ec45e8cae885318742ca875b03da10f453d9197117a32b220ac999082a29446ab441594a210446a94383801a21fa0b0c591172e310c08c40c3808e461c30c8ad9161e21cc626406780de) (ReplayFast.packedGroup 6 0x188400980bf084222341dd827b0762046400c83eb0eaa32a46a181771a89108600c83350c42004c0fb80bf077607841d8811907d61d5440a43eb9e42338c0978c66855f0abc19a9231066a1dc4209879d03aa00641f5441ba19a220486443eb9a9622046a742af866a48c43108021055e159c0098389066a272c8618dc3223a47243ed42af882a0cd415783eb111904661888118855f0cd40c7841b055e45ec1108c5f003234f463a8d4f087e336a08cc0a10231106e19a83eb83aa00641f544158c42159a208c03f00b50fe600c8c6287b3128c321837c8297052c03d43cd803232aa1ddc7dd0b2502fe28580bf076d0ec637086e7076d0ebe3998dcc86bf07740dc8d8284eb09d404243358042011c8c243098eb2333a17fd1711fd50236046887f00ef1aa4046807716d500fe22f803f16f50ba600083cc823b136c08e42d98d3e0d7a166cb5916ce1032148c38f0d4a47f20fac1f505210b160ee81890442072a12ac45503c6183c30d8185039e215412a427784ee04fa154c00f050e0ba40c5429b919a0a460e983f9039d044e5af8112850b00846d8427797da263a12ed07f003e391a12cc01d191509361c59206846741d44cc907a83ef463c00791c100c2491a0e2c1e70311058618b816082571ee4095406180c212d40308621038a093411981f6849b004427e88b683ef004431081c50406462c40a801918ee1d5465b41c580c2008405481c5142a09641ec8376838b063c03081f7038a18841268a1484b318843b8842b084e1e7412c81dd20460d1c01a8789050e00ac3dc81d284b317cc142424d8f1601ac0d388cd0ea507de34e81f70a0a12520fbc6210a0a25d462382912405071635581c4835307d433e406186ba106c03041a783ba06e4776414183ea26ac0e7406180c20ebc0a041658be6118c154414180c2019c0a0818f034e059403041a784060b320b2c999142905060308011166d03fe2318d5880c3018440a40d78056073a030c061090e035c4028413082a0eea06bc80508262a2c0fb406180c2069c00880a908220e247c98f5d1f1e001c88882f5171d01860d3806101ae3e6466288391ebd035e030809d0022462c3a4406181ae069c030801102820a6c210918b003203fa0a0cfaf1ed220e4667412d8c16093206bc09d0022462c0d389f901ae00641078619077e071c38990c107ee132c6998413034a48941d840ff958e330206bc0610535031e235805a80c30184010819108d62f22030c02100c2201420980c701ae43341fb82031fc5035e3fc8f86818f018424381a7018e18741c488c3004e121c4028413123a3da2063c099234501868f58061034e031c06b801901fe34cc69b81651a1d03fe0138cbc81af069c03080c70032333c2b4818f03820044101859b038e0cd40d4881b1042296430784cb0a2610f41848d191a2a343c0d280d70eb2050449240c780c2069c00c8011071202a406385690cbe1c4c09689fb038e0fdc40d8a5901fe00742d485390b9e11ec22787eb14322bf43d3412d8c1e0cd2063cd55034a0ed40634061825a0184282801120ce1d22096c061025a14140089067175104b60108061100a104c282801120ce24747c34061825a01843a68061025a02a416c4061804204b456182590d5e01847be4259825a1d2c8ce83890c3245240089067186621a412c84fd0a02104c24d8457131a453c2ed85e70ffa12fa096c021025906f6162896a825b2b0c0de86af230a0186008906709fa140422b914f0a521bcc0968060837b00840c783890c32452400c8cc3037a0064008825905fe34ea12cc01104b106f6660801120ce132c27e81a9037a071c13b825d22890eee1dd8428885b18c405584590129106e0b381a687d731d46a58d4f22fe34f2108c5e7235d06f61f3861910d21ca40de41c58502027410841a7831e00741ca81c5034e288c1d7c227231d0eb601091f0842312dc12b41c587d607120d3c3ad075e106c3a58749031e084400880a9231611ac10181a71f323c8c17a88e70ade3e220d3d093212e344c6078759034e225c32b441b875a38221d7c3ad230e1d221d6c411086e0eb420d8439002218842358203075e3c842b684ad0996245c1a38413079e3e3410d8f8a88373acc0088621040610c21d6c42d075a0ebc50643ad8c420044101841b13fe0eb2216c6210022080c2164437886e461c21cc3af17510eb61d68e70858b0a7c3ac88e7095e1ce411b85130eda0b1221bd18713f110c63aa8f2c885b39d43aa8e248853008486643ad875a3c8220dc7791c8d10561fb81f685ff18644ff42278022117c5bd88dd044e124c2f38108844f0e24008920705fd08463108011013a129c140880708aa0ba416541c5842e311c10882270389104604e8376875f15a431083ae8803062c0c4825b03aa285a1fcc1dd061a02121f5c50512ea311c40282910c860ac40d643bb808e0eea17fd01705fd0f0e00683c287530e448de41979fde065a1cfc33912a50e1e0238872870b004c422437d808e119a0e1c5fd03850cce005853482430284199403fa02e00fa080c1210201009e0b380268133059c04c421d8d3608721b0c38f07090846148821086a70024387406b837601aa19cc56300650c4e04d8360807b2e2401e42d9808e1df216bd1831272157c83c42b58d42187441e42a38be2127a12ec09b0012))) (q (ReplayFast.packedGroup 6 0x8341108eec81c7018c4c281c48173022c01d877b021218aa020c26909ba26640208b9101722d1454282ab1bad02e68e18dda816f186c023819b10d102d601d808b008e123a045c0790076022c05a861b004202dc05c822b1b9102e626e80b901c604b4134821d01ca0802096cb1f20e5038e26e812d163241ca05cc4dd071a064a05bc02123e200ec3ce8771085627d401080b5011613740dd822304d2446405b80e31e3d02de26e822304d244640f9861b00f2069c252803b016e0b3405c8a14844701e48eb41bb8116137401d8021016a186c1c68079032736c413483af22e2064a05cc79d03c21dc40b2829b102e06ec3d683ef0c9902d605c80b5011600848678223045709bc853422380761dc43ce841303aa2d14869822321f63fa2111c85b13f906565a28fa68173022c05a822d04d2008405c8195043b137488c8b1f1fb1065601d808b016a08b401080b9032a04b4100c3171212164493689b3069e0804314419581ca09a4564801d0456386a072c0e5025b09140ca90aa817309a426e803b0ee21e7420981d5223202e4096820b9fce2d147f2412d807602e43ce8771085627d40ea841301c6091486b8b4521a102e626e8269223218841c680b9025a07ce1228fec825b470c17f40b981ca216c122812c816b12cc04584dd00f202e414280211b8a256c05a41d7804237145a28dc68083075c5a280408173022c01d821d23f202e40108193a386372a05cc62104d213741c6917100420eba05bc61b071a185405b86ae8117022c1af91e4811b16343f38331119d022e046808b09c6064c27180790172008458c826903e5022e046808b0e9102de3ce81e10ee207d410581bb0e3e097c40b408b807601e41488021011602dc8e190a8816f02e414887710f3a104c0ea91c3016d02e630d8c3c811b02e48f1808d09c6008458f8dc483af1ccc6ec408d8076008485180130ee21e74046841303aa220486840b983ae02e4271819283af00ec05c802103ae09a424484e303e72c7c1d741d780f236c40cac4230f3d02e605c803b00423dac092c77117be1e7205cc0b909c604940c9c021163e370a092c4e3007601e409280211b8e421413491c321aa0da488c8fe6824b00ec5368a1481730cd405c8c2881cb2e5c4848591062e49b4339833a81c7164445840b980761e743b881d5082618841c680790042420420d91712386432a05bc88121b1022e83980130ee21e74046841303aa220484440419102377201dc03b0ace1844199403b80822e1419a803b00823db4271808b00322b84639408b963e373a020c03b00820cd400c8d4b145234a2020c0410076008419a80b7011645947b740b780f200646898a291a19010601d8021066a01e40fb8223016e45946df403b80762e14010803b00820cd47c480b7803202d626e8269084a278c54286bf0b8e0aac150853d1582146c07180e4808301e4586803b80760064665403b80760cd4010804123d6022e26e8269084a278c20e8a850d7e15842b28403055600640c987910a7a2dbc56087f305ee0b44345863280830cd401d86210026363c3aa80b88077049400e801900f20cd468984dd0e261884009838903ee063c21289e3083a1d542b08565080602d41ee803b03e60a9c05b825b04da223440381d50342010432d848d01162bc434282a5032902de36f83dd016a004c31086bf0d8202dc38686e50ebe03943da920f06421efc3e987f70bde0bec240804103aa075c1c286dd06ce0d0416189d913b60e744eb42a7883a2a8412d888d100e07540d092270082477c2e5848b0fd900ee00986210a6e14f429f803b0d7e096c4038969062a21f47f8887883e7295468e412580f207ca05cc4dd0e2609a42128a85221e158415380b90d820cac17c812486bf011c1d642eb8c1e159a165c5d308090236310808c838b011c83b907d038a390a0cdc01303360f9c01d427580622312116c0791691088e6bb8db5145236ba10ec0790509071653487c883732b846b0407980f2048655486ab0c2a001437e40f78016071205fc61b0372265c34791d90c9101e603c86a10c3e289c03c8283017e1a8430f80f70002227c0c689510e420f648c740f786be0a0c30f86a11fee3ad418382fd010a314c391894f1f9502fe03c86a10506143c0c780bf01ee038475a830705fa048410e808503ba360c110822d04e904861418eb51fee187c350812081ef02fc19a8f8900f20a0c35083350c3e1154287801918ea353c07b8cda824315544a787650bf6484205fc07905061a8419a818f017e48c47b6818f00f21a8414180bf0c3e115400c8d2d025e31ba05fc61f0026223440382cb05d6254203cc33503ee02fc03c83eb03ee088a03cc079077e07dc09080be858b199c605839a80f302fc19a81f700f20b141f5cbcb15022ca2162c07903ee02fc19a8223910a1d244428a81147d01e603c81f7044602fc162801d003206441ddcc6101da326a162c07902ef0cd45e54079817e01e40fb81218446006440a82e1196e03dc632407983ee088c5b2812102ee497c16288cd00f201cc15b807d231d02fe05f82af831e0fa48c74275943a016a111c00b03c62d942b38031077e160c0e78255044609d205fc2af017e491a162c311228a05fc0e84177862204841628b6502ee184c8e44177862243f446491b6817f18842b381f7066a) (q (ReplayFast.packedGroup 6 0x132c6af827305261c6430b82e306f630ba027cf47009e282403889cd02ce03f40868ba715ba36a2086d05b1c8a4a32027c071139a059c07e804f075204345828a0a821b2b746d686f51b51013e6d0844d20b62c141e483cf0bb100f601c8051005e00f451a810d009e41147688c0919f5013e0b380fd0256136c514804e82573b645eb8ca0821b059c086878f076a27346ce410d939a04345e88add20ad00f60b3803900a203f401e8167208241143c78935209504366d08da522fa31aa07ec047019a415206bc16706f241ac3968d0680a30fa401c403d99762f5c7a740399ea200e47a58f49071a00bc01e80d7005e04ac07e88bd1db2014465040fd8d463d3c45c82671ea61874402850501fa25d201ec7c30079035e7a4802f01ae22e4862810c81af035c095cf47003622e468182671ea6096c34083d313ca280c31784cb118d035e01780d700790436133923c81af1a6c38c86171172096c4a8888304e6253c0e8403d80362b7c68340399ea200bc01e8f490072059c35180d7158611141fe810d13423d3c8cb868103da074c93681cf05e20c3c0e381d503be444411e808515961964832825b0e361d5c54e40398d46035c877855f090a00e206bc12b01ae006c45c826717263d3c4978d0682571a8c252812b025b22e41328692825743bc2af84c70996237c7a3410d888a21941fe8da31b4a2b2c8cb81099622071a06bc44507fa059c8218865159636740e38329062e49b445e83131da100f67a8802f025600f406b904d20a615a408481bd20a10426829861d025e367c00689fe81af00f482986a507fa059c06b905104ce1d64533896b0e663b9c0e3829f09961c24084855f134e1ce206bc16702be3b4c1328aa502e2071c0ed80a30706367a01ec0d7158e059c1fe90c1038e00f40868c1302ce0ff486081c70146111443288311b52369436d8c6a821b304c051810c807b25dc30c8c1302ce1b7c3f88379047608f41a182f302de05c41678215007904ae0178f471e92035c3dd816707fa43040e389ad082e237c1a583970996157c1e781091b4604ac5c9892720c104ae8328d5b16724442084c6a5248100be0b383391e8a00bc08481670672009c7a5410d888a2104909410982ce0ce4071caff1e9102e600f8e38805f059c19c8f450172059c19c8f5102ce0ce40178f550072038c084904d0bca48540af90531f7e299c82841099172099c60983651ea5038e0088f49011f1f14193855f0996456c5bd843d057e2132017c16706723d540b38339005e00e645c82651d3100be0b38339005e059c19c8adf1172023c82690510bca1c5c01c90530a26157c377823711a1023e0b3833915fd00be017903f14c24144047903f1b3e2f4421181db076a17641fa904e805f1f14193855f0996006c8ad88b9087a096c1308267005e15047a380e114de26cc3e2855f22b610f4017840f0826146407183d1035a31ac579870903b619742d286e881cb211c6ff40e3953248fa06bc01b1a1502e60b3833907d102de65f8061193902c601d901900c20432024c13705b100ee01d89c703ee012405b80b1110a2ca2058c1f7147e012600c8049008e02dc05c801d016222141378bca8173012400c801d016e0d1444289910ee21e744e5841303aa2d1464a40b1910a3182024c0490076139c1c0826f0e9101260248b5c810305fc4a84049816e00ec05c80b10092038c01d80b701021dc4158879d03aa104c01090fb0416035c07240b1871a2222024c0b70ee21e740ea8413007602e404081d700920c02040c79d03c21dc42158427002602c48b98867010102c63b882b10f3a078421584270c3e051c23081d909fe02c43d681ad05120502072c47d168a0e92071c049142902060d4846101c60762024c79d03c207740099173010a1dc42158427119a074c2e983570102118c02480e389fe157206bc79d03c21dc42138165053613fc40b82890f5a06b205bc0b7102901e63188078816f02dc4e3803a816f00648c780470076250405b40b9a31e00ec34d861f107902de8f58c65025e333a03cc4ff0785010602081dd23a60622020c04103c204aa020c0d7031900ee03c81f7031e02e407289990076002c0f18219039e2214020403b81c602dc05c80e5007607dc74e83f9163e0074442898a816f02e40728999007607dc3bd87710f3a104c91481d5021202dc19f8b451afe32b451d8df081cb07dc01d80e50172105400591c11d3903960fb803b01c603940968f0b1afa2b84779412d803232c45d38ca481cb07dc01d8ea1007602e4009862101c60e2c003875500323112071c1f70172011c01d83cc817300840fb803b1d3d010610682970c7500ee020803b011709d42b340418076022c4cc804700f207dc02080b90c36069c44282cd016e1a0c7cc826f1cb234a205cc0410076022c05c80e301ca2a045c640e5808e439c85a84230dae352a071c0471ba637546e084db12b631ea05cc9990ef61dc43ce841303aa04240ca80b588123a0a020c08b008207dc01d89990c3601e40d382cd016e221405a84dd025a0e6c4c84041817202d4045803b0082221426e8b1f1321010601d80b501c604b402080e5183a0742072c03103062dea020c03b011602d40718885133201e40c780e503aa0102096c41314e1038e05c80b5011601e401d80e3055903960e781d106aa) (ReplayFast.packedGroup 6 0x54c1f980cb0b623c4c0fc4145843a082c10a81d50f1e087a03fc09b139a0874105821503be45640f282ed025200240a2887b022a0c340e4814d010a0b9407488af00fe0fcc04a85b923ba1844413864b0f1d01fe0a6809100b2124403f421f82da3cca0a2c241090604a4004809b028a0b9c0a94145842a07943fd821d0416077c8ac82ed03ce03f41208483025203d405480cb0aae16c425885930bea17842ee85df08660fcc29681c90cfa46b4326878f11d2224c48988ef121a230419185af0289085612081290012026c10a421d848204a4004809b03c6085627280570866083e2fd85b902a5082e09480090672158c4bc81e31011015e02b849d09c9079e241809b14de079a0fcc8af11d60a620fbc6030865079e094809b22da0c4408c852d0bc2164c2d885b306a622bc27282e504fa077c042834d24bd06e620b83bc8353007c0ae416598be0efc112864881fb04a404d876905820b7c16d829881df011c7a440eb83be06a2064ccd90395030e04e828104a9025e16b903c80bb00bc7974037806e00b601680338066187c707862100621844003817d030608540ce883303a100de70480330c3e383c30d86211c0613641f889c503ed00b611c80370062183c07e8257043e0aec0198fef0186059430f861b0e4e383c310822b0b86065c075850d0bf6180c36281b9149607e44cc809701920cbc21980ef00ba00b470141b9832e180c70780330446231470188d9058903f601b80330c3e383c30d86210502082a01bc033018605947f780fd1c1e00dc140827b0372079c105ce091906380c169895b1c15079e0d99217043a46020dcc033103e3bac4e583cf034206e201bc033006e3bac0d0881f079e272c06180fd1c1e05940dcce1123be382a01bc03703aa00cc06180fd1c1e08ac7f7820b0576079c70181b91c1e302c440420b806e00cc0ce81750b320d4201bc0331fde063444681870002002c0078037033e18fc1284037806606cc0d080c301fa08d414f820b0cce229c162402d832e00b41e583cf006d082e707820b0dd6395201bc667073100b62868e0f0a9a380c3338759006e00b463041978ffe2adc1be40fd82ca3fbc3508283041e065c07e8fcb12a21b5441d85bb083d065e1a4880f079505967f78165032d08ae0618e12841f0a0c0d982432302098c0e48eb4832f083c0cb42098c420822111c5cd103a11d42f989a90ffd08868818c570bad087611282dc842b011c72488d91c85083e15e9216841b12641e4420b8066396c0cb8e428413004c200420190de061a0fbcc8f1c9e256c73141f38076010c59141938362064a0eec083006507665918a6d0329075e2b38338838b207c19c417f80262dea084c1bb021205fa0dec97916ca3fbc45541bb867207fc2fb8a6b0336074c3d788671fde0c620d5c20923020e8207bc00b0c3e2a2414780f683370ce42fb81ff03a61f2c1ff897082ff05fc2fb81ff03a61f2c0cd87af10ce0c943c0402b846a00aa0d4c1cf0b3a07420d3c031000a238c1278614831325e40c441a392f21e740d187b90fc9068e1c68013000e18848b88fe1091206c43c38e3d13ce029a0cdc3ff0cf902ae3a387450e8202aa0cac045200106260c487e48327217c0c34189860a1cc205cc0b9207905fe306803282cb0af41bf863f033d03f631080fc82bf010c0a3c03b072905060d281a31aa904de43488530d2a0dec3ef412b88d62c8a086cead00c23de2084c4610b0e456a07ec9511119036600f8e7681af008486740ab83a6456c3a887af0c51010657f8011804e3d2406c8f4b01ae004c31080ab1e9e00447ab805b0ace361423580411ea248bc36e40d99e92036406bcf491e8e009c07e80d71d3103f600791c0804f3d247978235018e00aa008cf49046a00444cc80d900563cba008cf4901563d3c0238f4d20d23d2c0088f530c3a009c797801301fa132c48b834708260f3c063821b1ea1009e461802681fb3d240238f4d143e03660558f4f13321e743b88bdf1ea1035e0238f4d14520fa47a540b38ace3612008c0b3002204bc6c2401180223d24018800d231502ce37a8f46802315a439784251d323d5c008906901663d3427b880b08260fdc9038f188167083c7ab40ab9e06011c7a6805b08d622144e58f4b1e5e00bc4aa91bf1ead01e65368dff1332014600f9168809f26dc207402f82ce0ce47a2802b9ea200bc01c8167007a014407e802b00f21a8c4a38ac30156013c1c59171146a10b48c583a7079228440e3831724da15f462040ab821233fa03cc16701fa01e405589770c320e1c56c8823161d02ae05580171bca302471f407982ce03f403c897715b2144c05989551ead02ce82d89e31da901e622c816701b202cc1e1807909960de406b872d0e6641ba059c0b3181206ac1da8d7481673b640598da48213415c6048ed481b311640b380fd19fe32846858245025e035c03c8c6a805700e401e802f002200ac51a918a809f013c67f8d03191226c4084833c805700f401c918702ce00e402880fd007a00ac055804f12ea2d6c5fc404f802e013a055ccff1912258c685402b82ce00f40088039005e18c4216845923160934055902300620edc1e185c1071618548ed869b22ba036414a802b0c09041e80b8106809f38fc36d8e40807b00e4017816700a200f4027810d1e8e237c7a5410d808e)))) (q (q (ReplayFast.packedGroup 6 0x27e070807116da2d4405480510002029c7ce8b97055e104c04f8339101a169c5da408380ca03840388b6d16a2000404186450076027c4068bb50b4e0f4c209839909c62a4c01d809f0002142454484cb16ea00c434f80a103de2cca050c2f10fc9027e78c80a31e99020e0708b51117a2dd2032c0510122020c04f80e1013a0044038803b00ca2bdc09d8aa51f0d027e0488f6b110a264c041c0830002005c65f91c10169020e04880f50002020c7018f6b08be46bc1e483390a56153440687728107024407a8031000203848e08f7d1c0a2bdc04f80831f0202847c28339101a159c08784891682362c2f48f87023e05e4763876f11510286070800123823df40188c06813b3d7c0238f5a81230ee4039801b197e000419c880d0062159c63289dd198d01460488051003203fc6604091814a04e402880430142000408a809102021944170809d099620fc79288351b0102760608051027200040488651003221341e78cc915ce331a048c0c100a200c4048813900860294070809d046a2c5474e8f771ef23dcc3b7856d084a3dd435089bf0e7e3dc417881a502d104560528115143204e40b380a1038d045640a8050814b02948f5805081ff008402840c180a202940d38bcb01c201440608019016d030609c83a3049e07440ea86a100a2069c8d98c1e80a304540a28f4900a2069c5f44051822a05147a480a5046a3d340708f47018201440f88f5508e60f1c7ab4051822a3d447a78115014a08d47a680e11e8e0304018800100a21d547a54051827204540528f4d01c23d1c0808d8503b60514050803100022d1402884131bfe103420783c701fd051608a80a5046a3d340708f47018204e401880011e063d3c3aa8f4b11ba26646c28f5103b62d1420988250f2d04e60a2803b022a04e40708f47046a267c060814b1e9604043b8879d1b0a104c0ea90fa8297051401d8115027208d44cf80c1006200142b5842523ce3d4a0a2c09d008a2c8c0d38f3c8273045405282351e9a00ec5aa412999561e7c6a54115867225e47f7824716ca021418382bb03f625f412981730395033e01d81c68117022c244803303121e1c1b9836b071a45c406780d9016a20f44cc875b0b2a116c89a81930f0607240cb85fb0f46157c00b8cc50f6e12b2045c08b008e02d2045c1bb0066159c0678b7f00c6022c0388363002e32746678cb7015e331207ec86f0f5103664bc8033036603f40dd82cd01b2485c10081d081fb2f3c0d98979031202ac3e8819b059a191a06cc1b30c8e1f2c3e887e4819f1dc43bd80cf016b007c47f408b869e0b1c2068d170b66056a019c6210116158c2c7808b0ac600cc0d4861b011600cc24481bb0bfe187c3888621008e05e40de85630062059c05a80fd01b2383c6478e6907b62d8c3ac8a5281b3011c06c8f5a81fb3fa45518fed1fce1d643408a5281b3011c1c680171a6e34ec17a910f046102d60238f7e8067022c2b1861b01fa00cc73b80171a8d00ce06c80fd011606f42b1861b016a00cc73140b5811603f430d861f0ac6036405a84d9002e229c69940d98116158c30f8b1d011603f41ef85630c36036207ec08b0ac6187c07e8115003e382208ac3df163903f607e808b0c3e158c70780171a6e26643ad859517b2355a07eca9901163df43ad859517b2022c2b189991785022e01d83e901fa0454094808b209a00ec30f8f5309b2256c67e408b8252045407e803b0c3e3d4c1e9839909b2022c4ee8da2825304541f480fd0076187c7a9861b209e0f7c83041158076186c7a783e901fa00ec7a480310c1e0f4c2d383990826132c09c840c81fb188401d8f4681f3420c6d8907320fe3b8c36840f381e6350a074c29f0475035e7638d8b0da23daa065c207029502461c5914880ef00ec030829c80cf06d40bd82e900ce01da03fc7d10c8d01d60da82f1070a0cbc0fe8075047e0a7c0cc81af0596480203ac013129901ce8c78afe80b33e2c1eb8cc280af2d5c07b403d813620c412084830252002401e83530532015c2b8926d13420c5c466887b0a5a0a2c2be80730a0e07dc02c4057807a0a6412d835309960904241809b139a015c2dc807509c9015e1208057048200f41a9809b139a0a6412d84cb090601d60ea81e302e203e202bc4e500ae10ca01ec241090604a4004809b007a15c415184d50b260b9c5108152807b026c4e6821d041608540ef82ed03ce03f424180f5015200f43978317161621ec17280e90abe15f445788f503f2477426586b10d3a1c0c03a88fb008612b47164075905e20a4138882a807b08540f281df0482120c0948009013600f426588af02a60b941738085061a21ea01ec07f0136273410e820b042a077c8ac81d50482120c0948009007a157c17381530b62164c2fa80cb01f20e640b68ae5095a478c830403d80fe026c4e6821d041608540ef915903ca075417681e70482120c094800910f6045418681c9029a021417280e9115e051489e8059012201d404a8b2b23ba140c33c80f902e20e640b6866307aa2b9413380d7007903e671680f90e260e4a0a2c9cd0012051402c820f0faa025424d864c828b273404883f323ba1844325407f8136273410e820b042a077c8ac81e505da0904094800900fe104c02c8091028a032c43d830d010a4774074861107e6192a065c2ed090604a4004809b05ce) (q (ReplayFast.packedGroup 6 0x1b5c220844909c2137c0114031804e0004028803b00822034002803f008e00c40cb860314b6158c1114031800a00fc03880311e3a026c74e80271eda32fc0238f6f146a3de400b8569025e10947018d8900ae3dd2018c047004e014401880f5014e1e2c014c97923c1009e01a800500a2009c19c8cbf00320102013c03500520384038813b15ee099429d8339004d00d619c80051626038419c8029004204b4592402980a200147ac80e1162e0272002c005005200fc0288031000200d425280a700c201147a5833914b620344968f8d1f1625f43408059034218ca022c035094a014400280a7015200a44108af8806b00a40288035008a296c7a686931e8a06d47a9801f221e2b3c0ae4045800a00a40288045016a029a022c029006a011401f804d1f1a012c7a5404d805200d4022801f00a200bc5a98031003633240ae804d078a0192026c1fd06ba014458b807503a501160148051005e2d4c1dc8001101a01ca01ac0210051001601480a31526026c014803f0002001475080351f1a01145a9803b1e962034025cf8b00b2007c5a38ab31c0d0116014803f000a026c7508083006b00fc0288f5d14b63d2c01d8c1a800b00a40228005006a3e7c0108051000200bc7a8880d16a500d601483b914b601ca002c09b00520144312801f00a6296c0028e011bbe37fc025803b1645001601880050146185452d809b00520ee40288001150e238c10291a1065e0c340858d0500f610f44a2846d045221948cd80850cee1e0437c86f1218a01940f5804d076600d40364065807602ca029c0290062007c02280011c1a014c93689ff1f55014e0fe80211ea10116014865f014603d41dc805100620014022805324da057c0178b5300ca07f42749171128e23ec4f18f5280cb00a400f80011c1620346ff4053805200c400089ff0491011601484450062000400d919713fe07b49368cce805300fc02880310002011401d804114b620340298f7b1f023dfc0148f1f16da019493689ff1f0d01960f681fd067a3812014c053008a0004028803b008220347bf8a5b1f0200fc7bd8f5b006200144108f7d15ee06d47c1910f05ea3e1c8b88f8500523302029c04500a200ec020803f0062014c49681fb0cc2074a029ceeb008e014405380530cc20c0c0d7405380a23bac02380a700a601940d88a5b0062000403385f1038607a48d78155022e04c41d8406780ca3bac0d881c507c60f940188001012a019c08b806903c2078c1d84069806200040c681cb00d2037c0fd80f680cf17ac1084065838a0f8c1f2803100021f741104053836225e4018800103fa014c0d78c2b0196078c876405383c20602022c051067201040308045017604ac79a404580a20ce40208061072200fc00080450ca201940298f5d1f16012c750406580863da408681411641014e19c805100822fbc0008045006227fc04c404580a20ce402080611eb6168c74f404180223d1201fc041007e29b402d404194b600fe0288041094a011c022803f1772048a01fc067007e0194020804706ba014c02280a30722023c03e8f57012202c2047ce9514722a1203ec2f523fe443c3cd4053808a01940338041094a06d401f80511ea63d947d78ec323fe1422022c06500ce010425281b5007e01440008339101a01147b28fa71f5e3eb42848fa10ede0bd4340873f00a619a2022c0670082129402880451ec63eac5f08baf063d011601f804100ce01940da8051067200044068031045e102c36280451ed23d9c7b082090eb21c2c340917515a5011601f8041008e019c0328339000220341ae80451f623e947c38ead0e161a04134862f0d7a0f5c1844045807e010403281b5067212941ae82090eb206c402280a1013d011617a910f0e761dbc75540418082019c022807d011e2da47c0407d86720004406803f00ca01447bf901702d63bac2a58cc7002e382c113845f00fa029a047c339007e0194340808f1f0a3e1c3b786010cd207b421e810f22b6074c70281110115023e0e281031dd501160288045014e023c05ac01b18ed023e01f814f00ca0004047404580ca010401f83390002203405a809b016e3ea47cb8ea71f3e039c7d38a89008902de00f806500820ce4000880d006202dc1bd81b10dba062c0ea80fd0ee2066420981fd168a382a05bc06500820ce4022c79d03c244fa020c0b5008a00ec0204045808a2d4c041c0210105011605a801100ca018405a803f0176014402288bd159901160328061016a011479e89ef1d4d011603280610722011400c89ef016d02d6028803f00ce01947b48f631ece2fd43b7805100020ce44068f61016a3d6c0e28213244902d60288b1680cf0194028806702922c5c7ad406780ca0abc0418b2503460abc032803100ce00fc0008f4d0022023c7aa409f96a2443c284403f806200148b8803f013e2c9403280b512f21e740f091e0816b3d5c86287710f3a07347a940a5816a08e204fc03f02ce020c0ee807881070144017403f80ca00ec0008083164600fc576408380ca063c000841100ca01840418091117a014405380f51521024603281b515be0eb2041c0511691019604180651e3a026c74e80511eb202447a3803b117a3cca048c083013e0244412858e813f020c19c8001101a0244106845f0b1d024604180911ed5020e03280310106027c05189f11e59) (ReplayFast.packedGroup 6 0x105c6de40338672008a018c61b00621f445ff847e805f08f412e402b9a2241d455a8ee480472bfc01580111e96008c01781c714323d22017c02300563d240178b23006a11ac1018194805f00cc7a480c7005d00ce0088f4b00663d1c8b68f57082e00447a5891d004500ce0118039006600447a5916d123a3d5a01cc203007e31ac6ba802322da3d5c188802b0f1a3d4c350807521fa010412d80890e5a0b244bb8da48067004420e8f4a80573d240b38023006a004c04a40239e9a03bc00d8be900560e3c019802311c60bc4015801119f633940da8f53007232848888cf90d5a27ec090831c807300ac67d81b51ea633940118a8703aa46ca015c01b007200ac0248ce48057008c093805b0056238c543832f00223d2c148805300d607d43b0841706150126011812700b62a1c0ea80111e96059c0b8825b224e1ab44fd809d038e22847ab402b8092049c7a9801b1942138c015839a8093006c01cc0111e962e4c681402b8022105c7a540239ea200ac011804700ca00e2015c0110a223d2a011c0231ea606d4033805d1e8e008c7a981b5008e3cbc015869f0a1e096c87e829f02c63d5c0088f4b0036105c04785a71a12340c0b781a10091017602e806780463d4c34f802b1e8a0a0c287402b80ce3d441c78033071e00447a589ad0055019e7a88011038e3d2c03390c11ead019e7978121005d008e0088f4b00463cbc7a8806700da071c86081211ead01b635686b1062243f4287804104b6016c036829d10c60322036c0111e96111419b88410231019e02e8023804601961c780338036001c0098cfa8057006c1998c6a80470e3c0088f4b00360ccc90f8c6a8023027c03280110ace17b4019401180ca0044011809f09123d5c015806700b60db401791830d5a24e42af879505e21d0c18388e71ea613b402b854f035a1dac13c80ea80cf00440118078805700ac008802303b101960088023013e011c03292210022008c04f84891eae019c7a9802b008e1f9c209888103aa073c04680e480cf01940088023013e011c048858d2441019601580110046027c03680651ea606d41c0801480cb00ac0088023013e12247ab80471d322ebc032801b012d01960088023013e12247ab82d719f100ae04f802b008e0044011806680570044011809f09123d5c01591831272055c2af82f111ce3d4a015c09f06ba00440118f470142027c023801100460e34051802b00ca3cba051cd9b207a46a467c40a186e2027e00880231e99000600080d4813b0004125404980020122046c0010119026e00082768133000415440958002462a048c00101e1023e00082d4811700044e6408380020d6203fc001065901f6000901c80f700041b1407580023ad2039c001027d01c6000872a80db00045bd406580022f02031c00101b5015e00084c4808b0004263402780020372003c001000d0096000825680470094011819b021202ac5134023804a0ce44bc82cd00460364018802680470ce40de8023008a2a3c0ae40458672018c02b808a804700040228339004a075c01190c71a8e37448d4817f2161008e7cb8339008a00940eb81bd151e008c0928065003e4282032c36f0846467a011ce611ace324c4ee83d71ca61dc40098022808b009419c804714b622143ad859500e210f40f6808b01b20fb2012c001067206f430d80450066042401385ed06e606c4012875b0b2a0d8c0ce88c5087a0eac0f6811b053e0bc411f9093232e4252012c339006617b4032801f1ef90046012801080d305d40f0897d010900c60d8807e804b158c05280010672296c442875b0b2a0d8c4628b7b087a07b4009806901ea022c06c803100da37c46b48c9509b6108c012406da32e325c6f98d6b17ba136c012403180623952034c00106722dec00988c500d201cc0b0806d00e101ce0008b7b002622140458e1880e3000446283630b2a1d6c013837303260eac0e4811a80db00045bd80130b2a07b43ad843d06c6296c0de816707fa186c019817d004e067414f82b909761a341198a851ded01a600084a5067206f41b185950eb60eac46288a709b601a40138b3d023606c442f87e305e207240c3829f0c3e08fc38a406980020d8c442808b1bc1004600880c500b50046000806d237e3d5c0388011062201a479784a5071a262426c8f532442226447d87c315fe413c0a18cfc802301a4797801100e600bc4cc8a6d017101ce000807123721a8454c8f5280e301b47a3800106ee038c74c8001237e3d5c0348f2f0f1a0ad47a9406980d2038a036c0111e8901a6000816702fe00d2008c00100d22dec0098f47000201a41c68bc10022006c5db8ca080d308d47978079005d019e53680e4807300e479740658ac6382202cc999020d00e611a803880af011c1ad4005800a4572029c37b017d01463f28338809b0024061404b83e610ba022c3e10065010600088be807f000441840359e8e016c01a8f4700b60fa47a58001231611ac0ca800915ba366201ac0012316003c4428b2d1e9500c68cb8e56804f44fc18187e48047104c10d4005a2be15441e54001800a000453c80228003008c013803f000200c401a880d03723e2a01ac023004e00ec01f81b91e9500c6011803f17262aba011c03f00623dec0028f6b01c22bdc013800100a200ec020880d1efe2e6c5ce8a5b1f02105c082840311be))) (q (ReplayFast.packedGroup 6 0xf9c0b781a1003605c200cc013007600641cf816e803f004c01d806102a2063c1c3807706ea1a544de88a5003d008e0098001007601840a880030d4223540ea91b3000a352a005c001002e002c235817680431bdc03f807700f9007e00c8013073e4a5c6a5400b80260254006800100c200ec0a881210016001463a839f0769002e0098095001a000401d806102a20b843388d3d05de373a004d1b31a95001e00280070026002400540119332004200ec1910ef2012a00ac0010076063c8a2808911aa281c92f4009800227240008009110a463a004c001231e000440a800100760e440048095002a2a340e38311056623640794009802e022c5dd8002800f004c0028001003a008c68980071a2228a4076800318da002401e8cd5012a00a2003c00104b2004c0038025018a344a00ec001000a051c000801d003e002435d401f8056000400e8021007600b4001801f04ca2c840b881d5005e104c013811d00bd00be00981a107360e5c26d83cf0252353443b839e805b00ac000801d0086008401d803d005a00bc6618a8b019d00be00981c71a9e0fdc69e402d803a00ac01084171985009e00984171a79008600980010086004401e8009004200b401384cb140a0e6c209804e805b0004021825b12da05c40ea91b08043004c01e8133026a46c402a804e803b004c000802b003a35240108013000200ec63a802d0a8e34f2016c0cd135a009200ec007004a000400e802d102a0314641402d8002463c000804315ba06fc63f402b800200bc021802d006200ac00e8007004a11ac1dd402b800200ac019802c806300b40158001006200ce01d80cd231d00c60178001117a0ff400e8031004a11ac50c8c81007a033a018c3fd000200ec1e081c7007a3272016c02d000206dc0c8402d805a0002017c00100762c8c016c46b231d00ae00b800108d60ab2014c3c1004b001466040238076339c0218d1c803f0aac4f7401b83aa0592009c33500010046000803b002e22145918017110a005c00d803f00020044009801f0d4226fc5278019076a318200fc017202e00040018e0f00324a5c0d28c9500b204da00dc0030002005c442801d008e382400080191502323200bd18f0001004e00e80008023004c008806e802700440018001007622f45914011800e0004001803b002222141fd4011910a2e02007c2b70e3e020a005d1eb0001001e0108000800b0064000400396620006000856300450006000800707160292000c023001e011c00088f301490006011801f0066004c0018023036600140078047002e002c000801103960bc40cf829f047e03e47b2801b0056343490f8c6c800b0094011803312f201a2001c00f0d3e00cc01180250312000c0028979024e014446180710102073c069915123ed00960118b090046007e007804703fa029200bc023006625e47f78b65010a07ec183897d02ea072a007c00f0046158c01980130b1d003e00b800f0046296c019800b0022007c0128a291a6214446a440259a5e2edc69e401f803e2eec69e401f9776056200bc0230ac6003c00880171c12136c4f4400f8046296c0198005003e4604007873500a1007e019801300023a7400080110066002c0098025003e059c75280291af618f46314029a43e106436b8aea804b3c1c7798d7d098632a200fc02314b600cc009800b0002007c6bc8ef7083a27dc2b18de8803f105c019800b00022b746bf86d718c5003e0188192800b00140118563006600b43108a5b0c3600441118603008e065a002c02300661844003802d0c42296c30d8011003e011c0c181d1039e07b430f800100520c0c2d680251e4200140078f6c805b008c2b180a4804b009400b8d27067a3492012c047002e32746628ab9196d007e02380230ac600b2007cf8b0f6e256a002c047195234846a280af1a7900060118033000201ec0078005151e0292000c01100660a040008023051a2a3c12d87e3053e08ec09e400f800200cc007802312f200440f1804d00f62a3c4048133003e096c143808503f6072c178802e800300cc007802312f200440008a5b03c60bac01e804d00f62a3c4048133003e096c14380d1031202140fd81cb00a60bc401280452486015a012c23d00b5007e01981e30046061410c81ae8003008c01c8005151e0002002c033001e008c7f784a70136017417e80248003008c019800f0002001430f8a89227624b2002c023006600040328049007200040318033004601ec0078a63006e00140f0801f03fe07d40cd85d106d61e0434385f51655007e0198621004625e404980110bfe02f4033801f0069019e22380d680c700cc033862100c5019e011803300cb24b43c3913a80c7008c019807b14c6003c4bc860f000a0784915826b0226018a002c033004606140d891948003008c0198039001e00041b980fb00e5000601980390092003c04d81e1042e2234052800500010176019800f0c1e02643c5809a807300cc0118281151e00cc1408049050e008c0c48979051a02140fd803900f6004402e805b182a05cc4be405d8066008c4bc8287051a02140fd825b1122072c0b980e90331016e3f0840712e602b47eb4039804600cc4bc8287051a00e40424053804600a4019404986c200ca01cc0330356008a01ac435006a00e418d841d010e214201cc90f1b8d00d621a8a5f083a) (q (ReplayFast.packedGroup 3 0x1c92340038026005c000812100c200440018009000a17f42fa83e30b2600fc22c800b0232037c00a400b8076071c5088190800b005c0048001024200141f38ad910a6153c1be86a7001e25dc010400580121a4400b80030002051c04a800d00020184008800b000a34fc41a8c728017000409082e1000201840088001031e00ec0e0800b034a1512005c0130ad204840b681d511aa166c49086531239002600b8003000211ac030800100220072001c01700020184008803b0016071c001846b056a2c8c00988d503aa00140048caa8007004c01190fd0a1e096c1888041000200ec030815100060efc00f827f0032) (ReplayFast.packedGroup 1 0x1000e491c002800900062fbc00040098002018435d4005828e0002001c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41357 : (runProg 6 (evenMask 217) (s41357,get4 s41357 0) p41357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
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
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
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
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h54 h57 h68 h69 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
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
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s41357 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7497,(R u65 Z21 65)⟩,⟨(R u85 Z1188 85),Z5702,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6500,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),(R (R Z7057 u11 11) u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z351 u67 67),Z5046,Z7698,(R Z351 u67 67)⟩,⟨Z1341,Z5814,Z1341,Z1341⟩,⟨(R u48 Z2039 48),(R Z6731 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u54 Z2841 54),Z7159,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z645,Z5370,Z645,Z645⟩,⟨Z1499,(R Z5998 u68 68),Z1499,Z1499⟩,⟨Z2180,(R Z6811 u68 68),Z2180,Z2180⟩,⟨(R Z3047 u115 115),Z7261,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z927,Z5564,Z927,Z927⟩,⟨(R u96 Z1655 96),Z6232,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,(R (R Z6917 u11 11) u75 75),Z2333,Z2333⟩,⟨Z3258,(R (R Z7366 u11 11) u75 75),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3881,Z7535,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1232 96),Z5738,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u54 Z1941 54),Z6568,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2558 113),Z7079,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z449 65),Z5135,Z7734,(R u65 Z449 65)⟩,⟨Z1362,Z5836,Z1362,Z1362⟩,⟨(R u112 Z2074 112),(R Z6751 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2928 113),(R (R Z7180 u11 11) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z692,Z5408,Z692,Z692⟩,⟨(R u32 Z1523 32),Z6064,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,(R Z6840 u68 68),Z2223,Z2223⟩,⟨Z3092,(R (R Z7299 u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨Z989,Z5601,Z989,Z989⟩,⟨Z1751,(R (R Z6262 u11 11) u75 75),Z1751,Z1751⟩,⟨(R u48 Z2349 48),Z6963,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R Z7385 u11 11) u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4732,Z7589,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1281,Z5759,Z1281,Z1281⟩,⟨Z1980,Z6628,Z1980,Z1980⟩,⟨Z2673,Z7104,Z2673,Z2673⟩⟩,⟨⟨Z491,Z5199,Z7768,Z491⟩,⟨(R Z1407 u75 75),Z5860,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2130,(R (R (R Z6770 u11 11) u68 68) u75 75),Z2130,Z2130⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7205,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z723,Z5453,Z723,Z723⟩,⟨Z1572,Z6128,Z1572,Z1572⟩,⟨(R u48 Z2253 48),(R Z6859 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3132,(R (R Z7318 u11 11) u75 75),Z3132,Z3132⟩⟩,⟨⟨(R Z1038 u68 68),Z5635,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u3 Z1783 3),Z6308,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2389 112),Z6998,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,Z7415,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z299,Z4901,Z7612,Z299⟩,⟨Z1312,Z5793,Z1312,Z1312⟩,⟨Z2017,(R Z6713 u68 68),Z2017,Z2017⟩,⟨Z2795,Z7138,Z2795,Z2795⟩⟩,⟨⟨Z565,Z5317,Z7802,Z565⟩,⟨(R u96 Z1446 96),Z5926,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2154,(R Z6790 u68 68),Z2154,Z2154⟩,⟨Z3005,Z7238,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5503,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1606 96),(R (R Z6172 u11 11) u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2300,(R (R Z6885 u11 11) u75 75),Z2300,Z2300⟩,⟨Z3181,(R (R Z7347 u11 11) u75 75),Z3181,Z3181⟩⟩,⟨⟨(R u85 Z1126 85),Z5668,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1844,Z6380,Z1844,Z1844⟩,⟨(R u112 Z2431 112),Z7038,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3656,Z7453,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3858,Z7513,(R u65 Z66 65)⟩,⟨Z1192,Z5707,Z1192,Z1192⟩,⟨Z1899,Z6508,Z1899,Z1899⟩,⟨(R u112 Z2484 112),(R (R Z7061 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z377,Z5053,Z7704,Z377⟩,⟨Z1348,Z5823,Z1348,Z1348⟩,⟨(R u48 Z2047 48),(R Z6735 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2847,Z7167,Z2847,Z2847⟩⟩,⟨⟨Z654,Z5378,Z654,Z654⟩,⟨Z1504,(R Z6008 u68 68),Z1504,Z1504⟩,⟨Z2184,(R Z6816 u68 68),Z2184,Z2184⟩,⟨Z3052,Z7268,Z3052,Z3052⟩⟩,⟨⟨(R Z932 u81 81),Z5573,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6241 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2337,(R (R Z6922 u11 11) u75 75),Z2337,Z2337⟩,⟨Z3262,(R (R Z7370 u11 11) u75 75),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4448,Z7540,(R u3 Z151 3)⟩,⟨(R u96 Z1241 96),Z5742,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1954,Z6576,Z1954,Z1954⟩,⟨Z2646,Z7084,Z2646,Z2646⟩⟩,⟨⟨Z459,Z5156,Z7739,Z459⟩,⟨Z1373,Z5847,Z1373,Z1373⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6756 u68 68),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2936 113),(R (R Z7185 u11 11) u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z702,Z5412,Z702,Z702⟩,⟨(R u32 Z1534 32),Z6080,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2232,(R Z6845 u68 68),Z2232,Z2232⟩,⟨Z3101,(R (R Z7304 u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨Z1002,Z5617,Z1002,Z1002⟩,⟨Z1755,(R (R Z6272 u11 11) u75 75),Z1755,Z1755⟩,⟨(R u48 Z2359 48),Z6968,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,(R (R Z7393 u11 11) u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z287,Z4829,Z7595,Z287⟩,⟨Z1292,Z5772,Z1292,Z1292⟩,⟨Z1991,Z6648,Z1991,Z1991⟩,⟨(R Z2677 u115 115),Z7121,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z500,Z5255,Z7779,Z500⟩,⟨(R Z1411 u75 75),Z5864,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2135,(R (R (R Z6775 u11 11) u68 68) u75 75),Z2135,Z2135⟩,⟨Z2984,Z7209,Z2984,Z2984⟩⟩,⟨⟨(R Z749 u11 11),Z5476,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1576 32),Z6138,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),(R Z6865 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R (R Z7323 u11 11) u75 75),Z3147,Z3147⟩⟩,⟨⟨(R u85 Z1070 85),Z5644,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6324,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),Z7006,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3467,Z7435,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z308,Z4953,Z7619,Z308⟩,⟨Z1317,Z5799,Z1317,Z1317⟩,⟨Z2021,(R Z6717 u68 68),Z2021,Z2021⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7144,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z607,Z5343,Z7827,Z607⟩,⟨(R u96 Z1456 96),(R Z5957 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2162,(R Z6796 u68 68),Z2162,Z2162⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7242,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z894,Z5507,Z894,Z894⟩,⟨(R u96 Z1643 96),Z6184,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2312,Z6895,Z2312,Z2312⟩,⟨(R Z3208 u118 118),(R (R Z7352 u11 11) u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1138,Z5677,Z1138,Z1138⟩,⟨Z1850,Z6400,Z1850,Z1850⟩,⟨(R u112 Z2435 112),Z7043,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3675,Z7458,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3862,Z7524,(R u65 Z70 65)⟩,⟨(R u32 Z1209 32),Z5724,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6528,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u113 Z2509 113),(R (R Z7066 u11 11) u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z5072,Z7711,Z383⟩,⟨Z1353,Z5827,Z1353,Z1353⟩,⟨(R u112 Z2058 112),(R Z6740 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u118 118),Z7171,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z663,Z5387,Z663,Z663⟩,⟨(R u85 Z1509 85),Z6036,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2188,(R Z6831 u68 68),Z2188,Z2188⟩,⟨Z3074,Z7287,Z3074,Z3074⟩⟩,⟨⟨Z941,Z5583,Z941,Z941⟩,⟨Z1712,(R (R Z6250 u11 11) u75 75),Z1712,Z1712⟩,⟨Z2341,(R (R Z6926 u11 11) u75 75),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7375 u11 11) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z4620,Z7546,Z161⟩,⟨(R u96 Z1247 96),Z5746,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1968,Z6592,Z1968,Z1968⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7088,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z478,Z5183,Z7748,Z478⟩,⟨(R Z1384 u11 11),Z5852,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨Z2110,(R Z6761 u68 68),Z2110,Z2110⟩,⟨Z2946,Z7191,Z2946,Z2946⟩⟩,⟨⟨Z707,Z5416,Z707,Z707⟩,⟨(R u96 Z1548 96),Z6100,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2239 u75 75),(R Z6849 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3108,(R (R Z7309 u11 11) u75 75),Z3108,Z3108⟩⟩,⟨⟨Z1017,Z5622,Z1017,Z1017⟩,⟨Z1760,(R (R Z6283 u11 11) u75 75),Z1760,Z1760⟩,⟨(R u112 Z2375 112),Z6983,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,(R (R Z7397 u11 11) u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z291,Z4868,Z7602,Z291⟩,⟨(R Z1301 u81 81),Z5780,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2004,Z6668,Z2004,Z2004⟩,⟨(R u54 Z2749 54),Z7129,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z504,Z5284,Z7786,Z504⟩,⟨(R u32 Z1420 32),Z5868,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2140,(R Z6779 u68 68),Z2140,Z2140⟩,⟨Z2992,Z7217,Z2992,Z2992⟩⟩,⟨⟨(R Z773 u75 75),Z5490,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1582 32),Z6148,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),(R Z6870 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3155 u117 117),(R (R Z7328 u11 11) u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5649,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1819,Z6344,Z1819,Z1819⟩,⟨(R u48 Z2407 48),Z7016,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3572,Z7440,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u135 135),Z4987,Z7630,(R (R Z324 u5 5) u135 135)⟩,⟨Z1330,Z5805,Z1330,Z1330⟩,⟨Z2025,(R Z6722 u68 68),Z2025,Z2025⟩,⟨Z2823,Z7149,Z2823,Z2823⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5358,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1466,(R (R (R Z5968 u11 11) u68 68) u75 75),Z1466,Z1466⟩,⟨Z2168,(R Z6800 u68 68),Z2168,Z2168⟩,⟨Z3026,Z7248,Z3026,Z3026⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5531,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1647 96),Z6200,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2319,Z6900,Z2319,Z2319⟩,⟨Z3223,(R (R Z7356 u11 11) u75 75),Z3223,Z3223⟩⟩,⟨⟨(R u85 Z1175 85),Z5686,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1865,Z6420,Z1865,Z1865⟩,⟨(R u112 Z2472 112),Z7047,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3716,Z7465,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3874,Z7530,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1218 32),Z5729,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1931,Z6548,Z1931,Z1931⟩,⟨(R u113 Z2551 113),Z7072,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z405 u68 68),Z5101,Z7717,(R Z405 u68 68)⟩,⟨Z1357,Z5832,Z1357,Z1357⟩,⟨(R u112 Z2067 112),(R Z6745 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),(R (R Z7175 u11 11) u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z669 u69 69),Z5395,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1515,Z6048,Z1515,Z1515⟩,⟨Z2203,(R Z6836 u68 68),Z2203,Z2203⟩,⟨Z3080,(R (R Z7294 u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5591,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6256 u11 11) u75 75),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2345,Z6946,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7380 u11 11) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z4712,Z7563,Z262⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5750,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R Z1975 u118 118),Z6608,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2667,Z7096,Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5189,Z7753,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1395,Z5856,Z1395,Z1395⟩,⟨Z2121,(R (R (R Z6765 u11 11) u68 68) u75 75),Z2121,Z2121⟩,⟨Z2965,Z7198,Z2965,Z2965⟩⟩,⟨⟨Z718,Z5439,Z718,Z718⟩,⟨(R u96 Z1558 96),(R (R Z6108 u11 11) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2243 48),(R Z6854 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7313 u11 11) u75 75),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1028,Z5628,Z1028,Z1028⟩,⟨Z1765,(R (R Z6290 u11 11) u75 75),Z1765,Z1765⟩,⟨(R u112 Z2385 112),Z6988,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,Z7407,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4887,Z7608,(R Z295 u69 69)⟩,⟨(R Z1306 u81 81),Z5787,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2010,Z6700,Z2010,Z2010⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7134,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z508,Z5308,Z7796,Z508⟩,⟨(R u32 Z1432 32),Z5872,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2144,(R Z6784 u68 68),Z2144,Z2144⟩,⟨Z2996,Z7221,Z2996,Z2996⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5499,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z6164,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),(R Z6880 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u54 Z3163 54),(R (R Z7343 u11 11) u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u54 Z1113 54),Z5654,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1832,Z6364,Z1832,Z1832⟩,⟨(R u48 Z2411 48),Z7026,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3616,Z7444,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z346,Z5026,Z7691,Z346⟩,⟨Z1337,Z5809,Z1337,Z1337⟩,⟨Z2029,(R Z6727 u68 68),Z2029,Z2029⟩,⟨(R (R Z2836 u115 115) u117 117),Z7154,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z622,Z5363,Z622,Z622⟩,⟨(R Z1490 u21 21),(R Z5988 u68 68),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2172,(R Z6807 u68 68),Z2172,Z2172⟩,⟨Z3038,Z7255,Z3038,Z3038⟩⟩,⟨⟨Z923,Z5557,Z923,Z923⟩,⟨(R u96 Z1651 96),Z6212,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2329,Z6907,Z2329,Z2329⟩,⟨Z3229,(R (R Z7361 u11 11) u75 75),Z3229,Z3229⟩⟩,⟨⟨Z1181,Z5698,Z1181,Z1181⟩,⟨(R Z1869 u68 68),Z6440,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2476 112),Z7052,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3759,Z7491,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7498,(R u65 Z23 65)⟩,⟨(R u85 Z1189 85),Z5704,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6502,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2481 112),(R (R Z7058 u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5047,Z7699,(R (R Z352 u67 67) u69 69)⟩,⟨Z1342,Z5815,Z1342,Z1342⟩,⟨(R u48 Z2041 48),(R (R (R Z6732 u11 11) u68 68) u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u54 Z2843 54),Z7160,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z647,Z5371,Z647,Z647⟩,⟨(R u85 Z1500 85),(R Z6000 u68 68),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2181,(R Z6812 u68 68),Z2181,Z2181⟩,⟨(R Z3049 u115 115),Z7262,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z928,Z5568,Z928,Z928⟩,⟨(R u96 Z1656 96),(R (R Z6234 u11 11) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2334,(R (R Z6918 u11 11) u75 75),Z2334,Z2334⟩,⟨Z3259,(R (R Z7367 u11 11) u75 75),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u11 11),Z3883,Z7536,(R (R u3 Z113 3) u11 11)⟩,⟨(R u96 Z1235 96),Z5739,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u54 Z1943 54),Z6569,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2574 u118 118),Z7080,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z5137,Z7735,(R u65 Z450 65)⟩,⟨Z1364,Z5837,Z1364,Z1364⟩,⟨(R u112 Z2076 112),(R Z6753 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),(R (R Z7181 u11 11) u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z694,Z5409,Z694,Z694⟩,⟨(R u32 Z1531 32),Z6072,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,(R Z6841 u68 68),Z2226,Z2226⟩,⟨Z3093,(R (R Z7300 u11 11) u75 75),Z3093,Z3093⟩⟩,⟨⟨Z992,Z5606,Z992,Z992⟩,⟨Z1752,(R (R Z6264 u11 11) u75 75),Z1752,Z1752⟩,⟨(R u48 Z2350 48),Z6964,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R (R Z7386 u11 11) u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4755,Z7590,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1283,Z5760,Z1283,Z1283⟩,⟨Z1988,Z6632,Z1988,Z1988⟩,⟨Z2674,Z7118,Z2674,Z2674⟩⟩,⟨⟨Z492,Z5221,Z7769,Z492⟩,⟨Z1408,Z5861,Z1408,Z1408⟩,⟨Z2131,(R (R (R Z6771 u11 11) u68 68) u75 75),Z2131,Z2131⟩,⟨Z2976,Z7206,Z2976,Z2976⟩⟩,⟨⟨Z739,Z5463,Z739,Z739⟩,⟨(R u32 Z1573 32),Z6130,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2254 48),(R Z6860 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R (R Z7319 u11 11) u75 75),Z3141,Z3141⟩⟩,⟨⟨(R Z1039 u68 68),Z5636,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6312,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2390 112),Z7002,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,Z7416,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z300,Z4902,Z7614,Z300⟩,⟨Z1314,Z5794,Z1314,Z1314⟩,⟨Z2018,(R Z6714 u68 68),Z2018,Z2018⟩,⟨Z2796,Z7139,Z2796,Z2796⟩⟩,⟨⟨(R Z588 u11 11),Z5320,Z7815,(R Z588 u11 11)⟩,⟨(R u96 Z1450 96),Z5930,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2156,(R Z6792 u68 68),Z2156,Z2156⟩,⟨Z3006,Z7239,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5504,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1607 96),Z6174,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2303,Z6891,Z2303,Z2303⟩,⟨Z3194,(R (R Z7349 u11 11) u75 75),Z3194,Z3194⟩⟩,⟨⟨(R u85 Z1127 85),Z5669,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1845,Z6388,Z1845,Z1845⟩,⟨(R u112 Z2432 112),Z7039,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3658,Z7454,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3859,Z7515,(R u65 Z67 65)⟩,⟨Z1193,Z5713,Z1193,Z1193⟩,⟨(R Z1919 u69 69),Z6512,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2485 112),(R (R Z7062 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z378,Z5055,Z7705,Z378⟩,⟨Z1349,Z5824,Z1349,Z1349⟩,⟨(R u48 Z2048 48),(R Z6737 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2852 54),Z7168,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z656,Z5381,Z656,Z656⟩,⟨Z1505,(R Z6020 u68 68),Z1505,Z1505⟩,⟨Z2185,(R Z6817 u68 68),Z2185,Z2185⟩,⟨Z3054,Z7269,Z3054,Z3054⟩⟩,⟨⟨(R Z933 u81 81),Z5574,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6242 u11 11) u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2338,(R (R Z6923 u11 11) u75 75),Z2338,Z2338⟩,⟨Z3264,(R (R Z7371 u11 11) u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z4492,Z7543,Z158⟩,⟨(R u96 Z1242 96),Z5743,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1955,Z6580,Z1955,Z1955⟩,⟨Z2647,Z7085,Z2647,Z2647⟩⟩,⟨⟨Z471,Z5158,Z7740,Z471⟩,⟨Z1375,Z5848,Z1375,Z1375⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6757 u68 68),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2937 113),(R (R Z7186 u11 11) u75 75),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z704,Z5413,Z704,Z704⟩,⟨(R u32 Z1535 32),Z6088,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,(R Z6846 u68 68),Z2236,Z2236⟩,⟨Z3103,(R (R Z7305 u11 11) u75 75),Z3103,Z3103⟩⟩,⟨⟨Z1005,Z5618,Z1005,Z1005⟩,⟨Z1756,(R (R Z6280 u11 11) u75 75),Z1756,Z1756⟩,⟨(R u48 Z2360 48),Z6969,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R (R Z7394 u11 11) u75 75),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z288,Z4831,Z7596,Z288⟩,⟨Z1293,Z5775,Z1293,Z1293⟩,⟨Z1993,Z6652,Z1993,Z1993⟩,⟨(R Z2678 u115 115),Z7124,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z501,Z5257,Z7780,Z501⟩,⟨(R Z1412 u75 75),Z5865,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2136,(R (R (R Z6776 u11 11) u68 68) u75 75),Z2136,Z2136⟩,⟨Z2988,Z7212,Z2988,Z2988⟩⟩,⟨⟨Z764,Z5478,Z764,Z764⟩,⟨(R u32 Z1577 32),Z6140,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),(R Z6866 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3150,(R (R Z7324 u11 11) u75 75),Z3150,Z3150⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5645,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6328,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),Z7007,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3515,Z7436,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z309,Z4959,Z7620,Z309⟩,⟨Z1325,Z5800,Z1325,Z1325⟩,⟨Z2022,(R Z6718 u68 68),Z2022,Z2022⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7145,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5348,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1457 96),(R Z5960 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2164,(R Z6797 u68 68),Z2164,Z2164⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7244,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5508,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),Z6190,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2313,Z6897,Z2313,Z2313⟩,⟨(R Z3210 u118 118),(R (R Z7353 u11 11) u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z1147 u118 118),Z5679,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1852,Z6408,Z1852,Z1852⟩,⟨(R u112 Z2436 112),Z7044,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3680,Z7459,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3863,Z7525,(R u65 Z71 65)⟩,⟨(R u32 Z1210 32),Z5726,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1924,Z6536,Z1924,Z1924⟩,⟨(R u113 Z2518 113),(R (R Z7067 u11 11) u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z400 u68 68),Z5079,Z7712,(R Z400 u68 68)⟩,⟨Z1354,Z5828,Z1354,Z1354⟩,⟨(R u112 Z2061 112),(R Z6741 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2888 u118 118),Z7172,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z665 u69 69),Z5388,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1510 85),(R (R Z6040 u11 11) u75 75),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2189,(R Z6832 u68 68),Z2189,Z2189⟩,⟨Z3075,Z7291,Z3075,Z3075⟩⟩,⟨⟨(R u3 Z944 3),Z5584,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1723,(R (R Z6252 u11 11) u75 75),Z1723,Z1723⟩,⟨Z2342,(R (R Z6929 u11 11) u75 75),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7376 u11 11) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z4628,Z7548,(R (R Z167 u2 2) u132 132)⟩,⟨Z1250,Z5747,Z1250,Z1250⟩,⟨(R Z1971 u118 118),Z6596,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7089,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5185,Z7750,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R Z1385 u11 11),Z5853,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2113,(R Z6762 u68 68),Z2113,Z2113⟩,⟨Z2958,Z7193,Z2958,Z2958⟩⟩,⟨⟨Z714,Z5417,Z714,Z714⟩,⟨(R u96 Z1549 96),Z6102,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2240 u75 75),(R Z6850 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3109,(R (R Z7310 u11 11) u75 75),Z3109,Z3109⟩⟩,⟨⟨Z1019,Z5623,Z1019,Z1019⟩,⟨Z1761,(R (R Z6284 u11 11) u75 75),Z1761,Z1761⟩,⟨(R u112 Z2376 112),Z6984,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,Z7402,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z292,Z4869,Z7604,Z292⟩,⟨(R Z1302 u81 81),Z5784,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2006,Z6672,Z2006,Z2006⟩,⟨(R u54 Z2750 54),Z7130,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z505,Z5294,Z7791,Z505⟩,⟨(R u32 Z1425 32),Z5869,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2141,(R Z6780 u68 68),Z2141,Z2141⟩,⟨Z2993,Z7218,Z2993,Z2993⟩⟩,⟨⟨Z774,Z5491,Z774,Z774⟩,⟨(R u96 Z1599 96),Z6156,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),(R Z6871 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u117 117),(R (R Z7329 u11 11) u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5651,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1821,Z6348,Z1821,Z1821⟩,⟨(R u48 Z2408 48),Z7019,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3589,Z7441,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z334,Z4989,Z7688,Z334⟩,⟨Z1333,Z5806,Z1333,Z1333⟩,⟨Z2026,(R Z6723 u68 68),Z2026,Z2026⟩,⟨Z2833,Z7150,Z2833,Z2833⟩⟩,⟨⟨(R Z617 u68 68),Z5359,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1473,(R Z5977 u68 68),Z1473,Z1473⟩,⟨Z2169,(R Z6803 u68 68),Z2169,Z2169⟩,⟨Z3028,Z7249,Z3028,Z3028⟩⟩,⟨⟨Z920,Z5551,Z920,Z920⟩,⟨(R u96 Z1648 96),Z6204,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2326,(R (R Z6901 u11 11) u75 75),Z2326,Z2326⟩,⟨Z3225,(R (R Z7358 u11 11) u75 75),Z3225,Z3225⟩⟩,⟨⟨(R u85 Z1177 85),Z5692,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1866 u68 68),Z6424,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2473 112),Z7049,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3722,Z7476,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3875,Z7531,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1219 32),Z5730,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u54 Z1932 54),Z6556,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2552 113),Z7073,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z437 65),Z5118,Z7720,(R u65 Z437 65)⟩,⟨Z1358,Z5833,Z1358,Z1358⟩,⟨(R u112 Z2070 112),(R Z6747 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),(R (R Z7177 u11 11) u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z670 u69 69),Z5399,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1520 32),Z6052,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2214 u11 11),(R Z6837 u68 68),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3082,(R (R Z7296 u11 11) u75 75),Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5594,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6257 u11 11) u75 75),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2346,Z6960,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7381 u11 11) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z263,Z4716,Z7566,Z263⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5751,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z1976 u118 118),Z6616,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2668,Z7099,Z2668,Z2668⟩⟩,⟨⟨Z486,Z5190,Z7757,Z486⟩,⟨Z1397,Z5857,Z1397,Z1397⟩,⟨Z2122,(R (R (R Z6766 u11 11) u68 68) u75 75),Z2122,Z2122⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7199,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z719,Z5440,Z719,Z719⟩,⟨(R u96 Z1559 96),Z6114,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2247 48),(R Z6855 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7314 u11 11) u75 75),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1030,Z5630,Z1030,Z1030⟩,⟨Z1770,(R (R Z6292 u11 11) u75 75),Z1770,Z1770⟩,⟨(R u112 Z2386 112),Z6989,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,Z7408,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4893,Z7609,(R Z296 u69 69)⟩,⟨Z1307,Z5788,Z1307,Z1307⟩,⟨Z2014,Z6704,Z2014,Z2014⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7135,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z509,Z5309,Z7799,Z509⟩,⟨(R u96 Z1440 96),(R Z5874 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2145,(R Z6786 u68 68),Z2145,Z2145⟩,⟨Z2997,Z7224,Z2997,Z2997⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5500,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1603 96),Z6165,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),(R Z6882 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u54 Z3166 54),(R (R Z7344 u11 11) u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u54 Z1114 54),Z5656,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1834,Z6368,Z1834,Z1834⟩,⟨(R u112 Z2428 112),Z7032,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3618,Z7445,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5028,Z7693,(R (R Z347 u67 67) u69 69)⟩,⟨Z1338,Z5811,Z1338,Z1338⟩,⟨(R u48 Z2032 48),(R Z6728 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2838 u115 115),Z7155,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z628,Z5365,Z628,Z628⟩,⟨(R Z1491 u21 21),(R Z5992 u68 68),(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2176,(R Z6808 u68 68),Z2176,Z2176⟩,⟨Z3041,Z7256,Z3041,Z3041⟩⟩,⟨⟨Z924,Z5558,Z924,Z924⟩,⟨(R u96 Z1652 96),Z6220,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2330,Z6908,Z2330,Z2330⟩,⟨Z3234,(R (R Z7362 u11 11) u75 75),Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1185 85),Z5699,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1870 u68 68),Z6444,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2477 112),(R (R Z7053 u11 11) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3760,Z7492,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3830,Z7499,(R u65 Z32 65)⟩,⟨(R u85 Z1190 85),Z5705,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6504,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2482 112),(R (R Z7059 u11 11) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z353,Z5049,Z7701,Z353⟩,⟨Z1343,Z5816,Z1343,Z1343⟩,⟨(R u48 Z2044 48),(R Z6733 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u54 Z2844 54),Z7161,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z650,Z5372,Z650,Z650⟩,⟨(R u85 Z1501 85),(R Z6002 u68 68),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2182,(R Z6814 u68 68),Z2182,Z2182⟩,⟨(R Z3050 u115 115),Z7265,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z930 u81 81),Z5571,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1657 96),(R (R Z6238 u11 11) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2335,(R (R Z6919 u11 11) u75 75),Z2335,Z2335⟩,⟨Z3260,(R (R Z7368 u11 11) u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3885,Z7538,(R u3 Z146 3)⟩,⟨(R u96 Z1236 96),Z5740,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1946,Z6571,Z1946,Z1946⟩,⟨Z2628,Z7081,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z5143,Z7737,(R u65 Z452 65)⟩,⟨Z1369,Z5843,Z1369,Z1369⟩,⟨Z2083,(R Z6754 u68 68),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R (R Z7182 u11 11) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z695,Z5410,Z695,Z695⟩,⟨(R u32 Z1532 32),Z6074,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,(R Z6842 u68 68),Z2227,Z2227⟩,⟨Z3099,(R (R Z7301 u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨Z993,Z5610,Z993,Z993⟩,⟨Z1753,(R (R Z6266 u11 11) u75 75),Z1753,Z1753⟩,⟨(R u48 Z2351 48),Z6965,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R (R Z7387 u11 11) u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z285,Z4761,Z7591,Z285⟩,⟨Z1286,Z5766,Z1286,Z1286⟩,⟨Z1989,Z6640,Z1989,Z1989⟩,⟨(R Z2675 u115 115),Z7119,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z495,Z5238,Z7775,Z495⟩,⟨(R Z1409 u75 75),Z5862,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2133,(R (R (R Z6772 u11 11) u68 68) u75 75),Z2133,Z2133⟩,⟨Z2978,Z7207,Z2978,Z2978⟩⟩,⟨⟨(R Z747 u11 11),Z5464,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1574 32),Z6132,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),(R Z6862 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3143,(R (R Z7321 u11 11) u75 75),Z3143,Z3143⟩⟩,⟨⟨(R Z1040 u68 68),Z5637,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1796,Z6316,Z1796,Z1796⟩,⟨Z2399,Z7003,Z2399,Z2399⟩,⟨Z3456,Z7417,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4903,Z7615,(R u3 Z305 3)⟩,⟨Z1315,Z5797,Z1315,Z1315⟩,⟨Z2019,(R (R (R Z6715 u11 11) u68 68) u75 75),Z2019,Z2019⟩,⟨Z2797,Z7141,Z2797,Z2797⟩⟩,⟨⟨(R Z590 u11 11),Z5323,Z7816,(R Z590 u11 11)⟩,⟨(R u96 Z1451 96),Z5942,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2158,(R Z6793 u68 68),Z2158,Z2158⟩,⟨Z3009,Z7240,Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5505,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1608 96),Z6178,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2306,Z6892,Z2306,Z2306⟩,⟨(R Z3205 u118 118),(R (R Z7350 u11 11) u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u85 Z1129 85),Z5671,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1846,Z6392,Z1846,Z1846⟩,⟨(R u112 Z2433 112),Z7040,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3660,Z7455,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3860,Z7522,(R u65 Z68 65)⟩,⟨Z1199,Z5720,Z1199,Z1199⟩,⟨(R (R Z1920 u69 69) u117 117),Z6520,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u112 Z2487 112),(R (R Z7064 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z379,Z5056,Z7706,Z379⟩,⟨Z1350,Z5825,Z1350,Z1350⟩,⟨(R u48 Z2050 48),(R Z6738 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,Z7169,Z2865,Z2865⟩⟩,⟨⟨Z657,Z5384,Z657,Z657⟩,⟨(R u85 Z1506 85),(R Z6024 u68 68),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2186,(R Z6829 u68 68),Z2186,Z2186⟩,⟨Z3056,Z7274,Z3056,Z3056⟩⟩,⟨⟨(R Z934 u81 81),Z5577,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6243 u11 11) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2339,(R (R Z6924 u11 11) u75 75),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7373 u11 11) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z4512,Z7544,Z159⟩,⟨(R u96 Z1244 96),Z5744,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1957,Z6588,Z1957,Z1957⟩,⟨Z2648,Z7086,Z2648,Z2648⟩⟩,⟨⟨Z472,Z5164,Z7741,Z472⟩,⟨Z1378,Z5849,Z1378,Z1378⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6758 u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2939 113),(R (R Z7187 u11 11) u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z705,Z5414,Z705,Z705⟩,⟨(R u96 Z1546 96),Z6092,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2237 u75 75),(R Z6847 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3104,(R (R Z7306 u11 11) u75 75),Z3104,Z3104⟩⟩,⟨⟨Z1015,Z5620,Z1015,Z1015⟩,⟨Z1757,(R (R Z6281 u11 11) u75 75),Z1757,Z1757⟩,⟨(R u48 Z2362 48),Z6970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R (R Z7395 u11 11) u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z289,Z4834,Z7598,Z289⟩,⟨Z1296,Z5777,Z1296,Z1296⟩,⟨Z1996,Z6660,Z1996,Z1996⟩,⟨(R Z2679 u115 115),Z7125,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z502,Z5267,Z7781,Z502⟩,⟨(R u32 Z1414 32),Z5866,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,(R (R (R Z6777 u11 11) u68 68) u75 75),Z2138,Z2138⟩,⟨Z2989,Z7214,Z2989,Z2989⟩⟩,⟨⟨Z765,Z5480,Z765,Z765⟩,⟨(R u32 Z1578 32),Z6142,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),(R Z6867 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u117 117),(R (R Z7325 u11 11) u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5646,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6336,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z7008,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3563,Z7437,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z310,Z4982,Z7621,Z310⟩,⟨Z1326,Z5801,Z1326,Z1326⟩,⟨Z2023,(R Z6720 u68 68),Z2023,Z2023⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7146,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5353,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1458 96),(R Z5964 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2165,(R Z6798 u68 68),Z2165,Z2165⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7245,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5514,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),Z6192,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2314,Z6898,Z2314,Z2314⟩,⟨Z3211,(R (R Z7354 u11 11) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z1148,Z5681,Z1148,Z1148⟩,⟨Z1856,Z6412,Z1856,Z1856⟩,⟨(R u112 Z2437 112),Z7045,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3684,Z7460,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3864,Z7527,(R Z87 u68 68)⟩,⟨(R u32 Z1212 32),Z5727,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u54 Z1927 54),Z6540,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7068,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨Z403,Z5089,Z7714,Z403⟩,⟨Z1355,Z5830,Z1355,Z1355⟩,⟨(R u112 Z2064 112),(R Z6742 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u118 118),(R (R Z7173 u11 11) u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z666 u69 69),Z5389,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1511,Z6044,Z1511,Z1511⟩,⟨Z2191,(R Z6833 u68 68),Z2191,Z2191⟩,⟨Z3077,Z7292,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5586,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z6253 u11 11) u75 75),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2343,(R (R Z6931 u11 11) u75 75),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7377 u11 11) u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z4676,Z7549,Z247⟩,⟨Z1254,Z5748,Z1254,Z1254⟩,⟨(R Z1973 u118 118),Z6600,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7092,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5186,Z7751,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1388,Z5854,Z1388,Z1388⟩,⟨Z2115,(R Z6763 u68 68),Z2115,Z2115⟩,⟨Z2959,Z7194,Z2959,Z2959⟩⟩,⟨⟨Z715,Z5434,Z715,Z715⟩,⟨(R u96 Z1556 96),Z6104,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2241 u75 75),(R Z6852 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3115,(R (R Z7311 u11 11) u75 75),Z3115,Z3115⟩⟩,⟨⟨Z1022,Z5624,Z1022,Z1022⟩,⟨Z1762,(R (R Z6288 u11 11) u75 75),Z1762,Z1762⟩,⟨(R u112 Z2377 112),Z6985,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3432,Z7403,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z293,Z4874,Z7605,Z293⟩,⟨(R Z1304 u81 81),Z5785,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2007,Z6692,Z2007,Z2007⟩,⟨(R u54 Z2754 54),Z7131,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z506,Z5305,Z7792,Z506⟩,⟨(R u32 Z1426 32),Z5870,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2142,(R Z6782 u68 68),Z2142,Z2142⟩,⟨Z2994,Z7219,Z2994,Z2994⟩⟩,⟨⟨(R Z775 u75 75),Z5492,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1600 96),Z6158,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),(R Z6873 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u117 117),(R (R Z7330 u11 11) u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1095,Z5652,Z1095,Z1095⟩,⟨Z1822,Z6360,Z1822,Z1822⟩,⟨(R u48 Z2409 48),Z7024,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3614,Z7442,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z335,Z4993,Z7689,Z335⟩,⟨Z1335,Z5807,Z1335,Z1335⟩,⟨Z2027,(R Z6724 u68 68),Z2027,Z2027⟩,⟨(R (R Z2834 u115 115) u117 117),Z7151,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z618,Z5360,Z618,Z618⟩,⟨Z1485,(R Z5979 u68 68),Z1485,Z1485⟩,⟨Z2170,(R Z6804 u68 68),Z2170,Z2170⟩,⟨Z3029,Z7250,Z3029,Z3029⟩⟩,⟨⟨Z921,Z5554,Z921,Z921⟩,⟨(R u96 Z1649 96),Z6208,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2327,Z6904,Z2327,Z2327⟩,⟨Z3226,(R (R Z7359 u11 11) u75 75),Z3226,Z3226⟩⟩,⟨⟨(R u85 Z1178 85),Z5694,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1867 u68 68),Z6428,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2474 112),Z7050,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3735,Z7483,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3878,Z7532,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1221 32),Z5731,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u54 Z1934 54),Z6560,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2556 113),Z7075,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z440 65),Z5123,Z7727,(R u65 Z440 65)⟩,⟨Z1359,Z5834,Z1359,Z1359⟩,⟨(R u112 Z2071 112),(R (R (R Z6748 u11 11) u68 68) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),(R (R Z7178 u11 11) u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z671,Z5404,Z671,Z671⟩,⟨(R u32 Z1521 32),Z6060,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2217,(R Z6838 u68 68),Z2217,Z2217⟩,⟨Z3086,(R (R Z7297 u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5596,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1749,(R (R Z6259 u11 11) u75 75),Z1749,Z1749⟩,⟨Z2347,Z6961,Z2347,Z2347⟩,⟨Z3331,(R (R Z7382 u11 11) u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z267,Z4720,Z7579,Z267⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5752,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1977,Z6620,Z1977,Z1977⟩,⟨Z2669,Z7100,Z2669,Z2669⟩⟩,⟨⟨Z488,Z5191,Z7758,Z488⟩,⟨Z1401,Z5858,Z1401,Z1401⟩,⟨Z2125,(R (R (R Z6768 u11 11) u68 68) u75 75),Z2125,Z2125⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7201,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z720,Z5441,Z720,Z720⟩,⟨(R u96 Z1560 96),Z6116,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),(R Z6856 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7316 u11 11) u75 75),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1036 u68 68),Z5633,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u3 Z1772 3),Z6296,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2387 112),Z6992,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,Z7410,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4899,Z7610,(R Z297 u69 69)⟩,⟨Z1309,Z5789,Z1309,Z1309⟩,⟨Z2015,Z6708,Z2015,Z2015⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7136,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z510,Z5310,Z7800,Z510⟩,⟨(R u96 Z1444 96),Z5914,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2146,(R Z6787 u68 68),Z2146,Z2146⟩,⟨Z2998,Z7225,Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5501,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1604 96),Z6168,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),(R Z6883 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3167 54),(R (R Z7345 u11 11) u75 75),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u85 Z1122 85),Z5658,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1839,Z6372,Z1839,Z1839⟩,⟨(R u112 Z2429 112),Z7033,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3619,Z7446,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5039,Z7694,(R (R Z348 u67 67) u69 69)⟩,⟨Z1339,Z5812,Z1339,Z1339⟩,⟨(R u48 Z2035 48),(R Z6729 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7156,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z634,Z5368,Z634,Z634⟩,⟨(R u85 Z1497 85),(R Z5995 u68 68),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2177,(R Z6809 u68 68),Z2177,Z2177⟩,⟨Z3044,Z7257,Z3044,Z3044⟩⟩,⟨⟨Z925,Z5559,Z925,Z925⟩,⟨(R u96 Z1653 96),Z6224,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2331,Z6909,Z2331,Z2331⟩,⟨Z3236,(R (R Z7363 u11 11) u75 75),Z3236,Z3236⟩⟩,⟨⟨(R u85 Z1186 85),Z5700,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,⟨(R u112 Z2478 112),(R (R Z7054 u11 11) u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3761,Z7493,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3831,Z7500,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1191,Z5706,Z1191,Z1191⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6506,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2483 112),(R (R Z7060 u11 11) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z354,Z5052,Z7702,Z354⟩,⟨Z1347,Z5819,Z1347,Z1347⟩,⟨(R u48 Z2045 48),(R Z6734 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2846,Z7162,Z2846,Z2846⟩⟩,⟨⟨Z651,Z5377,Z651,Z651⟩,⟨(R u85 Z1503 85),(R Z6004 u68 68),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2183,(R Z6815 u68 68),Z2183,Z2183⟩,⟨(R Z3051 u115 115),Z7266,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z931 u81 81),Z5572,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1658 96),(R (R Z6240 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2336,(R (R Z6921 u11 11) u75 75),Z2336,Z2336⟩,⟨Z3261,(R (R Z7369 u11 11) u75 75),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4280,Z7539,(R u3 Z150 3)⟩,⟨(R u96 Z1238 96),Z5741,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1951,Z6572,Z1951,Z1951⟩,⟨Z2645,Z7082,Z2645,Z2645⟩⟩,⟨⟨(R Z455 u75 75),Z5147,Z7738,(R Z455 u75 75)⟩,⟨Z1371,Z5845,Z1371,Z1371⟩,⟨Z2084,(R Z6755 u68 68),Z2084,Z2084⟩,⟨(R u113 Z2934 113),(R (R Z7184 u11 11) u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z697,Z5411,Z697,Z697⟩,⟨(R u32 Z1533 32),Z6076,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2229,(R Z6844 u68 68),Z2229,Z2229⟩,⟨Z3100,(R (R Z7303 u11 11) u75 75),Z3100,Z3100⟩⟩,⟨⟨Z999,Z5615,Z999,Z999⟩,⟨Z1754,(R (R Z6268 u11 11) u75 75),Z1754,Z1754⟩,⟨(R u48 Z2352 48),Z6967,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3340,(R (R Z7392 u11 11) u75 75),Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z286,Z4786,Z7594,Z286⟩,⟨Z1290,Z5767,Z1290,Z1290⟩,⟨Z1990,Z6644,Z1990,Z1990⟩,⟨(R Z2676 u115 115),Z7120,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z497,Z5240,Z7776,Z497⟩,⟨(R Z1410 u75 75),Z5863,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2134,(R (R (R Z6773 u11 11) u68 68) u75 75),Z2134,Z2134⟩,⟨Z2982,Z7208,Z2982,Z2982⟩⟩,⟨⟨Z748,Z5473,Z748,Z748⟩,⟨(R u32 Z1575 32),Z6136,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),(R Z6863 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3144,(R (R Z7322 u11 11) u75 75),Z3144,Z3144⟩⟩,⟨⟨(R Z1041 u68 68),Z5643,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1812 u115 115),Z6320,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2402 48),Z7005,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,Z7422,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4906,Z7617,(R u3 Z307 3)⟩,⟨Z1316,Z5798,Z1316,Z1316⟩,⟨Z2020,(R Z6716 u68 68),Z2020,Z2020⟩,⟨Z2807,Z7142,Z2807,Z2807⟩⟩,⟨⟨Z591,Z5334,Z7820,Z591⟩,⟨(R u96 Z1452 96),(R Z5956 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2159,(R Z6795 u68 68),Z2159,Z2159⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩,⟨⟨Z883,Z5506,Z883,Z883⟩,⟨(R u32 Z1642 32),Z6180,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2307,Z6894,Z2307,Z2307⟩,⟨(R Z3206 u118 118),(R (R Z7351 u11 11) u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1133,Z5675,Z1133,Z1133⟩,⟨Z1847,Z6396,Z1847,Z1847⟩,⟨(R u112 Z2434 112),Z7042,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3672,Z7457,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3861,Z7523,(R u65 Z69 65)⟩,⟨(R u32 Z1203 32),Z5723,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6524,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u113 Z2508 113),(R (R Z7065 u11 11) u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z382,Z5066,Z7708,Z382⟩,⟨Z1351,Z5826,Z1351,Z1351⟩,⟨(R Z2053 u168 168),(R Z6739 u68 68),(R Z2053 u168 168),(R Z2053 u168 168)⟩,⟨Z2873,Z7170,Z2873,Z2873⟩⟩,⟨⟨Z660,Z5386,Z660,Z660⟩,⟨(R u85 Z1507 85),(R Z6028 u68 68),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2187,(R Z6830 u68 68),Z2187,Z2187⟩,⟨Z3073,Z7280,Z3073,Z3073⟩⟩,⟨⟨Z936,Z5582,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6244 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2340,(R (R Z6925 u11 11) u75 75),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7374 u11 11) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z4532,Z7545,Z160⟩,⟨(R u96 Z1245 96),Z5745,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1959,Z6590,Z1959,Z1959⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7087,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z475,Z5179,Z7747,Z475⟩,⟨(R Z1381 u11 11),Z5850,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6760 u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2942,Z7188,Z2942,Z2942⟩⟩,⟨⟨Z706,Z5415,Z706,Z706⟩,⟨(R u96 Z1547 96),Z6096,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2238 u75 75),(R Z6848 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3105,(R (R Z7307 u11 11) u75 75),Z3105,Z3105⟩⟩,⟨⟨Z1016,Z5621,Z1016,Z1016⟩,⟨Z1759,(R (R Z6282 u11 11) u75 75),Z1759,Z1759⟩,⟨(R u48 Z2364 48),Z6982,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R (R Z7396 u11 11) u75 75),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z290,Z4848,Z7599,Z290⟩,⟨Z1299,Z5779,Z1299,Z1299⟩,⟨Z2002,Z6664,Z2002,Z2002⟩,⟨(R u54 Z2748 54),Z7128,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z503,Z5283,Z7784,Z503⟩,⟨(R u32 Z1418 32),Z5867,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2139,(R (R (R Z6778 u11 11) u68 68) u75 75),Z2139,Z2139⟩,⟨Z2990,Z7216,Z2990,Z2990⟩⟩,⟨⟨(R Z772 u75 75),Z5482,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1580 32),Z6144,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),(R Z6868 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u117 117),(R (R Z7326 u11 11) u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5648,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1818,Z6340,Z1818,Z1818⟩,⟨(R u48 Z2406 48),Z7009,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3569,Z7438,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4984,Z7622,(R u3 Z317 3)⟩,⟨Z1327,Z5803,Z1327,Z1327⟩,⟨Z2024,(R Z6721 u68 68),Z2024,Z2024⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7148,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z614 u75 75),Z5354,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1463,(R (R (R Z5966 u11 11) u68 68) u75 75),Z1463,Z1463⟩,⟨Z2167,(R Z6799 u68 68),Z2167,Z2167⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7247,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5529,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1646 96),Z6196,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2315,Z6899,Z2315,Z2315⟩,⟨Z3222,(R (R Z7355 u11 11) u75 75),Z3222,Z3222⟩⟩,⟨⟨Z1167,Z5684,Z1167,Z1167⟩,⟨Z1858,Z6416,Z1858,Z1858⟩,⟨(R u48 Z2471 48),Z7046,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3708,Z7461,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3873,Z7528,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1215 32),Z5728,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u54 Z1930 54),Z6544,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2550 113),Z7071,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z404 u68 68),Z5095,Z7715,(R Z404 u68 68)⟩,⟨Z1356,Z5831,Z1356,Z1356⟩,⟨(R u112 Z2065 112),(R Z6744 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R (R Z7174 u11 11) u75 75),Z2891,Z2891⟩⟩,⟨⟨(R Z668 u69 69),Z5391,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1512 85),Z6046,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2201,(R Z6835 u68 68),Z2201,Z2201⟩,⟨Z3078,(R (R Z7293 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨Z967,Z5589,Z967,Z967⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6255 u11 11) u75 75),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2344,Z6943,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7379 u11 11) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z4696,Z7551,Z261⟩,⟨Z1255,Z5749,Z1255,Z1255⟩,⟨(R Z1974 u118 118),Z6604,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2666,Z7094,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5188,Z7752,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1390,Z5855,Z1390,Z1390⟩,⟨Z2119,(R (R (R Z6764 u11 11) u68 68) u75 75),Z2119,Z2119⟩,⟨Z2962,Z7196,Z2962,Z2962⟩⟩,⟨⟨Z716,Z5436,Z716,Z716⟩,⟨(R u96 Z1557 96),(R (R Z6106 u11 11) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2242,(R Z6853 u68 68),Z2242,Z2242⟩,⟨Z3121,(R (R Z7312 u11 11) u75 75),Z3121,Z3121⟩⟩,⟨⟨Z1024,Z5625,Z1024,Z1024⟩,⟨Z1763,(R (R Z6289 u11 11) u75 75),Z1763,Z1763⟩,⟨(R u112 Z2378 112),Z6986,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,Z7404,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4875,Z7606,(R Z294 u69 69)⟩,⟨(R Z1305 u81 81),Z5786,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2009,Z6696,Z2009,Z2009⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7133,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z507,Z5306,Z7793,Z507⟩,⟨(R u32 Z1431 32),Z5871,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2143,(R Z6783 u68 68),Z2143,Z2143⟩,⟨Z2995,Z7220,Z2995,Z2995⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5498,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z6160,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),(R Z6878 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R (R Z7331 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u54 Z1111 54),Z5653,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1828,Z6362,Z1828,Z1828⟩,⟨(R u48 Z2410 48),Z7025,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3615,Z7443,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z336,Z5001,Z7690,Z336⟩,⟨Z1336,Z5808,Z1336,Z1336⟩,⟨Z2028,(R Z6725 u68 68),Z2028,Z2028⟩,⟨(R (R Z2835 u115 115) u117 117),Z7152,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z621,Z5362,Z621,Z621⟩,⟨Z1489,(R Z5980 u68 68),Z1489,Z1489⟩,⟨Z2171,(R Z6805 u68 68),Z2171,Z2171⟩,⟨Z3035,Z7253,Z3035,Z3035⟩⟩,⟨⟨Z922,Z5556,Z922,Z922⟩,⟨(R u96 Z1650 96),Z6210,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2328,Z6906,Z2328,Z2328⟩,⟨Z3228,(R (R Z7360 u11 11) u75 75),Z3228,Z3228⟩⟩,⟨⟨Z1180,Z5696,Z1180,Z1180⟩,⟨(R Z1868 u68 68),Z6436,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2475 112),Z7051,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3758,Z7487,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3880,Z7533,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1229 96),Z5734,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u54 Z1936 54),Z6564,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u113 Z2557 113),Z7078,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z441 65),Z5125,Z7733,(R u65 Z441 65)⟩,⟨Z1360,Z5835,Z1360,Z1360⟩,⟨(R u112 Z2073 112),(R Z6750 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),(R (R Z7179 u11 11) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z676,Z5407,Z676,Z676⟩,⟨(R u32 Z1522 32),Z6062,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2218,(R Z6839 u68 68),Z2218,Z2218⟩,⟨Z3087,(R (R Z7298 u11 11) u75 75),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5597,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1750,(R (R Z6260 u11 11) u75 75),Z1750,Z1750⟩,⟨Z2348,Z6962,Z2348,Z2348⟩,⟨Z3333,(R (R Z7384 u11 11) u75 75),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4724,Z7588,(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5757,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1978,Z6624,Z1978,Z1978⟩,⟨Z2670,Z7101,Z2670,Z2670⟩⟩,⟨⟨Z489,Z5192,Z7763,Z489⟩,⟨Z1404,Z5859,Z1404,Z1404⟩,⟨Z2128,(R (R (R Z6769 u11 11) u68 68) u75 75),Z2128,Z2128⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7202,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z721,Z5451,Z721,Z721⟩,⟨(R u96 Z1561 96),Z6120,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2249 48),(R Z6857 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7317 u11 11) u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1037,Z5634,Z1037,Z1037⟩,⟨(R u3 Z1774 3),Z6300,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2388 112),Z6994,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,Z7414,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4900,Z7611,(R Z298 u69 69)⟩,⟨Z1311,Z5792,Z1311,Z1311⟩,⟨Z2016,Z6712,Z2016,Z2016⟩,⟨Z2787,Z7137,Z2787,Z2787⟩⟩,⟨⟨Z511,Z5312,Z7801,Z511⟩,⟨(R u96 Z1445 96),Z5922,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2151,(R Z6789 u68 68),Z2151,Z2151⟩,⟨Z2999,Z7226,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5502,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1605 96),(R (R Z6170 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,⟨(R u54 Z3176 54),(R (R Z7346 u11 11) u75 75),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u85 Z1124 85),Z5661,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1843,Z6376,Z1843,Z1843⟩,⟨(R u112 Z2430 112),(R (R Z7037 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3620,Z7452,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5040,Z7697,(R (R Z349 u67 67) u69 69)⟩,⟨Z1340,Z5813,Z1340,Z1340⟩,⟨(R u48 Z2038 48),(R Z6730 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,Z7157,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5369,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1498,(R Z5996 u68 68),Z1498,Z1498⟩,⟨Z2179,(R Z6810 u68 68),Z2179,Z2179⟩,⟨(R Z3046 u115 115),Z7259,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z926,Z5560,Z926,Z926⟩,⟨(R u96 Z1654 96),Z6228,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,Z6911,Z2332,Z2332⟩,⟨Z3248,(R (R Z7364 u11 11) u75 75),Z3248,Z3248⟩⟩,⟨⟨(R u85 Z1187 85),Z5701,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1873,Z6496,Z1873,Z1873⟩,⟨(R u112 Z2479 112),(R (R Z7055 u11 11) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3762,Z7494,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41357 ok41357)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s36446 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 6862873421732043227152) (lf 1106053) (lf 1106053)) (node (lf 828759099802173576) (lf 9150512897748741242926) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 57729259986953) (lf 141303619682330) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9002902898769591320590) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 9298077831044803428376) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 9371927876426256826426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 630578715964833800) (lf 1695823) (lf 1695823)) (node (lf 68177573347380) (lf 1098989367538040852) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 150638596145172) (lf 8855419026968287068190) (lf 150638596145172) (lf 150638596145172)) (node (lf 12416639157) (lf 9298276019115222040654) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 9002893888271801679880) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735135) (lf 1108016358136594458) (lf 8523735135) (lf 8523735135))) (node (node (lf 1319057) (lf 9372062974519473537064) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 891801246301208588) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 891789699013197836) (lf 6241869853) (lf 6241869853)) (node (lf 3391821) (lf 7748515309948968140842) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 8043492064049366286352) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430763) (lf 9371765743541136310324) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 972891882211819656) (lf 1157532867514368038) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8389533741) (lf 108856348983316) (lf 8389533741) (lf 8389533741))) (node (node (lf 7527046286980976582794) (lf 7600896313666168111132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686313) (lf 9371873840927309676616) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 8781289765007005958152) (lf 122609439694991) (lf 122609439694991)) (node (lf 69277286588502) (lf 909817289648668698) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 117658348617862) (lf 8855220874082240544808) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819325099) (lf 9372062999808240975958) (lf 12819325099) (lf 12819325099)) (node (lf 119311441748167) (lf 76967558938636) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 882795693897973796) (lf 2105585) (lf 2105585))) (node (node (lf 1026919682631073957) (lf 9371783753541599313964) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46184589230149) (lf 882794047180668942) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087583) (lf 882783596853755918) (lf 6376087583) (lf 6376087583)) (node (lf 3408249) (lf 945849387216158762) (lf 3408249) (lf 3408249)))) (node (node (node (lf 92919001325703) (lf 9297996761853464100880) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460059277) (lf 7896134305132256542774) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314768011) (lf 141298653528106) (lf 129207314768011) (lf 129207314768011)) (node (lf 132507192058031) (lf 1107975676205760532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113810124955787) (lf 9372026939125384740892) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622757) (lf 9298276015816687157320) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 891787497707880456) (lf 5436448785) (lf 5436448785)) (node (lf 66528440393833) (lf 891806189405683738) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107160603) (lf 7527172394363048755240) (lf 6107160603) (lf 6107160603)) (node (lf 4228341815) (lf 141303619682337) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 945832893064888332) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 9003083054849314373668) (lf 3424537) (lf 3424537))) (node (node (lf 127005875364007) (lf 8043744281021662281772) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 141298653020180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778329) (lf 1098956382188814350) (lf 778329) (lf 778329)) (node (lf 954870334661230632) (lf 8781596042767016542276) (lf 954870334661230632) (lf 954870334661230632)))) (node (node (node (lf 7379454317793767399558) (lf 9372026932528314974224) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524510351) (lf 9371846811632964010042) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 1157560357452955718) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 1098971775351734292) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 7379535385880762466334) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292327) (lf 9298276018015710412876) (lf 12819292327) (lf 12819292327)) (node (lf 6107603027) (lf 6272640657369000624136) (lf 6107603027) (lf 6107603027)) (node (lf 8456732762) (lf 1071965570347876378) (lf 8456732762) (lf 8456732762))) (node (node (lf 10551816850933027127310) (lf 9150512894450206359592) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 17114325175) (lf 1157555955245629448) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 8781397853597086302220) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 9076680881059448520742) (lf 3424565) (lf 3424565))) (node (node (lf 57728185999397) (lf 9150404811357684154414) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211393151111) (lf 93469293232154) (lf 118211393151111) (lf 118211393151111)) (node (lf 9445732885817342951584) (lf 9076545759876487626766) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 954876383787122766) (lf 1071965570348154950) (lf 954876383787122766) (lf 954876383787122766))))) (node (node (node (node (lf 1597579) (lf 9371630615761105649680) (lf 1597579) (lf 1597579)) (node (lf 31888924573739) (lf 8855401021365870575662) (lf 31888924573739) (lf 31888924573739)) (node (lf 99135754527527676485877768) (lf 882795697723179044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 9002920913168100835342) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 6862900449926877265948) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 9298276008120105762874) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556239) (lf 7305541231908302716936) (lf 61028197556239) (lf 61028197556239)) (node (lf 134705544077493) (lf 1098993765584617492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004497941) (lf 9298239963929923944478) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 9298239993616737894484) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 7748542312855034740744) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153061708850118878) (lf 7305658340891777351716) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3489988645) (lf 7600842279266732589100) (lf 3489988645) (lf 3489988645)) (node (lf 1515681) (lf 1157540562351046668) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 7748542315054057996300) (lf 8389369933) (lf 8389369933)) (node (lf 3490133) (lf 9076680883258471776298) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 6862963493724590800912) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 9150503893848021368884) (lf 1417261) (lf 1417261)) (node (lf 49483258363979) (lf 945847189870624806) (lf 49483258363979) (lf 49483258363979)) (node (lf 8322416684) (lf 130849265893396) (lf 8322416684) (lf 8322416684))) (node (node (lf 25840603766799) (lf 9297996768450533867548) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 9298113886230101524552) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 765686706262409224) (lf 131406606491791) (lf 131406606491791)) (node (lf 140204444672215) (lf 1098968476816801818) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1253401) (lf 7379517376979811090472) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 9372026973210245202010) (lf 8389107771) (lf 8389107771)) (node (lf 14564384967) (lf 882782497342128140) (lf 14564384967) (lf 14564384967)) (node (lf 3514795) (lf 7453376408669798318116) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 7600977387255553949740) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 945833995731091470) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 78072305057806) (lf 8523604047) (lf 8523604047)) (node (lf 3506553) (lf 1071950177185366058) (lf 3506553) (lf 3506553)))) (node (node (node (lf 110510650499205) (lf 9150485859658302554128) (lf 110510650499205) (lf 110510650499205)) (node (lf 846773498580123812) (lf 9150566945342316298294) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634058123378647646346) (lf 1157533969039278148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485231) (lf 909818389160312852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600770206283894702214) (lf 8043555122140730982430) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 8855365009061525962828) (lf 16443154597) (lf 16443154597)) (node (lf 14027448525) (lf 1071931485487054856) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950943288) (lf 1098971775351734298) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069845) (lf 8043681228427855724584) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309039) (lf 141296371138568) (lf 4228309039) (lf 4228309039)) (node (lf 8120901705) (lf 1107962482066145292) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 7453250308979743342630) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583082487942) (lf 8855419034664868462636) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834058006599) (lf 141300800765972) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 7231862345302922264590) (lf 1827025) (lf 1827025)) (node (lf 954870335063883822) (lf 1107993268392362052) (lf 954870335063883822) (lf 954870335063883822)))) (node (node (node (lf 13624254603) (lf 6862891440528599253016) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 9298077849736501100602) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 1157559258209747018) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991730552880) (lf 945863679390810132) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 97316511015053) (lf 8855274911780210950174) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577388711) (lf 8043744299713359953998) (lf 16577388711) (lf 16577388711)) (node (lf 981902380739748034) (lf 747672311913824264) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2072701) (lf 111057654333466) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 8043744278822639026216) (lf 12819095695) (lf 12819095695)) (node (lf 516153) (lf 1157560353292206088) (lf 516153) (lf 516153)) (node (lf 6107586635) (lf 7748398199865981878284) (lf 6107586635) (lf 6107586635)) (node (lf 3408193) (lf 8781541983078813581350) (lf 3408193) (lf 3408193))) (node (node (lf 89464347826477860678565896) (lf 9297996778346138517550) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486430125394151096454) (lf 108862456250394) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 765690008958222350) (lf 1925351) (lf 1925351)) (node (lf 1144027568137027662) (lf 945866979402203210) (lf 1144027568137027662) (lf 1144027568137027662))))) (node (node (node (node (lf 13221568645) (lf 6862891436130552741904) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 9298140893534214635566) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 1157536165915082788) (lf 110514274869385) (lf 110514274869385)) (node (lf 65978214719528) (lf 9002956941965119864846) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 112711552868493) (lf 6862963500321660567580) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 8855355999663247949896) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 9002641686692668473352) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117027413064843444) (lf 135247849914388) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12282224793) (lf 6420241649148895789096) (lf 12282224793) (lf 12282224793)) (node (lf 16711622825) (lf 8855419057754612645974) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 9002956938666584981512) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105473) (lf 8781397866791225835556) (lf 2105473) (lf 2105473))) (node (node (lf 125905692598437) (lf 9371729710346070769708) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105505) (lf 1157560353560641548) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 1071933684510949388) (lf 14832853197) (lf 14832853197)) (node (lf 3473761) (lf 8781541985277836836906) (lf 3473761) (lf 3473761)))) (node (node (node (lf 22541666230281) (lf 7600842263873569800208) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251149) (lf 9372026952319524274228) (lf 3020251149) (lf 3020251149)) (node (lf 120410416455883) (lf 1157559255793827878) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 765702099425329172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42884040622095) (lf 8043699236229295472668) (lf 42884040622095) (lf 42884040622095)) (node (lf 1491124) (lf 9298122893429356281928) (lf 1491124) (lf 1491124)) (node (lf 8781650092566125297806) (lf 74773770174472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204310192311) (lf 891803990382395418) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416393353) (lf 9371765736944066543656) (lf 12416393353) (lf 12416393353)) (node (lf 12685107373) (lf 9298276037806919712880) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164807) (lf 76972793430028) (lf 135804116164807) (lf 135804116164807)) (node (lf 3408145) (lf 7748542328248197529636) (lf 3408145) (lf 3408145))) (node (node (lf 3624206375) (lf 9150503889449974857772) (lf 3624206375) (lf 3624206375)) (node (lf 117111478853765) (lf 1157559254183215118) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587355) (lf 738668406630465550) (lf 17114587355) (lf 17114587355)) (node (lf 927848735286345744) (lf 9076897056040585953322) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 92919001391241) (lf 8043708236831480463376) (lf 92919001391241) (lf 92919001391241)) (node (lf 846773498580074636) (lf 9372062982216054931510) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448843) (lf 1157555959272161348) (lf 5436448843) (lf 5436448843)) (node (lf 131407143362735) (lf 1098969576328445972) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842271574514024582) (lf 7600842271570151194654) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1499191) (lf 9298122895628379537484) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 6272631650169745866760) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315284696) (lf 945863679390810138) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736230924) (lf 9371846801737359360040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 747672307484598280) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 8781388846397831544844) (lf 16711885015) (lf 16711885015)) (node (lf 3522845) (lf 9002776811174164250662) (lf 3522845) (lf 3522845))) (node (node (lf 26940786663461) (lf 9150666019036560490540) (lf 26940786663461) (lf 26940786663461)) (node (lf 5772001351) (lf 17247830036) (lf 5772001351) (lf 5772001351)) (node (lf 1810641) (lf 8781388847497343172622) (lf 1810641) (lf 1810641)) (node (lf 918841538850160698) (lf 7748542346939895201862) (lf 918841538850160698) (lf 918841538850160698)))) (node (node (node (lf 1155085) (lf 8043492068447412797464) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 9298086856935755857978) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 1157559258746617938) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 909835981346619412) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 7600959365160463040542) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388711) (lf 9371909873022863589454) (lf 16577388711) (lf 16577388711)) (node (lf 1744981) (lf 7305676339897124077576) (lf 1744981) (lf 1744981)) (node (lf 1024061) (lf 115455700910106) (lf 1024061) (lf 1024061))) (node (node (lf 1318945) (lf 8855419032465845207080) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 88520081489932) (lf 466993) (lf 466993)) (node (lf 121510733439179) (lf 9076563773175485513740) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522881) (lf 945847188192903206) (lf 3522881) (lf 3522881))) (node (node (lf 97318121824393) (lf 9150485876150976970798) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 115459526115354) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 7453367389375915655182) (lf 16443547845) (lf 16443547845)) (node (lf 1080983770423492698) (lf 1071967769371410506) (lf 1080983770423492698) (lf 1080983770423492698))))) (node (node (node (node (lf 882795696314450053) (lf 9371648630159615164432) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 102816082649227) (lf 9372026949020989390894) (lf 102816082649227) (lf 102816082649227)) (node (lf 972891882211819716) (lf 1157559255659610148) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040943787) (lf 90162369609748) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 6862972507520915324956) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 7896134315027861192776) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 7231763262812585050120) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 747687700647411738) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429905049) (lf 7379481348182792060968) (lf 14429905049) (lf 14429905049)) (node (lf 4228341803) (lf 9150666042126304673878) (lf 4228341803) (lf 4228341803)) (node (lf 65426915254343) (lf 6051171644292049518604) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056881) (lf 9076563786369625047076) (lf 1056881) (lf 1056881))) (node (node (lf 99517413499013) (lf 7527109346167288709164) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 141296773840910) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 78067070566414) (lf 16980353237) (lf 16980353237)) (node (lf 3457393) (lf 909820590197129258) (lf 3457393) (lf 3457393)))) (node (node (node (lf 39585103085577) (lf 9150404794865009737744) (lf 39585103085577) (lf 39585103085577)) (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221707) (lf 1157536166317735978) (lf 120410282221707) (lf 120410282221707)) (node (lf 69276749652046) (lf 945846087204503572) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 113809185431687) (lf 8855419025868775440412) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 9298140907827865796680) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 738665108095582216) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371592886) (lf 1071947978161569818) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673631771) (lf 8855274917277769089064) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 10805583898) (lf 16980091061) (lf 16980091061)) (node (lf 16577716439) (lf 747674506507796492) (lf 16577716439) (lf 16577716439)) (node (lf 3522833) (lf 8781596025174830497828) (lf 3522833) (lf 3522833))) (node (node (lf 127005338443943) (lf 8043708252224643252268) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840311429) (lf 141298250317844) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 891790796242763790) (lf 14967038111) (lf 14967038111)) (node (lf 954870333855924252) (lf 8781541999571487998020) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 6198790635083801870468) (lf 9298113855443775946768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049810471) (lf 8043681238323460374586) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241755211) (lf 1157540566243360838) (lf 6241755211) (lf 6241755211)) (node (lf 8855513644349823500462) (lf 909820588183601172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898509) (lf 9371729702649489375262) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639143) (lf 9371927886321861476428) (lf 12416639143) (lf 12416639143)) (node (lf 14027399313) (lf 738665112659066888) (lf 14027399313) (lf 14027399313)) (node (lf 8523849819) (lf 1107993268392067098) (lf 8523849819) (lf 8523849819))) (node (node (lf 990895282853224588) (lf 9371864816135868874792) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325087) (lf 1157532865501102088) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 7231871351402665394188) (lf 14564368537) (lf 14564368537)) (node (lf 3457321) (lf 7748515307749944885286) (lf 3457321) (lf 3457321))) (node (node (lf 26940786663433) (lf 9372062976718496792620) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023060679) (lf 90170758299674) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 7231871352502177021966) (lf 2105561) (lf 2105561)) (node (lf 927853686511222860) (lf 945864780378947654) (lf 927853686511222860) (lf 927853686511222860)))) (node (node (node (lf 42334217805837) (lf 8043618169236979400728) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 9371909862027747311674) (lf 131404458746023) (lf 131404458746023)) (node (lf 936861435992506508) (lf 141303753916520) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727329169461) (lf 1098987168514752532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252833928) (lf 8043708244528061857822) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 9371927887421373104206) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 9002776794681489833992) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754468700348) (lf 130849266532378) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 270353) (lf 9150666016837537234984) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 1157516373094875148) (lf 1564849) (lf 1564849)) (node (lf 122060556427474) (lf 9002893890470824935436) (lf 122060556427474) (lf 122060556427474)) (node (lf 3424585) (lf 1071947978162110502) (lf 3424585) (lf 3424585))) (node (node (lf 6789194545579406164104) (lf 9298077843139431333934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874311) (lf 130849265950746) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 9076680867865308987406) (lf 16577847527) (lf 16577847527)) (node (lf 1135043458626453624) (lf 1108000964973756498) (lf 1135043458626453624) (lf 1135043458626453624)))))) (node (node (node (node (node (lf 1138821) (lf 7526956208386795044880) (lf 1138821) (lf 1138821)) (node (lf 828759099802157192) (lf 9298086850338686091310) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 57729259970569) (lf 141303753916442) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 9076689875064563744782) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 9371864807339775852568) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781442908838841073806) (lf 9150666026733141884986) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806795) (lf 630578716367486984) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905641205973) (lf 1107996566926999572) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946361877) (lf 9150566932148176764958) (lf 1946361877) (lf 1946361877)) (node (lf 12416639145) (lf 9372062995410194464846) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 7453376393276635529224) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975227967) (lf 1108019656671526938) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1351717) (lf 9372080988917983051816) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 1157533965281181708) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 8781541968785162420236) (lf 6241820749) (lf 6241820749)) (node (lf 3539279) (lf 882798992432857130) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1171591) (lf 8855148803294062952464) (lf 1171591) (lf 1171591)) (node (lf 1053937981860438154) (lf 7527172400960118521908) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 972891882211803272) (lf 1157533967026012198) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7583932461) (lf 111055640674324) (lf 7583932461) (lf 7583932461))) (node (node (lf 7527046286980775231620) (lf 8043618171436002656284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 7896161336625625464904) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717199) (lf 74768535683080) (lf 131405532717199) (lf 131405532717199)) (node (lf 69277286588470) (lf 945846087204503578) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 117659959279768) (lf 9150368779262130241576) (lf 117659959279768) (lf 117659959279768)) (node (lf 104466222637226) (lf 9372081014206750490710) (lf 104466222637226) (lf 104466222637226)) (node (lf 135804250415315) (lf 738667307118788620) (lf 135804250415315) (lf 135804250415315)) (node (lf 3416479) (lf 8781532974780047196196) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102788) (lf 7527172396562072010796) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5100863557) (lf 1157532865903755278) (lf 5100863557) (lf 5100863557)) (node (lf 6376054863) (lf 891790796242714638) (lf 6376054863) (lf 6376054863)) (node (lf 3424633) (lf 8781596028473365381162) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110512261111943) (lf 9371783738148436525072) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390243469) (lf 9371900852629469298742) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456770) (lf 1157555957527330858) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140203907735759) (lf 765703198936973332) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198697611) (lf 9372080982320913285148) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443187381) (lf 9372062992111659581512) (lf 16443187381) (lf 16443187381)) (node (lf 7583965257) (lf 909801896485797896) (lf 7583965257) (lf 7583965257)) (node (lf 66528306077785) (lf 945849385739436058) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738740763) (lf 7600959370658021179432) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1157502079175065608) (lf 4228341807) (lf 4228341807)) (node (lf 8120901719) (lf 76972793479180) (lf 8120901719) (lf 8120901719)) (node (lf 3473689) (lf 9076870031144286797860) (lf 3473689) (lf 3473689))) (node (node (lf 127005338427527) (lf 8855401020266358947884) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670170696942895236) (lf 141300398063636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194915959185433296928) (lf 1107963581577773070) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 878297596391964716) (lf 9002956971651933814852) (lf 878297596391964716) (lf 878297596391964716)))) (node (node (node (lf 7379454317793767399556) (lf 9298275985030361579536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403519221931) (lf 7600977394952135344186) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167947789) (lf 1157540566511796298) (lf 5167947789) (lf 5167947789)) (node (lf 7584211049) (lf 1107978974740693012) (lf 7584211049) (lf 7584211049))) (node (node (lf 82209907429036952849072136) (lf 7527109338470707314718) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564855) (lf 9372062994310682837068) (lf 1564855) (lf 1564855)) (node (lf 6107619411) (lf 7231871349203642138632) (lf 6107619411) (lf 6107619411)) (node (lf 8456732730) (lf 1098987168514752538) (lf 8456732730) (lf 8456732730))) (node (node (lf 10551960966121102983182) (lf 9371873823335123632168) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819226783) (lf 1098953083653988360) (lf 12819226783) (lf 12819226783)) (node (lf 6241869899) (lf 7231889365801174908940) (lf 6241869899) (lf 6241869899)) (node (lf 3506485) (lf 7453376409769309945894) (lf 3506485) (lf 3506485))) (node (node (lf 57727112224777) (lf 7600896323561772761134) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486173319) (lf 141298653020186) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892581) (lf 7231889366900686536718) (lf 1892581) (lf 1892581)) (node (lf 963883583041880142) (lf 1107994367903989830) (lf 963883583041880142) (lf 963883583041880142))))) (node (node (node (node (lf 106661890015364) (lf 5829873768000938803216) (lf 106661890015364) (lf 106661890015364)) (node (lf 3087368235) (lf 9150548926545760272430) (lf 3087368235) (lf 3087368235)) (node (lf 99135754527527676485861384) (lf 1157532867380150308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 9076707889463073259534) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743109) (lf 8043492070646436053020) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719405) (lf 9372062984415078187066) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330887) (lf 7748263089678137262088) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135043461982748884) (lf 1108000964973576212) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46731190542357) (lf 9372026940224896368670) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 9372026969911710318676) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 8781559980984648679432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153061708849987774) (lf 7453232293481722200100) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 3490021413) (lf 8855220876281263800364) (lf 3490021413) (lf 3490021413)) (node (lf 2105529) (lf 141296640262156) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 945832894541742092) (lf 6241755165) (lf 6241755165)) (node (lf 3539285) (lf 7453376411968333201450) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1630343) (lf 8043555114444149587984) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 9371864822732938641460) (lf 3288703019) (lf 3288703019)) (node (lf 5235114059) (lf 1157540564095877158) (lf 5235114059) (lf 5235114059)) (node (lf 7516815404) (lf 134148203429908) (lf 7516815404) (lf 7516815404))) (node (node (lf 43432789811215) (lf 9371783744745506291740) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 8043744296414825070664) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 882780298318872584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140204444672183) (lf 1107975676205760538) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10330573028833030774804) (lf 8043600163634562908200) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107765) (lf 9298276025712291807322) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 891789696731086860) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 7748524313849688014884) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 7896125292435443646508) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 1157540562485264398) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 1071934784021889038) (lf 8523603999) (lf 8523603999)) (node (lf 3539321) (lf 1107978974741200938) (lf 3539321) (lf 3539321)))) (node (node (node (lf 92919001325701) (lf 8043699229632225706000) (lf 92919001325701) (lf 92919001325701)) (node (lf 792728653582860428) (lf 9150666024534118629430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 1157536168062566468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411798191) (lf 945847186716147732) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7600842263877932630150) (lf 9371720695450234617886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 9298086866831360507980) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 1098953083653931016) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 1107978974740693018) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025421) (lf 8855337967672552390696) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309023) (lf 88519813054472) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 6125057699778824273932) (lf 8120901657) (lf 8120901657)) (node (lf 3391773) (lf 7748398214159633039398) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981128999046) (lf 9150566939844758159404) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 47284235075655) (lf 115459526115348) (lf 47284235075655) (lf 47284235075655)) (node (lf 2105567) (lf 7305649321597894688782) (lf 2105567) (lf 2105567)) (node (lf 981891932828155950) (lf 9003083072441500418116) (lf 981891932828155950) (lf 981891932828155950)))) (node (node (node (lf 11476787339) (lf 8043483061248158040088) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904807) (lf 9371864826031473524794) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793849541) (lf 1157560357721391178) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663541456) (lf 107759119400980) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114908697059469) (lf 9150422816960100646942) (lf 114908697059469) (lf 114908697059469)) (node (lf 2023607) (lf 8855401038958056620110) (lf 2023607) (lf 2023607)) (node (lf 117661972979906) (lf 8781397851398063046664) (lf 117661972979906) (lf 117661972979906)) (node (lf 1024117) (lf 1071967769371164698) (lf 1024117) (lf 1024117))) (node (node (lf 14966579343) (lf 8855401018067335692328) (lf 14966579343) (lf 14966579343)) (node (lf 516145) (lf 1157503178955145228) (lf 516145) (lf 516145)) (node (lf 50033349713947) (lf 765688909446594572) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440961) (lf 9076689888258703278118) (lf 3440961) (lf 3440961))) (node (node (lf 97318121824421) (lf 9371783754641110941742) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 141300532297754) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 8781415869095107444750) (lf 1892547) (lf 1892547)) (node (lf 981901280086278228) (lf 8781596046065551425610) (lf 981901280086278228) (lf 981901280086278228))))) (node (node (node (node (lf 11074117765) (lf 7526974222785304559632) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664843) (lf 9371927869829187059758) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614601) (lf 1157540563961659428) (lf 114912455614601) (lf 114912455614601)) (node (lf 61579698176040) (lf 9076743918260092289038) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 95118293049477) (lf 8043555121041219354652) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670225) (lf 9150503904843137646664) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967755) (lf 639585915219591176) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135041811574325428) (lf 1099009158747635732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429708441) (lf 6862963506918730334248) (lf 14429708441) (lf 14429708441)) (node (lf 16711622809) (lf 9150566962934502342742) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 9076897037348888281096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056895) (lf 7231889378995314442276) (lf 1056895) (lf 1056895))) (node (node (lf 99517145063557) (lf 9297969755648862617644) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 88520215658510) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 1098955282677825548) (lf 16980353243) (lf 16980353243)) (node (lf 3490145) (lf 9002902914162754109482) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 8043564121643404345360) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009381) (lf 9372080995515052818484) (lf 4094009381) (lf 4094009381)) (node (lf 129206509478091) (lf 1157560355305472038) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574767) (lf 882795691481792532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42884040736783) (lf 9298077833243826683932) (lf 42884040736783) (lf 42884040736783)) (node (lf 1523892) (lf 9371909869724328706120) (lf 1523892) (lf 1523892)) (node (lf 8781650092566125265038) (lf 1071931485487005704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 135805189939383) (lf 909818389160312858) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14563877001) (lf 7379535391378320605224) (lf 14563877001) (lf 14563877001)) (node (lf 16980091067) (lf 9372063014101892137072) (lf 16980091067) (lf 16980091067)) (node (lf 14430134471) (lf 1071933684510261260) (lf 14430134471) (lf 14430134471)) (node (lf 3440913) (lf 8781559996377811468324) (lf 3440913) (lf 3440913))) (node (node (lf 3624255527) (lf 9298077842039919706156) (lf 3624255527) (lf 3624255527)) (node (lf 125907571875973) (lf 1157560353694859278) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070879) (lf 747675606019424270) (lf 14967070879) (lf 14967070879)) (node (lf 981891930814890000) (lf 7453376426261984362564) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 110511187435657) (lf 8855364976076177129488) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 9372080996614564446262) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1157559257807093828) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203773255855) (lf 1107976775717404692) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1187857) (lf 8043564129339985739806) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 8855419052257054507084) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 7231862342004387381256) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410315284664) (lf 107759119400986) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120957017759884) (lf 8855355982071061905448) (lf 120957017759884) (lf 120957017759884)) (node (lf 8523341855) (lf 747672313591545864) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 9002749775282748817420) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 9076563787469136674854) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 9298239971626505338924) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393167559) (lf 141303216979988) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 9002749776382260445198) (lf 2105565) (lf 2105565)) (node (lf 954870335869190202) (lf 909835983359918150) (lf 954870335869190202) (lf 954870335869190202)))) (node (node (node (lf 24740957921293) (lf 9297870665461944008728) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746027) (lf 9371873833230728282170) (lf 131404458746027) (lf 131404458746027)) (node (lf 121509793800333) (lf 1157560358258262098) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 945864778902454292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674566190327676371080) (lf 9150485867354883948574) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 8855419053356566134862) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158341) (lf 7453250292487068925960) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566525) (lf 1071972167417741338) (lf 8389566525) (lf 8389566525))) (node (node (lf 270367) (lf 9150566937645734903848) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 141296639623180) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 7748515293456293724172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 8781596026274342125606) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335497) (lf 9298059828740921819182) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 141301337702426) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 7748515294555805351950) (lf 16443547813) (lf 16443547813)) (node (lf 1144034165206794330) (lf 9076870052035007725642) (lf 1144034165206794330) (lf 1144034165206794330))))) (node (node (node (node (lf 9597689991) (lf 6198817656675055681552) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 9298276001523035996206) (lf 129205167055019) (lf 129205167055019)) (node (lf 7969930299079227113608) (lf 1157560355171254308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 91262015455252) (lf 15772246187) (lf 15772246187))) (node (node (lf 6346382602072256233604) (lf 7600842270470639566876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702697) (lf 8855365006862502707272) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717255) (lf 7305550239107557474312) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827109511223) (lf 765702099425329178) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905055) (lf 7600842277067709333544) (lf 14429905055) (lf 14429905055)) (node (lf 4228341787) (lf 9298239994716249522262) (lf 4228341787) (lf 4228341787)) (node (lf 65427317907539) (lf 6272532573176966791180) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105599) (lf 7305793448880598712356) (lf 2105599) (lf 2105599))) (node (node (lf 125906229502117) (lf 7600896322462261133356) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 1157515273717448718) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 738668406630416398) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 8781559999676346351658) (lf 3482023) (lf 3482023)))) (node (node (node (lf 39585103151113) (lf 9371765723749927010320) (lf 39585103151113) (lf 39585103151113)) (node (lf 97318390292621) (lf 9298059833138968330294) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243915) (lf 945849385739436065) (lf 129206375243915) (lf 129206375243915)) (node (lf 69276749652014) (lf 90166933094420) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 113810124972175) (lf 9150566931048665137180) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 9371927884122838220872) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465169) (lf 747672307484540936) (lf 5436465169) (lf 5436465169)) (node (lf 1117028512710705334) (lf 1098969576328445978) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50029859676187) (lf 9150422822457658785832) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 141298653020193) (lf 12684992669) (lf 12684992669)) (node (lf 16577650887) (lf 765688905285713932) (lf 16577650887) (lf 16577650887)) (node (lf 3424531) (lf 9076743930354720194596) (lf 3424531) (lf 3424531))) (node (node (lf 127005875314855) (lf 8855364991469339918380) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377182341) (lf 91270269943828) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587343) (lf 945833992576516110) (lf 17114587343) (lf 17114587343)) (node (lf 878304192522305566) (lf 9076689904751377694788) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 7379382255801213173892) (lf 9298140877041540218896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810447) (lf 8855337977568157040698) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167996941) (lf 141300532576326) (lf 5167996941) (lf 5167996941)) (node (lf 9372026984762365821102) (lf 945849385739436052) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 26939175854089) (lf 9150404802561591132190) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515703) (lf 9150666036628746534988) (lf 1515703) (lf 1515703)) (node (lf 16174948497) (lf 8781388844198808289288) (lf 16174948497) (lf 16174948497)) (node (lf 8523849787) (lf 909835981346619418) (lf 8523849787) (lf 8523849787))) (node (node (lf 1302559) (lf 7896134297435675148328) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 1157533965012746248) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 7305658327697637818380) (lf 16711885001) (lf 16711885001)) (node (lf 3522857) (lf 882796793409601574) (lf 3522857) (lf 3522857))) (node (node (lf 31338833174537) (lf 9372080991117006307372) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 141298250317850) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777825) (lf 7453232281387094294542) (lf 1777825) (lf 1777825)) (node (lf 954875284275494988) (lf 8781596043866528170054) (lf 954875284275494988) (lf 954875284275494988)))) (node (node (node (lf 41783321034765) (lf 7527172385566955733016) (lf 41783321034765) (lf 41783321034765)) (node (lf 131403384938639) (lf 8855419042361449857082) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989769868) (lf 1157559260625666158) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68177774944340) (lf 945866977925742612) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 221205) (lf 8855364983772758523934) (lf 221205) (lf 221205)) (node (lf 3825541145) (lf 9150666037728258162766) (lf 3825541145) (lf 3825541145)) (node (lf 64327135043605) (lf 9076563770976462258184) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800687) (lf 134148204068890) (lf 8523800687) (lf 8523800687))) (node (node (lf 1319071) (lf 9298239969427482083368) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 1157518572118163468) (lf 1564833) (lf 1564833)) (node (lf 122060556427466) (lf 9076680866765797359628) (lf 122060556427466) (lf 122060556427466)) (node (lf 3457353) (lf 9076870032243798425638) (lf 3457353) (lf 3457353))) (node (node (lf 828759099802173604) (lf 7896134300734210031662) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120453641) (lf 130852689133594) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7453376396575170412558) (lf 16040911047) (lf 16040911047)) (node (lf 1144052856904466556) (lf 9003083080138081812562) (lf 1144052856904466556) (lf 1144052856904466556)))))) (node (node (node (node (node (lf 1138823) (lf 8043465042451602014224) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 9371873826633658515502) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 1157516374705487908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1108016365720617126) (lf 7748542316153569624078) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049483) (lf 9372026936926361485336) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 9298239979323086733370) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556295) (lf 6124949611188743929864) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641205941) (lf 115455700910100) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704491029) (lf 9298140884738121613342) (lf 5704491029) (lf 5704491029)) (node (lf 12416639129) (lf 9372081009808703979598) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 7748524298456525225992) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310388927) (lf 6272640672762163413028) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 29140078370853) (lf 6862972516317008347180) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 1157536164304470028) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 9002902897670079692812) (lf 8389369941) (lf 8389369941)) (node (lf 3391829) (lf 8781532978078582079530) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 9297870661063897497616) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204810) (lf 9371846808334429126708) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1663051) (lf 1157536166049300518) (lf 1663051) (lf 1663051)) (node (lf 8389238829) (lf 115454224056340) (lf 8389238829) (lf 8389238829))) (node (node (lf 7527046286980976582788) (lf 8855274910680699322396) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686381) (lf 8855392028460266979400) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 738665108095533064) (lf 122609439662223) (lf 122609439662223)) (node (lf 65978684325942) (lf 90166933094426) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 117659959230598) (lf 9297942731852075089960) (lf 117659959230598) (lf 117659959230598)) (node (lf 1548349) (lf 9150666044325327929434) (lf 1548349) (lf 1548349)) (node (lf 14564384979) (lf 747674506507747340) (lf 14564384979) (lf 14564384979)) (node (lf 3449251) (lf 9002893903664964468772) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613892) (lf 7896107278036934131756) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5637734469) (lf 1157533965415399438) (lf 5637734469) (lf 5637734469)) (node (lf 8523604055) (lf 909805195020632078) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 9002956957358282653738) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432581) (lf 7600959357463881646096) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460010125) (lf 8855401025763917086774) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 1157559256062263338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735727) (lf 882796790993436692) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113811198828687) (lf 9150341752166807830558) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 9372081006510169096264) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 945830694041632776) (lf 5436416017) (lf 5436416017)) (node (lf 66528306077753) (lf 93465468026906) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 7822320299542938452008) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1157503178686709768) (lf 4228341791) (lf 4228341791)) (node (lf 5973401625) (lf 1071933684510310412) (lf 5973401625) (lf 5973401625)) (node (lf 3490073) (lf 7231889380094826070054) (lf 3490073) (lf 3490073))) (node (node (lf 819750800968704134) (lf 9150548925446248644652) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670172895966150788) (lf 108862456250388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827037) (lf 6125057700878335901710) (lf 1827037) (lf 1827037)) (node (lf 954870334929666092) (lf 9076743947946906239044) (lf 954870334929666092) (lf 954870334929666092)))) (node (node (node (lf 9597722763) (lf 9372080975723843518480) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 8043699252721969889338) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 141300801011786) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211025) (lf 891820483057057812) (lf 7584211025) (lf 7584211025))) (node (node (lf 82209907429036952849055752) (lf 7600896314765679738910) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577454263) (lf 9372081008709192351820) (lf 16577454263) (lf 16577454263)) (node (lf 49483795300435) (lf 7305658325498614562824) (lf 49483795300435) (lf 49483795300435)) (node (lf 8322236474) (lf 1107994367903711258) (lf 8322236474) (lf 8322236474))) (node (node (lf 10551960982613844549658) (lf 8855392010868080934952) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325167) (lf 1098953084527083528) (lf 17114325167) (lf 17114325167)) (node (lf 6241869851) (lf 7305676342096147333132) (lf 6241869851) (lf 6241869851)) (node (lf 3359031) (lf 7748524314949199642662) (lf 3359031) (lf 3359031))) (node (node (lf 89462576903014139050622984) (lf 8043618181331607306286) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8486466157489772093634) (lf 107762944606234) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 7453250295785603809294) (lf 1925349) (lf 1925349)) (node (lf 981897981551394894) (lf 9003083073541012045894) (lf 981897981551394894) (lf 981897981551394894))))) (node (node (node (node (lf 9463472261) (lf 6198808649475800924176) (lf 9463472261) (lf 9463472261)) (node (lf 3892674603) (lf 9371909855430677545006) (lf 3892674603) (lf 3892674603)) (node (lf 114912455614661) (lf 891802896977936420) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 945833994053369870) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787525) (lf 9297870667660967264284) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719401) (lf 9372080998813587701818) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 630578721601978376) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982748852) (lf 130849266532372) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46732801155093) (lf 9298275992726942973982) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 9298276022413756923988) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 945830695518486536) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153061708313116862) (lf 7748380198661611896868) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 99517413531813) (lf 9150368781461153497132) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 1157555955514064908) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 8781596011980690964492) (lf 8389369885) (lf 8389369885)) (node (lf 3408225) (lf 7748524317148222898218) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 9297933711458680799248) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 8855364995867386429492) (lf 24741897609229) (lf 24741897609229)) (node (lf 6040420427) (lf 141298385092646) (lf 6040420427) (lf 6040420427)) (node (lf 8322121772) (lf 135247849275412) (lf 8322121772) (lf 8322121772))) (node (node (lf 43433863553039) (lf 7527172387765978988572) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550856885) (lf 8855401035659521736776) (lf 12550856885) (lf 12550856885)) (node (lf 8191291231262545068174) (lf 891787497707831304) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775440055) (lf 765703198936973338) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10330573028833030774792) (lf 8855256902879259574312) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 9372063002007264231514) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 909804095509004300) (lf 135804653068499) (lf 135804653068499)) (node (lf 3383707) (lf 8781541981979301953572) (lf 3383707) (lf 3383707))) (node (node (lf 29689901285415) (lf 8043699245025388494892) (lf 29689901285415) (lf 29689901285415)) (node (lf 112713432342661) (lf 141296774479886) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 1098956382188765198) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 9003083058147849257002) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187370117) (lf 9298077826646756917264) (lf 110511187370117) (lf 110511187370117)) (node (lf 846773498580123788) (lf 9298239977124063477814) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1679437) (lf 1157540566109143108) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 91266444738580) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174410) (lf 6862972508620426952734) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702859460773) (lf 8855392030659290234956) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948559) (lf 1107960283042889736) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 891820483057057818) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 9150485872852442087464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 141296371187720) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 7305649320498383061004) (lf 14564384981) (lf 14564384981)) (node (lf 3440925) (lf 765703203097755686) (lf 3440925) (lf 3440925))) (node (node (lf 1035927981531652230) (lf 9298140892434703007788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5235081287) (lf 141301337702420) (lf 5235081287) (lf 5235081287)) (node (lf 1826977) (lf 7453223274187839537166) (lf 1826977) (lf 1826977)) (node (lf 927848737836482614) (lf 9076870048736472842308) (lf 927848737836482614) (lf 927848737836482614)))) (node (node (node (lf 13624270987) (lf 6198817661073102192664) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 8043708259921224646714) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 141301337882706) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011731607728) (lf 1071964470836232212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 114910844559503) (lf 9297996769550045495326) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819292327) (lf 9150548944137946316878) (lf 12819292327) (lf 12819292327)) (node (lf 119860996235458) (lf 9076545756577952743432) (lf 119860996235458) (lf 119860996235458)) (node (lf 8389566525) (lf 1098989367538040858) (lf 8389566525) (lf 8389566525))) (node (node (lf 14966841503) (lf 9150548923247225389096) (lf 14966841503) (lf 14966841503)) (node (lf 1056831) (lf 88520081440780) (lf 1056831) (lf 1056831)) (node (lf 6107586587) (lf 8781415867995595816972) (lf 6107586587) (lf 6107586587)) (node (lf 3473729) (lf 7748542329347709157414) (lf 3473729) (lf 3473729))) (node (node (lf 101716168335525) (lf 7600959373956556062766) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466157489704943750) (lf 111061479538714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 9076563774274997141518) (lf 1925315) (lf 1925315)) (node (lf 1117009268907638868) (lf 9002956974950468698186) (lf 1117009268907638868) (lf 1117009268907638868))))) (node (node (node (node (lf 13221601413) (lf 8043483056850111528976) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431499) (lf 9150666020136072118318) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502125705) (lf 141298250874916) (lf 119310502125705) (lf 119310502125705)) (node (lf 65977744687144) (lf 1107963581578412046) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 112710479093893) (lf 9297933718055750565916) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703081) (lf 9298077857433082495048) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 639585915622244360) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040562678857908) (lf 1108016358136594452) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282175623) (lf 8855211866882985787432) (lf 12282175623) (lf 12282175623)) (node (lf 1531963) (lf 9298140915524447191126) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 639588114242846732) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1056893) (lf 7305676355290286866468) (lf 1056893) (lf 1056893))) (node (node (lf 125906229469349) (lf 9371765739143089799212) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 141296773791758) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 1107962482066784268) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 9076689890457726533674) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 8855220860888101011472) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020201997) (lf 8855274924974350483510) (lf 3020201997) (lf 3020201997)) (node (lf 113813212455051) (lf 1157532867782803498) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856700463) (lf 891802890870751252) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387275) (lf 9371864809538799108124) (lf 96216999387275) (lf 96216999387275)) (node (lf 1523894) (lf 8855419050058031251528) (lf 1523894) (lf 1523894)) (node (lf 8781650092016033906830) (lf 1098953083653881864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144050661371723990) (lf 945847186716147738) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 972878685320454280) (lf 7527109343968265453608) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 9372081028500401651824) (lf 12685058221) (lf 12685058221)) (node (lf 16577650899) (lf 1098955282677137420) (lf 16577650899) (lf 16577650899)) (node (lf 3457297) (lf 9076707901557701165092) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 9371864818334892130348) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 10804740116) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 765690004797341710) (lf 14967038159) (lf 14967038159)) (node (lf 927848735823216664) (lf 7748524331441874059332) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 110512261177481) (lf 9298086833846011674640) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743847) (lf 7527172404258653405242) (lf 34637770743847) (lf 34637770743847)) (node (lf 5167996997) (lf 1157560357318737988) (lf 5167996997) (lf 5167996997)) (node (lf 9372026984762366017742) (lf 882798990016725012) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 8855220868584682405918) (lf 9346855575561) (lf 9346855575561)) (node (lf 1396180759832100919) (lf 9150566957436944203852) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027432081) (lf 7305649318299359805448) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315055288) (lf 1071964470836232218) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120958896832669) (lf 9150503887250951602216) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819325111) (lf 1157516372826439688) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 9076536751577721241612) (lf 14564368585) (lf 14564368585)) (node (lf 3408159) (lf 7305793449980110340134) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 9372026947921477763116) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486189767) (lf 141303619682324) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810593) (lf 9076536752677232869390) (lf 1810593) (lf 1810593)) (node (lf 927851487487967304) (lf 9002920943954426413126) (lf 927851487487967304) (lf 927851487487967304)))) (node (node (node (lf 42333143965709) (lf 9371765728147973521432) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 8043744288718243676218) (lf 131403384971407) (lf 131403384971407)) (node (lf 990906280989769924) (lf 141303216980072) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727597867061) (lf 108858631045140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850316) (lf 8043699237328807100446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 9150566958536455831630) (lf 8120639543) (lf 8120639543)) (node (lf 46734814781461) (lf 7748398197666958622728) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754468896956) (lf 1098993765584617498) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 270365) (lf 9298140890235679752232) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 738678858970333196) (lf 1564861) (lf 1564861)) (node (lf 999920078253867210) (lf 882782499758440460) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375433) (lf 9002956955159259398182) (lf 3375433) (lf 3375433))) (node (node (lf 97318121808009) (lf 9371846805035894243374) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 10805379098) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 882783599270068238) (lf 15369543845) (lf 15369543845)) (node (lf 1135039060579942512) (lf 1071972167417921618) (lf 1135039060579942512) (lf 1135039060579942512))))) (node (node (node (node (lf 1122439) (lf 6862900443329807499280) (lf 1122439) (lf 1122439)) (node (lf 129205167022219) (lf 9372062977818008420398) (lf 129205167022219) (lf 129205167022219)) (node (lf 936859236700815496) (lf 765703206922960934) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857655943338) (lf 93461307146260) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7526974222789667537028) (lf 9371765730346996776988) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 9150512912042392404040) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 7748272096877392019464) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440148023) (lf 882795691481792538) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429905031) (lf 7895990182247599030312) (lf 14429905031) (lf 14429905031)) (node (lf 3959775259) (lf 9372026971011221946454) (lf 3959775259) (lf 3959775259)) (node (lf 65426781003847) (lf 8781289767206029213708) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105597) (lf 7453367401470543560740) (lf 2105597) (lf 2105597))) (node (node (lf 125906229436549) (lf 8043618180232095678508) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 1157516373229092878) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 747675606019375118) (lf 16980353229) (lf 16980353229)) (node (lf 3506545) (lf 9002920928561263624234) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454791) (lf 7527109330774125920272) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460059301) (lf 9371846809433940754486) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314800843) (lf 945849388893880362) (lf 129207314800843) (lf 129207314800843)) (node (lf 61580100878382) (lf 1071946878649925652) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 113811198713999) (lf 9298140883638609985564) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136852) (lf 9298239987019668127816) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436448841) (lf 765686706262458376) (lf 5436448841) (lf 5436448841)) (node (lf 1144050110474928310) (lf 1107976775717404698) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 6107144219) (lf 9297996775047603634216) (lf 6107144219) (lf 6107144219)) (node (lf 16980091053) (lf 141300800765985) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571270) (lf 882782497342177292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375385) (lf 1071946878650482724) (lf 3375385) (lf 3375385))) (node (node (lf 127004935774343) (lf 9298086849239174463532) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 93461307203604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14966972575) (lf 78072305106958) (lf 14966972575) (lf 14966972575)) (node (lf 927848736225869854) (lf 7748542345840383574084) (lf 927848736225869854) (lf 927848736225869854)))) (node (node (node (lf 7379454313395251101828) (lf 9371927853336512643088) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 9150485882748046737466) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448837) (lf 1157555959406379078) (lf 5436448837) (lf 5436448837)) (node (lf 9372026984762097385646) (lf 93465468026900) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82208726765350394861289480) (lf 9297978755151535980574) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16577405111) (lf 9298239989218691383372) (lf 16577405111) (lf 16577405111)) (node (lf 1728595) (lf 9002749773083725561864) (lf 1728595) (lf 1728595)) (node (lf 8389353531) (lf 945864778902454298) (lf 8389353531) (lf 8389353531))) (node (node (lf 34636696870927) (lf 8043708250025619996712) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 1157536164036034568) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 7748380185467472363532) (lf 14564270233) (lf 14564270233)) (node (lf 3391789) (lf 8781532975879558823974) (lf 3391789) (lf 3391789))) (node (node (lf 57727112241161) (lf 7600869301964008489006) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 91270269943834) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105553) (lf 7748380186566983991310) (lf 2105553) (lf 2105553)) (node (lf 981896882039767116) (lf 9002956972751445442630) (lf 981896882039767116) (lf 981896882039767116)))) (node (node (node (lf 41784394776589) (lf 9371846792941266337816) (lf 41784394776589) (lf 41784394776589)) (node (lf 131404458745999) (lf 9150566947541339553850) (lf 131404458745999) (lf 131404458745999)) (node (lf 990904631520952460) (lf 1157560360137310318) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68177774944308) (lf 111057654333460) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 679957) (lf 9371873817837565493278) (lf 679957) (lf 679957)) (node (lf 8120639529) (lf 9298239990318203011150) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 7748515291257270468616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800671) (lf 135247849914394) (lf 8523800671) (lf 8523800671))) (node (node (lf 1319069) (lf 9372026945722454507560) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 882794047046451212) (lf 2105535) (lf 2105535)) (node (lf 120960977617098) (lf 7453376395475658784780) (lf 120960977617098) (lf 120960977617098)) (node (lf 3490121) (lf 7305793452179133595690) (lf 3490121) (lf 3490121))) (node (node (lf 792726454291169416) (lf 8043708253324154880046) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57730333745223) (lf 141303216979994) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 7748524301755060109326) (lf 16040911015) (lf 16040911015)) (node (lf 5756068777307456864272) (lf 9076870056433054236754) (lf 5756068777307456864272) (lf 5756068777307456864272)))))) (node (node (node (node (node (lf 1597575) (lf 9297843639466133225488) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 8043744282121173909550) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 1157518573728776228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 909805197034340366) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093899) (lf 9372080980121890029592) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 9372026955618059157562) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 6272523563778688778248) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 1071972167417741332) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5704687637) (lf 9371927861033094037534) (lf 5704687637) (lf 5704687637)) (node (lf 16711622839) (lf 9150566961834990714964) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 8781541966586139164680) (lf 134705007206611) (lf 134705007206611)) (node (lf 140203773386943) (lf 7231871364596804927524) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2953117733) (lf 7527055302971760164908) (lf 2953117733) (lf 2953117733)) (node (lf 1515697) (lf 945844441829752844) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 9076689873965052117004) (lf 6241820701) (lf 6241820701)) (node (lf 3424597) (lf 9002893906963499352106) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 9150341744470226436112) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 8855355988668131672116) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033081294923) (lf 945847186716147745) (lf 50033081294923) (lf 50033081294923)) (node (lf 8322416716) (lf 6979534868) (lf 8322416716) (lf 8322416716))) (node (node (lf 1171471) (lf 9150422815860589019164) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 9150539933640156676168) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 747672307484491784) (lf 131405532684431) (lf 131405532684431)) (node (lf 69277219209270) (lf 1071946878649925658) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 117659959279750) (lf 9371729708147047514152) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094124061) (lf 9298239996915272777818) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415303) (lf 765688905285664780) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 9076680879959936892964) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049348) (lf 9371846803936382615596) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5637767237) (lf 1157536164438687758) (lf 5637767237) (lf 5637767237)) (node (lf 6376054815) (lf 945833992576466958) (lf 6376054815) (lf 6376054815)) (node (lf 3473785) (lf 9076743933653255077930) (lf 3473785) (lf 3473785)))) (node (node (node (lf 92918464454789) (lf 7896107262643771342864) (lf 92918464454789) (lf 92918464454789)) (node (lf 6936768500368374268044) (lf 8855419040162426601526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 1157560355573907498) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485263) (lf 891803990382395412) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6420178585566483398790) (lf 6862963501421172195358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443220149) (lf 8043708269816829296716) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 74773770223624) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950943320) (lf 1071950177184858138) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537051025429) (lf 7896107275837910876200) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 88519813005320) (lf 8523341883) (lf 8523341883)) (node (lf 8120901717) (lf 1098955282677186572) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 7305676356389798494246) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981531660455) (lf 9298122878036193493036) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630279) (lf 141300532297748) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 6272631653468280750094) (lf 1827033) (lf 1827033)) (node (lf 927848737299611694) (lf 1071964470836527172) (lf 927848737299611694) (lf 927848737299611694)))) (node (node (node (lf 11476770955) (lf 6198808653873847435288) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 8855355991966666555450) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 1157555959674814538) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210993) (lf 909834881834975252) (lf 7584210993) (lf 7584210993))) (node (node (lf 79724190736521) (lf 8043618172535514284062) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499303) (lf 8855392031758801862734) (lf 1499303) (lf 1499303)) (node (lf 120410953392339) (lf 7748380183268449107976) (lf 120410953392339) (lf 120410953392339)) (node (lf 8456454202) (lf 945866977925742618) (lf 8456454202) (lf 8456454202))) (node (node (lf 10551960982613844549646) (lf 9298113868637915480104) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325151) (lf 1157559253780561928) (lf 17114325151) (lf 17114325151)) (node (lf 6376087579) (lf 7453250294686092181516) (lf 6376087579) (lf 6376087579)) (node (lf 3522871) (lf 891803992664358950) (lf 3522871) (lf 3522871))) (node (node (lf 89464347826477860678582280) (lf 8855274920576303972398) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7896134315035445444742) (lf 141300398063642) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 7748398200965493506062) (lf 1876163) (lf 1876163)) (node (lf 1117005970372755534) (lf 9076870049835984470086) (lf 1117005970372755534) (lf 1117005970372755534))))) (node (node (node (node (lf 11074084997) (lf 6346382602065745772560) (lf 11074084997) (lf 11074084997)) (node (lf 3892690987) (lf 8855419035764380090414) (lf 3892690987) (lf 3892690987)) (node (lf 119310502125765) (lf 1157533966891794468) (lf 119310502125765) (lf 119310502125765)) (node (lf 65978214719560) (lf 8781596013080202592270) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 95118293082253) (lf 9371657643955939688476) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 8043699260418551283784) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465358) (lf 8781280757807751200776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982617780) (lf 134148204068884) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46732801187861) (lf 9372080983420424912926) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 9372081013107238862932) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 8781596009781667708936) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445881518900173848766) (lf 747687705076613156) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 95119098552453) (lf 9297942734051098345516) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105521) (lf 1157559254048997388) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 9002956940865608237068) (lf 14832853205) (lf 14832853205)) (node (lf 3440993) (lf 891806191687614506) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 9371720687753653223440) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 9298239976024551850036) (lf 3020251173) (lf 3020251173)) (node (lf 6040436811) (lf 1157555957258895398) (lf 6040436811) (lf 6040436811)) (node (lf 1957999) (lf 747687700647411732) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 9371846795140289593372) (lf 43433863667727) (lf 43433863667727)) (node (lf 12483739828) (lf 9150548940839411433544) (lf 12483739828) (lf 12483739828)) (node (lf 8781587041621250719886) (lf 945830694041583624) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775308983) (lf 882796790993436698) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107194376) (lf 9150404808059149271080) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 9372081016405773746266) (lf 12685107381) (lf 12685107381)) (node (lf 14967038163) (lf 945832893064839180) (lf 14967038163) (lf 14967038163)) (node (lf 3375377) (lf 9076689887159191650340) (lf 3375377) (lf 3375377))) (node (node (lf 3087335463) (lf 8855355984270085161004) (lf 3087335463) (lf 3087335463)) (node (lf 125908377215173) (lf 1157555955648282638) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070927) (lf 1107963581577723918) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 9076870034442821681194) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111941) (lf 9371864802941729341456) (lf 110512261111941) (lf 110512261111941)) (node (lf 846771849111306380) (lf 9372026953419035902006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 141300398358596) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 1071947978161569812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581174406) (lf 7379481342685233922078) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098981675520925860) (lf 8855401037858544992332) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448465) (lf 6125057697579801018376) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 909834881834975258) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 9298059825442386935848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 1157515273314795528) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 7748371178268217606156) (lf 14564384969) (lf 14564384969)) (node (lf 3490077) (lf 8781415882289246978086) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 9371927868729675431980) (lf 1384489) (lf 1384489)) (node (lf 5771952199) (lf 10805379092) (lf 5771952199) (lf 5771952199)) (node (lf 1810649) (lf 738668411193950222) (lf 1810649) (lf 1810649)) (node (lf 1144021519950659638) (lf 9076897070334237114436) (lf 1144021519950659638) (lf 1144021519950659638)))) (node (node (node (lf 13624500363) (lf 6862900447727854010392) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 8855364999165921312826) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 1157555960211685458) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663295664) (lf 1098986069003108372) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 97316510998665) (lf 9371783745845017919518) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577454263) (lf 9298122896727891165262) (lf 16577454263) (lf 16577454263)) (node (lf 119861130453186) (lf 7231889363602151653384) (lf 119861130453186) (lf 119861130453186)) (node (lf 1024093) (lf 1107996566926999578) (lf 1024093) (lf 1024093))) (node (node (lf 999903581619609742) (lf 9371909852132142661672) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 499761) (lf 141296639574028) (lf 499761) (lf 499761)) (node (lf 6107521051) (lf 9002776796880513089548) (lf 6107521051) (lf 6107521051)) (node (lf 3506497) (lf 8781559997477323096102) (lf 3506497) (lf 3506497))) (node (node (lf 92919941079177) (lf 8855337970971087274030) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 141300800765978) (lf 1646665) (lf 1646665)) (node (lf 128658297356482) (lf 7305793436785970806798) (lf 128658297356482) (lf 128658297356482)) (node (lf 981902379597906006) (lf 9076743951245441122378) (lf 981902379597906006) (lf 981902379597906006))))) (node (node (node (node (lf 13221798021) (lf 9297861653864642740240) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 9298239972726016966702) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502109321) (lf 1157555957124677668) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 9076870019049658892302) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 9371720694350722990108) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 9371864833728054919240) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 6051171642093026263048) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 1108019656671526932) (lf 2023543) (lf 2023543))) (node (node (lf 14429659271) (lf 9297933724652820332584) (lf 14429659271) (lf 14429659271)) (node (lf 4094124059) (lf 9371927891819419615318) (lf 4094124059) (lf 4094124059)) (node (lf 1761367) (lf 639588114645499916) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 8781415881189735350308) (lf 1056889) (lf 1056889))) (node (node (lf 125905424130181) (lf 7379535393577343860780) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 88520215707662) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 9003083041655174840332) (lf 14832804045) (lf 14832804045)) (node (lf 3539297) (lf 7748542331546732412970) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926082057) (lf 9371729694952907980816) (lf 40134926082057) (lf 40134926082057)) (node (lf 90671650296583557193433100) (lf 8855337975369133785142) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129207314784459) (lf 1157533967294447658) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438094895) (lf 909817289648668692) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431691) (lf 8043708243428550230044) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 9150566955237920948296) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1107960283042840584) (lf 5436465229) (lf 5436465229)) (node (lf 1144050661371723958) (lf 91266444738586) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2080612379) (lf 8043618178033072422952) (lf 2080612379) (lf 2080612379)) (node (lf 12685058205) (lf 9372081032898448162936) (lf 12685058205) (lf 12685058205)) (node (lf 14967038151) (lf 738667307118837772) (lf 14967038151) (lf 14967038151)) (node (lf 3490065) (lf 945846088681275428) (lf 3490065) (lf 3490065))) (node (node (lf 96218610196615) (lf 7896134299634698403884) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 90170758299668) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 882783596853805070) (lf 17114587351) (lf 17114587351)) (node (lf 954870333587488792) (lf 891820485338775620) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 110512261243017) (lf 9371873810140984098832) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841409253391) (lf 7896107285733515526202) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 1157536168196784198) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762366017710) (lf 891806189405683732) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 26939175854093) (lf 9297942726354516951070) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544570728486) (lf 9298140910026889052236) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948553) (lf 7748371176069194350600) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410180837560) (lf 1098986069003108378) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 990895282853224588) (lf 9298077839840896450600) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 1157518571849728008) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 6272640659568023879692) (lf 16711885013) (lf 16711885013)) (node (lf 3440927) (lf 7453367402570055188518) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241189) (lf 9298276000423524368428) (lf 57727112241189) (lf 57727112241189)) (node (lf 113812943986823) (lf 141303753916436) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 6272640660667535507470) (lf 1777873) (lf 1777873)) (node (lf 981894683016511560) (lf 9076707920249398837318) (lf 981894683016511560) (lf 981894683016511560)))) (node (node (node (lf 42334217707533) (lf 7527109335172172431384) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 9298122885732774887482) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 141303619682408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528305913909) (lf 1071965570347876372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850312) (lf 9298077834343338311710) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 9298140911126400680014) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158293) (lf 765686710423339016) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060609204125884) (lf 1108000964973576218) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270361) (lf 9371927866530652176424) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 1157515273583230988) (lf 1564857) (lf 1564857)) (node (lf 999920078253867210) (lf 8781532961585907662860) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408201) (lf 9076743931454231822374) (lf 3408201) (lf 3408201))) (node (node (lf 101716168319113) (lf 8855355985369596788782) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 17247830042) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155788124324) (lf 8781532962685419290638) (lf 134155788124324) (lf 134155788124324)) (node (lf 1144046259834699888) (lf 1098993765584797778) (lf 1144046259834699888) (lf 1144046259834699888))))) (node (node (node (node (lf 11208302727) (lf 7379409277394614468624) (lf 11208302727) (lf 11208302727)) (node (lf 837765199746654346) (lf 9372080992216517935150) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 972888033719779464) (lf 1157518573862993958) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8389533773) (lf 107756703137812) (lf 8389533773) (lf 8389533773))) (node (node (lf 7527046280383705464964) (lf 7527109337371195686940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 9298086864632337252424) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491851) (lf 639585920856735752) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826975031351) (lf 891802890870751258) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100066162573446) (lf 8043564134837543878696) (lf 100066162573446) (lf 100066162573446)) (node (lf 12685107371) (lf 9298276023513268551766) (lf 12685107371) (lf 12685107371)) (node (lf 65427317907527) (lf 9076437672385918910476) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105593) (lf 7748515306650433257508) (lf 2105593) (lf 2105593))) (node (node (lf 810742502202318980) (lf 9297996777246626889772) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412161093) (lf 1157518572252381198) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 765690004797292558) (lf 14832738461) (lf 14832738461)) (node (lf 3539313) (lf 9076707904856236048426) (lf 3539313) (lf 3539313)))) (node (node (node (lf 110510650499207) (lf 8043618164838932889616) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 9371864823832450269238) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439435) (lf 1157540564364312618) (lf 120410416439435) (lf 120410416439435)) (node (lf 69276682272814) (lf 1098968476816801812) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 96217938911371) (lf 9371927859933582409756) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 9372026963314640552008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965261) (lf 882780298318921736) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 882798990016725018) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 9371783751342576058408) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 17247830049) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 891789696731136012) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 1107975676206317604) (lf 3408153) (lf 3408153))) (node (node (lf 100617059360903) (lf 9371873825534146887724) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 93469293232148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 1071934784021938190) (lf 17114587295) (lf 17114587295)) (node (lf 981891931754414110) (lf 945863680867319876) (lf 981891931754414110) (lf 981891931754414110)))) (node (node (node (lf 7379454317793297612932) (lf 9298239956233342550032) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318524510375) (lf 9298059835337991585850) (lf 97318524510375) (lf 97318524510375)) (node (lf 6241755205) (lf 1157559257941311558) (lf 6241755205) (lf 6241755205)) (node (lf 9372022478413690945710) (lf 1071950177184858132) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82209907356971112272592904) (lf 9371765731446508404766) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 9372026965513663807564) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 9076536749378697986056) (lf 5839167571) (lf 5839167571)) (node (lf 8523571259) (lf 108858631045146) (lf 8523571259) (lf 8523571259))) (node (node (lf 52228882915343) (lf 8855364989270316662824) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292319) (lf 141296371826696) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 747674510937079820) (lf 16711884953) (lf 16711884953)) (node (lf 3391797) (lf 9002893904764476096550) (lf 3391797) (lf 3391797))) (node (node (lf 57727649128485) (lf 7896026214343152943150) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023109831) (lf 141298384551962) (lf 127008023109831) (lf 127008023109831)) (node (lf 1712289) (lf 8781397854696597929998) (lf 1712289) (lf 1712289)) (node (lf 1144026468625399884) (lf 9076743949046417866822) (lf 1144026468625399884) (lf 1144026468625399884)))) (node (node (node (lf 41784394874893) (lf 8043699234030272217112) (lf 41784394874893) (lf 41784394874893)) (node (lf 7010555477762724118670) (lf 9298140900131284402234) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989720716) (lf 1157560360539963508) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 65978550091828) (lf 1071967769371164692) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 679963) (lf 8043744273325080887326) (lf 679963) (lf 679963)) (node (lf 8120639513) (lf 9372026966613175435342) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 882780300735184904) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800639) (lf 1099009158747635738) (lf 8523800639) (lf 8523800639))) (node (node (lf 1319065) (lf 9298275998224501112872) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 1157532865769537548) (lf 1548473) (lf 1548473)) (node (lf 122060489244874) (lf 7748524300655548481548) (lf 122060489244874) (lf 122060489244874)) (node (lf 3539273) (lf 7453367404769078444074) (lf 3539273) (lf 3539273))) (node (node (lf 828755251310133384) (lf 8855364992568851546158) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166964745) (lf 134151224066074) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 891790798524825614) (lf 16577781959) (lf 16577781959)) (lf 5829855753602429288464))))))
set_option maxRecDepth 524288 in
private def p36446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c431089950122025c04c883b113a436c17e82ff05f224c443a8a210016010401490b48d2b1c6c3908a4f0e3a294c34a90e6a1bb1c7c38e85f10d15435e82a80f68d2b1c6c3908a4f0d2a24c486b802f0e3a294c2ec83910716188486e89948d2b435c01785dd0bb21a5421148df8e3a1c6c529832d0b1a1c8452784c7052e05e438f8a510e220e4446f50db8e3a1c6c529832d0b1a1c8452784c7052e05e438f8a510e220e44339854711bf1b3c3d087a30e461c943a587330f1e053c07085c302be029c85988de8d2b1c7438d8a530752290c38f8a510ce60eb41d58721149e435c0178621132a1f3c2ee85d9071e0e2c1c2842104060804016818d0c06073434a8c770cc631ec13790f30499435e38d871f14a21c84527871d14a617742ec838f0716436c304893121ae108c10186210c3e17d44ca8a3f031a0ea451086950cea2d9a86bc71b21ae28fc38d8721149e1c7430f8a52a1af1c6c3908a4f0e3e294486d86091262015441d805710ea43bc87685dd0ba60e441c290f508fe0ea41d590f721ae265403981571139435e38d8721149e1c7c528860912621c741c7838504a2435c0c68694a1ef1c7438d8a530e3e294452186730e42293c1c78385171e188434a8995031a094287ac71b0e42293c263871f14a2152c0bb807121e30394874c7330e4a43963a0812ca1b71c6c38f8a510e42293c38e8a530f9e17742e986210c3e265451f90db21e243a423a847f00d201c40488099107622740bc82970b1a0cb487187310e461d2c0a7815121ca152c43a908121d5436e38d871f14a217641c8838b05fe43bc86d50f38112002a878cb5f0e361c7c5288a430a8e1c7452986730e221b3c3d387270eb21e8c39287330e42293c30f8a3f0c4226542ee85d3071e0e1487690e308fe09441d5818318ee07a434a818d1261438e0388091107605e487150ef85fa0bfc498805710e943b614a82971262015441d50eb8bb20e441c58134a1d31c6c3908a4f0e3a294c1d490e78c3e28fa872c71b0e3e29443908a4f0e3a294c38885dd0bb2174c1c883850a2a0554338889d0d9e05143d186210c3e1c944ca8a3f0e6611fc048883b052e438e26380e4a1c315bc63150df8e7e04aa86ed0d9107600c486dc13510e943662ee8391071e024407c50998ce6151c2c286cf09fa42643d050d78e3a1c6c529871f14a2290c33990cea1ab1cac3a350d387521a2a868cbd70d822f4232ec2cf0561196e32e85e90cb5433e38d83850ba60e440ac889d171e2f540a28c00a19b17641c8838b003a04d2865c5f3205d2b56390871f15aa187c59250c98bf60fb2863c71f0e3617e435a50c588ae10b2861c5dd0bb200540068422a1830e3c1be8029004609fa85fc53307d942f601583eca1770ae40c550b986b205ba85bc2a1214542d6150818d03f10fb61cb83eca15b134485650a18b961c6c85050b386fa172c0b750b189d615da857c299049942b61d4841a88631554287440f872a132c2d78bb9081e17842188555078919be39084d70cdd2df65be8b7f072542ae390866e9773163c2c883c4976f2ee45db8392a15310c425650a78c32195a478c6630c79103e265840f0bc1233e47880ad0156233a478c8f1015227b2852c3950785428e0c68202881f103c25643d7872e0f5c00550a1895a12cc30b8656a13f18742f7509d8e561e5a84dc17d0b3e02640ab50998f5a1e123c9c7290f26170a84bc7ad0ebd302e100802d084130266058c09072542561508335031a2dd65bb8b7507251d861508335031a091a3a6c151057e1d343d28760a12717d423a4c1d983a307c1c950918c32423e2fc85eea11b0e6430d844a87cb0e5c1f2476d8e3219a41b987990f361db2845c067047e026a844c5f30bdd421e390871d0e362c143198afca10b1c744c789f8a107096412e8b9ea10317742e9801d00160044006847ea0ff0e3c1c28017002a094249cc5dd07220e3c04880f492671c8438f893b1266181c49c507d84a6083a83dc257041d41e634e860d079d41560329054a0d31c8438f9068a0ef14cc0158126a0eb073c0ee81d716d2306c839c00f034541c6243842ea0df0fbc1e6506d87de0fd42008c5516d200441e0506b8022002a525c7210e3e182c3068a4aa0d3182c3068b18a0cf0044811506597fa03fc63750638732005423683c4a0c30074005505f84b2082a82ec1d70311416e12e81b2a0b331fc2798c54a0af0fd41e65055802a002a829c10d17a9414622d842ca09f002c10a81a6a09b1424345504b807e03da824c0e70036411e03280caa08b1a7c50e504385d61ae2820c69f0d3a2c0a817c71f0e3a0b24346498f8e421c74817898ea07f30440eb8c64a07b039c210503ba0620ad281cc065004e002a81bc455085940d638f871b0a621ad2819c1cf035d40c616881b2a05f1c8438e86230c4a285a4c7c98f0c3e262a816c0652057008c0055029828a01fa813c00d0bda409603290238036002a810c22f182d407e032800aa03b11541d3501b845e062a80ccbfd18ce15ac63749dd8e3e1c744ee8a010cea280a80bcaf90c662bca80ac53309dd404e3118625164d4046390871b04de195a807c259041d403612c81b2a01731040eb8c06a013310412c8c74a00f121421750058c021ada801c4c3052a182c3345001871e0e2c0da81fa9fff17742ec83d30831) (ReplayFast.packedGroup 6 0xe1423b843900da10d459480f502ae42cc57f88611182242c055813b173144561fa8c550a3a3132804d115222e0fd48048c2ca22f308c61b825918b9445661a8c5104b23082527c06d149d43be30590eea1fb316c632848518e9436e17886b682a30cb40a8489da1b622746248401189d43d6390871b21ea181c87e50f58e421c6c87a8abea1470e3c1c590a2a1bf182486f51138b8603843c887270e6944463d78752a21f01bc005510d8a6613aa521c12f14860542885c1ef21f5441e38f871b220d44262f9868ca20f14ec35a50e38102002a86dc89d0806436a571c7210e3a1c6c57190e31669439e1288ae321cd4416037824ca207004c880c069001543fe46f800aa1fb18344be50fb8be6069287cc5dd0bb2108c38f871d0e36433c30f8b37158a221c829c9830c0e414a87bcc5508aa31aa87ac60912a143be01a8b5ea1db1c7438d871f166e1c8459a85dd0bb2108c562860700662d7a873c71d0e361c8459a838f070a0944871c62313b52b8e390871b15c5436e1fb8c5aa19f1c8438f871b166622144be8abf0c1a414e01b8b5e95c7187c31289d495bf19d482947ad8cea0cac15e86cf0ebe1eb43d04a978052002a4acc06b2045213e39587388e9b0e3c3a6871b0e3a2b943908adf070a094486747df8e9a1c7c38d8ae30e422b7c1c7838521ce094486d89590c121f7c861800d01162a5c5af8035109d1f7e38f871b15c61c8456f90db12b218243a68c1521ce237c3ef800b005230b40ea801d16bd437e0188b5ea1b71d3487388df070a0e3c128871b0fbe43661c5820303f6425e00f8b59801a002a3a6d0cb0e9928ae18a820c8e9b1c6c38e8ae50dd61c7c38d8ae30e422b7c3a68959136b182463b474d83061c6c38f8ae30e3a2b943908adf0e221d3454b85490c0e18844da818d145619d419582f90d9e436c3d048838e3e1c74346474d8e361c74572872115be436438d874d00ae220c02a884f0e3e2b8c38e8ae50cea425a3a6cb5900261c6c38f8ae30e3a2b942e98391070a1d3433a8a2b031a055445a4a3f804603da45ac5dd07220e3c05280a300ca03da3a6cb59002601c40c1871f0e362b8c38e8ae50bba17641c8838f0716437c42780f700ca438c45a80a30b1a0cb40c68a2b05f21d340848a3e8e9b05d43a650e396b21c6c38e8ae50e422b7c04790cea1bf2d6400985d307220e1406990df031a055405250df8e3617641c8838b145628fc84bc71b0ba60e441c290970212055445a50db8e461d7c15d50978e3e1c6c571854b05f21c74572832b02f2060c15f875f0e46437a5acc1830e3e1c6c571871d15ca1c8456f85dd0bb2174c1c8838f07160e145ac86070c122a5c4ac90db109e438c0bc90e7049a0634515832b02b222d484b8421040204d43018883202204243318bd2a12f0be401780571106152c084812f057e425c39f50118c324042605c5dd0bb20e3c1c58043181543a60168200a1cf1c6c3908adf0e3a433c57250e38e361c7c571872115be2d6430489590e3a2b9433a90d9a1b228aa86dc5dd07220e3c02a80f8a1b30634867c62113692d6638d871d15ca432c56cc6eb18ed29ae2a186ce94a3432c1234a4f804a002a521c74b0f5a1cfa51fc135110528f653586dd15b128861c58385059d24c61c78385126206640068250926317741c8838f070a002c46f818d00ba020407a806b0499237e1c7838504a2019c124489d96b62d641fa8b5e90eb1b3c20587a70ef71e6c3bd483b802e0266008820281130e3c1c581fb0402003c81140418e421c7438d8a53149e436c38d8721149e1c7452990e70e361c7c528804110ea0bfc0bb8695147a15243908a4f01120264048883b052e43a4871409981121c6c38f8a510e3a294c04c86751442010443a82ff0e42293c34a8a3d0c0e152426185dd0ba60e3c1c2847f04a20e740c1818d081624c43bf829503d21f3e395875a81331c6c38f8a51008221d417f8721149e1a5451e86070a92130c38e8a530e2217742e986cf0c3e1e9c51f87270ef60224205889d073a11fa044c71b008221d434a8a3d005e00cc86c883a80831c6c3908a4f0e3a294c04c8a430c3e28fc46f80410f9e17642e98515219a41fc0058089219d290e46f809900821a5438d871f14a21c7452987cf0bb2174c1c7838b070a19d45108515059e41fc2fa8995056a0f0404482150499237e38d8721149e1c7486d8a52913b01c438d8721149e1c7c5288695147a181c2a484c30e220bfc36787a30e4a237c0bb8733113a023c41d829701c9237e038871b0e42293c38f8a510d2a28f430385490e3a294c46f861f1076024451f4995a19a002a04cc71b0e42293c38e8a530e3e294434a8a3d0c0e187c51f8621132a19c42a487cf0bb20e441c58a4300e2024404c80891076227446f82ff21d9290e38d8721149e1c7c5288695147a181c5e8871d14a6187c51f8621132a1f3c2ee85d90ba60e441c7838b070a0944126847b02b201bc44e8a4321db21d484081349487060c38d8721149e1c7c5288695147a181c2a4871105fe04243678a210f4e063439389310eb20a5401b81e880831c6c3908a4f0e3e294434a8a3d0c0e1c7452987cf148619cc02090b520fe436e3108994a16b0f0c2f88c7680831c7438d8a530e3e29445218721149e1a5451e86070f9e17742e9838b0c3e28fc23a847f00d2)) (q (ReplayFast.packedGroup 6 0x1d4260814f08ca10942bd878881b317642e990cb0a29035e38e871b0e422cd40ba80dd0e3e2ccc2ee85d907220e3c39f80d714620364442854b05fe04b4095802f021603e45858861006200cc4be8abf01b606344ea8423075218943ef40db871e0e2c10140d98f42037438d871f0e422ccc38885dd07220e3c06d8b1d0a86037c43080f90eee01444be82fd17162f44366814501b1037e38d871f0e422ccc06d8b1d01ae28c406f816105fa045c4be41618e361c8406b8a3101b62c743b481750e3a1c6c3908b35065a1c443d0871f1666150c06f83730f1a17641c8838b070a04d408b8161001e1d9c16786710d9d058686683910716176409a80d30e361c843fb805d00161c6c38f87211666150c38e8b350b1a05d406e87110bba172c0b0890b0b4e0d3c2e18a19098212ec3a68aff222e030c21a841109590586390871b0b960e44088804106820d245438a19017e42e208bc3910716176409a802f0e361c7c3908b330a861e34398871d166a16340ba871100ae2afc26285c301c6169c05390b31215037e06e87210e361fdc2ec839107160a4c148828f12fa275450c8761042604d4025899481b71c6c39087690e3a2cd419681750e3e2ccc38881130232045c485804105ea0d2c1b9871b0e42035c518875502ea037438f8b330bba17641c8838f071604d406d886101ea1ddc0538bd1171605140b040db81ba1c8438d87f705260a44147897d13aa286402587610426002a06bc7690eaa1cfc38e871b0e422cd4196817501ba1c7c59987110bba0e441c782f90e5a221406f85c10a862c740898119121601041a5837302ce029c07a886101b61c8438d836b01ae059c089890a81b71c6c390871f1666037c2a48abf0a862c742e0873f0e5a221417c87690eaa1c7459a832d02ea037438881130232242c020834b06e6059c14980db12fa015c5a140df8e361c8438f8b330e7e1cb444282f90e3a2cd433a82b70f421cc40ba80dd0fee1c442ec839107161b3c203810f026a4334585802f0ece002c39a877710c2220c5c780df01c9220e06e87210e361304262874d157e0ea488b40df805e0374390871b071e0e141be829305220a3c4be89d51432015c1098abf048e131488580df014e09fa3bbc05100a643d239ac3910e361c8438f8b330e7e1cb4442840705f21c7459a86750e221e8436587690eaa0cb40ba80dd0bba0e3c0a280d9163a044c08c890b00820d2c0b08373014e035c39a40d98f1a1d5438e871b0e422cd42c6817501ba1c7c59987110bba0e441c7869d0082044448585a70b86058c05380d90e6b03d443044078e361c7c3908b3305f21c7459a86750e221e8436586cf0e7e1cb444282b70bb20e441c58735026a2f542038767809a012c87a44078e3a1c7c34783910716176409a802f219a1a5c3c687770e361c8459a858d02ea1fdc59987110b96002c3b3839d0be214245e6888307522afc87a805110c213142e184070a360f1c29e8b1c91071c6c39087f70fbe0f0403a805310c11d9e06e8883222e17cc3ef88df15c51cd606e8b6e8e5b0be40ba854b021204aa06ec71b0e420e142e983910ece03743fb87350016055446080690e5a242c038911d05ce0102893cbf70d82300a868d0d117a91d6638f871b0c02436a0f2c1e50e861e6c3ac4a4382ee290a892c71f0e361ada826c71f0e3a41323b5c373025a1dac891c7a50e812b7e2ee8391071e02f407b476780262b7a396cb2901ba1c6c39087f700160054009872d110a1c7459a871f166617642e9838b070a448c3b34adf871e0e2c0068203001a1cb456f5123a1962ca406e872d0e421c6c3fb838f0716002c00690c30406433a872c50d0d1d2ca61c8806521651cd606e87210e361fdc59487350015429e57187de96531cb41c7838b002600340fc8adfa186433a3b3c515059e2c2c56f8a308e6b1c7438d8721166a174c2e5838506fa019c03483230af62a1c36e8b288e4f1c8438d85fb214d1c96253865a89171c8438d838f06fa029c12b827f1431037606e80230bba0e441c7801d01ed037600e80dc836f1c8438d85dd2142196a06ec0dd0e361c8443085dd071e0e2c0158725157e13140118201113a06dc0de90a109151c9660580dc8917037438d872110c21c7c599872d110a152c0bb80710e3a2cd43888aff0e4a286432d80ad051e2ebc5d280e10916121439a8ba70e4e11b43c887df0b12170a392c7210e360e3c1be81b704fe0a1c30c865481bb1c6c3908861000a0004396888502ee01c44be80310526007486790e50e4a1ccc07280dd0976029c57f83d70ecd4396018871b0e3e1c8459982ff0a9605dc872511f82ee04bc07287410f4a1cca3c4c56f16511ca639487888ecf1c6c39085dd071e0e4407b88610bb2172c25d84c509822bfc55f87df095a11b420d472da19a1cb2395c72b0ecd1cb688d80710e421c6c3fb85d30b960e44005806700ca01a488c90b31182242c88e804102322c742d3911f0e59448612d8c2e8e5b1c7438d8721166a0cb42c68175070a0df40a787490e5a1d4c0b2834506462a1a88ec71d0e361c8459a832d0b1a05d42e985cb069644840a787490e5a1d4c0b285a12239448638d87210ba6172c88f47658f5e1d9288fc13b223b15ec594511b8bb20e441c5800d026944662e98391070a055288bc7210e3617742e98391071e) (ReplayFast.packedGroup 6 0xfc38f871d056e1a3201fc71d0e361fec2f885f30e621fdc3c48689146600fc4ed88df0f02230c87f871d0e361c7c59b80d70bba1764866888702122f443038609158a260c02184228f031fdc38e871b0ff6023c3c08864807f1c6c38e87890d1228cc2f985f10722174c1c287a102aa00fa3d0c71d0e361c7c59b85dd0bb20e3c1c582030846260c87a882e807f1cc42f987f7045217c42ee85d3103211d4034809b0e3a1c6c46187890d1228cc38f8b3701ae00fc5628607182a2f440c281091306014444347898be61cc43fb87a10f1100fe2f987310fee1c7438d871f166e035c01f80550f12260c3448609146620be0c28c1490331c7438d80d70eab188c57247318be21cc43aa90a68fef1c7438d871f166e035c1c7838b2186446c0068ac5110e080c82947a180561c7438d85f10bba176420c8ac50f1b007444e47898be61c7438f85f10e362cdc3fd80d70bba176487f800b13b61e2420c8ac50c0e305411a822f1716019c62047898f121c7438d87fb22191e262f8871d0e361c7c59b80d70bba17642e9850d161e1e143038609158a260c20c842300ae0154017888710ca010c14b80d7098e1c7438d871f166e0bfc2a383910ba60e140a88071223e042c0aa88c28f0b2f4462784f518d91e06005802b003a1dde06b871d0e3617742ec838f0716080c2108769930643bc5624767845e30523b0c53302411d7e06b871d0e36188403988c28ebb0e5c008841107811d562ee874f8ba611fa3a6c5f1209913fe278868a880f1e543a74349872e17742ec842307cd05460a883970e3e1c741c2837d09fe0c8c86584070bc61a2c00583490bba174c571874d0e7f0edc23f44078e7e101c853474b8c0617ec61786631859101e2ee85d308f611fc30d84068e7f1cc439ac2170bdd119623288bf1156050c447446588ca23bc09d8a808b4f2ff43318bf689ff169c2e985dd09fe186c23d87df15c613fc38f871d0bca1a341c28151072e0e3c1288199001513fe2d3815109fe0892398c38f070a17cc128472397162fdc0a28bd08b4f169c0a883970e451cb602480f88e470e141c790cb048e174c2e585790016429c2e0c5dd0ba611fc1dc904c8b4f0e1406b871d0e360e3c86582470b4e17045468621134117061c2838f2196091c2e9839102ae035c38e871b0b822cbc31089ce8b831c7438d813f0dba230a2d3c385071e091c38e871b16e62f8c5ed822d13b6273c36e89a088770e5c80a4151871e0e1415d806b14a20aec036815085770e3c1be84ff02a201bc8538439086a10ec15d82850b1b174c1c2839102ae035c38e871b0b1a230c31088968b1b0e4485985dd071e03d406b871d0e3616343108865143e2c1403980ad16d5163606b871b137e264446589cf0c6a04ec5fe41518bba174c0a844ff871e0e148658250898b104402e448b81ae1c7c38d8a8b0c1224fa232c13f0272241a203c5f10bdd0dae33180d686930e3c1c28250857f0c7410642bb8e421c6c148c5fb0ca9045e38e871b143e284c36e89ea81bf06ac61640dd81ba206403c882e81bb01d403b889681af1c8438d85d307220e1406e80d702b2230206dcbef08b62dca06cc38506fa186c19140d7822e036406b872301ba1c8438d87f70bba174c1c7838b070a0df4128847f08f627541488b75045e2dec037908101b6037c58583a9157d0a4638d872101ba0e141c780d904a227542e985dd022e11ec3fb839100e608c411a8861180e03e40379080822f036406e838f070a439c3ef40d9822e036400780d70e461e1438e871b0e422cd42c680dd0fee1c7c59985dd0ba60e3c1c2829108fe11ec1ce83a90bea2c2c339854709fe042c4428057210244140d142918e421c6c38e8b350dd6036408b87df001e1c6c39080dd0fee17741c8838f070a2b8c126829100ea218407a803f052701ac005429181ba432c5c742378bea0f0a0b0c24d02a311ec85341178306035c391875f0e3a1c6c3908b35065a1c7c599811702c20544518867505f20aea0b0c0dd0e421c6c38f8b3321ea2e2c0a28bf682a30364007818301ae1c8c3ae871b0e4203743fb818d03de27540b0801b15c61d340a8800a82c31c7438d8721166a0cb406e85dd07220e3c07a886100e60a445bc823716d60814245415181ba17742e9806d08f5045e06c85dd071e0e4406e871b0e421c7459a858d02ea035c391874b02a21c7c599832d0ebe060c0b08a31022e218407a801b0fee24c438d872101b2006c00780dd0fee17742e98ae30e9a11ec0b3c06d0015045e390871b01a601cc08b89d482c319d417c82be822f003c0c6805d219a018a06cc7210e36035c39180db16161d2c08b80d90e361c841c8838b0bb204d44428109146217741c780dd01f2218455f90cf01be063403989d4822f1c6c39085dd071e0e4406e80f910c21c7459a858d02ea174c0a880750e9a11fc1d48abf0e361c842ee838f0722037407c88610bb20e2c09a8b490066221206dc71b0e4217741c7839101ba03e443087850e961c7459a858d02ea1c7c59985d30ce6151c06d815109fe01d41ce847f0e99036e390871b0bb20e441c5810b01b5037e38d87210bba0e3c1c880dd01f221842ec838b168600cc06dc1351109036638d87210bba0e3c1c880dd01f2218406b87230f021d2c38e8b35065a16340ba85d30b9603641ce83a90fbe))) (q (q (ReplayFast.packedGroup 6 0x176409a8887030600fc06b85d3070a056404a88c3021604245878a330a2a04b4039807513b62b940c683a90ed104b61ce871d0e361c7c59b80d707160df45a1809300622b144c183a9212a429a042c5dd0bb204b421080850e361c742ee838f072204b407b88650e3e2cdc06b8ac50c0e2eb45af80d5171502565b78b4901aa2e52043c46d00d20272042c71d0e36021446180710bba0e3c1c8812d01ee219438f8b3701ae17641c58135110e021c1ce809308422b12049c54b098e0a5c0bc86070066039420587390ee61dfa043c71b0e3a0e441c585d9026a221c01f85dd0ba6106c28a8ac5161e00cc0858b48810b1cdc38e871b0ff602140058095012620644ed40858e361c7406b8085010e1d544ed412d8e3a1c6c38f8b3701ae00bc09686070c122b144c184c300ae0154443886502ee0bfc2a584c703d243c23a3c03f0e3a1c6c1c583851186042c0848b0f14660ea4167818d014907a638d871d01ae1c7c59b812d0c0e2b14304898300aa219402b88870bba176420c83910ba60e1403881e90e8e056446180730212276c0c68a328e8f01c438e871b0e3e2cdc01f874511861d7c03a89db15ca06341d48a33161e19dc5ea47458722174c1c2815683d301c406b871b0e3a1c7c59b812d0c0e2b14304898300ae221c1c7838b03f607a425fc03f0e3a1c6c38f8b370eb243420f4c03f0e3a1c6c1c885d307160e140ac82cf11860424519415f85fa079a096c15f0986035c38e871b0e220e442ee85d90b960e3c5d6841918b61d140968669098e12e425f8865160a2b9407a846d095904b60af803f18ee130c017871d0e361c7c59b838b070a1e643cf879b0ee61d6c096888700ae260c17e81e903061d0e5e882cf057228ca096c743167e1c7438d871f166e0bfc2a5812c8987035c38e871b052a0a5c4c1805510c9057e017803f0e3a1c6c38f8b3701ae1c4456284c30a92057c4438c77175a316c5e886cf08161df43ca879d0e8a19a480182971306014443247458e3a1c6c2ee85cb0c5e12342598b048d9f00fc38e871b0bb2174c1ce84fb0ee913e601f871d0e361c7c59b85d90ba60e2c1c282cf0a2a28cc33b8b0e82bf1c7438d871f166e1c4417f8ac50a9200bc0bb812d01ae130c3a387730f2e0e442e5837d09f2170c0af816f121d057e5d6815f17ed13e606b871d0e362b14261802f0e3e2cdc2a4817705fe04b43a387730efe102c1ce87110e8a1e543d486cf007e17642e984f90ee91cde00e87368eeb145458747378056035c38e871b0e3e2cdc39b8ac50c0e17742e58bad18b61dd463284ad090e2c123bac71b0e3a17741c7839101ee219406b871f166e1cdc562860700021fec5d68b5f0eee227406a85f5078211b45c5475396b603545c147378bba176400e802b08411cc63ce87950e6d1b261c885dd071e412a070c297098e0382363c17702590dc638d871d110e1fec1c885d90ba60e140aa88c302162c3c286853300162ca409042f58106002a01fc3910ba60e140aa803e8087430c005403f8e3a1c6c38f8b3701ae0e442ee838f00864334443837105ea00fc56280f91816219428dd0df13050dc600e8042807f1c6c38e8043219a221c0008005072217742ec838f02220bd45628421007e009c07b809c85eb1c6c38e90cd110e04441ce871f166e0bfc33880d70e220e442ee838f0e6200cc51f886482231c7438d83910bba17641c7842321da2b14432889d004e03da021c71b0e3a010c519871f166e1fec06b83910bba17641c7838b02220bd409a8423110e2b148768607113a21945af815101ee00dc03289830406064c00542f582221c6c38e88c302ea1c7c59b80d70bba176401782f505fe152c1b886070c122b144c1841900aa05444328071052e131c87843718e3a1c6c38f8b3705ea152c17f802f0f12230a17ac02f02221c7438d88c302ea19c438f8b3701ae1c442ee85d9110e0dc420c805300ae0544432898300e20a5c263860905fa039417a87370a661e5459187a914d50dc638d871d0e3e2cdc06b8ac50c0e2f4407d8bf685eb1c7438d85d90ba614343c28b0e82231c6c38e88c302ea19c438f8b3701ae1c441ce874d0d922b1426186070a922f446368781005e1cc4205836906e20bd417e82ff0eea1df43bc8a531306221c3d787950f4a01443a987a90e66219408c81110d8e0394591890f028a146c0b2478181ae1c7438d871f166e181c3fd83910bba17641c7838b026a2d7c443803310ca435c07c46c98e361c740218a3311861c7c59b87fb01ae0e442ee85d907161b2409a8421110e054400a803f116a428c4c190df21c6219201fc03f0e3e1c7486946c98e3a1c6c38f8b370d920bf417f898300ae221a364c411005e1d34338871d0e361c7c59b80d70e221b24443854b0f4218244c1805510ca0a5c26387a30d961fdc57283a9161e042c5e68781178d1fde0ba807521e11e8e06b84c7052e1c7438d871f166e152c0ba87a30f521e943ca87330e8a0394097807502162b941d48b0e8f431c7438d871f166e1b24443854b005e1e260ba86710e221b3c3d487950e8a04b2364c411005e1d340ba803f0ce21c7438d871f166e035c388805300ae21944c18297098e18246368c5b0f021b243d1868b0f4a0ea43998ae500ea03923c0c71d0e3617642e586970a3a14f459147318986181c2a488748087) (ReplayFast.packedGroup 6 0x1d16390871d0e362bcc57b8af90c661b6c4fe821914d90aee3a68c3f01fa2f02040c08116f61c8438e85dd0ba6172c1c78385049a0aec61c847b08b62f8c2bd856f0b1b2b5c569862113590aee2c685fb186e0aec00185eb0bd2178c0368739090210d483783c08b1b0e3c0408385049a0aec00183910ba60e2c1be8c430e8e01b45cf828517c6055c3bb875b0872163437d8c470c0217fc60e8c37091a1d123adcb9f071e0e141268721214e1de461b848d0eea263c319875b210d1de62f18721071e0e2c1c2837d0c061d746208c1d16ae0804331908303ba24823bbc06d000617ac2f185dd0b9610d425983d507811d1e621838f070a09345bd85eb0bc617742e985cb187211ec22d83c10e8e1dd41ea84aa8eeb1f7c390871d0ed22b223a3c74718811da631889a90c422b2a040c5dd0b960e3c1be806900ca30e45cf8743188612c4142848901021d7e3318c4081032ca4390871d13fe23ec57e80a910a6020c0408ac90eb718944dd47438bd217742e5875a857717a42ee85cb057601a403287430eb71ce42fd84ac8e870aec0328b9f00d230e46208c350e421c6c2ee85d90b960e3c1be8c4309620a142448743186e10641fa874f93da2a843198a9a8e870e3c032837d050a0e2c1c286030bfe30743a18c46857730d42ee85d3071e0e145bd82bb187211dc22b87df049a1d3c2fd85ff0eab310c37d8c468e9f310461a87210e3a17742ec8c3708320fd454a89a30c422a423a3c7210fbe0e3c1be8c430cc6121431b8c3713ee180c14042bb988217a438f871b072217742e9838f07160e141be806d01ea2e7c0ab874f0e721d1c6218285091a30dc30185ff183a311c84186fb143a0aec3608c448e9f0e141c785dd00da2dec6208c350e3a17641be8435087e09341918463214e1d3c24d8c3708320fd45478a950dba29523a7c5dd0b96310c25986fb0bfe311a3a3cbe3173e0e448598c41186a17a42ee85d9071e0df439c8c43050a1d1460f8603186e10641fa88cf10891d161c890b3070a0df484188d111360c8c09c89e28e87310c38d85dd0b9601a40328c3909622e7c84184890e831bec50247398e421c6c1c7837d0cb619542fe827e8e6f1c8450a871d14360e3c1c2862104a22632031c06300020182399c2a301e91c8e2db853c8d9f27848228a0a883f0b8c15a8359023d107620e85d7083d19a626490a889f313442c885e089871c6433444bf89b203d20f4c211215d0566151824c8223049c091801d061604d2087c5c50b9211ea04ac54f0b6a132c2f040938046031a042c069088900fe1c2838b0ba617641c8871b0e3a1fec01f8085097e024c035809503d2221c28a811109862c3c0ac88c3021e28cc167800f132907a60f484c3810a025400d809300d612fc01f871d0e361fec5ea800b001e13e20f4c4bf007e1c7438d83910bb2174c1c28515022207a204ac4bf007e1c7438d871f166e0e442ee85d90ba60e3c1c2811101f221940bc90eb110e0bfc2a580950f4a1d04095851503d305640f440958e361c742ee838f0722044407c8865097e035c0bc8085014e1ccc04a80e08127021401184c30126021403286ce8223024c04280650e3a1c6c3fd902307161c6c38e85d9097e0e4409a88870126021403287fb0222002a049c4bf001a004c04946cf8e3a1c6c3fd800a8a3731d412c8c2c89870e3c1c284c3049a429a261c5dd0e9e12fe04284c3097e0194035806d02c317742e9838f070a0582261c03f0e3a1c6c38f8b37072217742ec85d3071e0e2c1c28011002a005c0ac80f9059e04d446188651466221c0848bd5169219dc0198b0f07622b1225fc0850e3a1c6c3fd902a8817002c00d842086e311ec1df42f584da089a0f4cb0f0216230a072c0670015024e01f871d0e360e442ec85d307160e14167813509f21454519888705ea2f52042c1e90126021401f871d0e361c7c59b80d70bb2174c1c7838b070a0b3c0728a330c12260c10181fb0822015c25f8515110e0bd60868b0e83d3024c38e871b0e3e2cdc06b8ac50c0e039601f8c77182a1c7438d838b070a1d0a04ac0710e3a1c6c2ee85d30e8a11fc461807515c9024e0428737007e1c7438d871f166e1fec06b83910bba0e3c049886501ee03d40078095158a181c63b81e90bea0bd41e04095807e1c7438d871f166e035c208805503d226d44c14093810a00fc38e871b0e3e2cdc06b83910bb2174c1c28093001e02540ac88c301ca104428a81e9161e31dc5ea8b8f021e18240398a33130606344ed40e58e3a1c6c1c285d30722024c007809502b2230c06b871f166e2b143038722812b00bc06b84c7052e05e404283c70e3a1c6c38f8b3700e2039439c87730efe025456286070a92102204ac0850e6e00fc38e871b0e3e2cdc06b85d90ba6104428a8b0f012a07a463b86091306015c1b841e98e3a1c6c38f8b37007e17642e98515161e025427b86cf189a313c3608c55025b17fc81a409597aa2f0c86884f30bfe40d45e640938e3a1c6c1c885d9071604d444380950026024c5a48031130600fc38e871b0e3e2cdc1c7838b21a21d6410040938e3a1c6c0388093158a0e441c585d9026a221c069803f0e3e2cdc06b85d32232230c0858b0f0a2a1d1c28d40938e361c741c8838b0bb204d4443803f0e3e2cdc06b803301262d9c3678b48812b1c6c38e83910716)) (q (ReplayFast.packedGroup 6 0x1dfc12d8831106a27fc3108a02906b18c441a80ab11a920c64c5863113111dfe2e983850722055c3ad8b8d103226644488075105102fe1c2821306fa0c8c1c78079014e220c142877f010202fc418488780f2029c109838f070a226c44380be9137226c1c2821306fa0c8c03c80a7071e220c14280810e3a22ac08b88b70f12280c36d89e2916f1c743ad88328f13045c39087890c62283a455c2290426220c03c808104b61d6c10648319062319a44dc2130ba6172c1c783850af6221e034824c910701e40538213010217a4390871d071e0e141be85fd0e861ce43288069086a10fc1268323214e21144418257110e223e4f3862113d1221e03c8213010217f4053874300d217a439c84350ca210fc1c78385049a0df419190a7108a220c12b88858dbe1c8438e8a0f0c422842441c23116f121164228257131e261a422c71d108a2f7a430ca0514061b644fe479b840e1e6a3bfc079014e084c21287430efe0204429c38f014e0df414284250ba6172c1c283230af6214c43089e314da096c3c24861884a174c2e5857b0722029c85984890f0a239c05789e490a71c7438d875b04b61224502879b8db6280a03cc21301021c7438d83910ba6172c1c2837d00f21dfc430806500da03040ab8b8517de0c8c2bd879b10a6119243ac5dd0b9617f430184aa8f372184032879a90c301e43bf821301021c741c7838506fa2e9c0348435087e2dac5cc824d0646429c429c231108b0c74417c7a10db2267a3bfc2130102109405f806501861e6c06dc4250ba60e140b085dd08f61c8438e85cb06fa0c8c2bd882f0efe211406d8a6710a3188453440db884a15bc06d48458e421c743d1477f905e177421285d308f61c74103877f0db627e2417c4250ba6172c2bd871d105e036c2b787a0905f10942e985cb0af6177423d87f68eff109431bc31d01b502fe2ee85cb0e8612c203cc0790c6e01b4417806d18ce2fbc2e98385072201940ab821301021c6c2e5838f06fa0c8c2bd8831050202fc3bf483197de0c742e985cb0af61c7441886fb18d6180461282591067279436c89e890631c6c06b81170c6a29ca417cbef04260204390871b0cb6094c3cec31d041d18de03c8213010217a41c7837d0e720a145d78ba700d22dac3ce823117321c6c1c2837d06460c744c289a10c6e266a3cec38500d2084c1c7824c8e8b0fd41d140798e8a01e43ce481984622e323fdc45b17051ebe0f781a28e8f116c5c640798ff6174c1c280650bba109423d82130102172c1be83230af601e43ef88190f0a1d1c31b87ae8e8f1c742ee84250ba611ec3a348198fbe1c845698a65158e18c43ad4079884a174c2e5857b070a0e440ab87210e36036c18e856f14da29ec4518a81133a18c403c8b8c8ff70194390821301021c6c32d82530f5f10942e9838502c2177423d871d0b960df4191857b0f5e1fdc3fd86d90dbe29a23fdc7210e3a2b4c3108ad68fef266436f89ac8f5f10942e985cb0af61c8438e820b01b60c742b787a394f6188453f47a1933a1b6c4e6479d84260204212874306fa2e642e985cb070a1e723a2c79b00ca2e643a28425042602042e985cb070a0df43cec3230af61ddc18e856f14d91e6e109838f070a09323c4c7890f2b18dc31a80d68f131c8408b86310dbe279a3c2c56f17f91d6e18e8bfc8e8b084c212838f070a1d0c032824c84270e440358067071e177407a806f0006178c390871b0ba6172c2bd87450bfa17ec256865b04a6084c10c847b0eb61e143c48c25035e073c0d1903e8f13174c1c2839102ae1e6c3c4856f1056212c03c88148f0b01ac03780670e8a1c8438d85dd0b9617ec256865b04261d6c2e9847b0432094c2fe857b072242cc3c281cf0f2a06bc61247958ba60e141c881570f2a1e6e5b9878117051e563c4856f0f2a26e445b8079158d1e265f5848708b61f7c56386df14c51e16035806f00ce1d14390871b0bba172c2fd84ad0cb6084c2f1871d0eb6174c23d82190bfa15ec1c890b3070a055c00181a30f0a1e245f78c251822119481f8235122e1b6c48947898f361e223c2c78517051e6e390871d0ade1e543cccaf315ee18844dc47958156116c47a478996e62fac5ed848708b608d44d4478596e62e143c0c56f20e11d6e2ee85d308f6172c2bd87210e3a2dac5d38b990ade116c2c6474580de174c2e5857b072201ac859838500ce055c1c785dd01ea1c6c1be84b10e8a2fbc5d38c670eb60864143877f88ca18043bec6fb18d51d6e390871b0eb61df4612825d106a20c431888368efb1c6c301860118ae31ac24686fb10ad1d6e390871b0eb602ac05688d50c6223623a2c06f0ba6172c2bd839100d642cc033838f0bba03d41be87450eee12242438bfd18ba15bc30182870efa208405788328efb02ac05688d28eef1c6c1c7837d175e2e64242856f174a180c2ff828717661bec06b863514251d1603785cb00d6177425885d30af60e44859838500ce055c1c780f50e3a1c6c3a28bfd171a2ebc2b78af7116e2be442888f90db601cc0548a6d137208444fe474580de174c2e5857b0e891d6e3ad80a9113604ec4fe475b8e421c6c47e88fb0c6623423a2c06700de1d142b7856917e61d6c3a68c010eee1de6375803e8eef1c7436f86d9210e29c410c8a028eb715bc5b9871d0bba174c23b8be708ae1d1e3ef86d91595) (q (ReplayFast.packedGroup 6 0x2486390871f124126d63048a5c935330ac5ef86fb0a3a15b458b49a1809604d2367c7210e361b3c4fd499d8a6a1ae24cdc7210e3e2c6434d8a4492db41a44b6496b8e4225aa4c2c5eb00f2002c2f1871f0e3a17642e9838f07160e1415881c5032626124cbcc6d131f03fc5fb498d81fe31ca4c3c2e7024d1dfe24082530cb502063bf80810e3e1c6c3af89872085262e44d87210e3e18dc36d89331506183452d46378e421c7c38e8636930f0e141be86b3130d2626390871d035618cc4bd86d912e11d7e6218c470df61d7c06b498786460ad24b5c96b20d22ab244dc71f0e36035c87a889b0c162b0a4c2c2030022143434582ce9307317c8658c0e923b1c8438f891c9303182430589f0924b0f4462d491f8e3a1c6c49389250db2247a490ca15124218344f7496f8e3e1c6c06b8b210c1225ba040c38506fa0c8c49f808092871c8438f8a830d360b9c51a491d941624743048a08810302041c2837d064624a617582b48e5b1e54390871b14de18cc5394081871e0df43bf8281070a0c8c040871b0c0a1cb45d7892917311cb603c85eb0bd20e442ee85d30b960e3c24e80270896111c06585790a66002c1f3808d0e5924fe17382b4925f035c01f892d8c3e1f7a494c31d173a2ecc84186fb13d51dfe040877f173e1c8438d84a30cb6094c1c7837d071617f41c28c1d064640ea3bfc08112521dfa485c7210e3e242c5258a370c1228e2494c4a30bfa1c8438d865b04a60e141be8323056a0b440d9879d17bd245e3ce8bf69227306c0078b688eff17f42f48bad173a1ce4240877f05a2232c0d8477f8bf62e942fc8bb30bfa2e745d6871f0e3a0ac415a83151196233c47d889b12161a6c4bf86d90efd242e390871f125a24bc303892891f717ec46ac0790bd617742ec8419084223460089060919f17f403c85eb071e0e2c0fd820103264182465c0790bd6075c0ee8b9b168a230e0079060808b17ac03c800b072217641c5811f008a04d2460c315056922fe38e871b140a280c45bc6d9085d22ae4af89610c0e250a44dc71f0e3643d44c048918cc627fa447c8750569221e63a90fd110b1bec31f40418e3e1c6c02048838e421c7c50089ff0c0e27b2367caf10c662baa020c6cf00821a6c34c89de80831c6c38f86cf00821a745064875862a083a422c6fb06d520ce3318bac905f181c4b647a398fe31cc3a68c548f372c5436d8b168f1317ac28b851d09de318a3bfc3d103621a7c373477d8a2e0f423a1c7210e3e1c7431286230c6f2cc44bd860d1579169e03c85eb0bba176420c90670841102e36f86dd007d081e00981a28373102c1e040818ba6172c1c7838506fa0c8c2bd8081037230e45f1856f0b4e310c10386030bfe0a043bf8c46840f310c61c871d0e3617742e58c37095612141038af90db62bda2d3c38f07160e141be85fd0bf217ec6208c1d188e30dc38f871d036606bc2169079089a2b5459541b98ba6172c2bd838506fa0c8c38e87430b4e2fbc18e8c65037220cc08b41b998ce0e3c1be8281037218043be848a8b4f1d0c2e985cb0af60e141be83230e420e3c2d386030bfe0a0408b88b70df631e46018663063a18da2d3c743041e1d6c18e8beb090a169c31e477f8df6045a3a5d03f205e31a23a1c5fd041e01e42f5831d17ee2f7c0d7820b03ba08c45a68b7302c30034830408184a6020461c8be30ade05846218795085d10e63ca871b210e1b6c57c41618e421c6c32d80bf890210ba040c38506fa0c8c04080bf0ba6172c2bd8bef18ce0c7412c8795184a21d410340bf8102174c2e5857b070a0df419187210bba02fc0b0843904b21e5410384ab10ea1d2c5ef86378ade29ea21cc7210e3a1e143d1899c886b17ac2f180150781081e38e871b14da29cc36c8a7082c31c843ad8207063a09645ef860310ea169c5f58485137502fe0408385071e08a4124820d0e421c7c38e875b063a09648658bdf1802180437591270b4e2cc2040c0810e8617ec2fc838506fa0c8c38f871d0bba174c05f816108ea10d45f78c6518d60c7407f8c630e9a31a437586c1151110d61c2837d064617ec3a182530e421c6c32d8481010202fc0b08213889a10aa0b0c5d30b9615ec38e85dd0bb2058420c8213087210d46328c5718960fd44cb862514bd10d621a820c88731c743ef8a690db2299221ac72102ae15bc3118a7a8427174c2e5857b040e0c745f78be708aa1fdc3ef416180f217ac2f185dd0bb200541e0903d013d02fe11480bf0419055e22a8be6817f0e141c7824904a61c8438d865b0902178c817831d17de300421786eb0dbe00fa040c5d3070a172c2bd837d06461c8438e85dd071e093423d81610102081c05f86d9150a188c53440bf8e4229ec3118a648103174c2e5857b0e3a20bc2ee85d308f6172c2bd86370fed01e61c78079014e0df41098883050a0204390871d072217742e583850646221c05f806901ea055c2598435087e180c853877f108a096c44780790426020444185cb0bba029c44380bf02ae12cc3018069071e0df41428435087e0e14191839101ea429c422877f04b622120abc385072201a4053838f06fa0c8c85982850e421c7444d843902ae096c3c4811710621e6c4f141578ba60e141c8815717fa1d6c40c8891118e04ec4ce489b870a0e44053838f0bba03d41be832321660a14390871d214e) (ReplayFast.packedGroup 6 0x20405380790bd2178c38f871d0ba60e3c1c5837d0212094c143865103f60ca41128579211a12e416882ad11f61a341a387891846316c6078c5f14c6075c3608972868f0d1c39fc5cb0ba615e451f44b98722020405390b30b96176429e89e686530e3c1c58081014e0df4084828703f6194431782530bb2172c29e80790bd617a438f871d0ba6084415a82d111f61cfc2ba844712720ca425c88471846316c607889b03ae1a6449989478db625fa423c38f071607ec38f83c90a3a31b46158c131316075c303896089730e3c1c581fb068f04540d98c2c86530e3c1c581fb0e3e0ca425c851d1846316c1a38c0e89730e3c1c581fb0e3e31b46158c13068f226c0eb89e486531c8438f871d0e362a645598aad15622abc4a38a57108e12e430482fd052a0d1c19481790ed91cfe03c908d071e0e2c0fd871f0f361e246118c5b181e226c53181d70d3225ca084c0790bd2088c113873f055a0422457c5cb0bba029c2598c5d18ce20bc2438a4490fb172c2e9857900f2177404080a70966423438e85e30e3e1a3443e8c2318ae317c12e848913b921f62e585d30af2176429e808120b626a2417cc5d0a3a31ba084c3910102029c85985cb0ba615e403c85eb0bd21c8438d85dd071e0e14302865b11f612b4224909b0212025c12841158e3e25ac834882e8213020405380790bd617a422489390e3a178c38f868d0bb2172c29e871b0016299c8308115113a28fc4f8869921a222bc43e8109144927c647989f10152212239fc0790bd21cfc1114a49890e319a39fc5d90b9614f402083910102029c85987210e361774302865b095a1cfc00081268e7f01e42f585e90b96174c2bc84490e7e0e1484d8081014e24e41c7838b03f6002c533878d1216265a3c6c78d01bd25b638f889b0d361a7c4b640df8e3e1c6c524889b01be2542533c38f070a021c128473f8bba176420c83a90e7d292634d869f155d20ce02581248e7f178c1c7838520c60942040c73f0c0217f40408baf0b4f2eb44228bb281031cfc301808100f217a413680250b4e088c1738832931f022c12848cb92d62abc3048946906717ac1c582b1038a24c485b4777844e070415a473f90661ddc2e985cb119615ec4c685ff00f217ac2f48bb3004e127400584470a6613ac1f390c30e7d20ce4c787770ba6172c465857b131a1bec06b883300f217ac2f485d90ba6009c24e800b088e14cc27583e7076e430c0a88514931f232c3bb898d0bf601e42f585e90ba6172c5d78027001615ec24e8447089a14cc27583e7076e0fbc1d18c50931b174c2e585788eef232c2f590150102232c2fd85ff00f21c7c38d8777211a0f5424e8baf175a2ecc5d58b990df615b406b8b2d0c0e2aea3bbc8cb0bfe263452486fb119617ec03c85eb14c61ddc044898f12ee31b23bbc71b0bba172c2588ba70eee2be24c7c6fb00f217ac0448977131d298e52e90e117e529762b6856917dd29264658a478bf64192495c7210e3e29245238609125525de38f871b01ae2cb4304897694b7182c55b4a158e421c7406b8b270db629ea4b2c5d90ba6143c38f8c7d203231d45e98c6f18f613dc3608b06923f19cc4b248cb8102232c48f8a150a6a292a52ac6eb0dc9294e2f585e320fe0f0248fca150bf201e42f585d30b9615e448f8c5d18b631645f5856d0112169c33189b8923f172c2e98579142a169c2f58079011217e452585170d66247c52983d121fa226c83284850c62318c5f7856d1371294e2f58079004617a41c885d90716423422480c514a3420409a811e9313198c57947998e421c7480c8798923f1c7c83289971312247c4c089209313226c4858633131226e4615856d17bd292e38f871b20851d3e390871b0e9d291638e871b15de2bc436c8ae8947f1c7438d8ab315561b64558479b8e3a1c6c3cd840b14f21b6453b4a15942a09d43024a318bba174c23d8a31143d285650a8a3f0c0926a638d89a9185d27b6390871b18fa31ac63984850ad227b251fc7210e36196c2d38481094628fc62c8beb18ae15b42174a3f8bd601e404485cb0ba615e41e8898d0f131c7c3c4851d18da2fcc44d856f0d3228de4dc8ab70c1625ca4c6c98d18051cfe2ee85d30e7d28562f58a1509de28dc3024a398df61b9a51bc7210e36174c2e582750cb6128c2bd4a15942a181251ac48507a128ce6358a318df6429a50fc5d30b9615ec390871d18ce1e143a3858c943312041e84a158a2e1c8438d82750cb6120425183d118ae27ac5f54a0b97ee31944f5c56f085d232e04080790bd217742e5838f06fa2e745d288cb0bf20a1c5d784b3175a089c5cc8a0b0ac227ac18a85f9175e2eb4390871f0e361ae416881b303621b9c3ca8633079a284e3068afa941701e42f585e90e421c6c2258ba7090a15bc4f6d01713f927ae28b80790bd2020411383150e421c7c2b083d1079e1b9c3ca8631142a18340d7479b8e3a1c6c3cd8a7493d31bec18a86e693cf0e442ec81110561279634c894c91972ecc5d28b9d010201e42f585e90e3617742e5838f06fa232c1438baf0966089c37d831513ca112c5d3848515f215bc5cc49e58ac21b9a465c71f11f62eb446589e503620b4415888cf11361a6c4a649e580f217ac1fa8401174623445a249e3844e278615a89df84a640c24edcc2b01fe2f7a4dcc7210e3e2ad4592860d12e1))))) (q (q (q (ReplayFast.packedGroup 6 0x20406f86030bf6233c25c80a706fa0e3c14385ff09020f54457888518f1258e07e8bd2919f020405380df0c060df41c785fb050e01e42f585e90716088c46781fb0402063c448492b8e3e1c6c3ca825d185a30cc37d80d7160618244b148cf925625b403c8081014e037c301837d071e17ec14385ff0ba6172c2bc908d12ca0974467848918ca31ac37d8a6312ed25966168c33185630942b486fb12ed24ae06f892b07ba037c2fd86cf0bfe25b403c85e90102029c301837d071e0a1c11385170bc61c7c38e8391131a42cc846812712ca0ab4346496d80f217a404080a701be180c1be838f0bf60a1c11382230bd6178c1c583d507c624ac0fd818d031e413a495c081014e037c301837d071e17ec14386cf0a2e17fc495896d04ba22bc63c9031008125b66168c330df6226a495c0df0bf61b3c2ff871f18fa31bc63a889b0d3226345fe856d146d1b3e06f8603071e01e42f5838b12561b3a4b5c31520f5247604080a70c060df41c785fb050e17fc38d8a0d123a31d447fc6fb18f11b3e367848100f217a404080a701be180c1be838f0bf60a1c2f588ff07b2256c3ca8489115e31944c6844a92b7291c06f48ff8d9e020405380df0c060df41c785fb050e1c8438d88ff0f2a28243188a0c91ff1b3c04080a701be180c1be838f0bf60a1c63a891d015e037c2fd8c6f0102029c1c885d30b9615e48598bfd0ada23fa367c07901be180c1c785eb07161b3c495c1fb0402003c448c0210015220e38f871d18fa31d463d86c10dd62c7a367c081014e037c301837d071e17ec14385ff0e361ddc36783d91122220c6168c7904ba1d02441c74f0e421c7c441889a9123180c2fd80790bd630bc63a892511551b3e390871f12b62bac57686cf0c1231d23bbc081014e180c1be838f0bf60a1c2ff871b07aa0f7c08a8c2d18ea31e412e86fb1419037e04080a70bb2172c1c7837d01be17f4300853d0eee0a1449588cb0ea6248412d8891091a318402081bb11aa22ba448c08101be17f4300892b12421ddc3a9825b11960e3c1be80a7050a172c2ee84b30e422242495c08101be17f42e580a70bb2180429e838f06fa1ddc142892b037a06ec4c2492b80f217a42f585cb0bba020405385fd096624ac0cc844712ba176408a84210f32258600f800a925718042fe87210e3e1c6c5758af115da1b3c63e8c750d36182452081bb12b5220e455892b1105257662d848d18e924864178c7c90c3012c10147998bba17641d684188eef037c03c85e90eee17642e580df0c0214f42ee8081014e17f425980790e42174c2bc908d0332252443082110f3224844658a631311218638e871b10c125262e585d30af2176429e87210e3e1c6c0848a6315ea2bcc57c86990c6631f2457c71f115d24ae3198a1291571c8438f88aa8ea71d4c62349238e3e26d449947898f1230ca490c7210e3a2bac5778621136d232e62d8c790a3a31b21a3c71f1195037e04080df0bf20d1c25c89210a2e1cfc491892b18461234617492b8bd601e44958c5b035e07740eb8b5b1186303a495c08100f217ac2468c75035e24960ee81d716c2230c60b4923810212e4053837d071e0a1c2e585dd09661c8438f89ff1402246c30489248d670e141be8322868f0204053837d071e037c2fc82870b96177425980790ba615e4846819912421acc39f8347119d248652580de833306645248c5c919f172c2e9857914c627f21a3c5cb0ba615e42ee80a709661c8438d8347184630bc615848d14ba405a1a3c5cb0bba029c259825d18ba31d480c8c671256121c0d5895c81bf020405385dd0b960e3c1be80df18c230cc1a3827f119e12cc63e848d0e3a0204623825714061c6c50286db20f5233e0408c33188e095c1c7837d014e09fc38f8c7911f61cfc457c9211302248c3038918868f037c6308081014e01e42ee85d30b960e3c1be834709660a1c2bc908d13d90d1e06f8c330bb2172c29e88fb0e7e22bc1299031068d232e43e89b8915f31e46398081014e01e42f585e90e421c7c38d83910bba174c2e582230cb612b42bc90b3180611242b68939137221f4304860b13e121f64b98607129104262e985cb0af2291206fc5d90b9614f404080a7071e0df4084827f01be12e402082d110fa20bc82d878890fb010416885cb0bba020405384b30e421c6c4fd8a09141a18c40d98c2e897312e412b825d188512e68908c1e81bf042404085d90b9614f447d80df05a21cfc25c87530f12211e12b81b28f13308c28e8c2a8ea730fc28e8c368973045425c473f80f217ac1c7838b03f6230c10044b9810230b419481b2822b1c7c08a88ca81bf23ec1c7837d0102029c13f80410562233c194890b12da037a194cc4104ae30b2084c5d90b9614f404080a700f217a42ee85d3071e0df408484b3050e089c2bc908d115e0d1c16882ad10f90666244848d18ad04262f18109205e17a42ec85cb0a7a020405380790bd61c741c885dd0ba60e3c194865111f60d1c25c8225056608fc0cc818d01ea418428782370af22274846873f0f12317c3a98a630dd6216a25cc5e3071e0e2c10882ad034e06840078200868f020405383910bb20ac48598110865317a40848081014e01e42f585e30e421c6c2ee85d30b960e3c1c58223044e196c11f84ad0af2112423f801709720ab48308201034904262ec85cb0a7a) (ReplayFast.packedGroup 6 0x20419481c287630b4446041c3922e310206fc6cf071e0df40228081014e09fc06f80790bd617a42ec85d3038617ec2ff84b918fa22bc1ee83d507b2002c48d84eb21860ec42448c6b088e170428a46cf8d2e0e3c1be80450102029c13f80df00f217ac2f4871f0bba17642e986cf0e7212e430288af07ba0f64005891d09d6430c1d88423001e14540a886990e6d1b3e1c7837d008a0204053827f038617ec1ea84b9115d070e1c7837d008a0204053827f00f217ac1c885dd070a42cc19188d5038603dc0e09060838722bc38f898b0386181c30586ce8387262c44d871f0e3a20e44f841c1872217741c780f7001a03d2030c66318b9011603086030b96177404080a70bfa12cc3008695008a31e46308c7d091a0f7a022c0610c0602042fe81c118ea257437d804504a618fa022c0810c0617f44ae85cb0bba029c259871b0722281485988fd0152215c01482e70089070603086950c06172c2ee8081014e17f425980790bd617a41c885d907160f7c0cc844721661d2c0e081c314a11d2e1c88081014e17a42f5807900c2180c2e585dd0bfa12cc1ef81992166111c3908223115e24e405680af1046207c305881a8d2b180c03c85eb0bba176420c84210787007c83540618102029c1be838f00c20a1c3a58c2d0bf6308c32880790bd617a438f871d072223ec44d83df090e309422390b30786242c41a8225131624e434a860b0c0e1dda34ac98b11361c7c38e8694909318244a748358102029c1be838f050e23ec61685f9186617ec61180790bd6178c38f871d055a1a348408c310dd62d54360840115810f0e1c88081014e17a42f5807901be0df41c78061050e19443a585fb184630b447d83df090e3094859844b088e17e4619889b05a21a7c08a84e721020f0a3a5c081014e0df41c78061050e17e43a58c7904a620d4108903a8d2b1a5441cc9230c121b6c4a748358bc641d40d74777928e24ea3a5c081014e0df41c78061050e17ec32882530e96316c81d85e90102094c03c85eb0bc60c540d981af0eee121c6328447089642042b08b5f0dca07543758c15205e31da3bbc71f0e3641041e8474b8eee0204053837d071e0184143865101be17a447d83df0bf60e44859825300f217ac3a5844708964204273903107851e3636086a487871c7c2f1871d0d16177404080a707220e3c07b889b0bf617ac1c583850562242c34d8695113a0f0c00b82ce8e9740c406f85eb0ba6172c2bd84ed09e2226c040871f0562242c15b869b0e96121c5f5856f146d1d2e2f181af0cfe1d2a3bbc081014e0df41c78061050e23ec44d8253022a1a7c0d9469591e602ac42443df8e4222ac1ef860d0c122a6a1efc7210e3e2bec3058a9c83571a5408a40618102029c03c85eb0bd21c8438f871b0722088c03081ab0bf617fc6198c7918fa097445783d5123612246358447127242cc41a8926869312341e641ab869206ac1758604835701840d5434981be018438f871b0356267430241ab8e421c6c2fc865b18f23184240877d18c2120406f8081014e17ac2f185cb09de19a483683cc80c301840d580df0a6600ac03c85e9044e088c04080a70bd60e4485983df06910f8e299804087bf037c03c85eb0bc61c7c38e85d90ba60f7c1f184eb0082002c156907f0eed06ae0d5806100f217a411185eb0bba176461688af0832108483f90608357018434b860520621c8438d865b0722020405390b3035623ec45747778d1a1452030c0610bf61a5c0408777185e30b449586fb07aa226a3bbc3910102029c03c85e92166037c03085fb044617ac12e8c750eee00ac29983498242002c1f384eb009a0ec41a44777810209742fd80a700f217ac38f83d507c61ddc44d800b0d32256c36781dd03ae2d840078c1680c31c8438d86970c0a196c24080790bd2089c11180df0102029c2f585e30e3e1c741c885cb216601846118c2d0f1a0ab447d868d18621b041e8851709de19a45298c210dd60fd4560478d985a037c04080a70b96120434b86050bd61b2428b84ef0cd223ec0938a530f1a242a364c3d1184501861c88081014e01e42f482272166037c390871b0d2e181432d83150bd6178c38f871d00c206ac156868d18ee1b2428b84ef104f158452a46c99432316a0d5cc5b09020e442ec82b107a2145c08840618722020405380790bd2089c85980df0e421c6c34b86050cb6088c2f585e30e3e1c742ec85d30b96018428b84eb09de19a40d582ad11f61a345298514835706ac44d86958d3e242a0d5c0df0bd6145c2758081014e01e438f85dd0bb210641d8800b0d9206ac34c869d0d2906ae36781ab11b602a441c46cf918a02a441340618102029c34b860500f217ac2f1871f0e3a1b3c47d88cf05a20464156811d0d1a002c4ad806120fe22744f886c116ce25960ee81b092b70e442ee838f011603d2467c89b0102029c38f83910bba0e3c48581ab0d362314054882701ee007402246cf91f6045206fc6cf01be180c39f46cf92ca256c04080df0c0617ec46784b9014e0df41c782870bfe01e42f585e90bba174c4b686cf18f222bc1ee891b091231ac223800b21860eb423f491b8e421c7c48d8a010c1227fa367c95b0102037c30185fb119e12e43678517014e0df41c7828700822616168905a92db1c7c38d8c2d18661bec493c0d7143a1824493496592b6)) (q (ReplayFast.packedGroup 6 0x6643608c7b021217c420c8c5107ea2ac4556861f07450426022874b0211066638f871d0e36174c2e58b1f16421b642bc8b12821306ac63780450ba6172c2ba8c670ad21fbc2f740898e3e011438d81990e3e1c6c02283290111037e1e8879503650226084806f01be1794044831513c50226044872d0ac206ac0de8c75147231e20dec1a901be042403781bd01121cb40d587390a2e139c39b889b0eee1bec1e883cf0f2a0fd43678c548eef01bc2f385e507a20f3c2408401088e42045b047378bce17742ec8419015e0ecc39b47398352037c084806f037a02242f3872109d60f6444d81150eee1bec39c848d079218c45d9894b0046075c0ee891300151ce62f381ab0bba172c1ef84b30046002c1dd87388eef226c2f381ab0e3e31f434c8777079224944a647778bce06ac2ee85cb07be12cc011800b0776415c62841bd8bce0e3c1c581bd03f51cb6084806f01be179c84684ef068f12043be40898b96042403780df0bce17940d481ab0bba174c2bc908d0892120425980af132e0f44490808911361bec3bb41098e3e011438d810903330ca40d5879882131c7c38d8045065206ac2e580df0bce06a42e9857b021213b427783d90a2e0f440cc90fd068e12146358ba70df601ac044889a868f174c2e5857b0e3e319c3c28baf00d602241a389b90c12296a1b5c1b105a20ac2084c1ab0352037c2f385d30b9615ec5318109033243f41b5848518d62e9c37d806b011225da1b5c1ab20c904262ec85cb0a7a17740d584ab021224841b588ca8873186c3a5436b8e421c7c38d8af915ea2bcc3048633035d037e06f8117808a1c7c38d832881bf037c1cd80450ba6172c2f7861b0af613bc1b582b505a2047408d861b0386174c2e5857b0bba06ac25587990fae1fcc41786fb022e1cb420584388fe7319c5d7878520e11f5e03580d086d7011406f839b0bde085c10d821d0b96174c30d857b09de06ac2ee84ab0fae1fcc1b5882f8ba6172c2bd85dd0956300c5d98c6b033209742b789fc86d71bec1b58bad04ba221a3f9c5d30b9615ec0d487210112008c00580d10196044c3f98c0318f241d4635856f0cc625c23f9c6fb1462409c82a808d21f21f7a3ebc217043a174c2e5861b0af617740d5879903521c7c2ec8c7518fa319c518878520e22ebc813808908422d844dc81dd10f9037e0d580df0f3331746308c5b00c21bec06b40df8ba6172c3eb861b0aea176429e81ab14c6037c3cd8a151242198c46540df8fae186c0d581a914c617742e584ab0ba615d42f685d90a7a1c7c38e8315043a086c10b89ed1462037c156868d0f32147452a8c708f33042450387951105037e2ee81ab0b9612ac2e9857513da176429e871f0e3a0e441c7838b070a20bc020868b219625240aa850d03f606643ca90fd002a037c5d7879901451f5e2ee85d910720e5420c81ab0ba6172c1cc85750e361f5c62e8c610df6298c3f947d78ba6172c1cc85750bba12ac2ec853d14c61f5c3f283c90fdd20e602285ee8f3317742ec84210f32408a417c5cb0ba615e42ec853d03561c7c2ee84ab14c627b4020894921fa1e544178c7b0d822c4a41ac3f5104713cc1d2481f87ea0e823bbc3d1079a445420088d116d11d2e1cc85ee8e830b3c159473f808a1c7c38d90310d6d06ae38d80450e3e0ca402285dd0e361c8430c86550b96195c13a84ad073217bc1298481202206ac6198c6118f21b3c39cd05718a91b3e2fa8c1b0d2b075c0d741ab808a177438d87210c3219542e5865704ea12b41cc85ef090240440d58c23185a1a5482b8c208d2b30b4390871f0e3a0e3c1c585f10bea30c40fd86c10dd62cc44bf860b079906ae2ee871b008a1c8430c86550b96195c13a84ad073217bc2ec85d30e7206ac2e086ce835701142ee871b0e42186432a85cb0cae09d42568399035617bc39c806f2022094c34a844909ce0e4485983bb132a40c40914739808a1c6c39086190cae09d42ee86550b9612b403783992022094c0d585ef0d2a11242b0848109d6145c36782b707a2316c39c82250452066c0c58c0e8e73094c18a81af0dca075c37589828d9f011438d87210c32195c12986ce8e6f17742ec906108420efa34ac5dd0b9612b41cc84810cd213bc2768517076a1b2434a86cfa0620ac234ac5d90ba61706344851487bb0e3c1c5819503f50f662ee85d9075e10620d5c0450e3e1c6c0d5832985d61ada0d5c04520221c6c39086190caa195c1c88275216617742e584ad00de0e642e9857908920e3c1c581ab18e630cc63c8c030ada0ca401790610f32003c48981fb03ae0d1a194cc79186617742ec838f071608042108b6903ba0d1a0d5c5d90b9614f40d589df13b5070e12981b2837b08040cb9060835717742ec838f0716049c00e82010842265c06fc1ab113502be2ee85d907561062040d021188501e608f89a10015012e61b8c4107ea30d2022c38b008a17ac03c80af037a002c0dd82b103260e3c101804b0102029c1c890b3023d02be39f804581be1a541c7804506fa020405385fd050a180c2e585dd0966180438d80af115e31d44ae874118f102be06f85fd008a02040578c4104b631d2057c0df0d2a180c2e585dd0102029c2fe84b30c0201141c8838506fa226c1ef80af03861e543ad8c7d21660c8c4a189330c1623820e1cc37091a310a06fc0df008a) (q (ReplayFast.packedGroup 6 0x2e6618386d4972b001400180f501e60a9c02f4b898b9e171c2ac855321612e1e2c7857a96f3005c1e04b73805a07325b5c283050a00b414d81ca96cf0d8c0b74b5b80ae0c3c09a4b4d8aaa15341f24b49802a429259bc6630c552cd6244825b14e52cce5d08ba30bc12cbe360861096530344064829d01f12c8e28e83d096430b9c0e249ed8cc627b258fc5e700152c76331860f0d3218e2539ca7304152c6612b8aee962f08c41064b158a2e2c4e27884ea8d3b0774200869d03612c3e19a829907252c2e2fd83e8960f145c3504b059a5e13ec6c74b0397122e1c1c94aff97e62fc41c94af78d82185257ac6c10cf92bbe8198aee950f005c2fa8a8705520f04578c4d321552bbe0d1822904152bb62798e5095d7116c22a8d5895d30d7415a4ae39b6e0fdc64a4ac788020f32562c0fb1d0d2b0e16881b0956708a40d14ab187ee331a557c51d079d2aae07e8da2954313341f44a9d910e12c254cc40307212a3e1848200951b120428b83e695170b241584a87802e17d433782a9054a068a165c2cb21f52a0e26a87329503004c80f4a7989f6407253bc23100f929d601680271b8929ce21586230c7929c62f183e894df10bc2b084ef0a2e28d2052c4f1203902860528003014129b607d8e6491e7121c4794a6b81f638ea479c8f30799299e1f98519079d297674e8a5b81f638ca34ec3cf0d3a185252bc52f09dd26d612b89b520f5294e22a8a4b885a15845254a518a2e0f3a525c4ed09e20e9a524c4811105291e2a784ea948b14142764a418a1213aa51fc3ef07d128de07e8e32946312142154a2581fe3a7a50ec6630c25284e07e8caa941b03f47224a09802210448524a07881a0fa2500c1d5030d27f612d820a93f713241e049f1890a0f2a4f6c6c10c1d279e27883c493cb115421549e383ba06ba4efc3ef09e242924edc1d5035d27061fa83ce936f03f470c49b5876206ca270c3a709c210b24d4c2570415268627884e4933b10041e7499b885612041f483ef0721263607e8e289317005c2fa82291316073c0d1498b889a188c1e083ef0c2526262018cc0930f03fc766467f8d8219fa4c1c487085525c6240842a91f717d447d496f89aa03da4b6c0ff12bb03f4713495b88e60f124a6c0d500f92526117893e928f03f471e4943845e2494106493f83c6061a49dc1cf030d24e607f8ea4926709ec0e4492b84a6082a330c2530cc21962493c2e70399249618a893e923b0e54005491b81fe245e07e8e1a922703fc758490b8bea0f1247ec5f5002e0f1247dc017034d23ce21583ef089a0f02470c45b0855236e07f8eb691ab08bc467c20d03160c5415b82b2918b0acc460c2b70315214e24383d081b7081406d47ad840a214a1b8c39506e11e9603c90088f2f1c543d647918e2a42623c7c39521691dce02290a0809701e4025475380f21d4a366c99b01ad131600884c482eb1c5c366414f82ea053a0a6c17502991b2e38b86ca825f05dc097412b82ee04aa3a8c7730ea104063d281008f0f1e943c345c38f2e170a3b7c7910b851cee3c785c286e71dbc1b941018e760402455c721008a1c6c32a4887872a41520b1c17302c505960b9816481c705e407146698b5e19a2399c1810e6512fe0c084be810f00540434237802e08da042c399010907a619881e881c305e40704883805642fa0dbc045036d2186022910690af0e545dc48398aaa42b2417c17b21711fce009908a8fdf1e5484340f9830203e2079c18101e503de0c080f682ab05f40aa43c1872a0f0207ac18101e9054e0be8152888f0e64223466d8e4219b2335c7210cd50efe1ca83be878b0e541e244eb873613aa274c39b09d11c6638c9002877b0e541de43eb872e0faa1f3c39707cd0fa61cb83e889db0e6c27644438732110a225c399089504d60bf8134888b0e6422244498732112236bc71f0dad1c3e38d870e8dab1c7c36a46d38e3e1b4a368c71f0da105be0bd816e8e1b1c6c386470b8e361c2a384c71b0e111be638e86f88def1c7437b46f58e3a1bd2393c72700f11f5e02291248f3701bc846479980f230da3c4c5fd20211dc61b985c3213a1dc23c2c22f030d1df61b987730ee11dde2fd84a70e97009c1f6473980ca039c04f473783ae06c2367c569085d12d63318638895f097412d8f46851312d42e484ae85070a0c1bc8288872311541d142f589e20e920d5c45518910226635851d18c501e603c81ab0112308c3ac8798837b01ac17a4079822e01e20ccc42f0ac21df42774109883200442104079833201e4367861b00de04241cd80450722172c1c7838b06fa17bc0de816f00520b9c00581cb023e065c430472d8052261a367c089185a21146194079811204240cc85dd0356172c25580790e3e1c6c2ee85d9185a30cc61286fb090a035c58186c10c0e30c4550874d083113be1cd84ee837b01141738328833304240d58089185e01e649f839b008a0e442ec85cb07160df401482e70652072c0e6816f043201e2084c1090332174c2e5861b0aea176429e81ab0e421c74637892118ce1e6c2b4821716222c5431089c0821304240ccc1bd03310ca61368025039906f62ec85cb0a7a01141c8802905ce0734093826d216506662ec85cb0a7a02241c7838b185a30cc3c486fb033225bc36081fb219630c2084c5d90b9614f40d587210e3a177463a8c7d1242) (ReplayFast.packedGroup 6 0x6941248c11045e275a044c07718ae2c446358079187227fc2408baf18ce1c8438d865b1692094c38f871d0ba6172c34584f1011200fc30f862107421f7c1048c4b07520c54205874d0aea2962044c25318d6315c59280791872315c38f871d0bba174c1e7820f0416022436d86230e9a11d45704baf80ee198c5a4c0d70c1e2c9634c83ce9623315c03b9030960f31a43a6868b05ea312a4ffc07713fd2a2634c83ca93ff0f3462b49f5804a249a4ecc0451105081e11f82069397218463544b989722eba498c931180e08c45bb4931845e08d45bd47f58bba172c3c4826d09611fc612d89fe8eff2ebc5b087358036221a393c00f0f5d063e022838f0716063a10bc455041610bc3bf879518a1063e1f4802121d101de1f7871f0e3a085c06b80770db21bac0c787270e6a1fc4216868b18d11fc639085dd0ba611d456980d7008a1c7c38d84f115121ad45678699074e315239ac7490fe21cd4278839d0e9a1fd428b84e5085a318a42fc02707d11fd606b80450e421c7c38d8b110d321ad43d180fd17ad1fc62e985cb0aea1d3439a47498bba174c85283bd002a11ea39ac42d18d11c9e390871f0ba6172c2bd8b248133053c04c8748831f01dc312821701ae1b6402287210ba6172c1c2837d0af61fc450a89c90e6a0c8a0abc15717dd01de10b87210e3a174c2e580770aea298c5934099a222059203bc71d0e42085c3fa80450bde085c1f7863701321c9c30c80790e3a1c843fa80d7008a17742e985cb071e0e2c42f8201040600b41f484b100d6002c009818f08f6402407c807690bf186403c871d0e421fd406b80450bba174c2e5838f070a00841f484b112b2409c023800f04a211ec804807790be274c03b8adc8e4f1c743908217070a0df4393832315091c9e38e8721042e174c2e5840b0af62c9a04cc71d0e421fd41f780450e3e1c6c2ee85d90ba6172c09686b50bde1c9c542840b164e2a24313809916120e7c5e1889d1892116c83889f5204e2cca393c12d00f21aca10bc3ef0c0e24c439382170c0e198c31086eb0c3e276436c8abb0e3e17742e985cb071e0e148658249139626c423a874d0ae9276638f871b071e0e144ec824921962aee622905518f5085e33186210c3e01e40228217157631f45838b2d80560fa2583c0450bba172c24084b10852009c36c8b0707d52aee30c89711155085e03c8397008a174c2e5812d0aea41ac03c812d072e011438f871b18de15a42f789cb165a085c55d4b2b8df61a823fcc397008a41aa393c9310c0e182c1f780450e3e1c742ee85d30b961fe48258b490cc6188c570847501321c9c2ba8b2b0ad231bc5bf8c3f20d718642f7472789e217742e9871d0e3e2b8423a874d0cf631ec5bf8c450e4e1e241299069835e30c25bfc7210e3610ac2168481081641f432d4b498cc618b4226845508b62d2441dc83b07812d2638e871f13ae31445bf8b49186a4156601877e96930e3c1c5823f0f1207ea3bfc7210e36082c3bf842e95ab063412449318c0e182c1f780450e3e1c742ee85d316922f0c6258475072e100c5ae802107d624c45708623073e061c33d8c11219631a2498c71f0e3a1884375861f136231a43ef86d915aa2a24498868e969341a430383ef20960264278867b20a920ee1c7838b107502661ca8b49013141a6375905598d2414e3a68bc998c603f45e4504d85ce047a825c3ef0e3e1c7431b860b0c0e25fa822c0170015410e15c8188a08342ec5e8503d845a42ea553c86100f12516390871f154e25143048aa4a07706d435b41098bba17640844a898ba6172c4bbc4e70ae925d60eb8186927b0b4415b82b0926f1b04635448b926e122a1ebc39707ae002c45590108917122c2058976926f1c8438f871d126e102c36c8a851512182449e49378e3a285455d860912ea1b6c49b4abb8e3e1c7459586db14f92986022838f06fa0a1414080250395297e205871d0e36297a52cc71d0e36296455d86db1571297e53086d914bd02260448c56a06b31d41fa8c5ca0670114390871b071e0df4140827f09461952818c0450e3e1c6c52886b48097012c1d1502f83de2272811c6c10d4140862ec85d30a2a13aa80cc0490191405e02287210e36126c32a50158452061a808c38f06fa009c0168286a0132e3437d8b90a007218463c4c7384ba06ba630c4f309c930de01083ea985709640d74c238816083a3cbc4b111050be617c8796983f18c450b4c038816083204cc5dd0ba60e3c1c5823701320dc25fecc6d09e631da5e6c4f309f62f325f9c53b07d92fae37d8c7297cf0e3c1c5838506fa420c5ce8c1c812f025c8794bdf805a07e25eac11b019d2e7612d825917392eae012888693231c8438d8990924731d462180450e4207245d586b312961d6c4914bc783de27ba5e1cc6518ae0fd46254247870a01e41c782470bb2177420c87210e361d3c02589f5178208b44c8c9bf106226425e0c38f07160e141be8c1518120fd460749f5871e0e2c1c2837d17162e0c1fa8b7c937f1e54390871b137618cc4df49ef803e0722457c8af0f2a0f7a3a7c7210e361d3c3ca89ef0c6227d25dcc22d030d2eae5b08c7503ba30ba5afcc05182a305c6038259115d2d3e02280e7017207245aa8b4f180a077460a4b5597562d7c0eb8b54975707540f18c2c97470e3c86c4ba1872e002a021c0650085)))) (q (q (ReplayFast.packedGroup 6 0x198c31445778e3e1c742ec85d30be217cc60d818b056e43922b5c0d70c3e00fa22cc3d90df6035c331871f0e3a11442f885f3189e30540c583a7056e13c4347445181ae00fc1eec66315b10f6659b8c7887771b64477424780de0892109c7550ef2311208cc06f044d01362f2837d0bce01341c28045110601e4191821300d2111c08c82b500460b9c0059033011a411a109c2130bca0134022888300f217742e9847f088e01b408c421386fa01341c28045110601e4191838b0bea17c43a0419d80d211b4223404d809a084c0ce41ab8c462142026c5e709de13ac21f821300160eec2f384ef087e0114109800b0bba17642e5837d204206ac24e83eb02de108c0268120835713ac34481aa8427179439085dd0056008c014807920661dca0cec21307b2084c15b853300f217942f380450e421c6c2ee85d9070a0df40ce86890be61064276843f00160c8c15a82e7023640cc1ee86570ee62d7c04982471262062a123c7210bba1dcc2ec841900f21c6c0068b4f113a248c4a589510c662462109c533035701e41c2837d06460aca0cec5e70bb2174c510819d0a2a002c21f84ec823301141c2837d110606ac19182b3056a084c173811907b20e3c1be85e511560a1422c85dd0bb210641ee82470382018c22842478bb2177420c85e51156179c005805f00d22274123892288b3179445585dd0bb206540ce841900be114644e874f12450f661c583850bea17c416742138bb2174c1c5838509d61a2428a85f5059d06ae2f2837d070a0c8c15a82b30bb2174c002811d088e13ac1da85c080c318bc2ee85d3084a018410984850f2a0aec84985f50356265215dc799181e08bc10542138c5e109403085dd0b9612ac33180790ce21c8438f871d071e0e1457e8afb0ce619d45738a2d07b20f7c478819504a609242fb8991076a189456441b998fa04b4637408980ee17742ec8079011215ac15d806108a200542bb821308b211341e081b908421c8438d865b071e0df413f85a50d87121c1e645a5973e4154114822f0f5e2e6a22cc71b0e42196c12980790b4a260c22c8b9e8b4b1c6c390865b04a601e413d8459071e0e2c1c2837d183a1bac0d781cf20162acc316421388a215ac04485dd0b96120425682130373019400a83950bba17640dc45778ad6018404485770f324154117898b181d15de3cc806116fe0222228c061057615ac044807900ee17742e9847b08a212042bb842a88a301e4390871b0cb6094c228857788b62dec82a898b1261114603c85dd0bb215dc084842108a22dec22ccc2308591146375838f070a0934390871f0e3a0e2c1be8ae113662b74304823112621ebc0d78c1c80c30aec04480770bba174c2e584ab00c211ec1a8c3510ff626521a8c079071e0e1412687210bba17641a884850eea20ec146842086a30e3c1c2824d0e3a2e343a38c4304621bac4d940618bba172c25582bb0ad6022403b87210e3e1c742ec83510842018441d84510dd62b02228c6c1206231f2030c7210e3a01843758abc86a301e4390838f06fa21241a8879900c2317439a8ba5050a12243f84351805e0a343a183cc851b116422887210e3e1c74388838f070a198c24280d715f62bf436286c30c4a19d437989bb145a09240c6895f11e227c4146835114b2169459d8770932b1c8438e80610dd62b72424c84918ba10ac2448735174921260178a3108561d0e243877e8577022415d87430bba176442484210212022403c82bb188a317c2b587210e3a172c226845b171e26542558c7b0cc6121457e862514b223c24cac07918be18bc4798bb100ca039c04f82291575212615d856b01121d0c226845b078200545c7474380f231143a18c5e9077198c2428a9a8e8710ac2428b7f18f515ae04482bb00ee1c8438f85dd0bb2174c23a84190ad6145c3a18c5308aa2a443ef8a930cc61a6463d90c718fd1d0e2ee85d308ea176420c80790aee11543a48c351806085a2b5c0770bba174c23a85d908320aec04480790ad615dc22a8c49186a1d0c3a4c7210e3a2eba3a1c217084e0f2a2bbc7210e3e1c741c7838515222a545498b490cea18244d189ff144515ae1e78c5e8577022403c80770e421c7c38e85dd0bb2174c1c7838515aa15ac15d8475186a106422a8a911526268c30482491282063434642bb80f20aea2b5cad50e3e1c742ee85d90b9615ac20c874d0d160ea408b853d0ea615dc310862315a115de02287210e3e1c7438d86b50ea62c6c3128ace8ad72b54044807900ee17742e98bb7072a1d243a6874308f60edc41d81cf0c2601e43108c3f0e3a174c2e5857717c615ac55c483b84521c7c38e81a3107618844248ac09077301c390838f07160e141be894b2016078c60e8b57003e017402f808313291d0e5a4883b0e852ede2ee85d308ea30d4592c45516912b5603b87210e3a17742ec85d315aa2c943a6847508322d245d7c6230c4a2af25a4c7210e3a2a443108a94964b2b54117838f07160e141be90cb182603f45db4b118c46285256ac08900ee2c443a685dd0b9641542558ad514a63142588c08920aa01dc2ee85cb0956419456ac0790bba1764105825314b210843a74a59808a0e3c1c28253137e09241268bc720922e724ffcad51281022603b807918722c44635871f0e3a0e3c1c2808918d21bac3608ac10cfa185408482b7039e) (ReplayFast.packedGroup 6 0x17cc2fa804b0e421c7c38e85d30b96198c115845518a601842418b310d8243dc0968c4d0aea15a4593448388aa17d42f986eb18a508ae33180d70bba012c2e990930be617d402287210e3e1c6c38885d903362b6c4a982fd0c1a2a4420c822b16821a2456685470b0a1bec63f86cb0d6a1ea47ff8ac90b52120c3c9468998a6116627883a084571c8438f8adb0bb2174c36081bf0ce6142c09683a118a9045602585dd0ba6319c63a81150bea17cc8498c5118f61154375819a837f1c8438f8adb0ce62b320cdc7210e3e1c7456e89570c122b8208acc170336310c11781148337066c5538c7c822b066c63e8c1718ea012c63385d30b96310c515848b0ac215d40968c5d20e20454216874712921dfa0cdc19b0be231ec375819b0096319c0df8747002a31d42fa8c170be231ec36085e70e3e1c744bf8af503ae078c0c28c2f16c2275c00f90fe837f31d40cd85f118f61b0438f871d037e0eac375904b158106fe63a819b0be231ec360871f0e3a1bac570419b98ea012c63387210e3e1c742ee85d318a211d422a81150be631ec3608ae112aa2b6c310860b13620e840cd8679145104560258c6718a211542ee85d308ea31d4390871f0e3a305c2fb901d074613c4825868f056e062c0c486210c1a2b6a057cb49134501361c7838b00422f7a025c5e5009608ac03c404b8ba601342e585790ba602bc1c2838f049217d42ec804d0be6142c0c884590096179402287210e36177408a81bf202e195c20c8c4918be316c81984f30dd61d3c4a241bf8e421c7c38e8c5118f631d427986eb16122c343048966822b174c0578385071e09242fa85d9009a17cc285819108b2012c2f280450e421c6c2ee83c70832045432b8c5118f631d481a84f3128904562ec85dd015e0e141c782490bea0f1c20c8459049a01a42f28449089a06442f9804d0b9640cc3ac853d037e1bac63f8c770a3a04520dfc0af045218b2057c0af0bca06fc80b87990e3601143908655090201e4026865720661d643a983d08457405c0dfc04b12c61162057c4590bca02bc80b804b12c504263058186815f012c2f280450e421c6c0578c5d0cae094c10585e50e421c6c022804b18ba195c10290c10bce08c41178b832206303a057c11700961794390871b008a06fc32b804d021217642e5853d124208ac4e1861f13561c7c4e28721138631d40578607134908ae39085dd0bb208bc3108c170bea10646289035155906fe084820508b201342f287210bba17642e990330eb224ac0df851d045e188460d85f50be6106428590591196445455241bf9256172c2ec804d0bca081481987590a7a042422c87210bba174c118822f0c42189456781bf1722306c23685f308323154285905918f20fd455141bf821224ac31087210b96176402685e5040a40cc3ac853d045e011438d86cd037e08ac50c86548457012c2f388192206305a0afc6db04110426025804d0bca0114390871b021208ac0af86568457045c38e85d90b9614f449089c682bf24ac084c205009601342f280450e421c7c38e871b0bba17642e981090ece17d42f98c4f0832142c63a8bfd1552195c1158b0d16120fc41fb889d2066130c0f781a90f3e259c3e7815e821308142f385e5008a1c8438d81090d12195432b848120661d2449880690e8611b400a809f12c22b7a3a1c5dd0bb210643a1822f17811d0e01f80450e3e1c7438d8ac10c12253c0da86b70e8628ea3a4c5e5040a40cc22c804d0bba17642e985f50be6142c20c87490e9f40bc8254749807e011438f871d0e362b045548a890c12416481d894e8d131164025804d0e3a17742ec85d3045e305c2fa85f318a2142c20c8c7b206a13cc55441098096179402287210e3a1c6c2ee85d90212195c50b822f182e17d4344862708321e943a44109840a179c2f290330d1224c4034874f037e06d431b810900151d3e38e871f0e422cc401f80450e361adc52687438d361bce1178c1a8d131c8438e85dd0bb217d420c8abd205e18da22cc04d0bca012c637901718b21c6c02287210caa01e461f865704a61204105822f182617d4626905718d9012e02685e5008a18bc22c82290d121bcc375862518da31c42f885f3189a304c117804b187d1bce344804d0de6198c63646f38d1201343a18c7108b208a42f287210e3a17642e98627089a1bcc61f822f182617d42858c4d179a2c223a1c71f008a1c6c0268689007e2fac35b86b508b208a42f285f10be631b46098663045e189c61f844d00de088c22390011ffe18da344c1170d111bce03787428d131bcc344866301ae1bec02687210e3a17642e9874f0ee617d4285905916111dce3a786f30d12198c313844d01ae1bec22c862f009a17942e985cb183608bc109806f0af211223a7c6f30d12198c313844d01ae1bec22c82290c5e17942f885f318aa306c231822f17221d7c0348743844a11243a0c3150e6b158437246f38d12198c06b86fb08b208a431785e5008a1bac312811718fe17c42f98c55183608bc3af804b809601bc1d1822307de094c80883e9090223c2362c03f0e421c7460f8a028d131a2433884510df6045c63c468988b208a42f28c770be630541178c4100f201bc1128689062a1b942b68bf68d13188406b85c18df6400a2bbcc2d0c6606ca22cc117009a11642b586fb0aee31fc37585a598f2)) (q (ReplayFast.packedGroup 6 0x26bc498800d0e7212c414287750f2a27da030c04b0bba174c08a85f5212601842418c7480c3010c08a81950bba012c2e99093032217d40df806118a2115411982fd0c0e02ba17ec71f0e3a2b8431089b08577115c2154061837e010c08a81950bba012c2e99093032e17d42f385cb071e0e2c1c2837d0cc601840c784b1004e08cc22a845b203e2df2119c7210e3e1c7456e8adb0cea289a115c7210e3a0e3c1c5838506fa2df4375845b15b906fe63d8663075e035a08ac043009617742e58115182e306460a8061031e120425885e7071e0e2c1c2837d0856116c5ba806517450456021838f071607ec061822902ea04541178c42822b010c0e780c3071e0e2c0fd822902ea045482189310406007c2fb81bf00c22f420dfc043009617742e58a9d031d05d6021804b0bca17742e58079031e12c43fa817380d6088a08ac22f1889030e49d80438096045411583b30cc6010c3118c1518ca115462785f1208231da021c1150766198c0258c65022a06fc01f83b30c66198c3338043057608ac02580450e3e1c7438d87110bba172c06183ab159627e44ab8ae109620f4c06282fd0d6a2b4447b86990a8605cc1a98c1b02ea1eac3be823307b10eae02585dd0ba60eac23a40c3837e00fc08a83b30c66010c15d804b0e3e1c742ee85d30b96030c5808ae112fe286c56084b108ea0ee480880bd00ba43bc43140c3837e00fc08a83b30c66010c15d804b0bce1c742ee85d30b960f5c54a8a9f13e611d41dc84b12022030a1ebc1150766198c59f81bf007e18cc332804305760f1c02587110a920f5c3bd84290e02158c3b743d78e3a17742e985cb080a10241ce8475159627e44ab84b1017a00d442643b3837e010c15d83c700960114390871f0e3a1c6c2ee85cb16622bf44bd84b105fa029c01383b30d2e1ad41e98abd0c6e152463281750f4e1dec1ee83d715b90f7625e845508090ece2ee804b0b961c7439081bf00862bf4258803f057608ac08a85d307ba17c423a83b315b90f7601380a700961c8438e838f070a0f5c56e85f707ba01c422d8251182208d44e943dd804e029c38e872112f61c7c598803f07ba10441e98b1b0e061a6460d81e316d10f7601386370a8d0f5e02585dd0ba611ec23a83ab00e218dc38143b38df643da0dfc5dd0096174c0df8475022a0ecc331861f0fbe23fc08a83b30cc6187c2ee804b0ba606fc23a87df008a1c7c38d86b705a21d642bb43b381ae0ecc0df8043057604541eb804b0df61b6487b842887af035c2ee804b0ba611d439085cb025a15d41eb8c4f08aa1b6456943d78ba6012c2e5812d0aea011438d871f0d6a035c36c872107ae2bca1d9c11707650f5e1e989b8876704540258c6b108a31920dfc1bf01ae17c408a86eb075f1bec08b8c7e837f17c41ee811480870aec08a804509021174244804307ae06fc3318749175a0eac42f41bf87ae010c2f8845d09020aec11580450c62009c1f483ab07660ebc208874f110e1d0c63b8b8b08b606fa3a1c5e70e42002c87f888700d61d0c498845b135d1d3e2f3872112a6189487f89148c630f5c02185f1022a11742448481057608ac390871f17362eb45d8874f075e10443a98b4487af010c08a845d09121e5424082bb0456179402287210e3a0e3c1be803f0d8a18c4808897b07d20eac1d9841115ba116c38183d70e86019c03282848e872ddc0f18b428e072eb42a3c8871715010e08a804b0e421c742ee85d308ea010c3ef85470c622b72021c5dd0ba6045422e848909020aec2f385d90b960e3c1c5838506fa115422d8b33189e2df401380430e9d151e08a85dd0096174c23a874904561174244879509020aec0228721071e0e2c1c2837d12a627dc80883e907de151c38183a318111c0e2ee804b0ba611d439085d90b960e3c1c281d707462ccc610826d049230d42e1c22f135d151e1d18c4e88bf18940c5445d822a1e5424082bb0456012c02287210e3a2cf46088743007e1b1431885a9202225ec1f483ef0ee6312c63287210e3a177402585d308ea2b7422e845f0e3e2cc417e81df0bee0bd4338871d0e3e1c84598803f0e222c243478547056e1e4c2e187a90d961c0c0c582330ef91dce025841118ca078c5ae4743809608ac608848105760454390871f0e8617c46328c690cc61d3c1d7841116ba1d4e0f1891f12f11d3e02283e9202222ba3a1c115009617742e984750e861d26318892c8e8708ac2fb804b189617742e9847509021c8438f8c650e8618944a98adb0c1a0e8a3a1c04b189608ac60882bb00963194022871f0e3a062c15b893f0d1e2d742788021147e0e92344c079187212143cc43df9822121460742bb84560e141c780790492012c2ee85cb095604541be82bb182230e4117899114c20b9c14043b58e421c741ef42bb845604541da8795090a0aea1efc03f0c62274a1dac22b070a0e3c03c8249009617742e584ab022a174c34489bf0fde1894375877508ea0ee41d583b507be1e3a366c9bd1376187c215468980f2045453988f118811706524842e8b0b00b40e540c38186002a115c04b0be617d408a822b18ca198c2c2850b98ca31a462587210e3e1c742ee85d90ba62cc431b86c1083231ac0968c630a1613cc5844585809617cc3758c688457177402585d3212617d408a822b0907313c22a87df0b82012c87e842a8457) (q (ReplayFast.packedGroup 6 0x13c0d982d10fae31ac02083d318ca26040d7404f8e421c7406b8a170db2283a026c079072e010c02285dd0b962f242f786190f2d012e53f81391179010e025804d00861c6c2f280450e42013c3c48c390cae094c107831d17dd013e025804d184a010c38d85e5008a1c8432b89e100960134021871f0e3a0e3c1c2804f0bea17c46088c6518d21bac0308789187209241178759126e275a030c04b009a1794390871b008a010c32b8253184a40fc0d7404f809601342f287210e36011402186550902013c5d384a718ae2f0c1e6404f809a012c62585dd0ba611d42f287210e3601140218657014e013c2318b8500c207ec2f287210e36011402186570432177432a804b0b9612b42f381c1032d0186025804d062a1794390871b008a010c32b825300c1013e026804b062a1794390871b008a010c32b8253009e01861078c38809f012c02185e50e421c6c02286570422177432a85cb014e12b42e984750af6029421d8a62809b01840ab8067009617942ee85d3009a424c009823f015e0892026c5e50e421c6c022804302ae01e432a8481032a02c40278001009a02bc11580d393ca313a027c5e50e421c6c02280430cae055c13a80d3038201840ca81fb056a013c15941fb8ba60e1410880bc809f055c03c838f00861e241c5806101a600340fc80b1009601142e985cb055a430c1f585330aea122c6278455009d063e2bd84ec81a701840c78156816306540308015015e010c0ab8789071e0e2c0fd85e50e421c6c022865704ea01e41298655090208ac6168bad182a06bc5aa80b10042034c262422b8096174c2e5857b091502be030815700ce01e42f287210e36011402186570caa179c10880af032f224456f419582ae01e401581570bba012c2e98475077201840c7c067163d05d61c7838b001a430c101889a82af1c6c2f280450e42010c32a848102ea27ac0ab8bdb045e41520abc5f5009e179438d80450e42010c32a848102ea063c38e856b116e055c593862320a9055e025856f02ad063e02585d30b9615ea0bac17501b62f8a0bac04b0e421c742e985cb071e0e141be84550ad630d42fa85f104923114375857b06462f8c2b78b2702a3188c3d040db8ade10b2052c7210e3a1632030c061009e015c2f880a508b62e3a052c0570be21bac22d837d070a0e2c1c78b7504a21c8438e82cf16de0ae44c98623145d01862fa804f00af0e3c1c5838506fa116c22a8b7c809f1c6c2f280450e42010c4b88654808701841d58043009e065c2ec85dd0bea108c02a819100ae02bc0258a1f014a08cc5c240a5809601841d58043009e06440cb85d90bba17d4211805500ae02bc50f85d30b9615ec0ca85f3014a1c7463b8c4f17ee1bac22a856f15ad029639080a518a6300433184550ade2b4a052c18f0cc611541154057808a1c6c38f80610bb21774021804f0bea106405283d30d6a012c02b842303de0e3c1be828103220eac3af8a1f01b628ca052c04f0086176403085dd0bea108c0f7838f06fa0a0402a8419032a302c02283ed014a2f5415840a580ae018402185d90bba013c2fa8423009606540f785f3014a0e3c1be828103220eac0e781510b4e2f9c519848913ba41a20a8c061009e17d41f7804b18ce31443a383a2814b17642ee8061009e17d4430841880af013c02185d900c217742fa842300aa06441d585d3070a02f2027c06100860eac2e9838f07160e141018055009e092402b80bd1261015e2ec85dd00c2010c02b84190096172c2558385071e013c124838b040600bc1d580a501860bf46338c430f5a1dfa052c5d90bba01840218057083217c402585cb09560e141c7804f04920e2c0fd820307560fbc022871f0e3605444c881b50d6e05442ee85cb09560e141c782490e421c7c052817518ca31a463586630d8227420bac45b17162e3c1468b8282a317742e584ab18ce31d41a88c7a817b0554050405790c2012c1be804f070a010c030838b071e080c20885f7049207ec60583ab008a015c0618285124d015e2e985cb0af60df41c28323071e09244988151143e1bec87b87f6809f01841c58043071e080c02b804f03f6302c2f3800b0b960df4035816f209902be033809e80c3010c0e7804b00c202bc1148191030e3042057c043009617742e9838f071602bc05e909302ea07ea05ec04b00c2319c02181cf017a2e141198c11075f08d40c34233809617d42f98195189631a46328463031f198c11940bd815e01e4021804b0bca01142ee85cb071e0e2c033822320220fa425887f5017a030c04f801303f102be025806118ce010c0e785dd0ba6172c05785f50be6424c0ca8c4b18d23194331823308c62e14309840317862d740c780c3096102be0258061015e30e217ec5dd0b960e3c1be84b1050a2642061c00d0e7102be0258061182208bc06140a58fbe1c8438e85dd0b9612ac3ba876907be170c344406180c217cc2f880af182e029462840af85fa198c05742fd80c217cc2f88c15014a313a057c043071e0e2c03085f303f6177402585d30be211d417e817504061c842e5838506fa035c057845508b6302461a8b7d045e003439c84b1050a296441842fd80860e141c7825111be179c5d140a580c21c7c38e80a50d1e0adc02181bf839e062208ac2290c5502be021838f071607ec101804b0e4217742e5837d02ea) (ReplayFast.packedGroup 6 0x1343ac8281009e432c08b812d087a28443198b26825b1fbc36241178dd61b6c8078c30809f18bc1c7837d009a1d64140871f008a1c6c35b82d1008601041cc85ef01120e14124804f132208bc8068c04809b010c0208399008a17bc05286fb01120e3c1c2804d04921bcc02789bf02be1c741da89bc809b029437d862f00820e64390871d071e0df48658c7f0dd602c45938441087a1fbc3628281050a00942d2800b00260132058c66311fd0296020871b071e0e1406b803f125e188421b89cf0492432c2284089808601041cc80450bde18bc38d838f070a045c10987552196035c01f892f0492188421b89ce8103010430d86170101013e0208433087a013a03cc49d089501de055842a80c3073c30a40578ad210b2027c7210e3a013c4d689cd0c3e2722027c2290e421c7480980a4808301e402b812d0112010c03b84dd00821c7c38e804f00c21e8c63f845508b21a2a030c04f00c2015c044804300ee010438f871d108a055c0588c450e9a1a2c0a88c3482af013c02b8089008601dc020871f0e3a31ec3a6868b18a205462788455074102fe00b81a2809f018403c8057025a022402180770e3e1c741c783850dd6013c62386c11582185457a81cf056e02fc0d081a52186093205fc71f0e3a0e3c1c28249180e06144eb404f8dd600fc03c8057025a022402180770082013c390871d0bba0e3c05880bf0cc61bec55e85a50452189c226845b21ee1d74804888701ee019c861809e817f01e402b808909ba174c2e581b90d8219ec278818e8163010c3fc807880af265c0a8805700c201040588c3f0ad201e402780410086011405f84f1085a113422a83c518690546021807700ae174c2e58575008217741c7838b002a0034009815702ea11d410185690db207040cd40b1809e019c5d0807880af01040588151008201e40278045085a015c22d80bf09e243745c784f716dd05461c7838b070a0df48288b02816317742e9847b00c20104390871d071e0e2c1c2837d0ad230fc6368b0308b61f7c36c8add0cc610ac637848101610186044804102a215a410285610816010c03b871d00c20834359848b14be073c3098623143a06ac5bf83a909da31ba0e0c455189901862ee85d308ea081404481510816010c03b871d041a01840e786130d6606aa030c205011205442b0806082a3010403c80450ba6172c0a885c10ae90546020842d02a201040ca8217062a2c420abc7210e3e0e3c1c590c3001a004c55b8ab50406182443e415182ae054418a819482a30e3c0ab844d038208141c2824d0e3a28540a890a6838301e40218157089a1d7404482050ba60e1400a86b30916055445a90a3056502fe2728517017e0fb20cac20d01a718943724089808201e40278043008a282c24083ed0a2e02240698195089a116c5c58015078a13c40e084e518d907064ec8078832b02240abc42d0081034e0448041206e313a044c0410ade2fda03cc7210382094c38d80d30352010c04480791882146c32d8481008206540ab842a8383010c044807901a606a402085dd0b960e3c1be81c109560a0487e88be83830104021808900f231040ca815716fd06de12981ae832b034c0d480790e421c6c2ee85cb071e0df4256827f0cb601e42ee85cb095a010c044804121fa06520cbc3952089034e0698043011230b42ee85cb095612b4027804504f6249a0abc04f0082115422d8547189d034e0218089185a065c0ab80d2832b31d4620838f06fa2eb4142825b117d034e021808901a601020abc19702ae01e402087210e3a0e3c1c2819504921b320cbc0430112316c02087210e3643f4243865b04f62eb20cac0430112316c03c804f00820e3c1c28017032e1ebc0ca824c832f005c021808918b6013c02085dd0bb2174c21083c1089a11ec44389831759055e021808918b601e4620804f008208a43b382311716004c3d78157032b221c5d6878117ed055e2ee85d90842010c04480410ba611d4627889d1649045624283cc809f013c021802b00f2022462040b18c3222aa027c0290056013a057c205173a12e2027c043008a0e3c011820506fa09fc0db8007213d01361188b90808301340208c69015e414c6254041809e319c6328663008601dc020860f0d821d6463540af815e31a4632804300ee0e9438e871f008613fa057c39d009e319c6328663008601dc33883a5143a183c33981cf0a15013e6328045009e010c03b8041005a07240e786151792010c03b871f0e3a04b463586c1160d013e020878918720e5c021804518ca17bc325804f13b2318a027c2530082174c2e584dd0aea083c18a848b036a0ad2020c04d0082009c0278253008a02bc1f48c650902129c4788c66815f013c1c7837d015e0a04633804d04a6309402181af039e319481f866303ba081c5ae8b850822003c62581a308c60452057c04d0082129c0228883009e010413a8253184a174c2e58575035e073c63280618d66122a026c0430099013e021804d0082013c6338c65108a272a027c7210e361c92026c08918c901066128ba7009a30e412b838f06fa09fc02180450e421c6c2ee85cb070a010432b8c6709621b143758c692196304412485ef045e1f0a020cba7009a30e46128257071e0df413f87210e3618740db865b0082318c0d9812d18d60b441f140418e3e174c2e584dd0aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c232813912062414410879712011e660c0817102fa05fc45188bd1176205443588b9062e0c6c3cbc71505fe152c14b877d0f2b1eac3c7c6eb0d9511960bd817d02fe21c409c886a808705ec0be84650baa0e0c37c80430f1e05ec473817d026e228a021c17b02fa1b7c36d80428f1f05ec0be86d9008301044764789830205f41c1838d04920944033801501391dfe5f6845b16e11dee01481ca8ef303ec07f8e388eeb16540aa41738b2a05ca3b9c31f05651dbe72e876981f63b123b3c30b0ec3156409a475f8c3219621efc61b07bd1a1e18686870dad1d6e15180f88eb3186413a82268eab0fac26583ec8ea71124264844a8e9f0b14159474d80220efa3a4c411186d1d1e00789588e8709c4130804a8e7f00544ad473985660c0415a473588da1112392c5c70b92108c1f3435186aa069c1a890fa8413132405784ef041213b2390c617089508de1ca82368e3f0b9415a471d801a409238dc0a104921c460c0817d00260272381c5fd04de1962380c18102f61bce013849d01911b3615c86808d9305ec0bf87608d8b1bac31646b3801600745a5468981f62d2a33ac229031504361d2810d031119ce168811e8cdf073c0d8466b860a072a333c3090602072a332c4fb0c97100c1d240cf8b1e16b44bb40cd819a0014067424f85620cbc15a424b84960e041274637891a415a261c297098e130a319c39b072e0e642da84ad0bae14f2318c54f0a79130626085830e75113e22784530e7506d6181829b036a0802304c01d024d181e30482b506b205bc297c52f0c0d18261af811b02de181e2d984ee886b11b421a45e18bd207340e582b1056a0d5c14d8309058e012a2eec5550a9a0faa122c5950af1090e121824500951766036849d088d174e3378aa12155172e01285fd1265170e30085ee8b83185c25184468b53154436842ed80520bb40e645a78892133c2d2c5af09651676266866a8b1b17d40d2457780ce08fc112456b86ce16fc0b745638b261be20c9c001032607222afc223000600140e485e30345117611f8223044a02c422e41578b3a055a2a4c5b10e15151e30d835d06aa04622a1c0170bea01bc30d8459034e068c112832f08f9055e0ab86f90666089228dc35b0e15142e037861b098a0f7a14fc6550cbe0a7c85544ff8b5a01342a7854d046d13e604085b5046e153402644c5802e17d4485844916f215542d7858f0996013225ec61b07be1e6c1f483ed071f16b41c744b98b722d9a22ec013047e081c219845d034d122e129822288f3001400082250446068c0d38459065e11e222ec32f08b9120e30c822288fb186c123822308f30d5c22ec29b009511660d383090345114600781f70345110600781f7034910f620183a2886708fc00982070612069a215c6eb0dc510a62dc816e8833003c0f78408881f00942fe827b03990d362d4834d0ee1102e2cb804c8813068c19a81a4880b14ec09243e3805a0fb21efc06f088d0f7619781a687b31c9c0f785e303950f5e23e85d108f10f4e35b86bd0aa21b5a1dcc5bb0e190ed61fb83a28767007c0f981c48757180c5b943a18b5e16d42774393844e0cc411142a984be0aa415281c9000a088a1c7c54f01110e2e244842e870b01bc30d8603005a04640e4822306fb0d541a8c30305f90cee11382fd0445091e30d824685fb0a84198804a851b13ec1d2422b830205fc00f800f045508ce0bd817f209908ae0f7805881bf17fc06f421787ea184a109c4d70cd508262a681fb8b6a01320e0c001079e00ec0d8851702520b4409241b98546263a0d5c2c9055d030e03280e7001a030c0cdc09d02e70cec0aa40f381f203cc14e8172831f154436a41758a6a13aa0afc61b044e088c19882a304a1055e19e86f882a3157c1898134825b077430a41178a9e157409240f7858e0aba06fc02b17e503662dc882e81af157c36b40b180ce088c1ab8224815f16442cb84ec812b028c04e82a301ed00fe01f8b0e811300fc27c4081807e0252027c03f081d013601f85e0809700fc1c94045889a1204223404380962412020c13b115100fe02083990086011401f861b0bdd00fe02083990086011438f871d007e17bc30b804d0dd631ec34690cb056e02040c58c16809b013401f804100860e6402285ef071e0e1402782490102010438e80d9133d013e026803f0082010c1cc80450bde185c621804f011208a410640898082185c8658c7b00860224226862d1032004c23681a718a20adc5e980a589f61a02044c08910320832044c0410732010c2ee838f00d2004c04f80850346002c05c803d01ed013e39a804d807e01040218399008a17bc30b875b188500fe0208399008601142f7804d081600fc36c80d70c42010449784330cc631041c7838508a2432c12489bf041100fe3178041008a1c7c38d838f07160e141be803f009e1d5435a86b70a2e0b4404487ef0eb230745f3849d01be1e62044c62f007e013c3aa8089071e0e2c1c2837d0e7e3072027c04d081618bc020838f06fa013c0448281025a10cc842822904110226026840b008a1c7c38d80a521b60222052c0410e421c7406c8a84811302c401f404f807e1bec317804504a6096412d87950fde013c3ac89f51765013e02080450e3e1c6c61980af0d6a127428b86c8809b18bc020839900860114390871d071e0df42f78089014a) (ReplayFast.packedGroup 6 0x9fa070c6c705ae1d9439e40dd8bd2178c23383c10996111a066c5b10e1902662a582ff0ed501de034844880eb14c4277407389461c82021c6fb0d4d010628484ec806305f40c083830baa01040188be100e601d403b8229045e02840218bd880ef00c41c1838d013209240668077089a00c41c1838d0132092402080750e2201a45f6845517ca23f42fa800900e617341c481810baa0dec21385690df22bfc06e85090e1a1c2c5ff85f90dd617bc323885480ef01cc0be818101c220f44258077102503860188383071a0264124807303021754021c6f9019a010c06ec0dd0dba1b6442140dd90821b7c432404381ba03342ea83830df217341bd870d00861c2a06ec5df0baa0e641ca8474808717e4039804102fa176c0c085d502fe03745ff86eb102e201c0218bb50a1e042c42c40dd87120e0c2ef85d5071a0dec2f985ef0c2e2fb423a856915fe1424345814309d1033602085d507061be40398181107e216c36d86eb10ba2ffc2f982c9035604fc3464077829e0d142d0807500e2010403b409980ea01c4039804102fa053c0c088291056203c1a285a100ef1604193809880eb01040398031071a0e0c1268be116e208c40c08829105606041c185d50df21b744164073808200c45f0814f00e601dc5f6807500d201b45b88b970462064203ac44d030205f41c185d5071a0dec22484450c2e1be41dc871b17c206040be8383071a2dc412680750462037444986d9112901de2268be1030205f421284550efe2f94050801504520274032831680e705f4020803117c2053c0c08077045208bc1188bd916e2004c039809a80ef01040a785df0baa05740668bed08f601c421680770b4218ac070872f2222058a18bc191172d0336020803117c20c5c5cb820b00da06040bd8253019a031c251802517f609645ee4317808200c45f0814f032302a4105415d808200c40a78383071a057412689ad13320e0c2ea86f90dba26ca0aec18102fa0e0c1c680a104921c44039c06500d22e5c03b8bec806300c418c817d00820c5c0ae81810706175411480a116e2064403988b1113e1b7437c88b28323010418c8181062e057441e884b03020e0c2ea86dd0df22132018c04106362f640188319062e05745f685cd07120e0c2ea838d06f61be40c883410e1a18641a7839b0fba15a457f434186822b5c36f8ae4869f010418b815d06362f64316831900820c5c0ae85cd06f61bac1a08bff0e1a1c2c2f9908e832317341bd8a6913321f4449a834103221c34848870a8063010418b831902ba05fc1b68373006221dc1b4887e80630d3c018800f16950dce0c0817d02fe204c081880286db01045da4369870617540bf86dd0df222021a7c1cf030205fc0188b4b00b2001400386b28637010418c831702ba0c6c3168341947a1b6436d8a64863701042e6837b0e1a1c2c2fc8187039e2fd449f81d716962f7413789ee8633175418b85df08ea05f423d80150302019c04d822900821fcc4628bd8862f01043cd831717f6186c08c8253090223c45fa43178c3601bc224844d048e08a408c879b07320104328849b17d217bc3628bff0be22f943a28bf482bb2fb40c0817d089a1dfc22a80a10fe61e245f2414f82f617341bd814f02ba1c3418b86dd0db6241a18bc3bb11cd05760bd8041029e1bac5ff831b0c42187c1c185df0baa0e340ae831911ce1eec47188c7119a1b6418b88ee863305ec1c185df0baa0e3436e86db0f7e23d446488d3120e0c5e32786490ca617bc2f885f308ea1e6c124415d82f601040a786eb17fe0c6c310861f03020e0c2ef85d5071a094c18c86dd0db61efc41088f51192241c18b815d11f10c66129817b0082053c3758bff0636188430f81810706177c2ea838d11ce1eec40e88e3118e1b6418b88ef11ca057632686470bde17c42f98475023209220a7c17b008217541c186f90636057459c85cd07120e341bd890511da160436f8327121e1c34385834f029e0d0c1a0831911ae23745f086530d6213bc3cd8aff0ad22fb20a7c17b0302209414b817106e6101c0a7807300ea18b21a7c17f02f621cc17982ff11ba04fc486431784a606040bd8481062d0c6e1c685df02f617541c186f9215623a448086dd12110c5e066831682bb05f40bd83830baa057437c888c862f02b45cb415d82f605f444586dd1111050e2e6837b0d521c2a09fc5cd06f61aac3854043856a1ac427740418b9a05ec1bd817f00861c2c02086ab0d52048a020c0430baa0e0c37c817b02fa05740208143027e1b7444640418b9a0dec38586970e1a06040be836d062e01041b4813b1022131c25d88a50c862282020c31b0a960bfc2ea83830df2010438a85670aca06040b8817d0bbe0e343c987a921561b2c3768771069e04ec408829711490d3e0c0817b103a0a5c47443178baa0e0c37c8041063617341bd870d0e161a5c1a7831686db05ec0be88eb0276229a020c17b02fa01021a7c18102fa0da409d834f10222264263864511490da60c0817b103a131c25d88e90c86239218dc17b02fa05fc434813b10dd0c5e1b4836d0ace15940b8854b0f261ea43c7415d8b9a0dec021870b0d2e17541c186f9030205ec0b885df071a05fc8558799062e239c41f8a7f10f229f453d8715065a0bfc2a582970f2a213c86a877d02ba03840a2812a862f06040bd8171062e)) (q (ReplayFast.packedGroup 6 0x22de1ae8357056922d61af81249167008c09248b1803a047a457c8ab1db615b47e848ab8ad215bc76e48a98bea068a453c29d0445087e033823f043d1dce11c81f503450d46164835085470a8c0d14703987603f45de45078a0e13b2358c3010d610bb62f280670e061dca13cc27905d90df6178877a84e70ac415981a506fa069a131c27304c52296452856d0ade3ef2452ced10ad23b3a451c6190bfa0aa432b48a18c3601bc190826b044d227e014811e8b1b005c2c6489d913a3ad42b78f6c913b15b42b48eb290c312ec430489b80de186c11148998b2215ea44ac2c90be60682449c1750a6a0bac09f8609111b1d9c091488b8bf21d7a439c87302b9222616c802910ee0ac20c9c25f0325220e17486010d7922063758ea890ff3aac37d8ea688fb163c23e850e90fb21f47ac8f5f09ee391243ec87d15da392a43ec4fb09ea3dd243cc8570af121de16d830b023d21ce2bc859107bd21c61af82b4832707ac0c9466d804a071226dc4db0cd9157e162831f055d05562cd8154832708e42af85e90bca064a437c029164121ae190870a8abf08e412f855e86a30d44159410d821a00ea434c4eb000217c41c746d18ab61b4204ac09d099e02e404a4865805614a4431c135023d08262f48209089121862a681fa871f42941e2838f09d9217e2d884ee90bb16bc026485b90b63d42205d0a507821534205485b89f6390a42cc46d078121567c2825d1e89214612b825b1ee51fde27987f6907701bc74d42df8c020b7a408c013107508ae00f822a8fbb019c40847cf8fba1f3a39ec5fd0e79191630c864482ef019c0bb457d8c2e15f2119c0290465017600680e700360172427c399004e059a426c399221d212e1cb9038909309bc2fe81c884c7098c02548459c6a003c6564843893643220c9c1a10326068a22ec06708b921060358224907f0e64527474b893a1d2a193c027064d20f61fa87a4837f0adc0df483b834a069c0f682429063185c84746e18df61b82416c5b70e1120ae27d867e8e1f0d9c387482984b6083a3d0c2b70f421a42412c5b70e190ee61dc86b48833166c04a422b8456106240ec253062a046240cc25915dd205e11f81a684cf1a44133868c883310645e381ef0e4e072c0d2829906ba199c02548138cce00fa408c61908b9203e16681a6900f1a4c345830d031d200e1f783e68e2f0ae433f40998e2e02623fdc5e30a761aea084c463046a04223fcc25d01651fde27d8e5a8feb11544cd478b81ce167a3a8c7510f15125e252849700990b7e12f82de8917075c24542df84d60b7a3f8c463074d0c9e24e832709790ee635d836107711fbe18386d68fbf1e1c27e47dd8be617c474e47d7846a062a3e8c463046a01fa3e7cea90bea3b5a3e1c23120511eee11a90ba8f57016425f805e8f3f13d43d5471989ea13cc69a41e78e32079c3e7879e8f5f118c3a247ad846a355a3d5c4f31cc11ea6168840e8f4f08040cf445f89f6117a3d2c3cd008a1d123d1c48d07a11e8635f86148917061c24586948f3308bc85d479781ce026a3cac2b703111e4e1fa8cd88f1f075c82144e983c613a2084c10907451d4e49f875307451e261fb828c8eff13d41d2477d8b8a1744255476b87ee0f323b2c1d703c6339a084c1090c551d6627984f51cf11d4e31186128e7b09bc0e6459f8136027c2cf81548e6b16bc5c3472f83ae075464f471b80d211bc0268491088d1c566cd80fb1b611c462f28321056a0d741134703863e0cd4112444b8896111c2d685910af11c0604d896f01451bde18686d68c870fd432146f3893e1c2a376c4470b5e15e20e3c2e9038d1b7e19a832f048d11d626a84748d970c5452a46c99b7a03ec6d446c78dd61a02359c0ff01fa36620c2c1850cf91ac61aa804a88df11a423746ab86aa1aaa354c5e30d511aae1ab83aa8d5314842ee84ea8d0f0ccc37b464f87ee0e420fdc44b0ea607ea16fc04b05be193a329c5c50b8e1452328c5d10bae1452327c1f30395193627584ef0b1e1452324c3650e19191613783928c870fdc64f462184520c54123461f86221b5a2efc2e70561176e17482b08b43096434a4599863a403a0cdc19b013d117e15c845e8977163c2cb844888f712ec23d8e10897713cc25d45819c0213ec6d1457f955637f22bec069092611a422345678a4a13aa2b2c1d5140206bc245c2290915152607f8dc28413082422545138aae13aa288c58f009913fe01583ea89f3144c2e7851089d3062433b861488bf0e9c22f868089c3115427044c587ea0e9206fc49b01bd13061fb83a488df11bc02644bb89f6369a23ec5c70af111ee27984f51b59119616e82b082ef08ec1318222813305dc04c442782f213021a8c5f306a1101e037847c87c70e5427f43d9872a13e20afc06f02bd0e162628446832313240c840f38eb603ca0ffc385075507f60ff838703f90eee30c870286e701b4379436d80d21cd21b4c01f07b10d3e118820a828700a40a140cd86b603321a2c5570d0d0d060358758867b00ac364432780da1c02189c60307c5035e18980d686370d6c2a441198c36046218cc55d16b50c5e2fa8b7885af133c07a4267867a09262cc86f8835717cc16681a0832317442eb84cb07820efc2f8850e82c70c7c3a1415d8afe17142be414f8bfa00a413381cc8287180417881cc827f0bac158410b8532) (q (ReplayFast.packedGroup 6 0x14c432643718aba15642eb85cf06e211da095c2f3025521a601481c487c70cbc1f148678b6a0ffa430c355034e0694181823290bb09940e2427f86ea0e0413f485188c608c4316430185660c0415a482189da13ac2b885230099151e23183b486030c0408c82470a8e00fa2c2c6030b09206e0f18188902b20541fa8ab0902b262476f4199890e0662409c3cf1023145c58983a4901b11543a2480b890a415a022c3cd008a0e8a404c3f5080634120bfc53502fe05d2075c0eb013911d63758af4830314cc0c040af815e11d2056c1af015a00e20c0c18109dd19a62d780010cd20efc26584ad100b13ac2b8808087f713bc1fd84ec9003181c44947ff85ce0eaa3fec45b0d890b7e00f82de8e63001400080a28e4b16bc25844c386ca1c2a252c3790e15111622184450bca000c1e240e389861cc4071435186a22a2a20dc41b094a1c923fbc5b302dd1f762888d3704623a6a3cfc59709a201320b8c4d502e1038e26380e28f271e4c11782351ac91e4e6a682311e291d0e7c786631f211cd66ee88511e951cce0e688bd0cce0ad438dc32f06ae012a203c017005a180c0e485850b1a22a41ae84068e271404026418d8c2e11b40c643eb8a120faa36bce2f03ba38ea358c1d7194d1aa666a879319a51a2607f8cae8d0716e429e46738aaa291a31dc4c9013d178645a816e8bab08c469145cd81fe38722e0c7f71f0213dc72a454d8f3e3e1a2a1ceed0ad23bd2288c235045e34ea14bc7df0e75038e14b80e28a1716bc39244bd8c060c4c3aa85af00990dee2d7858f0a020dec026804f13f5051e09081270ab2051a24bc517138111e6331863a83e707c40f9804a88df16d41e084c907fd1176275873509dd102e2848272871f153429e4273871e13aa018c03104e50d460188350871f00c41c744078062204a131c03104c50ffe018840a87f700c443041fb806207ea1f5c03110d10826018820887c700c435843d9806222fa1eac03111890e360188810871300c43ee43858062117216fc03105bd0dee018849686a700c4237433d80621c6a0b1c03102c5090e0188242867700c43a1431180621782182c03106750bf60188406846700c417e420b80620f8a100c03108f107fe01883d883f300c42a141db8062142a0ecc0310979070e01881fe831b00c41c2403f806200fa044c031011102060188080822300c4088404f8062013a026c0310099012e018804a830300ac01885e307da16bc3aa84eb0d5214420bfc5e300520bc40e586bb06221a0c2ab86d682f7119c0bd817d8006111a0bdc40d08ce111c1e0800514e101ce036807282e302443ad40f581ea1ccc45341498242051e1828134828300c400884110a660f9c1f585e30282429421d80af0992140442e41418bc60f541e040bf8bea02fa09dc01102cd04e611a893e826f12144f54093845a082a01bc06d0b8100ce1378482806300c4019801d012500d612e8884806705ec0bf811f05a200cc1bd83ef030200d401b866f00c500de0188688806b0b44019803106f60fbc0c0817f0362073c0318b46806708cc4754031846623ac018803306f60cf45f4840117e900ce4718031805e0dec018833d006a00cc1198389071a080201ac37b0b9a06040bd817d0baa05fc01a80370ffa1ffc09d8579100900c61bd80310b9a06040bd817d0baa05fc3398137006a076c01b81dd03b21ff43ff813b027220144008579112621ac40485ab06a6050460687f311b90506389837b02e20ffc1fd8bcf0292051c3b84137826e0e341198389005e20340fc8031030205f43f981c301f62db406a8b92826f0e341198389005e20340fc818d030205ec0be81371016050440a4137871a08cc1c4802f101a07e40c0817b031a04dc09e8820831b00c42e6817b0baa05fc0c681b1035e0b44129811f000a088c30d857a901b00cc1bd467386f607541c68233071200bc0c181f9006705ec0be817f0ce600cc433813710d919ce0c0817b02fa203409b881a86f70dec33988e686f70cf41bd467382f605fc33982d114a2048a339c2330ce623e45dd467391fe19cc07d8965179d23fe0bd817f079e145c090801d168e23e607d867382f605fc3398b4b003a2944090467382f605fc1e7851702460b441198bdd12ca2fd20e1c03102f605fc011806b0ce6070a472c1d503110e0e008884c86f70e241c1838d06f623e457f80fb1795237e116820c91bb2f140a28b8081271a245a34031830205ec1c6837b046600c446e802300da024c46f80c891bb08cc47588dd06f60e0c19182b505a2211c47248f981fa03fc5da48f785a2211a0e1c18102f6070c04948eb91d62eea1dbc3b709d923d6284817491df116c11886c491db12241b5c25b110906360e7818d06d523ae07d8bdc91d31b0409648e7978a03ec5f448e5972e03ec5c940318b9a0e0c2ea837b064615ec01848dd91ba2efa471cbb501fa2fc20b3c39902cd237e251828091bb03ec5f048d781fe3a6a202c02b0809234e150820082cf006c0b348cd86b60c8a465c5970a1d232616082b0918f06ec15848c5917a07341b1804a90e30b242f98690854717d400b81f50546018a1acc35910e122fe00b858d05fa069a0e3c601038d144e03680d0831f1b540c78512917b072c14d81cc8deb1bd42b185070df122ee2a9855909d5220e80288830aa21bda45cc553024d) (ReplayFast.packedGroup 6 0xee62ff893f0771110e008891c87c31bac7f241738a4214ac235817307c2179422141738a4212440b9868d09d9110e295852108d60f842f48443081a14dc50344438a56148423581730d1a11121f0c17b0d1a110a1edc069002a002c1f083db033a179442c44bb802a259a119c23306010bf602684bb104108ce4c9831f064208cc17e45d39142012a29bc001078111ce2f888070b260102150c04d084200542828472817b0e0415080bc897b141439f446b88d6248a252c06d121505f61de83c5099605f20a6c7510299126e2ec859100f10a7e33f84f104e50a4630184eb097a13ba06fc6170bf6126c0158b2d01be0a4485e853709ae17ec2e984a5053d251607f8e1e8d6303f407f8e2a882f105c358894503c63d6a4e6c8c51d85272e11a822f1ad11c863758fa48cc3278c33086128523126c2fd86170cb20a4439084c28d1b15cc346470b853e130c385865906f22bc24e4ce69138f03ec76849c5998a03ec65749c381fe38624dfc0ff01fa387a4decf8101fa39524ddc0fd0b9926e607e8e2c92e303f471547658eca06224a2c1d50d61184e0ee86129087251468d82351b8d1c8624d861712e216c442180050e4126ce12b89e281c7038c31549b183d607b4025431185ce0c42465d0a511960f02494c13f12520b044c3c32100950346036803700e6128c2c880d102d615e2402c9871f690e862f283a1095626c440284ec936312ec2aa804c90830984138803f0e362102079c04901e50cd618f8335044126be2b78a54935b097c18f804a934b1bec23c44bd805a12f2274c40309d2192a389c5730ae21c4c27540d785d6035a3fdc06f07f51abe07d8d2a880b22ec32640d7880a035c3fd44bf89da0acc3cf86ae853b075c49940b5800a000c02f8059016a0a7425f485d85d2269484880070e7907c60f8885c837b0c1419081bc9357145c02149a584de179417481c70e7a0ac415a8309000a0c8418249a38a8a1932467c22d119d267e18a8300933700344b3499980520b9c4cb459583160adc2ef450782a6165428346af89d60ac434783070d5e063a4cbc5e310e1034601180d0932b014445848cd81222a0a445c30b007d0c6e066831b111623324c9c30306120ac24b3c39922011a8e36086a28f87116c3e1490789761554482c4a10099219e18e882890cb0774615485588da00da335c30f0cd511ce23983be907308bc4fe473384ba23c2387c70f12ce3762387c85504ae096c7ae468d8ae201322abc68d0d26155c5cc45db8bb60ba439945dd8056219409343a98b22043c2bd429985320a742cf42f38e1e0ea441c802705e512f62c785dd0979207e016860300221d24208881f10ce0fa240fc191140d106e1fa8907103d0bce2e4841a81c30bcc070488d911a0ac20b8c61902e1220e17488828527009c1494095800a0252105c011041512f601684bc87b317d41ec40bb8b7a02ea2a2c01d120904ae2a2812a90bb009442e4831873220c2451c25f1145216600a88588ee7003c3b9474f863e1d3a115c00f045524d625389348f3f0ccc2b1470f8aaa1e7a343c5930d0d09e62fe82788b7f16fc38741778c3205da35dc6bb0b6e1ada446c01d004613ac303888c932300a41738124931f059c1cc800b00b601a45ca498b8aa201324c4c61b0339260611a8a0092ff0a0c14e80b1050d13fe2fd84fe928b08bc4a2497b8b6a16dc32f49799a4a03ec69c497781aa118c53b49718b6a16dc32a45278b6a013429384aa92cf259c6fb496f8aa6047a4b5ce6d04b239524b3c2591bc5258e07e8d0c89b7156409242ab8556136a2eac22f0ba9257e2d9882e925f0d5c01f46d781fe331a2f0c5e1125e1b5a23bc5cf0bae11da4adc5910b5a013220bc6b119fe075c671436b891a0daa1f2c5ff0a620f92105c417046e156402d41ff83b6119c235820b03fe1e6a4abc2eb0a6a24824aac5db05d218043994921856213bc2758345124116ee015839705d624a42ff85bb0bdd0b1e16182c70095254e006884a928b08c468c493f893212440268557104124ee22d8b368c4f198c31349378096090c0fa819e88cb0b0c23241e78c16079a0b8c27500d6088c0b880ca926b009c5854933836224f40c449318006102e2f8840a925f07540f18e4c81770e5c1cc80bb095924b607f8e26925703f47e146b199a63c840ee8f068bc332c43588ca48b831784090454d8b8215347d2492780520b9c438492388ce0132146c3f50519248615a86bb0d7217e406648bd80020bc40a848718e660ac20bdc49102f520965458b9910e10d6e35d86b706b62092333c8bd039a199c38d491f8a6600ac48ac14709d505ce295809f8a0a013204ec09d02e6027a487c0fb19511a462f28690921b178c34846858bc61aec34282b090230fd440889c092171254223414180420502484c2d112c90ede2f88509077a0edc8524907962a0f3a482c52502660492481d06308da01a4480c5e5088d0636034818c91ff008c4434151824a054435d48f9890e1b3a475c96b0565239e2b7903691c716b42bd48dd891a23c2464c3f5155d231607d8e5a917f368c45ac0fb1b7122a607d8e54914f0b64464486d8b6621b42bc815d00da03142c8844690db16cc5b3407980da01e23aac0010c8f17fc29883ed89de13ac1f687550b5e163c2ee804c8b7717fc1f686bd0b760d6c323870c8abb)))) (q (q (ReplayFast.packedGroup 6 0xb4415882b5049e0b3c1bb838713260c2c191801d12b205843d549d7998e332c3c78ca293a701743a4847311330a7477843b78a120edc52083bd0b5a2262366c6eb0d9925a68218e24921702dc6624749936e1d22471c4850d9d1d2602e8ea31d4a11cc75486c111022bd433d82b709e20ac427582d1121511ce2848a41008211cc471446fa08638b21f4c01100421d24208846f07d124be2768561200d0ea61d484ea80bb01747578e9d053a3b4a448c0fd1c41017602e84e100bd192632483e88f433b146a189b512a636f236cc2b7055e0c5437385a98d361a7c4b985a912d1192624086ce80bb017c02e8ef707da3b9422a8ef7076a260c6668dc307361adc38e8d48821b121412c8a7280bb017c02e8e991d6a0e6c75b86491d620fd43a286c308ae36cc69c871d1976386c0f1810c8c933a640848649153234e44488cba8d7732ec6d986a787361c7435b8d3880bb017c35d82d1125e3a8c1be8cc50f423b740d881cf08aa260c1d18dbb07de01746a082bb085a08d41e4862d0db21a9a4d1c455130524f639b8cc68d77017c35d892f0f423b7422a83a3076a260c1f78cc51b760ac449982b7039e062c02e82351a8124be529805e82c3019c0b046e98dd23322448c00d11211aee35d805e9217145c3c648e587360ac44da82b70d6e4174472852891d3115c3a247f58a2e0fbc1e7432f85620ad4197832306ee0b3a3d0c02b0fe91d766648d450e3a36fa374c48511091aee5298ea28d6f115c52546819b72330438e8d3e8c9300143fa4559922e3ad2294cdbd1a861c7466344b9a0ba389a1bec1d503610c4608f84b902490bd601483108287180435b86bb0c92050a16bc3a509e21e840c442a38c020df2105c2b30562155c18a86e90dc5017e17a805e81af1b14375844d13ce1a02060c53b01ae16ea041c01d0bea00442088a090eba232c294820b0ab2242c04182a30242030416b4893802e0d42282c00f06a10bd607e8e2282eb0fdc41140b783aa06c449e88e4816b18040ba82f109de141435e405f816a3b9c2588eef016e0bd402f8eb306d3229c17385df04320ad202fc2f51dce02dc00783511dda3ba405a805f0bea27a202fcee7016a0bd405b800f06a213ac277858f06d2145433981b1039e017a05bcee7016a12c405a8ee709de13ac17a8eef1dd21e7c77680b71d66229c3b08990816f02dc76d8cc3080223a23cfc5f305922a2c159879f0aad164e2788031056e1b1a17acee7016a12c417a45058b622e1a258c4ef09d6141444942f59d423bbc05a8ee709d613c417a8eed13ee3ba202fc01d0736017c5c4864c86d302d477382d113450bd677380b509d613c405b8edb14823b3c2628ee8816b12c417384b10a2e02dc76d82b1056a02d44538ee904322674661421983de007c1b4892f038902d677382b1056e0ad412784b107363a8417a8ecf0b263ba440d8cc30022007c4b089d70bfa0b3c1bb8387076602d410c82848b270fac2f8850912aa164a17acea1056a0ac415b84b10a2e0bd47768ee91036330c00f895513ae3bbc2fe86c116563baa17ac2b1056e12c4774881b1986007c4cb8955016e3b6c77483f51dce0bd42c9c4ed0b26201a258c9d31dd23acc28b8ee709621cdc75089fb06a21e3477649fb801e259466149d39dce12c47748ee705a227ec5458eed016e3b6c28b82b113823b3c2fa801713a609ca4fdcee905a23acc75081d70f2a0ac24fcc27309e21b1a4fac01704e5194e1688042896314d477740b7816e3b3c7748ee70a6627d42f185ff1dde388c2588eed0ca63a844f4c01709d600c44e9c4f1056e19fa329cb130e2d12c677380b70cda3b3a05bc9f91dd23b9c4fd83ed0bf627a41ce839b09d613c43258cc30042003c005864d0ca2194c2aa89d307ce02dc25849e987da17fc2fd8eeb1dde13bc164856113d20aca4fdc5331dcd27e67508ee913ea180c14e8eb293ef1c5c71149f59dce0fb6299802b07d927ce3298b868b2716b42c9857a93df0b9c5454891872e22424f2c4f30cfd278628e878c91bb097446e495b8e3a34da3a6c5030491125e24b84ee8cc31204330425784ae0d3a1d4ce9d0022145c4f085230a5a13b41e783ef0e9a256c238846b0751278674e82731d563a9474e85170be21f3c44086c10cfa24f43c649dd936a36c24ecc9b71d4519b62998a40816b009444381f103e600444b0804b0cda0c2c05a415b82b61cb24ebc6670561274e2ac855500b5262e2d6898a920b121415d4901845a417a026c525009920861748601005221c23f7c8a91d7d1ad607d8e588a0b14bc5c3440d8d6a1fbc35e409f805614cc1f3843b081a16cc04f84ea899708a405f417b881a12440bd89cf09950f066738d0d03ae335a124c8210ae613b20fdc3330491020603480810ea2027426c84cf12020f02040c5010a0a13bc0fd836d0102132e2f283c087430efc1e284cb0741125624a890493a3274412e825b1e9127466ed82591bc9273e0008003088e17a41f4493f8b8a171c287490d8ae22912392c617088e1124249868c828f00ac0a385b3087514de29b85d882930524093468b8bea081a27fc4ff0e4a10ea222c023028d03e648684450d15011e15384d5011a011c07c49238046032a48ec02707cd242e01083e68ea31404346473f80f214de2f4874a8a571bac70845218dd639e2222c3390df1) (ReplayFast.packedGroup 6 0x86c02e82bb0573086c02f809300ba0ae41d486970bfe13a4455838b1b7217ac2f482cf00d61594660868112b200448628ecc875306a43178605075213a42b4838b1b86009c2f585e90a863b2c03585650016333400680111a92431476c454383ae09645dc89e30e910ea64ae83a9062a15a451c446f94720c541d4c1d715860ad215cc9b70437017c049805d1d463bc410d848505723ad43008ef70df612d215cc3c71de218bc0d4860503ae1e5409f421b81263b747518ef100ba11bc0eb805f0bfe3bdc6398dbb004e1bec2f585e3075201ac05b800b198a086c00881891c4a3b4415b82b9218a082c2a143a998e63b0c05b83a88a471fd477286031d7913a676f85ff1df912c677985fb1db911d675b86031dbd11be75a86031db91046114844d166d102e75a85fd1de50ede3d58eb90c063b821d4cbb904350b3e0eb8c730bd63b0412c8bb913c61a0215dc603122d0a7e04985588437331410d8dba838f024c4ec41158126257477840938962017c02e82cf0752024c7728ebd0bfa156a049c3a9059e024c15d805d00be071c1db8473081627a414f84110bfa045214fc5e30bd611bc14f8011177209cc47986bb09e22564368446f9946410c66541158802045457b8efe881711cc16782bb0126017402f840b0bfa11d2205c1e3039e178c2f586050816004413984f108de0a7c47986d112b2233c35d446f9c421c5c771440b99821ba4129886e876f3abc76685fd1daa0ece242888504a606fe2ef81bf10dd071e2f186850f563ac477081c70806078c27487a0838f1adc69f85eb038e330459a800d0cd63b021d4c2cf0576024c02e805f0c060ea4757847302823aec2378cba8753180c2f183a91976100c0f184e90eb90ea630185fb1d72008435388991b662cd475642cf81260a7415dceab00be024c02e82bb1d3e0ea474c85fd1d4e21fc242880b1d3a11cc75486a3022a22141688cb904a60ac412783b3059d0ea615d8e9f1d56017c049805d0bd60edc74e84731d521b0434e8cb9075213c4440867a876f415c243869d1b62170c4ad8cb885773aac049805d0bf63a9c43f82bb1d3a11cc75486c10d462cac16885170562093c275845d059e00ac43b8501013d0aee02e85fb1d4e180c74c805f01260aec6d88803153232e215dc4890e65024e02e82bb0c023adc2ff80931da63a941db852308150aee02e82bb1d6e17f477c805f0c063b7c2428efd01263b4c7138ea508e63bec4428253208614a60e7886e8577017415d85fb01263b4c02f8ea508e6264c20542bb8352017430280931da63a940a0840a8127017c752805d0bd6024c2fe8eb705763b1405b86b7198e05846a142bb9d6e2394168837d108e206a049cea500ba017c2588ef90bd63bf40498eb70c063b7c44184851d8a0aec3b588ed0a51024e77c85eb0352181404980b70d6e331c6a180210c91024e7628259012602dc2ed41158802045244cc5eb0d6e192469c4883890a0aec6a1876b00ce425c663481b9b7a331c38e86b71a85200e4a986b71a6d1fd630085ff1d611eae2fe85fb1d611e8616b8ee28ebb0b5c75d47499a92254c66646d9890216ee40183a4853f178c2f5829f002209cc47984f10b761b4438e8d210e2e351a368cd990e2e370214fc5e3199633346518c830572005414f46bb8bc63b2c75f8ec91c3a0ae433f84f1103609cc0088cbc8d0b0fd42f586b7098a13c436184eb0a2e26744f8875d0bfa1aea30fc457074d176e3d08cc68b87115c20d403f807e089a2adc4e51e010d1616182df85b60ac20e3c5eb038d086e38e8d40838f1adc3404143a03a13c449740f7872a0ba40e3801f132e07340e585c3028609ac16f821b01ee0abc30f88830b8e1c320e3c2e90bb60ac415a835b000a00041868345064226b40e383050bca42941e284d10ab61082335c06712c1080e33582028ca709ac4d682b4881f0b9c20740b58a6a02d2324c06716b116ee6a4871d1b8516c628b865280bb249c02e44e5890a29ba02ec05d09ca156229dc3950be2423a02ec05d0a75110e1f58931088510362d8840c8a47264c02f440b816e331a1dbc5f1081601045208011076e14b429184210ba215ea25cc06b20550d6e1ad82b480bb01744db80fd027e0adc25c45a98ad2208c21783c918c114ee27288991d450306060853b05d61a142dd44e580ba12c629a84b0877f0554276405d877e15641df8e9900ba11cc23acebb1d6e11d475e441188de3aec2f8841088eb386c15c847488df3adc0f190431c3510461db87f514810efe1df8eab00ba10447818efd03ae11ba208c47313723bda1dfc7ab09ba05743a4805d00be139420886490ad216a4008895d03ae015c226897101fa2bdc71083ef0a3a26841df45a983fa3304665893d198e14740eb85a92045192601781d503fa1b62208c74900be01743d584e50da2275c20880210c911b463a4805f00ba1eac26e815d09ca00bc0ea81fd0ad20df41688189056e00ac1578649062a1b44373869b12e51b662b4837d05a21b640c444e593a602dc2b48969002217c44fb851d079e277c27249f7853a3b7a4e9c5f107d202dc4b4c0fd19451eae3a4805d13a61eac7788ef503ae25a23d5c39500be02dc1f689d700221eac39b899293d338848218ee2932700441ca8edf1c4e3bec4c989e7833236f24c9c71d12b2350c81e8ec48f57)) (q (ReplayFast.packedGroup 6 0x1ddc0a38b87082a05ac28584050a0a40dc07d8e6b1c6616847364291884a0a4421dc1470a66000c013843b09d60a4e2858b86852314cc27785610006254c0a082910525124607d8e5088df13bc3cf86d8887f229c1708972884715bc82844158006009c03588bd09de13ac2c7845d0af60f9c29790190a150f9611782be876303ec717429981f6024a0fac0fb1c8504860098816813f08c482f407583ea41ca00cc4fb0fe1000e001809f0032181c03a8533005610ec09084eb0f3e15c428a4075813e006400185ff0a621d5403a84eb06a215c414c8b4d0ab908b61f385730829060644288f11f91027e001809f0302000a0b9c0fb00bd052627d867a8007000c00c8147000500660b9817b0e2610ea001c003029200646ea8dc90a62191c27580211b9e13c43258c968033124411681a90032037c141800302920ec42ff85310eaa191c03a84eb000a00842b8857309e207f4397829907ca2d341f7842309b2022404e884304960e943878910876325c46e1422d9002000c0a4808b1bc1052600c8003078e0524374822d07620b6618082d90ff50ec66e385991b6108b60018149078e00643748a751b8a180c1d841498032000c0a4849101be10fc6df8deb016e328427482bf045a347221fc0b7087e24042cc8d1709d2325221fc43b0ac211bc6f441498032000c21f80df06021fec0a483150ac228e46ef443f81be10fc0458dde887f10fc2d88a390ac213bc28b804305a21a5e15882b7203516c618a831d056a36cc16889ab052110fe6eb8603005a0ec614885b110e1000e1d8882d0006200421f84911e3110fe3848eaa800720b41d880190c0e0f1c001849120ee23dc36840038032037c303882d0d2e16ec0d4839704ba1bec299802b0876124400181210506002c45d88d9087e1a3450283e70156136441b482d8762022c74c83b10032022c06f8f110922219c7824709863a41ea23cc6fb04b611e21d8c3b1003214cc015843b09d613c400183a5117a0fbc21f83e68b7720b442f87088763022c00c83b109230064015800310990ec606f870f0762083c4da8413863a3aba1d8cf450d2a3e0a16cc3150ac228e20a4c02d0c0621c416c830104d6070a00cc847029214cc400843b0522158400c8f331b9a3cd47858a390762416a1f6c093067b03ec71b40198a660a440a480191ede0a747f840198876158429982911002052400c8e0b1bb611bc70340198c0e41dc168853309d613c4148802b0292006422e85ba8033416c7ab400380060fb42f482090ae615c400085330b8222ec346833d0032124420948d38f563a9a3fcc56f0feb0c7452a46d989de27cc27543b9890227aa0c0c3b90301145645d85148aab069446981a6829305244c983b986a20b2400782b30876257c48f41818a6600ac275864d0ca215541dc83e6813f06040158533002e0504277809f04e519b624487f8829320043368847029237546e88dcf005614cc21d84eb0ac213c451c831505660adc33f8dd314821b646e441498cda211c4ae8397135a14cc015843b09d615844c98a410a0637e40a487f51bd90526303814902c2431468f49ad8cda211c4c9853309d613c421d8561148200ac4ae86d91bea11bc6fb49a181f63902336c99312ba211c33689a10a6600ac21d84eb0ac213c41c586d91e452686299802b087613ac2b084f107161b6449981d71f8d265e1cb85fb20d5264e4c98425028d264e30384058a6600ac202812092bb022c4ae497383261d3c025497181f636ba4b4ceaf12c303ec722495d884a14cc01583ed087613ac2fd856109e225740a3c53309d610ec5c38141028d1b6636c842e86f70adc018409f86f6140404f814892bb10bc24083e707de0e946ec838b1eb9256e009835089ff115c06d43b98a6613fa14cc0df077102f615380bc8103005404040f98bc603e20a3c533028d0a561c0829883cf0a540f3417d88ce05f2135c26b135903ce26c80f285e71554179450b8b5a142a04ac0010129013e00a804e87b70e5c1ed48bd8736002a3fdc61b0ff51d7e1cd908882f7119c0bd40bb899e02ea3adc6011179012630c804889af15bc253c31d14710a4e575842c8117180c49340498bf60e5c14984a7126a01ac13a80270ebe032c11184d70092022c3ad493d858e0ac2498cd630e3a33ba475c8eb072a3ed2209c41307cd16862d08e54925f35ac38e8cf6922f03f4656490781fa32a2271c42f09c60f42476c0fd1ccd23ae682871d1afd23961ca906691330e54468488381fa395a440c0fd1cb121de1fb8812908f17ec1f6481b81f6399a405c4cd0959200e07d8e7a8feb38542d08e1689eb13d42798e80875303fc1d447ab81f638f23d0c0fb1c691e5607d8e308ebb00ac4b34171804605c23a4c0fd1a411cce200861282e3128c0b88036882b105404446e99b96037c6e846d19e2a037c78b46bb87ee0112342c2590d0a4032353c0fb1c711a161d8820e8d0303ec693466b83aa1dac1fb80ac886b25fc111419d889a00da027c66b0bc610d400a846d033a013c03b466b80d2178c21a9063033a037448345db81f63a122e1c5c908fd156e010899a8a870adc475452390023e52274c01d13350ea607d8e72859f03ec72b42bb81f639d215cc06b04ea120a10dc2b90436238c02f42b980be18bc049805d0572148c34b82bb115618144928a388577) (q (ReplayFast.packedGroup 6 0x11c0dec06b04da0b9c4378329118e17a418481bc808f022c023422d894a251a023c0470a5206a41d4822c8a53011c0d48529081623140d480470a52102c0e088030ac6172c0e787848ac704dc562440b8436102c02e4529808e14a42fe853381fe0172294c04701fe086c4c6450b8b2215d21f2c0e7001a0162023c02512aa20fc02385290a1614cc7c683e51db914ce41f80470a6603f473b4533910614cc1d48ee48a6714cc4484529907e011c27382e7056a0ac412782b70646062413b85288abb03fc772427b87523b72023c5fd00da128c13d8047006d15166568e751292395a166c5d10bae143a0e4c2cd0d25011e01280cb008e0722250c57900da17242508b28894b10ac001862f094a051a29ac021070514ce2b684a68a5f180c17387ff116e2daa289c01f1335142e2738532875b01ac013861b093a01e42ec844b10e6247428583ad109d139e46984a5894a0cf40c7842b12ae1fec1808561062a28e429744a589ca10aa235c469094905f61cd853081cb0054072404d8be214240208a41121a05f42b9804c888b13cc3f843b190e61e6a1acc61b00de0dd41c0828707250bc652a86210d89063e469818f08dd0a8e29a82f1054620cc2b1418f8856063c21282f3890a27ac049418f867a063c222871503e30b9c2ae82b4831f063c21581f10d0a0bca0f8c06d003a249c17385df04120ad42a281f1065e0b0c1638571092a1c6c1ac8512842712343b5418f867a084c2158957031e0ec4222c46b1d32219c6e243b180520b9c303872d1112047c2928134831f063c1d888771971063e036892705ce177c10482b5049e0cbc161818f0ae20c8c07c835909ce11122b1c5350eb5084e1098a5c8a771c746a743ed81fe071a109c53b07da084c3d580928a770fb479c894707db14ec272853b04260fb22aec31510510546300802905e214d40a8453b84261de410d45378dd618a21adc2b10a6e0d6a1d8c5990761084e1e38425042600d2258c48d1645084e109842b896207021f5ca1d04a614a2109c3a107d6084c3ca831d13420afc1188d51085628e42b08040874301a41d0442b9aa2354c37d842a87d7255417483eb065d084e7528ea70cc63a6c2dd887f1d560dac6d880250276221c65c824b0fba10044ea8213134d00d601a81468a6f0adc35f867c8a6738d407e8f2a828f1e8474f4035806a051c19e4405880a3cc20a3c4b1028d14c6036902a8a5f390407d8eaa896303f44e144158c2e01a42be83fb0e9a1a320a3c41505e6051c0e084b11022296a258ce9d20ae106c240844d07be00dc4ee8e9a841f175415f4147828e11bc107813b08d726d438a420f828e11bc0e089b5041e119e03980370ae6119c23587510acd083e30b8c97080207741078af709623752107c6170d3a083a0a3c147073201bc468414783820c043fd83150ac229540a387fb06020c7c0b88801134214bc28485f11482158c403452f8d3a33720a3c7fb0ac20c0418a839d073232e40a390910d3a3aaa258c5f90cc20f32237c7951d35083e6e9853b1ba900d601a820f0809117607f805e880b03f471b420f806a24e401a8947006a28941798035080a083c51b859907ea1dfc70c420f88ba01a412c8205041e417c18e87dc880b0bcc01a840508de12c430d806d0a5d11be237806f0c3614be41e8a36880b1014008839911ae10ee0379060880b101421d4515889a1b1226cc0fd108912c67898e3107ea1dfa237cf130c6e371a22ec89904b2278c21dc0fd1949101620081dd143900d601a833d867a017a01ac2f3006a3cac74f8f2d080a255c79744058b320b6478a43a188da005404083a1120500d601a81c0876f0e6483041c18ef23a8a01ac2f311a6101421d83b7006a10140e08db104ba278c65c8011117a1a1441d41c1876e00d40e08011109a11720e0c3b7038201bc22e41c1873207040054405882a0e641db806d001600d409d81c1880a070465c4405842e070620081c0842f03ec65241c183ba070201ac3b7042e234c01a843a87cf18142f7403587ce10140378801006a11763428794880b266c4008405006b36c401a8eaa87cf07f420e88010b760f9c64b848d20ae334a10bc8d3042e10565358ea4842f0edc03682171336101474e87af1a6d10164ab8a5b07ea0aac3ca8259134a0d3c6aa42ab8c36011210bc3b700da10744ab85bb042e100435442178cc6085c37d89a5157e094c155859d0195085e3318cdf1e4e077410b43b7880a0fac01183b71ba23d0437589b5082a3c5a1dbc3b70877373c246825d110a200479f43b7803a07f440083b711ba325a1dbc5bb080207741db89510426198c4be441586021d043fd44058046101420a801d19b51056202801d192e2004246825d110a337a202c02f03fa107440085bb07ce3cf46e78f3f006b123401a43e7880207744a883b70d3a3d0a1dbc3b704ba278a1dbc6fb1ba90bce1d88e98852703fc116429180060f1c02e821b096108b602e821b076d05ae10d8ef2828f29543e7414188ae015a001c003004e14cc2758141093a14dc0b582f307cd050621d853309d613c40a38003004e050422e805f07ce0fbc1d2881a82d714cc0018027093a1cfc1168536828f000c0138533084a13bc275816b028e0a4a0b5c16b0a66109400180270c8e0504237809282d714cc27584ef0ac210941488003004e) (ReplayFast.packedGroup 6 0xc1cd837902aa03ac10190ab095218742f7860505ca14b449044a984fa12a4383865a89c7012c1218074897717d425ac031056e27e2258c2e3056912964408f968283050472c449f9cae037c72f449989f60e9a23ac1411d010f061fa83c087030e0419887a6886f06646f14159834610240ac8058886b0e6c847440d90ee204467b440b890e12247dc43e58d763b720cfc121047e019c17685e5033e02c411182b1060624dc0da43c38b8e16b420642a185423e321e0c3f719ed09b622a826c877700744c743b39f2e2c6470243ad8486068a1d0c6bf22110e2e13e8169018d0e0e129827d04d206bc02581cf081103ae032847101d50dae7ed8c731bf9086e10d8cc8866b086c76342f5925e37a2154c2630cb50a8606f8fa2852717d463981cf052306940d182b70452035a137c5f5163109ae00183ac844f0e745754213808e0f02101c003054107262f981c883e7000c1d0408188da02020e2c01b07c9070e1cc8530837f139c79641799e1a011e023801082b705e4889413980ce10d207bc7fb0602158436540778e2a04e403b80f7028e3caa0a7c6c115ea041c33d41478652037c3bc8290827303dc512822d01be0fb209bc01d109903de00883c7016601dc3bc81c680ef000c03b814681cb127c3cd40b3884a00d203bc0110006066401a401181660044072802905ce03dc79580770bf621c207bc01101ca000c2ce40e5802215d2059c4dd0ada01de0088329002208b200fc4e70af50046008860705ce093c15a801f05ce222432981be8067000c291401f86460d5c0df4011803e00cc0088e0500520b9c05980e500ee383a072c8210766384a059c01100660b9c0148dfd0c0621c2008c56d0166004400f803301ca121c4f5843681cb3fac24690571fd103060608fee816700cc00f80b3011600a417380e500ee3f6a072c8af071502ce0458fd0806700cc00f82a88067080c00fc56d003e039401980b281cb007c00880e501ee04dc2e58926826f0e741b588cf1b1a01a42898d0f1d0e12943c482f51ff503de072801f002203dc0198fa281ef123401990571f4100ce30d803281cb250c137801f0a5e3e3200fc56d003e1aca019c02905ce0c042ef826b00660c240e2401f9042089c00f80ff01fa1e8c28e8e2c803f20840e1855d1286070c00f82e705ea177c15a82c3110600ce173802900de228413583050389007e0e1801103520b9c07f892705620adc77189e508e900462b681390022007c6f98033078e0a244108fbd090e3f047e286fb1f7a22940ae82928067004409c801f1be620840198fc10bfa00a41738279029e072c49e81cf1f86410c73440339f8a00cc1b58f80806712347e2806f1142186c4428253042621bc1c981f319f9007e4df8011827200cc1c1856d003e0044059c9431bcd004600f8011016617fc4cc88f28167007c19a84e9139603ec3108e5a803f007c008815b0166383c6dd8137109a3812059c3c702b603dc00881a90166102c4cc80fb01c90e0e2b68033027209bc2ef82b7203633d47d182451f410cd677988391d850a4e51a8af90a2e16fc396426f85ce177c15a81bf04d70b9c014826b06160c42019c56d0065056e00f873d109209bc30c82e103e60c7c19a82b2806700cc09c815b07760e0c14943bb870603f447c85f08707007c25d80ff0a2216520adc139055200cc059c01f070500ce2b68821006604e4059815b0776385c4718e0a87770eec47c88391fe50eee7d78f9f091a138a149c0fd0ba9056e0ad89431bd6238c6f2415b8a3a056c42987a31fe22524685415b8a3a214c5578cf308023e62059c03302720a4c1dd80fd1cc63a543d1825b091a145c0ad80b285270a4c01983bb805212ec4218594852700cc09c80fd096232cc74689491cbd00ce09c83c701ee04e41e3829300660aa607f8436852704e407e80ff044e38b428e87a3155e324c2008da8844f03f40ecc0ff1c5103de300885d01ed04e609c808b0afd00ce0378032827315b409c40778bfa21c2019c26f0c32089c19080330c8a17f403b82510552228c37983ba8273208409c81d905263f6c7ec8fd11fbe1bec24484b48527080c09cc1d9100a04e414985950a261e4a149c13905263f647c689491a090a4e09c80fd0a8904e6037839904be0f0c03b8d7f1fb204e4682425f81fe22420ecc52f038607641018fc11f7a22941c5420383520a4a0ecc02d0c061ffc173899904be0c442c2881f0405070e297802d0c06070c0ec849916ce0b9c44486528c4327f474345ff9f2e20e47f545f19cb220e473f40e591e603922ecc6eb0c4d17566d288e31b55172e3008ffd0c6e3fe2072c0e51cf516c623186c481cb0394741450988b6260a252c6bb1f81084e2468213079a10047df404f8bd2013a21bc1a900ba017c049821b0bfa102c47c8dbe848b10040f18a1c81cb12c473f4095872a039203bc61b00d2005423689890976025403b86690ea2133c04e40958c3601a41cc846d13120f0c25d8077012a16bc122407d846a118c03e43bd83c6100c3a9434f84b60d3a151c4a51c7902d601282a302fa02d219cca5109dd01062f885090082290421b8807077a1bd419c854f06fe1b5434845a1856e1f5a2cec56d0af71294796457589ce15b62fe89268acf1214470456381f63bca294c0fb1de90ca62528f3884db33c421e8f8e808f))))) (q (q (q (ReplayFast.packedGroup 6 0x361a019c267017a17d400b803301ba017c01882b706a20e6c4fc81990972370206ec0dd04e500ce13380bd002e17d401882b704e613c41a880330d8e3b244da817d1b8100ce1338033017a04b400b83511a8e3b2402f82ab8462116c3168b170dba10b2133c0bd0bea005c13982670556037603787fb087203743a842ab825a02f400b8351006603ec73080af1a6909b600b84b481a7034c15f4267806602f400b8351025a03ec69a84231d0104b605e811d802e12ea05ec003023a04b47108ecd006634fc05e8cc10a0a006477140bd825a000c08e80bd04da017c18087fb0466186c18a856114aa3b8c54585f3059222543af879f0d5a099a136c12d0006047476680331a7e115c21e8ede825b047405e8033073604b400789590a0a09b421d82aa859f0b0402542ab85ca017c16783f513cd09b66db8ed7033209b2096c11d017a000c096881506ae01bc1554357800604b408e8815006602f4167838105cb017c1728d46859f19c4167412d823a02f465f8ed308020d5c76b82c90e9e1bd41d0812c86af047405e867104da1094167ca510db109b607b805e823b000c08e80bd04da29b4001839b001e00cc35780fb09fe10ec738426d8006047405e82cf01f632b473c826d1ce90b3e01980030ce2107453680fb1a5632b473a840303ba13fc73883010ff608cc3438521129d047608e80bd07360b3c00789590a0a03ec6d6801d109a066474042cf823a02f416780fb06ae0e0654585f305921d3c37a89570aad0d5e0198d350f5e3a3a167c0fb1cd639bc655826d92122a2a0a9c5471969047605e81530736003c21d8033023a09b407d82cf1a59047605e81530736003c4ac80fb1b42066408e420d80960c842584153806602f40a9826d01f6083407b82cf8f5e39f2136c4250ce203ec36c851709fe27046984153817a054c21286710db2145c07d8cab133a39aa106cc811a5a01bc30d86ba82a703ec08ec0f71ccd02f60198003023a003c28280bd04da34ec7608e1d1d7e3b141fa84971382145c275864d0ca2163c33988bb02a608341dd805e841b109422b8477041909b605e8003059e09b405e80fb10223972136c8a9017b04740078003017a09b41ab805f02ce26d46dc435780063b342828ee31c4213ec019861f1a7d09b608e8505017a09b4007835700be059c4da8dc086af04742828033017a09b46a38ed705cb115c3a28efa84db047405e826d00660b9402f800f02ce26d440983f51b790b9647782e48677115c24c42e594f23482136c00f04da017c0b389b51b6d09b601988ef1a7902f608e80bd04da00cc001800f01f634ac27f8e7102ce26d46d140bd823a003c01980bd05ca03ec40989b507ea36a435b81671cf90b9607d88111a61083643d81031159072604f8e76823b000c08e81c91d823afc43b8cbc8393047400182cf041a04760198003023a0b9469f8ecd06763b8c54582c905660d541918333039213c43f8433b8006388427d80330fe234fa172c11d0066000c18e80fb162e34aa138c0fb195909b60018a6c823b0474136827110ee06ac66542718d0a00cc43b8ca31906332424c8813136a113422b8ae3006e017a136c11d04da06ac76b426d823a09b43428ed484db00cc69e88ef046226d402f86c5033a36da08ec11d017906ae54582c905a20b8c1598323066219bc0d5420d915203ec43b8ca8840703ec73c411d806603ec18e8877041a08c464040bd806603ec69480af863a2c5a04ac24d151e068a019c013015e17d401882c505820654019823f00ce1a2c04a87f3007a0a9c0258701064209c410f4033802602bc2fa8031056e020405e835111fe09cc2788003023a3e4c019867f1f1d047613680fb1b6a066402f40af802606a40578069023a067c180823f11361b7c16083210676098c14a8286823b02bc27480bd00260d4400187ef081a0472057c39b015e05841cd80af000602f438e820305ca3e2c4738ec085cb02f440983f50edd09b672c81991b3d047672b8f9319e219947c740af802604740cf823f00ce0b1445e859f032a02bc398411d800602f41cd8013205a080c206811c8407000c7be84371efd04761368f8a817b02f404084e9023905561ab84e28103004c2fa8080823b06a410280bd0026259c034815505ca033c15a82b305b60474162824309d6065405184f1089a0e9c4da820285cb004c05e8967000605541a8806906ea0de417181950e022234114851705ca26d40748643079d0b964d48202819f0c8c1bf80ce8103020413941558026070c05e40cf86460b141c040bd8736055438e80bd00260d4400186d90a2e033c17289b51b720c741df42e5936a270417280fb1b79033e4da80ce877f36e470089af1bf50b964e08da8819f37c40678db68407368407d8db6832b1dd41df4155802602f41a880eb02aa000c4da88be82ab1b6428b89b5079e2b8c07d8da110ee324a075c06500260e6c81540e981d216046f740e99bde37fc3258c9a817b004c05e839b0e3a0d442fa84bb1632370470480cf8ade0c740ca842c817b081400985f500620b0416282730a0212f40d480e901d6012c12180bf054e181c2cf80bd000a11c41018a57019e2452075c1a90bea004c0188379151e02fc11482e314560ad2074c0130bea00c416082c500ca03ac025824301d2167a075c0130bea00c416282730a02) (ReplayFast.packedGroup 6 0x2540698a8b05660b4418a8b1701be4034699409581a6015416485f300ae0d4454582b3062a02540078183017239dc73a8865108902e6212900f19660304746409581720aca02ac057012a003c02a80df01a6059c4da8dab0b32366202ac0d300aa0254007808500ae059c4da8da11b4636b441a8da880ab025406985f5001e015c02a8b1902f6027e007816680ab00cc04a80d3010a015c02a85f5001e2c6417240558bea003c036801b00e6128c23e8879214a16cc064805500a6056204ac08500ae025406980cf01d2054c0ec809f039213cc0ba905f074e120431180bc813f027c69441d981be39b46d58cb312ee34ca0a9c49d02a603fc70f81750393027c69a417589e60e941d383ef089a273a0a9c0df03b103a642780ff136a3662067c057010a02540698017109e03fc7158017019e0a4c6cc40cf81be38a204ac0d3012a005c04280cf02ea07240a9896b0f3a387a067c08501a6025402b8033002e05d40678e65088a39e2067c01702ea000406780e902a711140a940e984ae3682067c61700e600dc068859110da128204ac1a9012a0acc1588355019d025604282b7012a03a42fa80fd0d0a080a0bacd351a5234ac0ba8c8084073a4c73684f30d8e3a4a074c085012a03a407e8b1902f720646d540e98386015a04ac08500ae00cc04a85f5136a05ec07480fd1a2a324c2a38da082f701cc01b859108fe17242bc409580ae034c16281a9012a0de419182b505a2070c58c8c9312ca36a2069c0fd010b06ac04240b986aa20c42ab83330645021605c805702f6004c019808506ae02142ad808501be0e0c01982fe810b004c01980d31d1239cc042803304a902163758069195e1dac35d83b5090217a430b844d010a3a1c2b0900d0dc20b441ad8e8a81a7004c0698069076d034e019842501a505ee019805702f6037c1018e870b323892101c057040600cc02b817b01be0cec697809f1d0d0cee019805702f6037c05c852905ff13ec1c0864b05ab03ec778417b80ae05ec019800f040609560b389b51b4d080e007803301f6059c4da8dba82f700cc05c82550066080c0bd80190a8e344212acd2f195e151c73942039fba00646bf417b9b1e1e2464540d3873a0eec7fb8d1101823f7205cc05701a602e42ad80331392050603480130bea418c0bd83db009e11b442c84310e96106205cc0d30026015c01980871f6a02e40198167136a37ca05cc033084a33f40608fbe810f004c1cc80330bea418c0c68859127e10c42e888570b360db404384b301722a02069c0d3001e015c01982031d1239a469785f50281080e01980d3138e015c01985f5001e206410188310ac5080e2fa800f02762c647088e130a56053c70640d380ae00cc06982030066271c2fa8017163203ec4278dba81a7015c01980d304073a247348d2f0bea005c0a0cb190462369c362905f089a00dc74340d381a600cc13d40d38066015c0698425006603ec0608ef081a703ec66240c1880207744f1869d133a26cc4b288650e660f3430a803b0072095426385a305fe123c16a872b0f05015e0198057094a030402b80d304060d44009833b0282349a19dc0fd0407015c01980d306a2003c5458cf505a225947d040d380ae034c2e680fd01a5043621b810c81a7015c01980c11cb629e47d240c18066015c10189bc80af015c54582d1018208a4337889481830b2451582b280af0ecc1d080131096015c19d89b51b49015e06084e10182080c07e856900ae387c18e80d28743030421683a1085a1034060442d8766030421680fd086e11d469a443789e60e941f785690d9e00ac5468c60885b030410180fd0ad2414469443b38182080c1d9842d067639c474088351cf910b610180c1076623b2206c20311d90ece27089be874313d419d87f11a590cee07e80c0821b15a486285a91a550306086833b002600cc06083579c4a1c244258da68183080c086833b06ae00cc1d08fed1fd2004c01980c1109620ac2a18e0487430d5c53c8383806614a21c0cd0f0b3233121abc03313910cee019833b1fda00cc1ab433b840600cc19d8fbd1cf613ec01987f11b110cee1018033067629e41d0433b80660e02086c03304060cec0868fbd1fa23fb473d84fb074a0fd47f4410d80660ecc7398e69021a3a1c742801300660fd482b8a990d8612046578da700ca006c8248b1f07060efe1608440876700cc1d98fc31fba00cc4068ff6876729e41d943bb89f60e94404826f1a190ece01989c6867700cc101833b1f7a3fb46c480191cf50e8669788ef1d110d5e1558d8e867700cc101833b1ce634bc1ab8e68867700cc19d8fc31fba363c4748ff6867700cc19d83a107010cee6c5833b1f7d0e8624c828d08ae35fa1c0c2ab1ae50d5e4748e8484df3f643c48fbe8407080c4dd820304cf00cc4e6420384ce080c00b839504de03f481682e581fe366216fd02d1925099e00b8351040600cc16f8267072a005c81642df80660b7c74487f91c490b7e00b826f006603ec47f8dba8407005c1a88033040609664dd89cc840700cc101805f01fe200a101c20304b223bc358425988460962101c20301fe1d22133c0170bea0eca12cc8ef1de9080e6c787f91a81043e49f810f078905f616082de825b1bac0a740bd84b218f2019c033017a005c2fa8031056e0d4400189f904063b8a06ecd810cfe)) (q (ReplayFast.packedGroup 6 0x13408c80e481f300641f640e9838e006435340e58032071c00c8778809b03944ab8041009902ce30b8073094600dc2be85730ae20d4c385850309d6262c07c404d91aa00640d480b300320a64719404188e6010402640e58736039409080e9021a1c740a0410d827a03a600c82051e4a03a40398561021904860728119003204ec102832f05a2048423380b7026d048642a81f281cb048446a80e48283233c6bc8d290f1e35d209ec0b71a021e6465540e58032039404941218736048438e80190126006407d820e82430064102832f05a2048447f837d0032024c00c80fb1c7e38dc4778d228243006404988d5024104de467900d191d048600c82168233109400c810f835200d2086c7f51d3903a60c78f1a81cb006478e87f91e49035600980d30be6090c40784e280eb090c03a828081a707dc16540cf801e04da060c57301c902f600b84b881730e6c25c40ad89d232a2042c0231501020e032879680f7158419c404f809e343202ac0130759013e7fb826f1d09006600c804f05920acc18f813f007b0b241598a8b0be6155c0fd86f90b9e2092019c5db1de100ae4df89c88033013c019802b007a179c04a808300de0154461801880ab01bc2f385e50bc61d1c19380ad010900f6027807b001e00f409b8054807b013c03d800f047e019c1c282070e9e17b42cf803d0c9101ee015804f0066025404180b90033006407f80fd1c5611146904019803203ec7448d2f195e369c06a846300f604f417840199a82389400c8ef48173013c041861b00de00ac019826b010a09ac30d80ad80de03f407f8ca30d763882042c08501f632bc35d8e72810b0f946624083809e025402ac02b0066015407e80ff1c56043402f405580aa03ec02bce7b09fe34ba02ac05f1c4a29e477a402b8056003c02a85e7009e00cc2fa80830876015a041c5e5001e08fc03382ed0aee067c2cf8223058203bc38d4057914a015a02ac02b001e013c09b802b077e013c02a82070e9e073c2718321036e087a02ac02b00660154452803300af26fc6b990511f790156019804f001e043c0428055077e1dcc05680050106021c2e0813311960c6405f8409042a015a056c00f072a4182042c3bf0ee6003c01882c500960c8438f4055801e013c1ca89588057021401585f5137d00ae0158017137e0212015c055010a26fc02781f900560844180402b809e07e411c874f00660464190804b05820694430830f03f208e43a7804b058207fc0e1802b02461fdc2de879a812b004c11f80670e9e02542f287110446067c14a82ce812b019c3a7823f002610cc103859f054e012c1908ae9043d015604289bf009e06a42fa80950066013c2fa8017021e02e447d80bf03522a3c1bc81cf08b20e5402a81b105a212e40b785dc80ab00cc2fa8017021e02e447d81a9017e2a3c1bc804f053601543868459015a073c1ca81b105a212e40b78123023e021c10085e907a500ae11c823d002e17d41ca8929055e0854827902b005605bc0438122817308a407e80ff1a4238ac3fe805e815b1d9c09a83710789021e318838f214902160278033010a021c11f81f9113602f467e4087810a00cc4e48033009e17d40ed844d03f208a405680b90352005c04340b98066013c0fc82390452076c226874f0c360b0402583210232094c42089e31b16253470640ad8d8a3442042c04f006602147e18cfd015a02e405ec25313c63efa05cc21f062a229452a40ad9f7a35cc4529050810b17d402781a9010a025604a8120810b00cc04280170bea0e5402781a9015a163447d855504520c0c05c802b209e0aba056c0330bea005c0878085072a013c0d482c1015a02fc0e78a8f06f20a6c02a80bd060a088403582ad105e17741b540bd83620b4415a821d001640ac015836a80ab17d430c8054815b013c16282c1015902e67e88fdd0ffa35fa02ac221132e0152056c2390419021600b85f503520214043c58d0aaa0c0c15840858066013c0d48095010a021a04ac2c5002e17d4103823f00ce2a3c153859e810f021c04a8fe91b16159c7fa4095880207744f189650e6626741e6803b05a2145c0568635025222cc70740879a12322c2b38d0e810b0b041628033078e005c2fa804f07121864131810f00aa088411c80578962012a02ac5f5072a424416082c504c6186400b832110d6012c11c8223017e01ac543865b032212b2027c1ab00ae021c034801307324184027803300aa15340428e551952192c72e40878066013c02a854d010a349c3f88e54810b03f40424055810a03f400b8055009e015c1cc8e611cbe0a4c2988d9e810b013c1334055809e015c1cc862f0c2e01540098069031a021424f8e550d764184654408581fa013c02b8055031a00cc2a6862f05423e041d283f51f41015602780550b9a03f402ac033009e35a402a854d0fe23e0202ac04f00ae00cc72d85f510623e9c7d08fa50e42053a027c05500260d4402b804f00aa004c3ae404f80ae015403480130732418402b808500aa025407e8399009e004c01989b5010e39dc65688651ce9021e16f83f7074a40b423d404f80aa015c009808501fa013c043409580ae0154042804f01fa025400989b501721d646d1819d074d02e630b806907321aec16f40958026021e1cc89b5205a3682027c0330bea013c04383e90281015602b80550592) (q (ReplayFast.packedGroup 6 0xe6c1ca887d09f21faa077c39b000e0e5c00480c90c1216d429e403f807e007416d81c5056100fe00485ed01de0ad415982e3042e00fc1124217873217ac02e80ff04320e642f5821f00b903be10c83990bd601740778217043f009c1cd88c481df00240068321063e012c077821d8476167a0e2c30b0612071210cc3990bd6086402e4083866e020a10cc39b03ca06aa10bc3990bd614ca108c00700120d741af80c6841f0e6c1cb839905121cd43e341e58bce17ac1158046825f0bec521812f06de0792045c01106d2022c2bf80110422208413c89ef0406083c7098c9d1c1a383c20089ec84232084045857f002227bc101820f1c2632747068da7080226743c48af70a2e37cc0e78991017e1634445886e841f152428e80fd192626746d442018bea0802103c4f70d99080600b829080fb08d403e41ff840207ec0ff801900ee02dc14e8c9e83ff081c10081fb003201dc0ff84430406410c14e8da8840f08040fd801900ee075c3644201802207fc00b85f5006209cc27882b7040e1b1c10141ff841e07ec00888a7040e080c0ff821105620ad410c82010c8621dc1d284fb1925080610781fb04220ad400888a7056208640ff82011931084610782e703f507fe10781fb040e080c0018def1bfe084416882e91c061e3428b81ff042b209c2774211840e080c00888a700060ac415a8219193619946d142078022081c21f8a8a841f006403b829d0d91081e0bf81fb004e367c07d8db482ff27bc00840d981b20ad20a8c17f0c020542101cdad01f63702100cdf5133a145c303872c83ff0c5415982b5056e0b4457a86db0d450546115815083f736cc07d8d9c835703fc0d5411f800a22e408f415f82be393a0fcc2c5055d0696185830f034904c6042812583261d3c45385d2803b0ddc00e82db02620494214811e83eb03fc07ac093009a0172044c1bd1975018e03780c106020fec119831f01ea175c2498725011213542698063100204c443582a881eb01bc1fd80f50d1a077611986731176018a0edc2711981076666380fb1961071e29282db0245070607d8ee082bf03ec75c40f380d6126c24e8079089615e448e85b301e60dca00dc01b00d609d4251815f0195058e44d8163048d06f607d8ca680bf017c07d8e48832304647a5418d83ea3ab208cc0fd1c8502160de8010809b063407e808503820e742fd804d0382071c2fd8119031a24b42f48191137503a600c80e91c61071e0e0818d01fe071c14e8e26838f00640e341c99c8e03ec75841c18bfa246c0c6419d81fe386a030c0610b1906362fe818d036d0646037848a831b00640e0829d0065021601581d90066076c04285fb03b206340ce81910bc6075c16b83f51fa222ac862419d833a17e42fd818d010a07640ed81910c5e07240138fa720ba30f4381867107ea270453383cd0e8a0e942d184b708c2041c14b419d8bf607640ce827a832317a40ee8d7f004e06447c641dd83ae178c1fa82d683b7076404280190bd601dc0ed853b010a00640ec8f3700ee17ec79585e903ba01b441e41dd91d23cc20edc5f903b2021400c8f3b1e6e17ec795869d19ad07660ec8085003217e40ed8077004e3c6406880f883b7076404285f903b603f40138e6283b702140ed81d90bf217a40fc81dd091601ac22e80ff11f2370a0fcc1db03b217e40ce81dd81fa3a420edc1d90bf617e42ae41d98bf6097c28e89c112d9072601382a0810b021407e85fd1c8a021407e85fb0bfa391c04280fd0bfa393404280fd0bf217f472983f5155e02162fe85fb1eca3d647b883f51852309c2fc8f77031a19c42f581c91eda07646ae83cf20ae1d141d285190a3e121c229844f1bba1e1c042871d09fa05e4083876483b33db47ac88e91ee107262fe85fb1eca17e40e48d5d0ce23ddc7b883f51852309c4e090570e8a0e9428c851f096e118475a873b01f61f7a0e4c5fd0bf63d947b883f50bd201a402241b79d6a06ae07d8e4a81a309d4068419f9a0605847c5419d87ea17a403787a48323019c245418d8bf617f40c6801910fa06440ce8e47098a39320cec5fd0bf606340c8801910fa03f47b284c51ee1064600c8190831b06740c6819f01fa06ac27d85fb036e3cdc2628f2a836f17ec2fc82d509f61c5c2628fde835703f4294419f8bf617e40cf8e8f1cf23a5c4648e88833f17ec2fc819f1d0a38e47458e7303ae1b041fa8614833f24b42fd882307ea0ea4710419d831a0674719829d1cd50676495818d01fa3c7c3c78fbe831b17f40c681919c8a03f47ac418d8bfa17e42fd8191031a17f42fd8191033a03f47ba419d8bfa03f41468f708323244c7b2418d9c9639344648e5282f703f47b8417599c221dc7a241598892169422341538dda11220a7c2351275053607e8ca681c705dc07141418492140c17e40e385720d041208986804f235407480270282037c07141418032037c001832881c70064116402781f200640748003065203a400180191e6201dc49a83ef004e0e4478f402781d2006403b8003004e221c79882ab1a9d01f623180e300f904f60a684fc81d3235407441378e322c12090c0fd1389043e07d8cc68167105405940e9803203a4212810e81d3235400c804d0242101400c84e101d1048600c8a5306790136026801911aa01da026c8d500990436011824f056a049c0b48322809b) (ReplayFast.packedGroup 6 0x6dc01ec0030392033c02f8083007a016c04a808f0162033c02f8341062a26bc757403d812a024c017808f016200f42f98f5b1e0e105c2009015019e017c15c86c303f500f604a8093005e023c058861900060e6c2f78f5b083a00f478381fd082e061c1148401019e02ec03380970c46120c320894a812f1004067805f130625040fd82b90046025a05dc05f07ae2bac4a0403d812a02c430c8435019e017c1c28aeb130607ec1a082b9066200f204ac04100b602c4067805f0126020c15c8341062a02544ce85170429025611480cf00be393485d8f0f047e1ff46af4093819e017c041808f0736024c3a380bd19c5024e0498ca7011e024c671804100b6333c05882b9045242ea049c08f00d623944b4408f873602540fd80b1057208a406780bb0126033c04740bb81761d12092c1b9019502ee0678132812733a43a3803f00be357c72684572052024a04ac0cf00be121c3b5839b1306115c4bc809502c206f404940b1819e017c05882f302bd02c61cd812501763d7400b80cf00be12e40fd8095016102ee06780ba824b033c02f81430736033c02f819903f621dc3a38cea803705c401f801a819f04c409280cf0ff60c042b0831512ae057407d8eb914723af2067c125019e05a4274816d8c36006c03140cf819e05a20b5c877194d05a6098816900b603dc092416982d604c403781250006186c02081691d5d05ae098806f024a000c30d87fb0602158418a8a5500b601044b080fb1c8e1aec65341699d621aec65d40c180de03041a98724824b049409881b682bb394c51c8e4e824b246c26e8125008d05562318d5a81d30f1c07440c386ee030a0a8c151002103be04980ee811707fc045407b87ee01ec81b413388aa017a097c17d04190466442881d147103c667c804119dd034e0788f4480f3186c24e80d300f1044e21088ca82170e1c1bf824d08b1040e2de85b9062503c6020805a81df03d40b540e7809a1812070c0f5066903567b086fb01aa08c46ac895b00b61bac20986e281ab0afc75740d387be21cc2c885c2818f391c06380d300ea02cc7a3879900b5034e7b489571ed6235416c8f46818f017c47f8a531ea903160bc80031e11030e1ba835f07a902ee272805e816314246b040ab80be009c7c5404191ea0102054c6c700b5028e64283b51ab1026e05b8cee8133255c7b54091809608ec0b1408f8c9e017a041c19903f50026004816080eb0c0418f83210c3601bc1fd839902c215f40bb81710d1a012c30388bb038d0186006806f0c36226c12380b1052a0c7c3c5828680b7124475d405981f63ada029c22f0f590146278823707de0adc33b8060807f1c74004c00d00e200bc2f38395000e0e6c0f2803f0306006400481f7034a1144069844100b2023c04884f910fa0c343dc87b70fb61f043f6858b0a96040c09740098bce17b401f838500320e6c0f2839500120034017807500a6035402a824309c6057404181a7064a09fc19b86d309f221f404d87c90fa61f143f6805106860a2c04c87b680a701d42f385ed007e0e1400c839b03ca0e5c1cc85eb005e0cfc05181fb00a605b41b1835f06ce016c062865f0432083c3e387e90f9a1f8c08c869f04b63dea02dc1fb07360e5c2f683990bd618cc08986830cbe14fc2a882190fce1fa43e687b50d360382029c07507360e5c0cd80a900b600fc00c839b03ca01d405181fb0bce17b41c28007072a0e5c1cc85eb001a0b8c3048995116225bc0d180530a7a02442e2850d056a055432f821704321f543ec839f0fc102a603a80a30c660b8c304405b807e00641cd81e500ea028c0fd83970bda0e642f5805b0c120d741b080ab0512195c26684ad0b5e22743e587bf01521eca055c3970bda0e642f5865f0175016e03a8007001a02ac099854f00b502ae319803f00320e6c0f281fb072e0e6429e85ad113a02aa05dc2190f8e1ec405487bc81571f943df80ab0f65028e0738169042218240778553116101d600380090146039c03a838b010700fc2f3800d0486138c04181a680eb028c07880c707320e5c05180f10efa039c2f385ed007e0e141cd81e5001a02ec03a82110c12030c29340758bce17b401f83850736079403a40f18bce17b401f83850445028e2f385ed007e0e1400c839b03ca0e5c1cc81fb01460a241418219041e1f1c10f88f90441028e01f839b0bce00241cc85eb001a03c40e280d50486138c0d3833702160f0c28580a2838b0e5c2f683990bd60bbc38286bd0cbe195c4bd880a82bb00fc2f3800d04860f74271410b81e200fc00c839b03ca0e6408580d50389042e2f685eb05de1c1435e810b0cbd03c601f8019073607940fd85e70bda0e141cc85eb04fe138c1bc836506c60bbc35e815d0216227432a87e50f7e02ac3d980f1215505761cd839902b905562f385ed007e0e141cd81e504fe05520cdc36103361824099872283370d9c1b088b0818b0e5c0048399001a0312085c39700120e640068539018b12b42e884cf0992066a05dc39700120e641b180bb018a16f4085863b0959071644e81c4818f0e5c1cc828901ce1df40038009018e16f425580c38992030a111c39b03ca001c004800d01ce41240648363052a0a02110c4af1ed1087e4e88f6e843308647b184891ed1086624684871edd085e141839707320a240fd83951eae1c3c20587c6838b)))) (q (q (ReplayFast.packedGroup 6 0x2aa031c00d09ba018c03a80611cb101d603a89a303fd01d643b8063001a137407784ff0d0200fc48740638ada009c529805e808b3c1c0138f128043000c26e80c5018e3d5400dc6b71ab50056006800300be00d4013829d1f310036006801b033207fc01e84dd00321094077839b097203ec4f58481002a008c035803d0032186415c82750726049200dc4dd007a0064006842501de000c15d8091007a0064001801f0036186401e801900ee01ac13a839306820084031865b008a0c6c27740638c3201ac13a8393057200f400c82a504a1011632d86590b6e17e428d4021807a003426e8019084a0ee4077401b807a006403b80e3068a00f400c800d00ee0d0418a84dd084a03bc07d89af1c7d003601e8019001a018c01080770036139a010c063007a0064050807502da186c0378021008a122c0878094808b00f400680630c3601bc1fd856106020c5405080750032006c400816d0042122c04e80f716ca34046898b6319220ebc37386e5008a0fcc1f886fd0dfe07440e986f10dde1dc2050c00100c50276031803d0032000404e816d03b102761808321018205dc28182c7097d018e01e80190352000c031803481230a7401e407980320182031c03d053a006426e8e7d00c303ec077400d800600f400c800d1e5208141cd8061016e067a030c003001a35f4001803d0032003479482351ce2137485d8fd500823ecc231902901dd003630d803d0032000400d800d00ea018a006c00d0c3601bc001802103b5003601e8019000601dc00680008043159401e400d807a006400d8f28800300f400c8001001a01dc0108001000601e4049400d80c2003203cc0fb01fa3bca010c0010122156c01e861b0006008442680f30126040403c809d1136094c05082d105620adc0c481d71a86041c76940a1a0b606b40eb8dbc813b08a40c3818b03ae0adc05d8dbc8123024c000803d0202000c037861b0aca03f46624079807a14d405b829d198d018609d826a801b000c135803f00f1000604980fb001a00f400c801f000201bc30d809300c23b847718301062a0c8418f80fd1dba1fec2b0857314723b942328141019e012a030c03d040e117c82181d501ee1eec475400d812600040e0803d0126006400f800100de186c2b288b520b60b4407d82b10b4200f400c801f000206a41588d3f19820adc33a8060800302f405c8093007a006427383c700de186c0d4809106b2033418083210002046408f81590b8a171c0ab850d003a0484030823b127a0b1c02583070d1d000606683c7017a024408880010ff615cc037800d03ba0d4c04e4001807a06a41ac8607078e04443fd8573032a0c04190806f068a0004025835304760282066c3c7007a033405c861b073203b2000c8bb0a4a048c48a82db000208740254091819a02f405c803d0032139c1e3806f0c36024c01f812f0122159409880fd08be3442098ca1319f9024605e830101220c841c3893d05a20f1c05c80cd025e00fc01e801909ce06cc129889b045225d40c381d50dae084a097c61b08d60e6401e87fb06021a3404880ed0a060b0c25f40ed803206a42fb83e6819b02f4076895701990446037861b007a06a409c88cd0b4e0f7a066c1110602024416e82b1061a0c2c06683471165024618f832101210336037861b0f36112c06686b88223186c0378119078e047c2e3813f05d614e437b81110ad61ae2076c301063e0c8405e83c700de186c01e81a908ca012c11d889b02c601844bf8295000203b408c811f0b8e04d41758310823f12cc1d841198ba211a40a940ed86020c7c1908465009608ec037861b0ff606542b980a108d2050205ec0bd12ae0462067c5d70ff615c407680ce823302f43fd8561060200f405c806f062a186c0808119023e00f41808315017a1fec2b0810101720064273811901263b64083c2350fe2041c0c5411f8032139c51c8bf91daa011440889330dce118c11a83f103a2074c37f862d0c561bc43b641199a8a28e46a4410181f6024a05ec09301fa00f430d806f0032139c24582d48177261415840b9812603ec05c80b1017600f400c84e700de186c24540bb9a8607cc77840b980de226405c803d0032139c04980fb003a1eec66540b9812602c4020803d0032139c03780fb1132242a058c0fd0125025644c8cb081270254049892c812b00540498e84802b02ec04a80150006024c05880bd0172399205ec003017a32b473886b7001234aa05ec1431cf902c60018e771cda02c465940bb817602f2067c06f04c2125449140bd8126255c74840bb8ff6158405d84dd0126033c05e8e8c819f000c73b899f147102f6037861b007a011408c86e109020f241ef8043165611341698791074d02ee00a80931cd502e62728e66816339fc0cc86b71b5600fc6994097846a118c3f8818b0cf218b204ac03d003202dc1514015802a024c746401d816e00f200ac015007a024c00c82a31a62007403588e5130232c200ec093008200746d44015807a00640d4801518e600242f0401583fe005405c4093807a006414e82a2803b00f400c81a91d1a09740d7905b0bc20b440498e7d06b2007432e409384ba1224336863f13d61b3c2d5834b02ca04043ab408f87c62182042c11f10c500f601e808503260b9c2af812e810b021401e406781fe0a7a01ec067007a0674725406781fa) (ReplayFast.packedGroup 6 0x9c02180c701d63c22021c003004e3da40ff804312b6016c414831505661bac15b80a51c8d010e26e88d50189004e0058003001a3e447c7801303fe010c7a384af00321a5403b40438026002c00680031efa3e3c7c8801100863594231817f0bb23e4a021c00d000620847ca8f7d12b63e4c72b86eb005f1b040a440138016000c0068f8f1efa1d0c1cd80131aca00fc678802f1e8e02441de8f14805f00340018f8f19e2100c3094013801600340018f8f00e2004c7a380191e2a1e4c4ba40138006002c0068f7d08c63e3c084843d1e2a0da4678400b80a202d4021802f0026002c02a81ff04b612340c0405580a2010c00885f5005e004c006839b011207fc45381f304b6187444785ef05c206ec02a408980a2010c0068011002e17d408582730a020da409a82e71322036444f404380a200340218041010a0b9c1974085804a229c00b85f506d209cc0188761058a0254437841f1361010e028802f0026002c1cd8821010a02440218fc91af6198c118853713de3f3a021c00b005e01440428369008639ac07d8ed280871bec331863901120f242008043204634041688a8a81130fac4d2408580a202140094051805e004c0058051014202244ab80d4811302842fa826d0111028600984e7045e00bc028808909ce14dc85d86631c9902260068089031e006402d800b003201044b4408991aa004a028c027002500be009802f00820144044802700b502260178051001a02840c78019002e17d47bc837b0112255c7bd4089811217d44fa40a18026014411790bb004e393a028c02f00a217d400b8041104200c413982b709e202bc07d80a0815f3a34749867f1d29028677c8f010cfe3bfa028c02f0082004c27380dd119e365c11790bb1a6500be009800b1f8e00bc46a84e6805f00bc4108fcd00a235dc4ad8fcb025a39b2028c02f124a2c5a017c0271eb9004e006802f031e02bc2fa80130032002c410826d0141004e00680af005e063c00b801900260e6c02880cf1f5e37b47a98091107e35c42b38f9e819f0034009802f031e02bc02880170032002c1cd80cf1e9e37ac048883f1ada3b1c2118f9a819f005c020800d0cc6033c076860f01a61b042428f9d107e080a076c6630bea00341f78401062e113459b8229017e1c9c0e78b2f01e1034e58e83ca819f198c00c80a1165e073c1004051803200340288f4f019e3d4a028c041001a01447d78fb1091a2b1c67d81ef04010146020800d019e3eb436086eb15ea014433d40cf891a0d243d186630c720fbc34c83170c2211340e784cb166d02be005800d0fdd00be009800d0016060c0178011104202bc0698f85019e3e22069c00b001a004c017818301ba034c0768d6d0f76397a076c18301ba2084008800d0cc6091407480ed1ace35c437d84850c7103b633182350a6d03a6006813b190e1eec65440d38306004441080af001a3eb47c380dd1ade053c7ce813b048a03c2057c183001a0e6c0208f851f1239541228cef126200fc11a824b0b763afc28386fb028a225a017c02f053a028600680d2805f0034057802f014207ec33180e90dd60d2430681850c5103a600690431c85028600681d718e60282057cf4f03ae410c72f402f801a0e6c0178f4503ae09141d78930805f003447f80af01d2053c02f813b005d03a60eb83ae815f355c0eb90431a4d00be1228ce0802700343b7400b801a000c03f88110026002c7d480af1e9a006427380ed1f3203a41418de904ba00bc2748cf6805f00641ce802f03aa0fdc20e81fd123103a60058811001a01fc1cd80e881db00341cd845513460ed417a40af902200340058fa9002601fc1cd80af002203a643b892e815f00341cd80911bd202bc7cc851307820d22057c00d073602444d18de88017004c408802700163de443b8ce9007e07ec4338eb68017002c042c94309cd002e0058013802601fc408800d1ad6009c4108d5e8027204403f8d950026364443b8c8d001a35ac01385051abe139c4cc822f0df62304105401380fe20446c8800d1ad6364c37d86eb0dc60c746a1400b86d2229c1cd8091002600a4173800b0c0e021203fc097046216c403f409780fe025c00687f109f6387203fc463074601fc1fa8097001a3b1203fc463046201fc3f8809709ba2144196846307460fcc08285870279025e04b8463015e0034074887707461d143f883f309e213ac28b80ed01e608d40c3818b0c5618b481482f705f22cac0f340f389ce15b478240ed801a03b4079836919ed03ce006885a81db003428289ef19c103a62318957001a106c7d540978032118c057800d074603ec1f98e310fe2137411a8933012e1f440c581d30b0e052c15e84fd0e521d8a071c37706fe0c8c39c40dd97560042067c00d1f061bec7c386a30d820b4459582b10a2e0adc04484ea819b03ec76440c185a21cda05ec0dd1b0902d605a8150817700340018cf11cae3e4c0ea9042817303a471740ab800605ac72340a1a086367a04ec9b100a902561328277009502460128a80811313c433f406380c614144f7801900be02444ad808912f2089c0068003076a3d1c72387c31d61024616482b3062a006402089ef12b600347a28b171ab1018e2b68063012201040068f4511aa0112048c04100c6003401382991ca901d600680031efa009c7aa4063801a15b4001806314a6)) (q (ReplayFast.packedGroup 6 0x8bc3c2818b03be0784305860d0c5618a435286a1065616241a6401b800600440078425002a00d409d803f003e006c01080231eee009c7d340238022003c2128015006a04ec01f801b003e008401183f5004a1dfc7294025804e1dfc73140239ed6009c7ca4021853a000c0108f650f5e3572010c8c91225006e0018021004e006c7ac40218006007c00d8f80803f000c009401b941a009c0eb8695030e094c114889b0fdd005604f800300320534673400f800601b40238025107e065c0078015195e341467e828d13de344200ac003008e003c0c184d9001a232450940118022000c3b7801381a20002008c0270386000c008817b1c9900460018047001e258c658400d81fa32da005c9bb1cb6000e001800b003e004c04b801b002206640c1802f001a00546b587690041007e00d8013001a008c0208f828037002c00d801f12e9008e009801b0016060c0068023065e030472e4023803e004c005800d2176033200fc00b0026060c006801f00461ad407040238046004c00d800b0306003405b80fb0fba13a465e4023801608d4009800d1a4e008600d800b016e004c00680ac803f00440cc8002802300440ff400380060034009801b00160a747c7401b805e00340c6801391aa002e008802f001601dc00c801b003e017c30b80130042393403f841b20ae3494226848100d2111a010c013002201dc00c802f0036204402c4013802201dc00c802f002625a200fc01b005e004403b80190105006e0088077005e000c00c81c88027004403b802f008217d400c801e8023006c009801100320034237401b801a0044009829d0edd004e013801180260084017800b001a0044020805b00463c14029801b001a00bc00980231e0a00846ab8053002201043fe805a80470044009802111aa008c0178d4b008223bc02d40238042004c01788d51a9608c4008804100b6002c00dc05f0a2a00da008c02f001a0084009801b008a2354008401b804200440118231005e000c231807f003640a47234023804200440178013001635646a58a5300be01cc01b806d094615c4226847f09aa1a5c1d384f109d6008c08d80c8802300bc006800300223d1a00dc02f000634e4757807f1d61004e017800b0026003c0b3806300b604740178013001e059c02f802115d6006c6ac84231d5d006e01786b701b634e2009c013002e17d401880130bea005c1398013008213c401782b70151004e010802f0016004c02f80730c2e00dc03684a30ae615c423f84d309aa255c010800b001a248c071827d04d2130c0258655058a093c2f182b3036a07a40d04013805e002c212806300b6008400680131e8a23bc6ac4013805e000c00d802f00250086028803f0016003403180eb11fe0084013805500863e1c43b8cf88087002c031800d004e0154017807500ca010c05c4075801a009c017809b00890196006887708be3342010c8ff00a203ac01f802f00be0084032802f00be01d4667807b1e0d01d60058063005e016c006845f11aa3d12032c02f0156391202ac00d000602ec78a40518046002c039857d0d1a01940598037089a158442a84a3007e00bc0068967011a032c129852509d6043427882d10366016c028802f074e104c52a4051805e003400181751e8d010e00680b7195100be2b6800a803f005c139859300b5004e113807f014500460068f4500fe355a005c0030016004c0208011004e007c00b85f5006209cc15b84f1005e3d9c02d867f013100be005804303fe2084009801f002e17d413984f100620adc0088041000600bc05e808100aa01447f28b351fa90156009801f0006002c00b85f500620adc020882104e613c401780bd0102010c0ff80111fc22cd47e940518026007c001800b002e17d401882b70082208413984f1005e02f4040804303fe004433f8fe7166a3f5a017c04303fe00bc00880030016004c020834f1fc9010e00f8085002500be00882310026007c00b85f500620adc06b401f8006007c008c0030016004c020800d0e863e447c78f9300223d1c00c8f150f1e395a008c041000600347c988211f2a1b0459781cf0c1e0fbc017801101ba3c546b2879303c624ec0748f8a805f02fc20883168027014402180130016000c410805500ea3f847f3808912b63f941f0802f1ced022600881bf007e252468340758086004c03a81f103fd01d6001804300a2004c1cd8074803f235400f40558006010c028801300160e6c7db805503fe01d60488943003d0156001882100e9014602180130016000c02881ff104201547db80759f7211e47dd40558006010c4108013001601440ff80551b02360c23c8d8680ab000c02180130016014402a823108c605fc3628fe480ab01440ff834f0025014602180130016000c0288fb91fc2360c23188d5087a06fc1b48d0680a3010c009800b00aa010c41080130016000c03a856109da13c40288fbb1d9a135c7d940518016000c028856f0fe235f203ac0030112014418e8a391b0e41447eb40518006014202ac821000601b441f80750ac20154044cfbb094e3b3202ac00300aa28e418e805180a23b7a02ac00300aa3f8a03ac209124d0156001800d00a20c7415f82310f26361c00786fb19121b8c312843c80a334fc1188463166d010e00980270016000c03a8f671ed2198c0218d5b02aa08c431540438006) (q (ReplayFast.packedGroup 5 0x2400a803d003200040fa40158022002401e8001003203bc008803d00120064080804900ee03ec00180211d09004e001802a8013005407e80030026005407d80091da1005600980030012251473440138006004400a8013003a007c037802d11321a22016c8991945007e001845d1cf500760b9806f1132000c090401380061094008803d0032004c006801d0126013402e8781000603fc6d3401d807a006403b842501f600bc01e40158022004c01e8019003a01da009c01100260074001803d003e0392009c0130006004400f806b11ca002401e801500f239a200ac0fd002201ac47280091289004e008801f007a0064016800301fe2712004c011002a00c4004800301ca00f2004c0310012004a017c019005d002601e8019001203fc017c29d0229002601e801901de03ec004802e80630004006806f0c3620f44b680030065004e0018013138900b607a821a802700f4009801900ee0a7436b40138006004c001803d003202c40268532802b004400e8015007a03e40164015802a0034000c0df000100be0018056805b00740018015001a00f400c8146802b000c01e801908561dac24083f7007a00b426083a3089a0f7c2c184b703aa0f3c335803b0072276c0d885170a82168c094828f05a200bc0ad842700e2115c8918015025500be00188b3175100b61fb83a507ee137c1e74025880e07b40f5802d0c06005c355808f0cce0f62011c2e703f100860018183008e0a74007401180060962007c003007a23540c840078bd6179c003800f05c221c2007c8a7071a0b1404e400d84be000c13d400b8006003c005800d008e019c008400d8022002c48d8011001a006c48b400d8022003c22e80110036003400880ff0022008400d88e30046232465f40239126332c66487a913c10086010801b0022002c46d40218dae0046001800b001e00446738d051a12000c010840f1a1d00860018485085e15bc662401b80060da40234011800600fc008836900be35742118eb48023000c01e804702f20a7c7a58d5d063a237a005c00f0032009c008801b00c2002a00dc011001e008400d8023000601e46574023800601ac01f88e51ae6116c00c80db01dd0086001801b00320084682803f1afe13fc07740218006006c00c842b003201840018caf0006029c01f8d2f120a23a403e401b800601ac00c8d091e6200fc4728fbd1cf6005600181071b11004600780ff000600640d480e700b9003e008800f002a006c0108ced004e007c67d4021884a00d4010802703ae000c011801f19e9008e0d78253030e08a444d8906804333940018ce70a3a00f46708b5116a62abc1e883f907fa) (ReplayFast.packedGroup 4 0x110006003c0004003800a000c02340058306000600080150006006400281ab0ab1001600180471126000c0238017000a0e5454b40058006002c00380091756006c02382e7000a072c0e6831106321d8411b400b8006011c00b8395152e000c02385f50c02180c00b80071756006c005808705ce001415a882f024d002e00180170bea17242e381128013000c02382e703da21a4004838706ee2eac2b68284800f000c02383690012000c1738047002e17d4014810b000e0c5c47e8117059a1d8400540078006011c0068237059a165c003400d8012000c02380170bea042c01482e7022e134409a800b8842227c301802500460f52003c00300520b9c02380170bea24fc218850f07fe136a000c01d05ce00040098015003a0da4005802903da001c00685dc800f2a2c1b4856d000d00363018103018605ba005c003001601343bd400b86d22a2c2c2800780060034045800707ea0fdc36b804e800f000c00683a5079e0f3426f848d1d0e0eec7fd40018002007400a82e7114e001c1d58253012a0b1443a82ae800f007400a801305ce001c4108003001a2a2c00583f7074a151c09b4007800e024200ec015003a000c00c81b6803b005400c891a802b000c2154011804e0002004c2050003004400a80b10022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36446 : (runProg 6 (evenMask 217) (s36446,get4 s36446 0) p36446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h57 h61 h74 h75 h77 h89 h116 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u54 (R u49 Z2686 49) 54) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s36446 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4740,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u116 116),Z5563,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1828,(R Z6340 u77 77),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7142,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z5027,Z276,Z276⟩,⟨Z1196,Z5746,Z1196,Z1196⟩,⟨Z1977,(R Z6714 u74 74),Z1977,Z1977⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7269 u74 74),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z5303,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u96 Z1440 96),Z5835,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6845,Z2164,Z2164⟩,⟨(R u61 Z3225 61),(R Z7484 u77 77),(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5416,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z6066,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),(R Z7003 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3672,Z7645,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4779,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1090 u81 81),Z5597,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1869 u116 116),Z6412,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u54 Z2749 54),(R (R Z7193 u74 74) u77 77),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z297,Z5140,Z297,Z297⟩,⟨(R u96 Z1238 96),Z5767,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2018,Z6744,Z2018,Z2018⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7403 u77 77),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5336,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1503 89),Z5861,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2217,(R (R Z6902 u74 74) u77 77),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7525 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z5463,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6130,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),(R Z7043 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3859,(R Z7667 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z175,Z4857,Z175,Z175⟩,⟨Z1129,Z5681,Z1129,Z1129⟩,⟨Z1917,(R Z6472 u116 116),Z1917,Z1917⟩,⟨Z2820,(R Z7213 u74 74),Z2820,Z2820⟩⟩,⟨⟨Z341,Z5189,Z341,Z341⟩,⟨(R u89 Z1335 89),Z5786,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2045 48),(R Z6784 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3054,(R Z7425 u77 77),Z3054,Z3054⟩⟩,⟨⟨(R u9 Z631 9),Z5373,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1573 32),Z5942,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),(R Z6939 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3434,Z7561,Z3434,Z3434⟩⟩,⟨⟨Z980,Z5494,Z980,Z980⟩,⟨Z1761,(R Z6188 u74 74),Z1761,Z1761⟩,⟨(R u48 Z2457 48),(R Z7079 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4288,Z7750,Z4288,Z4288⟩⟩⟩,⟨⟨⟨Z192,Z4900,Z192,Z192⟩,⟨Z1177,Z5716,Z1177,Z1177⟩,⟨Z1942,Z6596,Z1942,Z1942⟩,⟨Z2840,(R Z7235 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z377,Z5258,Z377,Z377⟩,⟨(R u89 Z1397 89),Z5814,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u9 Z2090 9),Z6806,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R Z7457 u77 77),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R Z745 u11 11),Z5394,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1605 96),Z6016,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z6967,Z2295,Z2295⟩,⟨Z3566,Z7595,Z3566,Z3566⟩⟩,⟨⟨Z1004,Z5529,Z1004,Z1004⟩,⟨Z1809,(R Z6302 u77 77),Z1809,Z1809⟩,⟨(R u112 Z2487 112),Z7105,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4624,(R Z7783 u116 116),Z4624,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5573,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1843,Z6362,Z1843,Z1843⟩,⟨Z2646,Z7149,Z2646,Z2646⟩⟩,⟨⟨Z283,Z5062,Z283,Z283⟩,⟨Z1200,Z5750,Z1200,Z1200⟩,⟨Z1993,Z6722,Z1993,Z1993⟩,⟨Z2992,(R Z7275 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z471,Z5308,Z471,Z471⟩,⟨(R u96 Z1450 96),Z5848,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6856,Z2170,Z2170⟩,⟨(R Z3258 u125 125),Z7492,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5423,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1653 96),Z6076,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z7009,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3713,Z7650,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4802,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1095,Z5622,Z1095,Z1095⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6423,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R Z7198 u74 74) u77 77),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z308,Z5146,Z308,Z308⟩,⟨(R u96 Z1245 96),Z5772,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2023,(R Z6752 u74 74),Z2023,Z2023⟩,⟨Z3031,(R Z7408 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z565,Z5353,Z565,Z565⟩,⟨(R u32 Z1523 32),Z5865,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2224 75),(R Z6907 u74 74),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3337,Z7531,Z3337,Z3337⟩⟩,⟨⟨Z936,Z5473,Z936,Z936⟩,⟨Z1749,Z6143,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R (R Z7047 u74 74) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3863,(R Z7674 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z180,Z4865,Z180,Z180⟩,⟨(R Z1143 u118 118),Z5699,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1922,Z6536,Z1922,Z1922⟩,⟨Z2828,(R Z7219 u74 74),Z2828,Z2828⟩⟩,⟨⟨Z348,Z5217,Z348,Z348⟩,⟨(R u89 Z1342 89),Z5792,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2058 112),(R Z6789 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3074,(R Z7431 u77 77),Z3074,Z3074⟩⟩,⟨⟨Z678,Z5377,Z678,Z678⟩,⟨(R u32 Z1577 32),(R Z5964 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2259 48),(R Z6944 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3451,Z7570,Z3451,Z3451⟩⟩,⟨⟨(R Z985 u81 81),Z5499,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1770,(R Z6204 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z7085,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4396,(R Z7757 u116 116),Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4910,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,Z5723,Z1184,Z1184⟩,⟨Z1954,Z6620,Z1954,Z1954⟩,⟨Z2865,(R Z7250 u74 74),Z2865,Z2865⟩⟩,⟨⟨Z382,Z5264,Z382,Z382⟩,⟨(R u89 Z1401 89),Z5823,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2130 u121 121),(R Z6812 u116 116),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3158,(R (R Z7462 u77 77) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u75 Z767 75),Z5403,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1628 32),Z6024,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u61 Z2312 61),Z6975,(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3615,Z7601,Z3615,Z3615⟩⟩,⟨⟨Z1015,Z5540,Z1015,Z1015⟩,⟨Z1814,(R Z6314 u77 77),Z1814,Z1814⟩,⟨(R u113 Z2511 113),(R Z7112 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z4648,(R Z7797 u116 116),Z4648,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,Z5579,Z1070,Z1070⟩,⟨Z1848,Z6372,Z1848,Z1848⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7155,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z289,Z5091,Z289,Z289⟩,⟨(R u32 Z1215 32),Z5757,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z6728,Z2004,Z2004⟩,⟨(R Z2996 u121 121),(R (R Z7281 u74 74) u116 116),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u75 Z544 75),Z5313,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1457 96),Z5853,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),Z6866,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3264,Z7497,Z3264,Z3264⟩⟩,⟨⟨Z922,Z5430,Z922,Z922⟩,⟨(R u96 Z1657 96),Z6096,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),(R Z7023 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3761,Z7656,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z158,Z4818,Z158,Z158⟩,⟨(R u54 Z1105 54),Z5649,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1899,Z6440,Z1899,Z1899⟩,⟨Z2795,(R Z7203 u74 74),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5160,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5777,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2027,(R (R Z6758 u74 74) u116 116),Z2027,Z2027⟩,⟨Z3044,(R Z7414 u77 77),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z599 75),Z5362,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1547 96),Z5869,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2229,(R (R Z6911 u74 74) u116 116),Z2229,Z2229⟩,⟨Z3393,Z7539,Z3393,Z3393⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5478,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1753,Z6160,Z1753,Z1753⟩,⟨(R u112 Z2430 112),(R Z7068 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4020,Z7685,Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z184,Z4878,Z184,Z184⟩,⟨(R Z1147 u118 118),Z5706,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u54 Z1927 54),Z6556,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2832,(R Z7224 u74 74),Z2832,Z2832⟩⟩,⟨⟨Z352,Z5227,Z352,Z352⟩,⟨Z1360,Z5805,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z6794,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3099 u116 116),(R Z7446 u77 77),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z697,Z5381,Z697,Z697⟩,⟨(R u32 Z1581 32),Z5977,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),Z6955,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3458,Z7575,Z3458,Z3458⟩⟩,⟨⟨Z990,Z5503,Z990,Z990⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6212 u74 74) u116 116),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2478 112),Z7091,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4520,Z7769,Z4520,Z4520⟩⟩⟩,⟨⟨⟨Z247,Z4932,Z247,Z247⟩,⟨Z1188,Z5730,Z1188,Z1188⟩,⟨Z1963,Z6644,Z1963,Z1963⟩,⟨Z2946,(R Z7257 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z392,Z5269,Z392,Z392⟩,⟨(R u75 Z1406 75),Z5827,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2136,Z6820,Z2136,Z2136⟩,⟨(R u61 (R u54 Z3167 54) 61),(R (R Z7468 u77 77) u116 116),(R u61 (R u54 Z3167 54) 61),(R u61 (R u54 Z3167 54) 61)⟩⟩,⟨⟨Z777,Z5408,Z777,Z777⟩,⟨(R u32 Z1636 32),(R Z6042 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2326,Z6980,Z2326,Z2326⟩,⟨Z3619,(R Z7612 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z1021,Z5548,Z1021,Z1021⟩,⟨Z1819,(R Z6322 u77 77),Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z7129,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z4696,(R Z7804 u116 116),Z4696,Z4696⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4767,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1082,Z5583,Z1082,Z1082⟩,⟨(R Z1865 u116 116),Z6392,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2720 113),(R (R Z7188 u74 74) u77 77),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,Z5104,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5762,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,Z6738,Z2014,Z2014⟩,⟨Z3005,(R Z7398 u77 77),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z548 75),Z5330,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u61 Z1481 61),Z5857,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨Z2197,Z6887,Z2197,Z2197⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7510,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z926,Z5455,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6112 u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3829,(R Z7661 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4846,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1122,Z5669,Z1122,Z1122⟩,⟨Z1906,Z6464,Z1906,Z1906⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7208 u74 74),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z333,Z5183,Z333,Z333⟩,⟨Z1327,Z5781,Z1327,Z1327⟩,⟨(R u48 Z2038 48),(R Z6779 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3048 u121 121),(R Z7419 u77 77),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z621,Z5369,Z621,Z621⟩,⟨(R u96 Z1558 96),(R Z5895 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2234 75),(R Z6933 u77 77),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3399,Z7548,Z3399,Z3399⟩⟩,⟨⟨Z969,Z5483,Z969,Z969⟩,⟨Z1757,(R Z6180 u74 74),Z1757,Z1757⟩,⟨(R u112 Z2434 112),(R Z7073 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4164,Z7737,Z4164,Z4164⟩⟩⟩,⟨⟨⟨Z188,Z4887,Z188,Z188⟩,⟨Z1161,Z5712,Z1161,Z1161⟩,⟨(R u54 Z1932 54),Z6576,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2836,(R Z7230 u74 74),Z2836,Z2836⟩⟩,⟨⟨Z357,Z5234,Z357,Z357⟩,⟨(R u89 Z1388 89),Z5810,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2074 112),(R Z6800 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u61 Z3108 61),(R Z7451 u77 77),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R Z723 u74 74),Z5389,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1601 96),Z5992,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),Z6961,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3512,Z7590,Z3512,Z3512⟩⟩,⟨⟨Z995,Z5507,Z995,Z995⟩,⟨Z1799,(R Z6294 u77 77),Z1799,Z1799⟩,⟨(R u112 Z2482 112),Z7097,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4592,(R Z7776 u116 116),Z4592,Z4592⟩⟩⟩,⟨⟨⟨Z267,Z5007,Z267,Z267⟩,⟨Z1192,Z5742,Z1192,Z1192⟩,⟨(R Z1973 u118 118),(R Z6668 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2965,(R Z7262 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z405,Z5287,Z405,Z405⟩,⟨(R u32 Z1426 32),Z5831,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,Z6826,Z2153,Z2153⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7475 u77 77) u116 116),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5412,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z6052,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2344 u77 77) u125 125),Z6998,(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,⟨Z3654,(R Z7619 u116 116),Z3654,Z3654⟩⟩,⟨⟨Z1036,Z5557,Z1036,Z1036⟩,⟨Z1824,(R Z6333 u77 77),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z7135,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z4724,(R Z7821 u116 116),Z4724,Z4724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4742,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u116 116),Z5564,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1834,(R Z6344 u77 77),Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z7143,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z5028,Z277,Z277⟩,⟨Z1197,Z5747,Z1197,Z1197⟩,⟨Z1980,(R Z6716 u77 77),Z1980,Z1980⟩,⟨Z2986,(R Z7270 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u9 Z460 9),Z5304,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1444 96),Z5836,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,Z6848,Z2165,Z2165⟩,⟨Z3229,(R Z7486 u77 77),Z3229,Z3229⟩⟩,⟨⟨Z883,Z5417,Z883,Z883⟩,⟨(R u96 Z1650 96),Z6068,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z7005,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3688,(R Z7646 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4780,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1091 u81 81),Z5608,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1870 u116 116),Z6416,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u54 Z2750 54),(R (R Z7194 u74 74) u77 77),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z298,Z5143,Z298,Z298⟩,⟨(R u96 Z1241 96),Z5768,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2019,(R (R Z6749 u74 74) u77 77),Z2019,Z2019⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7404 u77 77),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5337,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1516 u77 77) u125 125),Z5862,(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨Z2218,(R Z6903 u74 74),Z2218,Z2218⟩,⟨Z3331,Z7527,Z3331,Z3331⟩⟩,⟨⟨(R Z932 u81 81),Z5464,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6132,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2406 48),(R Z7044 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3860,Z7669,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z177,Z4858,Z177,Z177⟩,⟨Z1133,Z5692,Z1133,Z1133⟩,⟨Z1918,Z6480,Z1918,Z1918⟩,⟨Z2821,(R Z7215 u74 74),Z2821,Z2821⟩⟩,⟨⟨Z342,Z5192,Z342,Z342⟩,⟨(R u89 Z1337 89),Z5787,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2047 48),(R Z6785 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3066,(R Z7427 u77 77),Z3066,Z3066⟩⟩,⟨⟨Z634,Z5374,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5956,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2248 48),(R (R Z6940 u77 77) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3436,Z7562,Z3436,Z3436⟩⟩,⟨⟨Z981,Z5495,Z981,Z981⟩,⟨Z1762,(R Z6196 u74 74),Z1762,Z1762⟩,⟨(R u48 Z2471 48),(R Z7080 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4316,Z7751,Z4316,Z4316⟩⟩⟩,⟨⟨⟨Z193,Z4901,Z193,Z193⟩,⟨Z1178,Z5717,Z1178,Z1178⟩,⟨(R u54 Z1943 54),Z6604,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2841 54),(R Z7236 u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z378,Z5259,Z378,Z378⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5815,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u9 Z2096 9),Z6808,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R Z7458 u77 77),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R Z746 u11 11),Z5396,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1606 96),Z6017,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u61 Z2303 61),Z6972,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3569,Z7597,Z3569,Z3569⟩⟩,⟨⟨Z1005,Z5534,Z1005,Z1005⟩,⟨Z1810,(R Z6304 u77 77),Z1810,Z1810⟩,⟨(R u113 Z2506 113),Z7108,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z4628,(R Z7785 u116 116),Z4628,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4751,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5574,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1844,Z6364,Z1844,Z1844⟩,⟨Z2647,Z7150,Z2647,Z2647⟩⟩,⟨⟨Z285,Z5068,Z285,Z285⟩,⟨(R u32 Z1203 32),Z5751,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1994,Z6724,Z1994,Z1994⟩,⟨(R Z2993 u121 121),(R Z7276 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z472,Z5309,Z472,Z472⟩,⟨(R u96 Z1451 96),Z5849,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6859,Z2183,Z2183⟩,⟨(R Z3260 u125 125),Z7493,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5427,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1654 96),(R Z6080 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),(R Z7016 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3715,Z7652,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4808,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u54 Z1099 54),Z5624,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6424,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R Z7199 u74 74) u77 77),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z309,Z5147,Z309,Z309⟩,⟨(R u96 Z1247 96),Z5774,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2024,(R Z6754 u74 74),Z2024,Z2024⟩,⟨Z3032,(R Z7409 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R Z588 u11 11),Z5358,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1532 32),Z5866,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,(R Z6908 u74 74),Z2226,Z2226⟩,⟨Z3339,Z7532,Z3339,Z3339⟩⟩,⟨⟨Z941,Z5475,Z941,Z941⟩,⟨Z1750,Z6144,Z1750,Z1750⟩,⟨(R u48 Z2411 48),(R Z7049 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3864,(R Z7676 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z181,Z4871,Z181,Z181⟩,⟨(R Z1144 u118 118),Z5702,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1923,Z6540,Z1923,Z1923⟩,⟨Z2829,(R Z7220 u74 74),Z2829,Z2829⟩⟩,⟨⟨Z349,Z5221,Z349,Z349⟩,⟨Z1348,Z5794,Z1348,Z1348⟩,⟨(R u112 Z2061 112),(R Z6790 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3075,(R Z7432 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z679,Z5378,Z679,Z679⟩,⟨(R u32 Z1578 32),(R Z5970 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6946,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3452,Z7571,Z3452,Z3452⟩⟩,⟨⟨(R Z986 u81 81),Z5500,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6206 u74 74),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2475 112),Z7086,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4404,Z7763,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4916,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,Z5724,Z1185,Z1185⟩,⟨Z1955,Z6624,Z1955,Z1955⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R Z7251 u74 74) u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z383,Z5265,Z383,Z383⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5824,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6814,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u61 (R u54 Z3163 54) 61),(R Z7464 u77 77),(R u61 (R u54 Z3163 54) 61),(R u61 (R u54 Z3163 54) 61)⟩⟩,⟨⟨(R u75 Z768 75),Z5404,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1629 32),Z6032,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2313,(R Z6976 u116 116),Z2313,Z2313⟩,⟨Z3616,Z7603,Z3616,Z3616⟩⟩,⟨⟨Z1016,Z5541,Z1016,Z1016⟩,⟨Z1815,(R Z6316 u77 77),Z1815,Z1815⟩,⟨(R u113 Z2513 113),Z7114,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z4656,Z7799,Z4656,Z4656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1071,Z5580,Z1071,Z1071⟩,⟨Z1851,Z6376,Z1851,Z1851⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7156,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z290,Z5097,Z290,Z290⟩,⟨(R u32 Z1218 32),Z5758,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2006,(R Z6731 u74 74),Z2006,Z2006⟩,⟨(R Z2997 u121 121),(R Z7287 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 Z545 75),Z5316,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1458 96),Z5854,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),Z6881,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7502,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z923,Z5441,Z923,Z923⟩,⟨(R u96 Z1658 96),(R Z6102 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),(R Z7024 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3762,Z7657,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,Z4821,Z159,Z159⟩,⟨(R u54 Z1113 54),Z5652,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1900,Z6444,Z1900,Z1900⟩,⟨Z2796,(R Z7205 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5163,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5778,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2028,(R Z6760 u74 74),Z2028,Z2028⟩,⟨Z3045,(R Z7415 u77 77),Z3045,Z3045⟩⟩,⟨⟨(R u75 Z600 75),Z5363,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1549 96),Z5870,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2230 75),(R Z6913 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3394,Z7542,Z3394,Z3394⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5479,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1754,Z6164,Z1754,Z1754⟩,⟨(R u112 Z2431 112),(R Z7069 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4032,Z7733,Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z185,Z4879,Z185,Z185⟩,⟨Z1148,Z5707,Z1148,Z1148⟩,⟨Z1929,Z6560,Z1929,Z1929⟩,⟨Z2833,(R Z7225 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z353,Z5230,Z353,Z353⟩,⟨Z1369,Z5807,Z1369,Z1369⟩,⟨(R u112 Z2070 112),Z6796,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3100 u116 116),(R (R Z7447 u77 77) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5386,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1582 32),Z5979,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),Z6956,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3460,Z7576,Z3460,Z3460⟩⟩,⟨⟨Z991,Z5504,Z991,Z991⟩,⟨Z1796,(R Z6220 u74 74),Z1796,Z1796⟩,⟨(R u112 Z2479 112),Z7092,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4528,(R Z7770 u116 116),Z4528,Z4528⟩⟩⟩,⟨⟨⟨Z261,Z4935,Z261,Z261⟩,⟨Z1189,Z5731,Z1189,Z1189⟩,⟨Z1968,Z6648,Z1968,Z1968⟩,⟨Z2958,(R Z7258 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z401,Z5274,Z401,Z401⟩,⟨(R u32 Z1419 32),Z5828,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2144,Z6821,Z2144,Z2144⟩,⟨(R u54 Z3176 54),(R Z7470 u77 77),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5409,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6044 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,Z6994,Z2332,Z2332⟩,⟨Z3620,Z7614,Z3620,Z3620⟩⟩,⟨⟨Z1023,Z5549,Z1023,Z1023⟩,⟨Z1820,(R Z6324 u77 77),Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z7130,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z4708,Z7813,Z4708,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4768,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1083,Z5584,Z1083,Z1083⟩,⟨Z1866,Z6396,Z1866,Z1866⟩,⟨(R u113 Z2726 113),(R (R Z7189 u74 74) u77 77),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z294,Z5107,Z294,Z294⟩,⟨(R u96 Z1232 96),Z5764,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2015,Z6739,Z2015,Z2015⟩,⟨Z3006,(R Z7399 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z557 75),Z5332,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u61 Z1482 61),Z5858,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨Z2201,Z6889,Z2201,Z2201⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7522,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z927,Z5456,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),(R Z7039 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3830,Z7663,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4848,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1124,Z5670,Z1124,Z1124⟩,⟨Z1907,Z6465,Z1907,Z1907⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7209 u74 74) u116 116),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z335,Z5184,Z335,Z335⟩,⟨(R Z1329 u25 25),Z5782,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2039 48),(R Z6780 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3049 u121 121),(R Z7420 u77 77),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z622,Z5370,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5906,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u75 Z2235 75),(R Z6934 u77 77),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3405,Z7550,Z3405,Z3405⟩⟩,⟨⟨Z971,Z5484,Z971,Z971⟩,⟨Z1758,(R Z6182 u74 74),Z1758,Z1758⟩,⟨(R u112 Z2435 112),(R Z7075 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4212,Z7739,Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z189,Z4896,Z189,Z189⟩,⟨Z1164,Z5713,Z1164,Z1164⟩,⟨(R u54 Z1934 54),(R Z6580 u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2837,(R Z7231 u74 74),Z2837,Z2837⟩⟩,⟨⟨Z359,Z5255,Z359,Z359⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5811,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2076 112),Z6802,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u61 Z3109 61),(R Z7453 u77 77),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z724,Z5391,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5996,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),Z6962,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3515,(R Z7591 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z997,Z5508,Z997,Z997⟩,⟨Z1800,(R Z6296 u77 77),Z1800,Z1800⟩,⟨(R u112 Z2483 112),Z7099,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4596,Z7778,Z4596,Z4596⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5012,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1193,Z5743,Z1193,Z1193⟩,⟨(R Z1974 u118 118),Z6692,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7265 u74 74),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5288,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1430 32),Z5832,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2156,Z6827,Z2156,Z2156⟩,⟨(R u61 Z3222 61),(R (R Z7476 u77 77) u116 116),(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5413,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z6056,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2345 u77 77) u125 125),Z6999,(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,⟨Z3656,Z7628,Z3656,Z3656⟩⟩,⟨⟨(R Z1037 u116 116),Z5560,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1825,(R Z6334 u77 77),Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z7137,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z4732,Z7827,Z4732,Z4732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4746,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5565,Z1042,Z1042⟩,⟨Z1839,Z6352,Z1839,Z1839⟩,⟨(R Z2626 u116 116),Z7145,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z281,Z5053,Z281,Z281⟩,⟨Z1198,Z5748,Z1198,Z1198⟩,⟨Z1989,Z6718,Z1989,Z1989⟩,⟨Z2987,(R (R Z7272 u74 74) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u9 Z466 9),Z5305,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1445 96),Z5837,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6849,Z2167,Z2167⟩,⟨Z3255,Z7489,Z3255,Z3255⟩⟩,⟨⟨Z894,Z5420,Z894,Z894⟩,⟨(R u96 Z1651 96),Z6072,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),Z7006,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3708,Z7648,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4782,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1093 u81 81),Z5616,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨(R u54 Z2754 54),(R (R Z7195 u74 74) u77 77),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z299,Z5144,Z299,Z299⟩,⟨(R u96 Z1242 96),Z5770,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,(R Z6750 u74 74),Z2021,Z2021⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7405 u77 77) u116 116),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5338,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1519,Z5863,Z1519,Z1519⟩,⟨(R u75 Z2219 75),(R Z6904 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3333,Z7528,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u81 81),Z5467,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6136,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),(R Z7045 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3861,Z7670,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z178,Z4860,Z178,Z178⟩,⟨Z1138,Z5694,Z1138,Z1138⟩,⟨Z1919,Z6484,Z1919,Z1919⟩,⟨Z2822,(R Z7217 u74 74),Z2822,Z2822⟩⟩,⟨⟨Z346,Z5205,Z346,Z346⟩,⟨(R u89 Z1338 89),Z5788,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2048 48),(R Z6786 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3067,(R (R Z7428 u77 77) u116 116),Z3067,Z3067⟩⟩,⟨⟨Z676,Z5375,Z676,Z676⟩,⟨(R u32 Z1575 32),Z5960,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2249 48),(R Z6942 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3437,Z7568,Z3437,Z3437⟩⟩,⟨⟨(R Z983 u81 81),Z5496,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1763,(R Z6198 u74 74),Z1763,Z1763⟩,⟨(R u112 Z2472 112),Z7082,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4344,Z7752,Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4903,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,Z5720,Z1180,Z1180⟩,⟨Z1946,(R Z6608 u116 116),Z1946,Z1946⟩,⟨(R u54 Z2843 54),(R Z7248 u74 74),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z379,Z5260,Z379,Z379⟩,⟨(R u89 Z1399 89),Z5816,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),Z6809,(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,⟨(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R Z7459 u77 77),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R Z747 u11 11),Z5399,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1607 96),Z6019,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u61 Z2305 61),Z6973,(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3572,Z7598,Z3572,Z3572⟩⟩,⟨⟨Z1010,Z5537,Z1010,Z1010⟩,⟨Z1812,(R Z6310 u77 77),Z1812,Z1812⟩,⟨(R u113 Z2507 113),Z7110,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z4632,Z7791,Z4632,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5576,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1845,Z6366,Z1845,Z1845⟩,⟨Z2648,(R Z7152 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z286,Z5071,Z286,Z286⟩,⟨(R u32 Z1206 32),Z5752,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1996,(R Z6725 u116 116),Z1996,Z1996⟩,⟨(R Z2994 u121 121),(R (R Z7279 u74 74) u116 116),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z475,Z5310,Z475,Z475⟩,⟨(R u96 Z1452 96),Z5850,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),(R Z6863 u116 116),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3261 u125 125),Z7494,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z920,Z5428,Z920,Z920⟩,⟨(R u96 Z1655 96),Z6088,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),Z7018,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3759,Z7653,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,Z5628,Z1101,Z1101⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6428 u116 116),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R Z7200 u74 74) u77 77),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z310,Z5148,Z310,Z310⟩,⟨(R u89 Z1281 89),Z5775,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2025,(R Z6755 u74 74),Z2025,Z2025⟩,⟨Z3034,(R Z7411 u77 77),Z3034,Z3034⟩⟩,⟨⟨(R Z590 u11 11),Z5359,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1535 32),Z5867,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,(R Z6909 u74 74),Z2227,Z2227⟩,⟨Z3341,Z7535,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5476,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1751,(R Z6148 u116 116),Z1751,Z1751⟩,⟨(R u112 Z2428 112),(R Z7050 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3875,Z7682,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z182,Z4874,Z182,Z182⟩,⟨(R Z1145 u118 118),Z5703,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1924,Z6544,Z1924,Z1924⟩,⟨Z2830,(R (R Z7221 u74 74) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z350,Z5224,Z350,Z350⟩,⟨Z1351,Z5798,Z1351,Z1351⟩,⟨(R u112 Z2064 112),(R Z6791 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,(R Z7444 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z694,Z5379,Z694,Z694⟩,⟨(R u32 Z1579 32),(R Z5972 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z6950,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3454,(R Z7572 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z988 u81 81),Z5501,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6208 u74 74),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2476 112),Z7087,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4484,Z7764,Z4484,Z4484⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4921,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z5727,Z1186,Z1186⟩,⟨Z1957,(R Z6632 u116 116),Z1957,Z1957⟩,⟨(R Z2890 u118 118),(R Z7253 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z389,Z5266,Z389,Z389⟩,⟨(R u75 Z1403 75),Z5825,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6816,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u61 Z3165 61),(R Z7465 u77 77),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨(R u75 Z769 75),Z5405,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u32 Z1631 32),(R Z6034 u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u61 Z2314 61),Z6978,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨Z3617,Z7605,Z3617,Z3617⟩⟩,⟨⟨Z1017,Z5543,Z1017,Z1017⟩,⟨Z1817,(R Z6318 u77 77),Z1817,Z1817⟩,⟨(R u113 Z2516 113),Z7116,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z4664,Z7800,Z4664,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5581,Z1076,Z1076⟩,⟨Z1853,(R Z6380 u116 116),Z1853,Z1853⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7161 u116 116),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z291,Z5100,Z291,Z291⟩,⟨(R u32 Z1219 32),Z5759,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R Z6733 u77 77),Z2007,Z2007⟩,⟨Z2998,(R Z7288 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u75 Z546 75),Z5323,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1466,Z5855,Z1466,Z1466⟩,⟨(R Z2188 u74 74),(R Z6884 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7503,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z924,Z5453,Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6104 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),(R Z7025 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3763,Z7658,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,Z4822,Z160,Z160⟩,⟨(R u54 Z1114 54),Z5659,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1901,Z6456,Z1901,Z1901⟩,⟨Z2797,(R Z7206 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z329,Z5164,Z329,Z329⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5779,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2029,(R Z6761 u74 74),Z2029,Z2029⟩,⟨(R Z3046 u121 121),(R Z7416 u77 77),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z5364,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z5871,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2231 75),(R Z6914 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3395,Z7544,Z3395,Z3395⟩⟩,⟨⟨Z967,Z5480,Z967,Z967⟩,⟨Z1755,(R (R Z6174 u74 74) u77 77),Z1755,Z1755⟩,⟨(R u112 Z2432 112),(R Z7070 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4092,Z7734,Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z186,Z4881,Z186,Z186⟩,⟨Z1159,Z5708,Z1159,Z1159⟩,⟨(R u54 Z1930 54),Z6564,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2834,(R Z7228 u74 74),Z2834,Z2834⟩⟩,⟨⟨Z354,Z5231,Z354,Z354⟩,⟨(R (R Z1383 u11 11) u25 25),Z5808,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2071 112),Z6797,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3103 u116 116),(R Z7449 u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5387,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1599 96),Z5980,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),Z6957,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3462,Z7588,Z3462,Z3462⟩⟩,⟨⟨Z992,Z5505,Z992,Z992⟩,⟨Z1797,(R Z6224 u74 74),Z1797,Z1797⟩,⟨(R u112 Z2480 112),Z7093,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4560,Z7773,Z4560,Z4560⟩⟩⟩,⟨⟨⟨Z262,Z5001,Z262,Z262⟩,⟨Z1190,Z5738,Z1190,Z1190⟩,⟨(R Z1971 u118 118),(R Z6660 u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2959,(R (R Z7259 u74 74) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z403,Z5280,Z403,Z403⟩,⟨(R u32 Z1420 32),Z5829,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2145,Z6822,Z2145,Z2145⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7471 u77 77),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5410,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z6046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2342 u125 125),(R Z6995 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3652,Z7615,Z3652,Z3652⟩⟩,⟨⟨Z1027,Z5550,Z1027,Z1027⟩,⟨Z1821,(R (R Z6326 u77 77) u116 116),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z7131 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z4716,(R Z7819 u116 116),Z4716,Z4716⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4773,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1088,Z5585,Z1088,Z1088⟩,⟨(R Z1867 u116 116),Z6402,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2731 u118 118) u125 125),(R (R Z7190 u74 74) u77 77),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨Z295,Z5137,Z295,Z295⟩,⟨(R u96 Z1235 96),Z5765,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z6741,Z2016,Z2016⟩,⟨Z3009,(R Z7401 u77 77),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z558 75),Z5334,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u61 Z1486 61),Z5859,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨Z2203,Z6897,Z2203,Z2203⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7523,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z929,Z5459,Z929,Z929⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨(R u112 Z2388 112),(R Z7040 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3831,Z7664,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z173,Z4850,Z173,Z173⟩,⟨Z1126,Z5671,Z1126,Z1126⟩,⟨Z1911,Z6467,Z1911,Z1911⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7211 u74 74),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z336,Z5185,Z336,Z336⟩,⟨(R Z1330 u25 25),Z5784,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2041 48),(R Z6781 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3051 u121 121),(R Z7421 u77 77),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u9 Z625 9),Z5371,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1560 96),Z5922,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2236,(R Z6936 u77 77),Z2236,Z2236⟩,⟨Z3432,(R Z7553 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z972,Z5486,Z972,Z972⟩,⟨Z1759,(R Z6185 u74 74),Z1759,Z1759⟩,⟨(R u112 Z2436 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4224,Z7741,Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z190,Z4897,Z190,Z190⟩,⟨Z1167,Z5714,Z1167,Z1167⟩,⟨(R u54 Z1936 54),Z6588,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2838,(R (R Z7232 u74 74) u116 116),Z2838,Z2838⟩⟩,⟨⟨Z374,Z5256,Z374,Z374⟩,⟨(R u89 Z1390 89),Z5812,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2083,Z6803,Z2083,Z2083⟩,⟨(R u61 Z3115 61),(R Z7454 u77 77),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z738,Z5392,Z738,Z738⟩,⟨(R u96 Z1603 96),Z6000,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),Z6964,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3528,Z7593,Z3528,Z3528⟩⟩,⟨⟨Z999,Z5513,Z999,Z999⟩,⟨Z1801,(R Z6298 u77 77),Z1801,Z1801⟩,⟨(R u112 Z2484 112),Z7100,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4604,Z7779,Z4604,Z4604⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5020,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1194,Z5744,Z1194,Z1194⟩,⟨(R Z1975 u118 118),Z6696,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7266 u74 74) u116 116),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5291,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1431 32),Z5833,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2159,Z6841,Z2159,Z2159⟩,⟨(R u61 Z3223 61),(R (R Z7477 u77 77) u116 116),(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z6062,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2346 u77 77) u125 125),Z7001,(R (R Z2346 u77 77) u125 125),(R (R Z2346 u77 77) u125 125)⟩,⟨Z3658,Z7643,Z3658,Z3658⟩⟩,⟨⟨(R Z1038 u116 116),Z5561,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1826,(R Z6336 u77 77),Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z7138,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4733,Z7828,Z4733,Z4733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4749,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5572,Z1044,Z1044⟩,⟨Z1840,Z6356,Z1840,Z1840⟩,⟨Z2645,(R Z7146 u116 116),Z2645,Z2645⟩⟩,⟨⟨Z282,Z5056,Z282,Z282⟩,⟨Z1199,Z5749,Z1199,Z1199⟩,⟨Z1990,Z6719,Z1990,Z1990⟩,⟨Z2988,(R Z7274 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z469 9),Z5306,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1446 96),Z5844,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6852,Z2168,Z2168⟩,⟨Z3257,Z7491,Z3257,Z3257⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5422,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1652 96),Z6074,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z7007,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3710,Z7649,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4796,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1094 u81 81),Z5621,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1873,Z6421,Z1873,Z1873⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R (R Z7196 u74 74) u77 77) u116 116),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z300,Z5145,Z300,Z300⟩,⟨(R u96 Z1244 96),Z5771,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,(R Z6751 u74 74),Z2022,Z2022⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7407 u77 77),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5339,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5864,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2223,(R Z6905 u74 74),Z2223,Z2223⟩,⟨Z3335,Z7529,Z3335,Z3335⟩⟩,⟨⟨(R Z934 u81 81),Z5472,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6140,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R Z7046 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3862,Z7671,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z179,Z4862,Z179,Z179⟩,⟨Z1142,Z5698,Z1142,Z1142⟩,⟨Z1920,Z6488,Z1920,Z1920⟩,⟨Z2827,(R Z7218 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z347,Z5211,Z347,Z347⟩,⟨(R u89 Z1340 89),Z5791,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2050 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3073,(R Z7430 u77 77),Z3073,Z3073⟩⟩,⟨⟨Z677,Z5376,Z677,Z677⟩,⟨(R u32 Z1576 32),(R Z5962 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2254 48),(R Z6943 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3439,Z7569,Z3439,Z3439⟩⟩,⟨⟨(R Z984 u81 81),Z5497,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1765,(R Z6200 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z7083,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4392,(R Z7755 u116 116),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4905,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,Z5721,Z1181,Z1181⟩,⟨Z1951,Z6616,Z1951,Z1951⟩,⟨(R u54 Z2844 54),(R Z7249 u74 74),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z380,Z5263,Z380,Z380⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5819,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2110,Z6811,Z2110,Z2110⟩,⟨(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R Z7461 u77 77),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R Z749 u11 11),Z5401,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1608 96),Z6020,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u61 Z2311 61),Z6974,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3579,(R Z7599 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z1014,Z5538,Z1014,Z1014⟩,⟨Z1813,(R Z6312 u77 77),Z1813,Z1813⟩,⟨(R u113 Z2509 113),Z7111,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z4640,Z7792,Z4640,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4753,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5577,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1846,Z6368,Z1846,Z1846⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7154,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z287,Z5072,Z287,Z287⟩,⟨(R u32 Z1209 32),Z5756,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2001,Z6727,Z2001,Z2001⟩,⟨(R Z2995 u121 121),(R (R Z7280 u74 74) u116 116),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z478,Z5312,Z478,Z478⟩,⟨(R u96 Z1456 96),Z5852,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),Z6865,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3262,(R Z7495 u116 116),Z3262,Z3262⟩⟩,⟨⟨Z921,Z5429,Z921,Z921⟩,⟨(R u96 Z1656 96),Z6092,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),Z7019,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3760,(R Z7654 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,Z4812,Z141,Z141⟩,⟨(R u54 Z1102 54),Z5648,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6436,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2787,(R Z7202 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z320,Z5156,Z320,Z320⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5776,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2026,(R Z6757 u74 74),Z2026,Z2026⟩,⟨Z3035,(R Z7413 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z591,Z5360,Z591,Z591⟩,⟨(R u96 Z1546 96),Z5868,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2228 75),(R Z6910 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3392,Z7537,Z3392,Z3392⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5477,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1752,Z6156,Z1752,Z1752⟩,⟨(R u112 Z2429 112),(R Z7051 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3881,Z7683,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z183,Z4875,Z183,Z183⟩,⟨(R Z1146 u118 118),Z5704,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1925,(R Z6548 u116 116),Z1925,Z1925⟩,⟨Z2831,(R Z7223 u74 74),Z2831,Z2831⟩⟩,⟨⟨Z351,Z5225,Z351,Z351⟩,⟨(R Z1359 u74 74),Z5803,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2065 112),Z6793,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3078,(R Z7445 u77 77),Z3078,Z3078⟩⟩,⟨⟨Z695,Z5380,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5976,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6952,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3456,Z7574,Z3456,Z3456⟩⟩,⟨⟨Z989,Z5502,Z989,Z989⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z6210 u74 74) u116 116),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2477 112),(R Z7089 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4512,Z7766,Z4512,Z4512⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4926,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z5728,Z1187,Z1187⟩,⟨Z1959,Z6640,Z1959,Z1959⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7254 u74 74),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z391,Z5267,Z391,Z391⟩,⟨(R u75 Z1405 75),Z5826,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6819,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u61 (R u54 Z3166 54) 61),(R Z7466 u77 77),(R u61 (R u54 Z3166 54) 61),(R u61 (R u54 Z3166 54) 61)⟩⟩,⟨⟨(R Z774 u77 77),Z5407,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1633 32),(R Z6036 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u61 Z2315 61),Z6979,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3618,Z7608,Z3618,Z3618⟩⟩,⟨⟨Z1018,Z5547,Z1018,Z1018⟩,⟨Z1818,(R Z6320 u77 77),Z1818,Z1818⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7128,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z4676,Z7801,Z4676,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4766,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5582,Z1077,Z1077⟩,⟨Z1859,Z6388,Z1859,Z1859⟩,⟨(R u113 Z2719 113),Z7168,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z5101,Z292,Z292⟩,⟨(R u32 Z1221 32),Z5760,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z6734,Z2010,Z2010⟩,⟨Z2999,(R Z7290 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z547 75),Z5325,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u61 Z1476 61),Z5856,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨Z2189,(R Z6886 u77 77),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7508,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z925,Z5454,Z925,Z925⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6110 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),Z7031,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3764,Z7660,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z161,Z4825,Z161,Z161⟩,⟨Z1116,Z5668,Z1116,Z1116⟩,⟨Z1905,Z6460,Z1905,Z1905⟩,⟨Z2807,(R Z7207 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z330,Z5167,Z330,Z330⟩,⟨Z1307,Z5780,Z1307,Z1307⟩,⟨(R u48 Z2032 48),(R Z6762 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3047 u121 121),(R (R Z7417 u77 77) u116 116),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z5368,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1557 96),Z5872,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2233 75),(R Z6932 u77 77),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3397,(R Z7546 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z968,Z5482,Z968,Z968⟩,⟨Z1756,(R Z6178 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2433 112),(R Z7072 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4096,(R Z7735 u116 116),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z187,Z4882,Z187,Z187⟩,⟨Z1160,Z5711,Z1160,Z1160⟩,⟨Z1931,Z6572,Z1931,Z1931⟩,⟨Z2835,(R Z7229 u74 74),Z2835,Z2835⟩⟩,⟨⟨Z356,Z5233,Z356,Z356⟩,⟨(R Z1385 u11 11),Z5809,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2073 112),Z6799,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3104 u116 116),(R Z7450 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z721 u77 77),Z5388,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1600 96),Z5984,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),Z6959,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3463,Z7589,Z3463,Z3463⟩⟩,⟨⟨Z993,Z5506,Z993,Z993⟩,⟨Z1798,(R Z6228 u74 74),Z1798,Z1798⟩,⟨(R u112 Z2481 112),Z7095,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4572,Z7774,Z4572,Z4572⟩⟩⟩,⟨⟨⟨Z263,Z5003,Z263,Z263⟩,⟨Z1191,Z5741,Z1191,Z1191⟩,⟨Z1972,(R Z6664 u116 116),Z1972,Z1972⟩,⟨Z2962,(R Z7261 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z404,Z5283,Z404,Z404⟩,⟨(R u32 Z1424 32),Z5830,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2146,(R Z6823 u116 116),Z2146,Z2146⟩,⟨(R Z3207 u125 125),(R Z7472 u77 77),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5411,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z6048,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2343 u77 77),Z6997,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3653,Z7616,Z3653,Z3653⟩⟩,⟨⟨Z1029,Z5555,Z1029,Z1029⟩,⟨Z1822,(R (R Z6328 u77 77) u116 116),Z1822,Z1822⟩,⟨(R (R Z2574 u116 116) u118 118),Z7133,(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,⟨Z4720,(R Z7820 u116 116),Z4720,Z4720⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1089 u81 81),Z5586,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1868 u116 116),Z6404,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u54 Z2748 54),(R (R Z7192 u74 74) u77 77),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z296,Z5139,Z296,Z296⟩,⟨(R u96 Z1236 96),Z5766,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2017,(R Z6742 u116 116),Z2017,Z2017⟩,⟨Z3018,(R Z7402 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5335,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 Z1497 89),Z5860,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2206,Z6899,Z2206,Z2206⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7524,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z930 u81 81),Z5462,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1723,Z6124,Z1723,Z1723⟩,⟨(R u112 Z2389 112),(R Z7041 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3832,Z7665,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z174,Z4854,Z174,Z174⟩,⟨Z1127,Z5679,Z1127,Z1127⟩,⟨Z1912,Z6468,Z1912,Z1912⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7212 u74 74),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z340,Z5186,Z340,Z340⟩,⟨Z1333,Z5785,Z1333,Z1333⟩,⟨(R u48 Z2044 48),(R Z6783 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3052,(R Z7424 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z628,Z5372,Z628,Z628⟩,⟨Z1572,(R Z5930 u116 116),Z1572,Z1572⟩,⟨Z2242,(R Z6937 u77 77),Z2242,Z2242⟩,⟨Z3433,(R Z7555 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z979,Z5487,Z979,Z979⟩,⟨Z1760,(R Z6186 u74 74),Z1760,Z1760⟩,⟨(R u112 Z2437 112),(R Z7078 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4236,(R Z7748 u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z191,Z4899,Z191,Z191⟩,⟨Z1175,Z5715,Z1175,Z1175⟩,⟨(R u54 Z1941 54),Z6592,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2839,(R Z7234 u74 74),Z2839,Z2839⟩⟩,⟨⟨Z375,Z5257,Z375,Z375⟩,⟨Z1395,Z5813,Z1395,Z1395⟩,⟨(R u9 Z2087 9),Z6804,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u61 Z3121 61),(R (R Z7455 u77 77) u116 116),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z739,Z5393,Z739,Z739⟩,⟨(R u96 Z1604 96),(R Z6008 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),(R Z6965 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3564,Z7594,Z3564,Z3564⟩⟩,⟨⟨Z1002,Z5526,Z1002,Z1002⟩,⟨Z1808,(R Z6300 u77 77),Z1808,Z1808⟩,⟨(R u112 Z2485 112),Z7103,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4620,Z7780,Z4620,Z4620⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5024,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1195,Z5745,Z1195,Z1195⟩,⟨(R Z1976 u118 118),Z6704,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7268 u74 74),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5298,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1432 32),Z5834,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2162,(R Z6842 u116 116),Z2162,Z2162⟩,⟨(R u61 Z3224 61),(R Z7483 u77 77),(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5415,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z6064,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2347 u77 77) u125 125),Z7002,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3660,Z7644,Z3660,Z3660⟩⟩,⟨⟨(R Z1039 u116 116),Z5562,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1827,(R Z6338 u77 77),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z7139 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4734⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36446 ok36446)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s43168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 7305631313796454940698) (lf 57349)) (node (lf 1368103) (lf 3539327) (lf 1153052361255551086) (lf 1368103)) (node (lf 106115691421857) (lf 9150449844055423057960) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585337444088807456) (lf 1112511164489383968) (lf 1585337444088807456) (lf 1585337444088807456))) (node (node (lf 1225023082331373582) (lf 70926889525313) (lf 8707655924293503942688) (lf 1225023082331373582)) (node (lf 131404458762415) (lf 1135014319756378152) (lf 131404458762415) (lf 131404458762415)) (node (lf 745549) (lf 9150485876150976970798) (lf 745549) (lf 745549)) (node (lf 1108016365720846502) (lf 1112518863486812228) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 32437673631771) (lf 3277083) (lf 8781541981979301953572) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 1026930679290298440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080978823360118984) (lf 9298194943326812946490) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826572574767) (lf 9445453619753585475598) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8191210140627843104910) (lf 3211601) (lf 990906279847919676) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 9371846795140289593372) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794139) (lf 9372026979807314968678) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 6936696429023057936404) (lf 2007267) (lf 2007267)))) (node (node (node (lf 2483200005) (lf 141304224719069) (lf 7305703371390492999706) (lf 2483200005)) (node (lf 10920724719606218145828) (lf 1035935126880305176) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933327044768) (lf 9298239969427482083368) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345474209) (lf 120958292885540) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 83418980840616371454885892) (lf 141304358772929) (lf 8781532972581023940640) (lf 83418980840616371454885892)) (node (lf 4362477615) (lf 878304193596047406) (lf 4362477615) (lf 4362477615)) (node (lf 1925339) (lf 9372026949020989390894) (lf 1925339) (lf 1925339)) (node (lf 7584129065) (lf 1112511167710609488) (lf 7584129065) (lf 7584129065))) (node (node (lf 33537319477275) (lf 3309867) (lf 7231970450385677025328) (lf 33537319477275)) (node (lf 2023615) (lf 1035945575126450262) (lf 2023615) (lf 2023615)) (node (lf 14832804051) (lf 8855464081656258527296) (lf 14832804051) (lf 14832804051)) (node (lf 8855513644349823500462) (lf 8191147080333092323342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4362346521) (lf 3318163) (lf 990900782826569796) (lf 4362346521)) (node (lf 106115557138589) (lf 7084360459103108497438) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766869) (lf 1112503466699915278) (lf 139103053766869) (lf 139103053766869)) (node (lf 8121131093) (lf 8707601874500905631764) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13490135175) (lf 115457138711704186634747998) (lf 7674737332057157451802) (lf 13490135175)) (node (lf 3288703013) (lf 1035935127148740636) (lf 3288703013) (lf 3288703013)) (node (lf 954875284611965122) (lf 9150449846254446313516) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7315693667) (lf 135804451422256) (lf 7315693667) (lf 7315693667))) (node (node (lf 2080579607) (lf 9482761497348356702400) (lf 1153042461624369184) (lf 2080579607)) (node (lf 132504104607919) (lf 963877534721294388) (lf 132504104607919) (lf 132504104607919)) (node (lf 1695823) (lf 8412616116499787612212) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 1112519965682810988) (lf 16846266603) (lf 16846266603))) (node (node (lf 12684894365) (lf 3522871) (lf 990900781484392496) (lf 12684894365)) (node (lf 12416622761) (lf 1080990367493259366) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419007622332438) (lf 9371954905720602493000) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7584194641) (lf 8707745986390446866446) (lf 7584194641) (lf 7584194641))) (node (node (lf 8265006124671624773784) (lf 3211631) (lf 8781713136357328388164) (lf 8265006124671624773784)) (node (lf 4362592315) (lf 9298059819944828796958) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701855) (lf 936847138716516372) (lf 69825498701855) (lf 69825498701855)) (node (lf 16443547829) (lf 8707709960891962720276) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 3154370575) (lf 9408965512754617893054) (lf 6493992592248802672672) (lf 3154370575)) (node (lf 12684992677) (lf 1116999920575774750) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453701) (lf 9297969756748374245422) (lf 44535120453701) (lf 44535120453701)) (node (lf 134705543946405) (lf 1112511166368432188) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1261038684137005078) (lf 3375377) (lf 7305757420083579682852) (lf 1261038684137005078)) (node (lf 1466531) (lf 1116999922454822970) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 9372026952319524274228) (lf 16040714439) (lf 16040714439)) (node (lf 132507057873069) (lf 7231817309306648477710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 105014166282395) (lf 3195205) (lf 9445732861622180626480) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 9150395792063801491480) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101239497) (lf 9150621006130030886998) (lf 15101239497) (lf 15101239497)) (node (lf 141303419347121) (lf 1071977667123593230) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88255274414894044227608580) (lf 3473785) (lf 9445795924111591833670) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 6641611585233067819048) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579599) (lf 792721498770374688) (lf 140202699579599) (lf 140202699579599)) (node (lf 1153058410315284664) (lf 8191291198819703324692) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 286727) (lf 14020102025499227619436) (lf 8707583863400931000346) (lf 286727)) (node (lf 11342766243) (lf 878288798956634136) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 9150485872852442087464) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212065) (lf 1071955128343183392) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10134659219) (lf 70926620958785) (lf 7305757417884556427296) (lf 10134659219)) (node (lf 855780697969049742) (lf 878307491996762156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 876623) (lf 8486511175887282241582) (lf 876623) (lf 876623)) (node (lf 7584145509) (lf 1153057307447263300) (lf 7584145509) (lf 7584145509))) (node (node (lf 10404369013426366930962) (lf 3359007) (lf 8707800041680603316260) (lf 10404369013426366930962)) (node (lf 516119) (lf 1135017070347386952) (lf 516119) (lf 516119)) (node (lf 1728595) (lf 8412616123096857378880) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332567638062) (lf 7305649321597894688782) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18144022470681) (lf 3375445) (lf 9445669817824467091516) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 8486258965512056012830) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12765696389844703002650) (lf 9372081032898448162936) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023651) (lf 990879888884105236) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4764852231) (lf 139104664527069) (lf 8707655920994969059354) (lf 4764852231)) (node (lf 101716705222821) (lf 1144021517937393688) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 8412499018511429255212) (lf 581699) (lf 581699)) (node (lf 141302345375905) (lf 1112518861339328548) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 99516339626131) (lf 141304224686305) (lf 8191246169420499304480) (lf 99516339626131)) (node (lf 4362477613) (lf 963877534318641198) (lf 4362477613) (lf 4362477613)) (node (lf 7315529805) (lf 8264979113515059462196) (lf 7315529805) (lf 7315529805)) (node (lf 8121098313) (lf 1112519963803762768) (lf 8121098313) (lf 8121098313))) (node (node (lf 88521223397525) (lf 3178801) (lf 8191201142220318539824) (lf 88521223397525)) (node (lf 9076653869361316282518) (lf 1144031966183538774) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 121510330785941) (lf 8855473088855513284672) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 7231970431693979353102) (lf 1974385) (lf 1974385))) (node (node (lf 88521357631641) (lf 3490145) (lf 9445624786226239815748) (lf 88521357631641)) (node (lf 139101174472861) (lf 8412553054010376405022) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053717661) (lf 135804451143694) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566517) (lf 7305703368091958116372) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13423018118) (lf 141304358985967) (lf 8781541976481743814682) (lf 13423018118)) (node (lf 7315234853) (lf 1144021518205829148) (lf 7315234853) (lf 7315234853)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 1071953475719815216) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10268893319) (lf 3293443) (lf 9445795903220870905888) (lf 10268893319)) (node (lf 132504104607913) (lf 1080971125033140276) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465167) (lf 9150548929844295155764) (lf 5436465167) (lf 5436465167)) (node (lf 1941613) (lf 6051198666989325418510) (lf 1941613) (lf 1941613))) (node (node (lf 121508719730837) (lf 3178813) (lf 9445624775231123537968) (lf 121508719730837)) (node (lf 12953526425) (lf 1117024662070427760) (lf 12953526425) (lf 12953526425)) (node (lf 14967038151) (lf 9371972920119112007752) (lf 14967038151) (lf 14967038151)) (node (lf 62129722499121) (lf 990900779202691086) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 303139) (lf 3342703) (lf 8191291226307494019142) (lf 303139)) (node (lf 4228341807) (lf 9150593953745941037086) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 1062947928283119636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1040503) (lf 7674728321559367811092) (lf 1040503) (lf 1040503)))) (node (node (node (lf 113811198828687) (lf 70927023841377) (lf 7674584212968361459744) (lf 113811198828687)) (node (lf 1062952877965025444) (lf 878297596123529256) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1477224663142154308) (lf 9150422825756193669166) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1099004218327990436) (lf 1112519962461585468) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805780631) (lf 3227925) (lf 9445579732637779984420) (lf 10805780631)) (node (lf 33538661720085) (lf 954870336271843392) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714383) (lf 8855301948771138011194) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823917) (lf 8707556835206096961550) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 105014166282383) (lf 3162439) (lf 7674728343549600366652) (lf 105014166282383)) (node (lf 35738222026781) (lf 9298023787849274884120) (lf 35738222026781) (lf 35738222026781)) (node (lf 14295834777) (lf 9371972933313251541088) (lf 14295834777) (lf 14295834777)) (node (lf 1153054011731837104) (lf 8781713106670514438158) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99517413499043) (lf 3219847) (lf 1153042464845594704) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 7822203205952626606120) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161194654) (lf 846775146974248992) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523833435) (lf 999920073488187412) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 9518817198302440767492) (lf 14020088513050675347516) (lf 6936714446720102334490) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 878300893584719896) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 8855446054063609479208) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 1112485875990003748) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1220629) (lf 141304359002353) (lf 8707709967489032486944) (lf 1220629)) (node (lf 8781505959783715618958) (lf 1008913530458210348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679555) (lf 8855464071760653877294) (lf 1679555) (lf 1679555)) (node (lf 8121098343) (lf 135804451602502) (lf 8121098343) (lf 8121098343))) (node (node (lf 102815008776339) (lf 3260709) (lf 1062970469345230884) (lf 102815008776339)) (node (lf 1515687) (lf 1026937276360065108) (lf 1515687) (lf 1515687)) (node (lf 14295916691) (lf 9371846814931498893376) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 8707601871202370748430) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 35736342749209) (lf 3359063) (lf 1153042463503417404) (lf 35736342749209)) (node (lf 106115557187741) (lf 8412490003615593103390) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832853147) (lf 1112477078420455438) (lf 14832853147) (lf 14832853147)) (node (lf 2056371) (lf 9445453623052120358932) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1368199) (lf 9445872513900345131228) (lf 7674692296060883664922) (lf 1368199)) (node (lf 828759099802173604) (lf 878297595318222876) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1859779) (lf 9371729710346070769708) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 1112492473865175088) (lf 15504023779) (lf 15504023779))) (node (node (lf 117110136316053) (lf 141303956250817) (lf 990906277968871456) (lf 117110136316053)) (node (lf 7583703081) (lf 1080971124630487086) (lf 7583703081) (lf 7583703081)) (node (lf 15906513101) (lf 9297996781644673400884) (lf 15906513101) (lf 15906513101)) (node (lf 13282160192310947151912) (lf 135805525524588) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 10537361557) (lf 3424565) (lf 7305793455477668479024) (lf 10537361557)) (node (lf 3825639449) (lf 1117015865977405536) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 9298239982621621616704) (lf 16443416773) (lf 16443416773)) (node (lf 62129856946225) (lf 8191201123528620867598) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 123705863954585) (lf 3228009) (lf 8781587035567761784900) (lf 123705863954585)) (node (lf 139100905906333) (lf 8412580075608140677150) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811278492) (lf 1071955127135223822) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980582645) (lf 8707655917696434176020) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13758734493) (lf 141304358887615) (lf 8781587012478017601562) (lf 13758734493)) (node (lf 59927477755949) (lf 878304192522305566) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217785703672605851654) (lf 9298276000423524368428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 1153057306105086000) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10671546503) (lf 3547567) (lf 7305703376888051138596) (lf 10671546503)) (node (lf 1080969475564880044) (lf 878307492936286266) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7449862223) (lf 9150593965840568942644) (lf 7449862223) (lf 7449862223)) (node (lf 68726792429613) (lf 7305577264003856629774) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18144022454287) (lf 3350935) (lf 8781587024572645507120) (lf 18144022454287)) (node (lf 16711622809) (lf 1144050657881211000) (lf 16711622809) (lf 16711622809)) (node (lf 16711868629) (lf 9150666034429723279432) (lf 16711868629) (lf 16711868629)) (node (lf 70926083956785) (lf 9445624756539425865742) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1351717) (lf 3424627) (lf 999920076843630662) (lf 1351717)) (node (lf 8523341871) (lf 9150611968144450551838) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862875) (lf 1112477079225761818) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089207) (lf 9445615752638705991700) (lf 2089207) (lf 2089207)))) (node (node (node (lf 113261375897743) (lf 70927023808577) (lf 8781388857392947822624) (lf 113261375897743)) (node (lf 61026184060943) (lf 900827139132686376) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 8486367060699206123566) (lf 14027399367) (lf 14027399367)) (node (lf 6913024071) (lf 1112497972765573188) (lf 6913024071) (lf 6913024071))) (node (node (lf 101715631349909) (lf 3408153) (lf 8191237164420267802660) (lf 101715631349909)) (node (lf 103916265447573) (lf 1035935129564659776) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965257) (lf 9371846811632964010042) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167084) (lf 6936696425724523053070) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 105014032031887) (lf 3457353) (lf 8781532987974186729532) (lf 105014032031887)) (node (lf 68723570860085) (lf 8855473066865280729112) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711950489) (lf 9298276029010826690656) (lf 16711950489) (lf 16711950489)) (node (lf 1153054011597390000) (lf 6493947549655459119124) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 125905692598437) (lf 3441021) (lf 8781713142954398154832) (lf 125905692598437)) (node (lf 70922862567457) (lf 9297942731852075089960) (lf 70922862567457) (lf 70922862567457)) (node (lf 1843297) (lf 1112497970349654048) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 9445732846229017837588) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1335443) (lf 139105067180253) (lf 990882088310046746) (lf 1335443)) (node (lf 15503515783) (lf 954870333587488792) (lf 15503515783) (lf 15503515783)) (node (lf 7121298999747529801888) (lf 9150611973642008690728) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17248821469) (lf 891811143516471332) (lf 17248821469) (lf 17248821469))) (node (node (lf 46732801187861) (lf 141304358969569) (lf 7674728328156437577760) (lf 46732801187861)) (node (lf 3288719405) (lf 1116999921515298860) (lf 3288719405) (lf 3288719405)) (node (lf 1794255) (lf 8855473078959908634670) (lf 1794255) (lf 1794255)) (node (lf 8121016361) (lf 1153030368271532102) (lf 8121016361) (lf 8121016361))) (node (node (lf 981886983818403986) (lf 3162411) (lf 8781650068370359042084) (lf 981886983818403986)) (node (lf 1466535) (lf 1135023667417153620) (lf 1466535) (lf 1466535)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 7231916388498450808846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 53330676293663) (lf 3539287) (lf 8781713131959281877052) (lf 53330676293663)) (node (lf 103916399599773) (lf 8486285987109820284958) (lf 103916399599773) (lf 103916399599773)) (node (lf 14698569883) (lf 882803942785318926) (lf 14698569883) (lf 14698569883)) (node (lf 9224480056518695862450) (lf 7305649324896429572116) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 13355835527) (lf 9335178535360133824700) (lf 7674728324857902694426) (lf 13355835527)) (node (lf 1342130966160048162) (lf 954870333855924252) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 97926090784102505085681668) (lf 7084387488397454164012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 1112497971423395888) (lf 15504007331) (lf 15504007331))) (node (node (lf 954862087250813074) (lf 9482770506747171700928) (lf 9445669802431304302624) (lf 954862087250813074)) (node (lf 106114751783085) (lf 878304193998700596) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679557) (lf 8412580087702768582708) (lf 1679557) (lf 1679557)) (node (lf 893035) (lf 1062971569863491678) (lf 893035) (lf 893035))) (node (node (lf 14832345243) (lf 3359031) (lf 8707746005082144538672) (lf 14832345243)) (node (lf 8120705081) (lf 1080989267981631588) (lf 8120705081) (lf 8120705081)) (node (lf 134705007206549) (lf 9372081002112122585152) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202577) (lf 7305793436785970806798) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 123708011454621) (lf 3244397) (lf 1071977670747471940) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 9298023791147809767454) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690034775) (lf 1112479277846396948) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980549861) (lf 7305757411287486660628) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13691617436) (lf 9445881521099734106334) (lf 1071977667928899610) (lf 13691617436)) (node (lf 130304007577765) (lf 1008913529518686238) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486430125394151096454) (lf 7379508373079091216430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 125909316706469) (lf 1112503469786923068) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1253401) (lf 3244303) (lf 8707655926492527198244) (lf 1253401)) (node (lf 483379) (lf 1008913531397734458) (lf 483379) (lf 483379)) (node (lf 14966989007) (lf 8855473082258443518004) (lf 14966989007) (lf 14966989007)) (node (lf 110016824881924623630434348) (lf 8707529813608332689422) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 52228882915343) (lf 3473729) (lf 1071977669405294640) (lf 52228882915343)) (node (lf 855787295844221082) (lf 9297870665461944008728) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101255833) (lf 9150593983432754987092) (lf 15101255833) (lf 15101255833)) (node (lf 141303419363537) (lf 8781587005880947834894) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 55528894341157) (lf 3375481) (lf 8707863110767084290118) (lf 55528894341157)) (node (lf 12953575583) (lf 9150620975343705309214) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862863) (lf 936847139119169562) (lf 140202833862863) (lf 140202833862863)) (node (lf 13872528070710259515448) (lf 8707754996888236507156) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 5436219407) (lf 70926889590897) (lf 7305703374689027883040) (lf 5436219407)) (node (lf 91277957943850287122137102) (lf 1026927928699289640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399365) (lf 8265042160611307880494) (lf 14027399365) (lf 14027399365)) (node (lf 61029808365639) (lf 135804451586116) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 12416458905) (lf 3522841) (lf 7674737337554715590692) (lf 12416458905)) (node (lf 134702322458773) (lf 1144021520621748288) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579145) (lf 9298167921729048674362) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007367613317292) (lf 990879888481452046) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122608365592719) (lf 3260747) (lf 8191246184813662093372) (lf 122608365592719)) (node (lf 35738221977629) (lf 7084360458003596869660) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117015867253227672) (lf 9150621013826612281444) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1007699) (lf 990876590349172756) (lf 1007699) (lf 1007699))) (node (node (lf 1026915284316102818) (lf 3383707) (lf 1071978771869712478) (lf 1026915284316102818)) (node (lf 96718788228421268288241696) (lf 9297996775047603634216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010214945) (lf 120958292852768) (lf 70925010214945) (lf 70925010214945)) (node (lf 17114816699) (lf 6051252716781923729434) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 155653) (lf 70926889607277) (lf 7674566195271317061658) (lf 155653)) (node (lf 3154452519) (lf 3178881) (lf 8781713150650979549278) (lf 3154452519)) (node (lf 141300197744829) (lf 8412616109902717845544) (lf 141300197744829) (lf 141300197744829)) (node (lf 15101321437) (lf 1062947929088426016) (lf 15101321437) (lf 15101321437))) (node (node (lf 149538950479904) (lf 70926889394241) (lf 8781442900588476366880) (lf 149538950479904)) (node (lf 131403519221903) (lf 1144021519011135528) (lf 131403519221903) (lf 131403519221903)) (node (lf 876621) (lf 9298059828740921819182) (lf 876621) (lf 876621)) (node (lf 1108012517094375590) (lf 1071964475467087940) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10404224882845128286226) (lf 3293467) (lf 9445624768634053771300) (lf 10404224882845128286226)) (node (lf 9002857884217955877012) (lf 1035937878545055816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898670284) (lf 9150666026733141884986) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826438291503) (lf 6493992582353198022670) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140627843072142) (lf 3244369) (lf 8191291220809935880252) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 8855464061865049227292) (lf 68723570810909) (lf 68723570810909)) (node (lf 6376087579) (lf 9298276037806919712880) (lf 6376087579) (lf 6376087579)) (node (lf 2007251) (lf 7231844334202947633172) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630683653) (lf 141304224653533) (lf 7674638252865355120666) (lf 4630683653)) (node (lf 97318121824421) (lf 1080971123154092056) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602263833815416992) (lf 7084333445201925619756) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248821457) (lf 135804451323940) (lf 17248821457) (lf 17248821457))) (node (node (lf 83418980840616371656237060) (lf 141304224751857) (lf 9445615759235775758368) (lf 83418980840616371656237060)) (node (lf 62126769446959) (lf 878307492130979886) (lf 62126769446959) (lf 62126769446959)) (node (lf 1053962173398220994) (lf 7084387492795500675124) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8121000009) (lf 1062963873282097232) (lf 8121000009) (lf 8121000009))) (node (node (lf 33537051025429) (lf 3326251) (lf 7305757426680649449520) (lf 33537051025429)) (node (lf 1368215) (lf 1080981571400237142) (lf 1368215) (lf 1368215)) (node (lf 14295916741) (lf 9150611986836148224064) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762365821102) (lf 8707655914397899292686) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6509830169) (lf 3342687) (lf 8191246189211708604484) (lf 6509830169)) (node (lf 139101174472885) (lf 8264952079822667284510) (lf 139101174472885) (lf 139101174472885)) (node (lf 121510733455517) (lf 120955808931854) (lf 121510733455517) (lf 121510733455517)) (node (lf 8121131061) (lf 8781388850795878055956) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13490266247) (lf 115457138711704186634747966) (lf 990900780007997466) (lf 13490266247)) (node (lf 4094042157) (lf 1080971123422527516) (lf 4094042157) (lf 4094042157)) (node (lf 1026932878649893058) (lf 9298023798844391161900) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778806341) (lf 999897535378866224) (lf 6778806341) (lf 6778806341))) (node (node (lf 5838675991) (lf 3162371) (lf 8707863089876363362336) (lf 5838675991)) (node (lf 106114751766697) (lf 1008913530995081268) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465223) (lf 8855337974269622157364) (lf 5436465223) (lf 5436465223)) (node (lf 16040943843) (lf 1153051258992459884) (lf 16040943843) (lf 16040943843))) (node (node (lf 14832378013) (lf 3359035) (lf 8191246178216592326704) (lf 14832378013)) (node (lf 12416622745) (lf 1117019164512288870) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248573974) (lf 8486529204579442917448) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7584194609) (lf 8781532962685419290638) (lf 7584194609) (lf 7584194609))) (node (node (lf 1008911880453079192) (lf 3244399) (lf 9445795923012080205892) (lf 1008911880453079192)) (node (lf 4362592303) (lf 9371846796239801221150) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451359) (lf 1112503467102568468) (lf 69825364451359) (lf 69825364451359)) (node (lf 16443416757) (lf 8781496937186935144468) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 5301985295) (lf 2105473) (lf 6936714450018637217824) (lf 5301985295)) (node (lf 130304812884133) (lf 1135014319085289502) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528773) (lf 7084387489496965791790) (lf 4899528773) (lf 4899528773)) (node (lf 1099008066820260036) (lf 1062952878165819452) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1261038684137005076) (lf 3440913) (lf 7674692301558441803812) (lf 1261038684137005076)) (node (lf 1466515) (lf 1135014320964337722) (lf 1466515) (lf 1466515)) (node (lf 13893165199) (lf 7896071256936496496698) (lf 13893165199) (lf 13893165199)) (node (lf 130307900350637) (lf 7305604285601620901902) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 122606352326811) (lf 3227973) (lf 8781713125362212110384) (lf 122606352326811)) (node (lf 1548349) (lf 9297969744653746339864) (lf 1548349) (lf 1548349)) (node (lf 16711950549) (lf 8486529217773582450784) (lf 16711950549) (lf 16711950549)) (node (lf 132507057660081) (lf 1153042460416409614) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95119098552483) (lf 3506553) (lf 999920077514719312) (lf 95119098552483)) (node (lf 12819226783) (lf 6862972514117985091624) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 806241101060374560) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056315) (lf 8707800032884510294036) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 548871) (lf 114852675792889672658419772) (lf 8781370839695903424538) (lf 548871)) (node (lf 11745435815) (lf 878294296514854936) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 9371846801737359360040) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321425) (lf 1112519960582537248) (lf 15101321425) (lf 15101321425))) (node (node (lf 10403094675) (lf 70926084087873) (lf 7674692299359418548256) (lf 10403094675)) (node (lf 1071961176731410598) (lf 900827139401121836) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876635) (lf 8855446057362144362542) (lf 876635) (lf 876635)) (node (lf 8121016421) (lf 936857586157355078) (lf 8121016421) (lf 8121016421))) (node (node (lf 87421711769747) (lf 3440927) (lf 8781587017975575740452) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 1144024269602144328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5839167571) (lf 8486403099391829803072) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332299202606) (lf 7674584203072756809742) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 35736342749213) (lf 3391829) (lf 999920076172542012) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 9150341752166807830558) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14967087323) (lf 806225706689396750) (lf 14967087323) (lf 14967087323)) (node (lf 2023603) (lf 8191075026037589147668) (lf 2023603) (lf 2023603)))) (node (node (node (lf 4764917767) (lf 139104664527037) (lf 8781442897289941483546) (lf 4764917767)) (node (lf 11879653541) (lf 878288799225069596) (lf 11879653541) (lf 11879653541)) (node (lf 1614019) (lf 8486285994806401679404) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 1071946878650048548) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 117108525670547) (lf 141304224686273) (lf 8707755003485306273824) (lf 117108525670547)) (node (lf 7583703085) (lf 1008913530592428078) (lf 7583703085) (lf 7583703085)) (node (lf 7315497029) (lf 8486340042399976734772) (lf 7315497029) (lf 7315497029)) (node (lf 8121098281) (lf 1153035865829670992) (lf 8121098281) (lf 8121098281))) (node (node (lf 10805813403) (lf 3211569) (lf 8707709976285125509168) (lf 10805813403)) (node (lf 1515577) (lf 1026943873429831776) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 9150620994035402981440) (lf 14832804037) (lf 14832804037)) (node (lf 7584211053) (lf 7305757407988951777294) (lf 7584211053) (lf 7584211053))) (node (node (lf 106113677910173) (lf 3514795) (lf 990906280384790596) (lf 106113677910173)) (node (lf 103915996946589) (lf 9150422816960100646942) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298167940976811344076) (lf 999897533097164814) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 7852564565) (lf 7674638249566820237332) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13423149190) (lf 141304358985951) (lf 990906277566218266) (lf 13423149190)) (node (lf 7315365933) (lf 878294296917508126) (lf 7315365933) (lf 7315365933)) (node (lf 56630687899719) (lf 8486529189186280128556) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 1071955129416925232) (lf 7315693637) (lf 7315693637))) (node (node (lf 14429659287) (lf 3318163) (lf 9445804910420125663264) (lf 14429659287)) (node (lf 864788446912544936) (lf 1116999922052169780) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6375989319) (lf 9298122882434240004148) (lf 6375989319) (lf 6375989319)) (node (lf 68727060930661) (lf 6493920524759159963662) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14832607389) (lf 3244349) (lf 990906279042613296) (lf 14832607389)) (node (lf 16711688377) (lf 1135039060579942512) (lf 16711688377) (lf 16711688377)) (node (lf 14430036119) (lf 8855473093253559795784) (lf 14430036119) (lf 14430036119)) (node (lf 8657969233) (lf 8191246159524894654478) (lf 8657969233) (lf 8657969233))) (node (node (lf 11208532131) (lf 3482023) (lf 8707800060372300988486) (lf 11208532131)) (node (lf 4228341791) (lf 9298167906335885885470) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 1112518860265586708) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 974951) (lf 990899680093700116) (lf 974951) (lf 974951)))) (node (node (node (lf 95668115988614) (lf 70927023841345) (lf 990882088712699936) (lf 95668115988614)) (node (lf 1433647) (lf 878300894658461736) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 7379562416274619760686) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074083391570215076) (lf 1153024870713393212) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805780631) (lf 3277077) (lf 7305793448880598712356) (lf 10805780631)) (node (lf 93091568025198314593337380) (lf 963877535526600768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125265038) (lf 9298023806540972556346) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 8781343811501069385742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 122606352326799) (lf 3211591) (lf 990899682778054716) (lf 122606352326799)) (node (lf 68723839311931) (lf 9371846792941266337816) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711852185) (lf 9150666047623862812768) (lf 16711852185) (lf 16711852185)) (node (lf 1085498367919390896) (lf 9445795893325266255886) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 125905692565667) (lf 3375485) (lf 8707863116264642429008) (lf 125905692565667)) (node (lf 1581121) (lf 8412499016312405999656) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 882803943993278496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8523833403) (lf 1062970468271489044) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204359) (lf 14020102025498824900668) (lf 7231862351899992031258) (lf 1204359)) (node (lf 15503515811) (lf 878304192119652376) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 9371954888128416448552) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 882803944261713956) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 29139004497941) (lf 141304359002337) (lf 8781496943784004911136) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 1026927928967725100) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794253) (lf 9150611976940543574062) (lf 1794253) (lf 1794253)) (node (lf 7584145481) (lf 1112511167039520838) (lf 7584145481) (lf 7584145481))) (node (node (lf 837756402579759250) (lf 3309861) (lf 1071977668599988260) (lf 837756402579759250)) (node (lf 1515671) (lf 1035944475614822484) (lf 1515671) (lf 1515671)) (node (lf 14430134419) (lf 8855401031261475225664) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 8781388847497343172622) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 53328528793625) (lf 3408215) (lf 8707863105269526151228) (lf 53328528793625)) (node (lf 139101174472891) (lf 7084333437505344225310) (lf 139101174472891) (lf 139101174472891)) (node (lf 14967070931) (lf 806234502782550030) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 6493992585651732906004) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1630343) (lf 9445872513900345131196) (lf 8191201130125690634266) (lf 1630343)) (node (lf 3154485283) (lf 878304192388087836) (lf 3154485283) (lf 3154485283)) (node (lf 1613893) (lf 6862999537914772619308) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 882803945067020336) (lf 15772459235) (lf 15772459235))) (node (node (lf 117110136348821) (lf 141303956119745) (lf 8191291205416773091360) (lf 117110136348821)) (node (lf 7583834161) (lf 1116999921649516590) (lf 7583834161) (lf 7583834161)) (node (lf 1712333) (lf 9371783757939645825076) (lf 1712333) (lf 1712333)) (node (lf 13282196226605658472488) (lf 130856648556595) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 103914386186389) (lf 3473717) (lf 7674728336952530599984) (lf 103914386186389)) (node (lf 8120639541) (lf 1135030264486920288) (lf 8120639541) (lf 8120639541)) (node (lf 14295802005) (lf 9372026958916594040896) (lf 14295802005) (lf 14295802005)) (node (lf 8657969263) (lf 8707709957593427836942) (lf 8657969263) (lf 8657969263))) (node (node (lf 123708011454623) (lf 3309929) (lf 9445669822222513602628) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 8486367051903113101342) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298154428528259072156) (lf 1153019920428040206) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16712114405) (lf 8781442893991406600212) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1409180) (lf 141304358756543) (lf 9445669799132769419290) (lf 1409180)) (node (lf 59927477723173) (lf 878307491057238046) (lf 59927477723173) (lf 59927477723173)) (node (lf 98531217821735768159698950) (lf 9372062976718496792620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 64328208785445) (lf 882808893070671932) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 14429708439) (lf 3383707) (lf 7674638258362913259556) (lf 14429708439)) (node (lf 1080969475564880040) (lf 900827140340645946) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6375989263) (lf 9298167918430513791028) (lf 6375989263) (lf 6375989263)) (node (lf 110016824881924623630630988) (lf 7674512145478718750734) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 52229017165851) (lf 3375425) (lf 9445669811227397324848) (lf 52229017165851)) (node (lf 1531963) (lf 1144052856904466556) (lf 1531963) (lf 1531963)) (node (lf 14430150809) (lf 9298239987019668127816) (lf 14430150809) (lf 14430150809)) (node (lf 141303419363565) (lf 990906276760911886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29140078370853) (lf 3506547) (lf 1062970471626932294) (lf 29140078370853)) (node (lf 8523341855) (lf 9298185920734395400222) (lf 8523341855) (lf 8523341855)) (node (lf 123710025195679) (lf 806241100657721370) (lf 123710025195679) (lf 123710025195679)) (node (lf 2023655) (lf 7674737328758622568468) (lf 2023655) (lf 2023655)))) (node (node (node (lf 927837191354310790) (lf 70927023743073) (lf 9445471644047699640352) (lf 927837191354310790)) (node (lf 3154436111) (lf 954870334661230632) (lf 3154436111) (lf 3154436111)) (node (lf 14027399367) (lf 8855301942174068244526) (lf 14027399367) (lf 14027399367)) (node (lf 6913024039) (lf 936856486645727300) (lf 6913024039) (lf 6913024039))) (node (node (lf 10805780629) (lf 3424537) (lf 8707745998485074772004) (lf 10805780629)) (node (lf 101716973625493) (lf 1080971125838446656) (lf 101716973625493) (lf 101716973625493)) (node (lf 7584096337) (lf 9150548933142830039098) (lf 7584096337) (lf 7584096337)) (node (lf 8855504637150434525356) (lf 7231844330904412749838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 122606218076303) (lf 3162443) (lf 9445615774628938547260) (lf 122606218076303)) (node (lf 68723570860077) (lf 9298239960631389061144) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711753881) (lf 9372063005305799114848) (lf 16711753881) (lf 16711753881)) (node (lf 1007733) (lf 6936669407425293664276) (lf 1007733) (lf 1007733))) (node (node (lf 125906229469349) (lf 3506557) (lf 9445795929609149972560) (lf 125906229469349)) (node (lf 70922862469153) (lf 9371729708147047514152) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329681) (lf 936847139521822752) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980598971) (lf 8781713109969049321492) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597587) (lf 139105067180221) (lf 8707601877799440515098) (lf 1597587)) (node (lf 8486285992611741450374) (lf 963877532842246168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 8855473075661373751336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101304993) (lf 1112497970618089508) (lf 15101304993) (lf 15101304993))) (node (node (lf 83417800140907063963435012) (lf 141304358969537) (lf 990899680899006496) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 1135014320024813612) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925327) (lf 9150620984139798331438) (lf 1925327) (lf 1925327)) (node (lf 6912811049) (lf 120960239165520) (lf 6912811049) (lf 6912811049))) (node (node (lf 981886983952621714) (lf 3195179) (lf 8781713118765142343716) (lf 981886983952621714)) (node (lf 1466519) (lf 1144030866671910996) (lf 1466519) (lf 1466519)) (node (lf 1531287650685304900) (lf 9298167925027583557696) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140203773255855) (lf 7305703364793423233038) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2214830105) (lf 3490139) (lf 9445795918614033694780) (lf 2214830105)) (node (lf 139100906021037) (lf 8855220868584682405918) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846119067) (lf 891811142040076302) (lf 16846119067) (lf 16846119067)) (node (lf 2007157) (lf 7674584206371291693076) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355901063) (lf 9445872510601273245884) (lf 990899680496353306) (lf 13355901063)) (node (lf 1342130966965370924) (lf 963877533110681628) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 97926681079912863791333380) (lf 7822257251347178405932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442787) (lf 936847140595564592) (lf 15772442787) (lf 15772442787))) (node (node (lf 954862087519248530) (lf 9482770506747171569856) (lf 999920074293493792) (lf 954862087519248530)) (node (lf 132503030849709) (lf 878307492533633076) (lf 132503030849709) (lf 132503030849709)) (node (lf 15906611405) (lf 8486367063997741006900) (lf 15906611405) (lf 15906611405)) (node (lf 909419) (lf 1071978769118249054) (lf 909419) (lf 909419))) (node (node (lf 121508719730843) (lf 3408183) (lf 8781532981377116962864) (lf 121508719730843)) (node (lf 8120639529) (lf 1117018065000661092) (lf 8120639529) (lf 8120639529)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084202545) (lf 7674728318260832927758) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 123708011454617) (lf 3260781) (lf 1153042464040288324) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 8265042151815214858270) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825498701915) (lf 806241100255068180) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980549845) (lf 7674692292762348781588) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13691617436) (lf 9445881521099734106302) (lf 1153042461221715994) (lf 13691617436)) (node (lf 12685025453) (lf 1026927928028200990) (lf 12685025453) (lf 12685025453)) (node (lf 8486466154191170060422) (lf 8412526041208705155118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081079493) (lf 120958896988220) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1261025489527685140) (lf 3260687) (lf 8781442902787499622436) (lf 1261025489527685140)) (node (lf 417827) (lf 1026927929907249210) (lf 417827) (lf 417827)) (node (lf 16040730831) (lf 9298194940028278063156) (lf 16040730831) (lf 16040730831)) (node (lf 110016824868412175078228012) (lf 8781316789903305113614) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86441664369572614550765582) (lf 3522881) (lf 1153042462698111024) (lf 86441664369572614550765582)) (node (lf 1126004373065261234) (lf 6420223625954293252120) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711868617) (lf 9372026969911710318676) (lf 16711868617) (lf 16711868617)) (node (lf 141303419363505) (lf 9445669792535699652622) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88253503491431971867082756) (lf 3408249) (lf 8781650087062056714310) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9371981904228622581790) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 1112503467505221658) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249018101) (lf 8781541973183208931348) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 5436219425) (lf 70926889590881) (lf 7674638256163890004000) (lf 5436219425)) (node (lf 97318524477583) (lf 1035935127954047016) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646789) (lf 8412616113201252728878) (lf 1646789) (lf 1646789)) (node (lf 131407143526599) (lf 999906881429028932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1319065) (lf 3162395) (lf 990900780679086116) (lf 1319065)) (node (lf 6936804533563976614036) (lf 954873085252239432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 8855464078357723643962) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 8191075022739054264334) (lf 1957999) (lf 1957999))) (node (node (lf 7010483411371519295630) (lf 3293515) (lf 8707755018878469062716) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 8265006121918684200988) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117010369560772760) (lf 9150666049822886068324) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 111830139851395718072385586) (lf 8781343814799604269076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1026919682362613922) (lf 3408255) (lf 1153043565162528862) (lf 1026919682362613922)) (node (lf 96718788228421268288176160) (lf 8412580081105698816040) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1585320401457250336) (lf 135804451291168) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 16846250171) (lf 6493974574551758274586) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 286725) (lf 70926889558125) (lf 990879889286758426) (lf 286725)) (node (lf 6912548903) (lf 3211649) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 8486403086197690269736) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 1112518861070893088) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1204243) (lf 70926621089889) (lf 9445525687243228184608) (lf 1204243)) (node (lf 131403384938639) (lf 878297596391964716) (lf 131403384938639) (lf 131403384938639)) (node (lf 647235) (lf 9371846805035894243374) (lf 647235) (lf 647235)) (node (lf 1108016365720617126) (lf 1112519962998456388) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10404368998033204142098) (lf 3326235) (lf 990906278237306916) (lf 10404368998033204142098)) (node (lf 516153) (lf 1080973874818842696) (lf 516153) (lf 516153)) (node (lf 1080987069898670280) (lf 9298239979323086733370) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110621361578709332567834702) (lf 6936714440123032567822) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140077751713934) (lf 3260753) (lf 8707800054874742849596) (lf 8191210140077751713934)) (node (lf 68723570745373) (lf 8264898036627138740254) (lf 68723570745373) (lf 68723570745373)) (node (lf 6107586587) (lf 9372063014101892137072) (lf 6107586587) (lf 6107586587)) (node (lf 2007219) (lf 7305631310497920057364) (lf 2007219) (lf 2007219)))) (node (node (node (lf 4630814725) (lf 141304224653501) (lf 990888685379911706) (lf 4630814725)) (node (lf 11342766245) (lf 1116999920173121560) (lf 11342766245) (lf 11342766245)) (node (lf 1597507) (lf 7379481350381815316524) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 999897534573559844) (lf 15101206689) (lf 15101206689))) (node (node (lf 86321931657363) (lf 141304224751841) (lf 7674737335355692335136) (lf 86321931657363)) (node (lf 7583703087) (lf 900827139535339566) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 7379535397975390371892) (lf 1679437) (lf 1679437)) (node (lf 8120999977) (lf 1112518864292118608) (lf 8120999977) (lf 8120999977))) (node (node (lf 33537319477269) (lf 3440943) (lf 7674692308155511570480) (lf 33537319477269)) (node (lf 2023591) (lf 1117010368419266646) (lf 2023591) (lf 2023591)) (node (lf 14295916693) (lf 9298185939426093072448) (lf 14295916693) (lf 14295916693)) (node (lf 9372026984762097385646) (lf 8781442890692871716878) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 53330676293657) (lf 3375457) (lf 8707755023276515573828) (lf 53330676293657)) (node (lf 106115557073053) (lf 8412526032412612132894) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890928797) (lf 120958292705294) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566565) (lf 6936768486617095995412) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13490266265) (lf 115457138711704186634616894) (lf 8191246166121964421146) (lf 13490266265)) (node (lf 7315267629) (lf 1116999920441557020) (lf 7315267629) (lf 7315267629)) (node (lf 1026937276696404162) (lf 9371810775139363586092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778806309) (lf 1062947930162167856) (lf 6778806309) (lf 6778806309))) (node (node (lf 5838725143) (lf 3227907) (lf 8781650066171335786528) (lf 5838725143)) (node (lf 132503030833321) (lf 1026927929504596020) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376005711) (lf 9371846808334429126708) (lf 6376005711) (lf 6376005711)) (node (lf 16846282987) (lf 5682263785514463297550) (lf 16846282987) (lf 16846282987))) (node (node (lf 12684861589) (lf 3440955) (lf 8707755012281399296048) (lf 12684861589)) (node (lf 16711622837) (lf 1135033563021803622) (lf 16711622837) (lf 16711622837)) (node (lf 14967038163) (lf 8855464086054305038408) (lf 14967038163) (lf 14967038163)) (node (lf 70926084186193) (lf 9445615749340171108366) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1008911880453062808) (lf 3285391) (lf 9445804930211334963268) (lf 1008911880453062808)) (node (lf 4362592287) (lf 8412724190796216795166) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 120958292754452) (lf 69825364418591) (lf 69825364418591)) (node (lf 9298276040562678857908) (lf 9445579723841686962196) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9961593105864873598982) (lf 70927023841401) (lf 7231862355198526914592) (lf 9961593105864873598982)) (node (lf 15906218149) (lf 1144021518340046878) (lf 15906218149) (lf 15906218149)) (node (lf 5436416071) (lf 8412553062806469427246) (lf 5436416071) (lf 5436416071)) (node (lf 1099008066820260004) (lf 1112518862949941308) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10268893333) (lf 3457297) (lf 990895283120865316) (lf 10268893333)) (node (lf 1482805) (lf 1144021520219095098) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 8265006138411358617658) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639725) (lf 7674539167076483022862) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88521357582479) (lf 3293509) (lf 9445804919216218685488) (lf 88521357582479)) (node (lf 35738222026805) (lf 9297996766251510611992) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101239449) (lf 8855464099248444571744) (lf 15101239449) (lf 15101239449)) (node (lf 141303419117745) (lf 8707863079980758712334) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99517145063587) (lf 3539321) (lf 1062970472298020944) (lf 99517145063587)) (node (lf 17114325167) (lf 7084333443002902364200) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 792721503333777440) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523849851) (lf 8781587009179482718228) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 286739) (lf 14020102025499227619388) (lf 9445453626350655242266) (lf 286739)) (node (lf 11342766215) (lf 878296495538143256) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728433) (lf 8265096200508301541416) (lf 141300197728433) (lf 141300197728433)) (node (lf 17248821471) (lf 1153019921635999776) (lf 17248821471) (lf 17248821471))) (node (node (lf 14161240211) (lf 116061638510497148122693696) (lf 990895282852429856) (lf 14161240211)) (node (lf 1071953480082833550) (lf 954870334929666092) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12175328519692063703106) (lf 9298167915131978907694) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 6913040457) (lf 1112503470458011718) (lf 6913040457) (lf 6913040457))) (node (node (lf 102815008792731) (lf 3178789) (lf 9445669804630327558180) (lf 102815008792731)) (node (lf 1515699) (lf 963886881576763476) (lf 1515699) (lf 1515699)) (node (lf 6107603027) (lf 8855337980866691924032) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 990882087504740366) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 53328528793629) (lf 3490133) (lf 1062970470955843644) (lf 53328528793629)) (node (lf 106115557187765) (lf 9371702681051725103134) (lf 106115557187765) (lf 106115557187765)) (node (lf 14832853203) (lf 806229005224329230) (lf 14832853203) (lf 14832853203)) (node (lf 2056419) (lf 8707583860102396117012) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1171591) (lf 139104664395965) (lf 9445525683944693301274) (lf 1171591)) (node (lf 12416524453) (lf 878294296783290396) (lf 12416524453) (lf 12416524453)) (node (lf 1630403) (lf 8855220876281263800364) (lf 1630403) (lf 1630403)) (node (lf 1859683) (lf 1071955128611618852) (lf 1859683) (lf 1859683))) (node (node (lf 99516339658901) (lf 141304224555201) (lf 8781541979780278698016) (lf 99516339658901)) (node (lf 4362477609) (lf 1026927929101942830) (lf 4362477609) (lf 4362477609)) (node (lf 14027432133) (lf 8855274923874838855732) (lf 14027432133) (lf 14027432133)) (node (lf 7583899689) (lf 122060556099678) (lf 7583899689) (lf 7583899689))) (node (node (lf 103914654638235) (lf 3375413) (lf 8781496952580097933360) (lf 103914654638235)) (node (lf 4362543157) (lf 1035951072684589152) (lf 4362543157) (lf 4362543157)) (node (lf 16443482325) (lf 9298194946625347829824) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202605) (lf 7674692289463813898254) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 123705863954589) (lf 3539297) (lf 8191291225207982391364) (lf 123705863954589)) (node (lf 139100905971885) (lf 9297996769550045495326) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265136760400524181660) (lf 1062947927880466446) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 7852564533) (lf 990888684977258516) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 109962438312070) (lf 141304358985919) (lf 8191291202118238208026) (lf 109962438312070)) (node (lf 33538393350181) (lf 878297595452440606) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768226848834) (lf 9298239971626505338924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 1112519961656279088) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671546515) (lf 3326211) (lf 6936768495413189017636) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 1135014320561684532) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7449731143) (lf 8412724202890844700724) (lf 7449731143) (lf 7449731143)) (node (lf 62129722662957) (lf 6936642382528994508814) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 8117414157133615939732) (lf 3277117) (lf 8191291214212866113584) (lf 8117414157133615939732)) (node (lf 12416524441) (lf 1144046259834699888) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 9150620998433449492552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657969201) (lf 8707754993589701623822) (lf 8657969201) (lf 8657969201))) (node (node (lf 15235063971) (lf 3359091) (lf 8781587036667273412678) (lf 15235063971)) (node (lf 8523341883) (lf 9371954882630858309662) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424395685918) (lf 1071938082557026324) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 974935) (lf 8707745989688981749780) (lf 974935) (lf 974935)))) (node (node (node (lf 113260302033030) (lf 70927023808625) (lf 8191093047033168429088) (lf 113260302033030)) (node (lf 3288719375) (lf 878304193193394216) (lf 3288719375) (lf 3288719375)) (node (lf 13490512069) (lf 8265006131814288850990) (lf 13490512069) (lf 13490512069)) (node (lf 1099008066820014244) (lf 1153057306910392380) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1253527) (lf 3293461) (lf 7674728330355460833316) (lf 1253527)) (node (lf 93091568025198314593337364) (lf 1008913531800387648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 9371810782835944980538) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 6051252710184853962766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122608365609119) (lf 3227975) (lf 8191237177614407335996) (lf 122608365609119)) (node (lf 33539064504365) (lf 8486529178191163850776) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950537) (lf 9298240000213807661152) (lf 16711950537) (lf 16711950537)) (node (lf 9445818464107209818288) (lf 5903651739295679725588) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 125906229436579) (lf 3391869) (lf 8781650092559614853200) (lf 125906229436579)) (node (lf 35738221944865) (lf 8486285992607378423848) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918370892693662) (lf 1112496870838009888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114833147) (lf 1071977667526246420) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335431) (lf 141304224768237) (lf 7305649328194964455450) (lf 1335431)) (node (lf 11745419399) (lf 878307490654584856) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695649) (lf 8486529186987256873000) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 882795694904606756) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 46731190542357) (lf 141304359002305) (lf 9445579730438756728864) (lf 46731190542357)) (node (lf 1450033) (lf 1035935128222482476) (lf 1450033) (lf 1450033)) (node (lf 1925325) (lf 9298185929530488422446) (lf 1925325) (lf 1925325)) (node (lf 7584145449) (lf 1062958375723958342) (lf 7584145449) (lf 7584145449))) (node (node (lf 981871590655615122) (lf 3326245) (lf 1153042461892804644) (lf 981871590655615122)) (node (lf 2023609) (lf 1080980471888609364) (lf 2023609) (lf 2023609)) (node (lf 14698569875) (lf 8412724209487914467392) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 9445471634152094990350) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 4362346527) (lf 3424599) (lf 8781650081564498575420) (lf 4362346527)) (node (lf 103916399665325) (lf 7379481342685233922078) (lf 103916399665325) (lf 103916399665325)) (node (lf 16846151899) (lf 806241099852414990) (lf 16846151899) (lf 16846151899)) (node (lf 1859763) (lf 6936714443421567451156) (lf 1859763) (lf 1859763)))) (node (node (node (lf 10134610055) (lf 9445872513900345000124) (lf 8707709964190497603610) (lf 10134610055)) (node (lf 3959808045) (lf 878307490923020316) (lf 3959808045) (lf 3959808045)) (node (lf 55531042054213) (lf 7084360466799689891884) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1112496871911751728) (lf 15369789603) (lf 15369789603))) (node (node (lf 810733705035423890) (lf 141303419248833) (lf 8707800039481580060704) (lf 810733705035423890)) (node (lf 91882494649641645491191848) (lf 1135014320159031342) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832738501) (lf 7379562419573154644020) (lf 14832738501) (lf 14832738501)) (node (lf 1925227) (lf 130856649121902) (lf 1925227) (lf 1925227))) (node (node (lf 121506572230805) (lf 3506485) (lf 990899681972748336) (lf 121506572230805)) (node (lf 4362543145) (lf 1144037463741677664) (lf 4362543145) (lf 4362543145)) (node (lf 16443416725) (lf 9298276011418640646208) (lf 16443416725) (lf 16443416725)) (node (lf 7584211025) (lf 8781496933888400261134) (lf 7584211025) (lf 7584211025))) (node (node (lf 106113677893785) (lf 3178861) (lf 999920076709412932) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 8855301933377975222302) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976408625308) (lf 806229005626982420) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16712114389) (lf 9445525680646158417940) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1671324) (lf 140204578824415) (lf 999920073890840602) (lf 1671324)) (node (lf 103915728511141) (lf 900827138461597726) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466157489772093634) (lf 9372080991117006307372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307497681093) (lf 891816092325429308) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14429642887) (lf 3162383) (lf 990888686051000356) (lf 14429642887)) (node (lf 1080969475564863656) (lf 954870335869190202) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7449731087) (lf 8855464075059188760628) (lf 7449731087) (lf 7449731087)) (node (lf 110016824881924623630630956) (lf 990873291411587086) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 52229017165839) (lf 3408193) (lf 999920075367235632) (lf 52229017165839)) (node (lf 4094124059) (lf 8264852997332330070040) (lf 4094124059) (lf 4094124059)) (node (lf 15101255881) (lf 9372026963314640552008) (lf 15101255881) (lf 15101255881)) (node (lf 132507192107217) (lf 8191291195521168441358) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 55528357437477) (lf 3539315) (lf 1071977670881689670) (lf 55528357437477)) (node (lf 12953575611) (lf 9371972897029367824414) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862871) (lf 1112485875318915098) (lf 140202833862871) (lf 140202833862871)) (node (lf 2023639) (lf 990900779605344276) (lf 2023639) (lf 2023639)))) (node (node (node (lf 3288604687) (lf 70927023743041) (lf 6936768493214165762080) (lf 3288604687)) (node (lf 7449600047) (lf 963877533915988008) (lf 7449600047) (lf 7449600047)) (node (lf 1646791) (lf 9150449847353957941294) (lf 1646791) (lf 1646791)) (node (lf 7449927751) (lf 1112503470323793988) (lf 7449927751) (lf 7449927751))) (node (node (lf 12416393365) (lf 3473689) (lf 8781532974780047196196) (lf 12416393365)) (node (lf 103915996881045) (lf 1116999922857476160) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901350691461298487368) (lf 9298122885732774887482) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368015970476) (lf 7305631307199385174030) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 122608365592731) (lf 3195211) (lf 7674737350748855124028) (lf 122608365592731)) (node (lf 68723570860061) (lf 9372026936926361485336) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117015867253227720) (lf 9372081019704308629600) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 958547) (lf 7231817312605183361044) (lf 958547) (lf 958547))) (node (node (lf 125906229502117) (lf 3539325) (lf 9445804936808404729936) (lf 125906229502117)) (node (lf 96716463925156082222497824) (lf 6862999535715749363752) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332689952801) (lf 1112503467907874848) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816747) (lf 9445795896623801139220) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1597603) (lf 139105067049149) (lf 6936768489915630878746) (lf 1597603)) (node (lf 1384489) (lf 1008913529116033048) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545760) (lf 9150620980841263448104) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345474257) (lf 936847139790258212) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 83418980732527781374738436) (lf 141304358904033) (lf 8191237162221244547104) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 1144021519279570988) (lf 3288719401) (lf 3288719401)) (node (lf 1794243) (lf 9298194936729743179822) (lf 1794243) (lf 1794243)) (node (lf 8121098341) (lf 135804451684432) (lf 8121098341) (lf 8121098341))) (node (node (lf 1286173) (lf 3244331) (lf 9445795905419894161444) (lf 1286173)) (node (lf 1564839) (lf 1008923977362178134) (lf 1564839) (lf 1564839)) (node (lf 1531287650685304852) (lf 9371954901322555981888) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9372026984762366017742) (lf 7674638246268285353998) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 35736342732825) (lf 3162463) (lf 9445804925813288452156) (lf 35736342732825)) (node (lf 139100906021021) (lf 9371729702649489375262) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029675162) (lf 1112497969141694478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389599349) (lf 990882087907393556) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 13356032135) (lf 2089087) (lf 8707745992987516633114) (lf 13356032135)) (node (lf 1342130966965354530) (lf 1008913529384468508) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 97926681115941660810297348) (lf 9297996777246626889772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8634112179769926238370) (lf 1112503468981616688) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 954862087519273109) (lf 9482770506746634698944) (lf 1062970469076795424) (lf 954862087519273109)) (node (lf 106114751783081) (lf 900827139937992756) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810637) (lf 8855301945472603127860) (lf 1810637) (lf 1810637)) (node (lf 16040960235) (lf 1071986461069115443) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805813397) (lf 3424567) (lf 9445615768031868780592) (lf 10805813397)) (node (lf 8120639513) (lf 1135032463510175844) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 9371909869724328706120) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 990899679691046926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 864779649745649816) (lf 3309933) (lf 8707863109667572662340) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 8412616104405159706654) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701911) (lf 882803943187972116) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980549813) (lf 990895282047123476) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1171471) (lf 9445881521099733975230) (lf 8707863086577828479002) (lf 1171471)) (node (lf 130304812916909) (lf 1035935127282958366) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489704943750) (lf 8486313017503677579310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079461) (lf 135804451520572) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10330428900450345598996) (lf 3293455) (lf 9445525689442251440164) (lf 10330428900450345598996)) (node (lf 1482931) (lf 1035935129162006586) (lf 1482931) (lf 1482931)) (node (lf 14027448463) (lf 9150666023434607001652) (lf 14027448463) (lf 14027448463)) (node (lf 110016824881924623227781164) (lf 5903651735997144842254) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 88521357615255) (lf 3547567) (lf 8707863098672456384560) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 6862999526919656341528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430052505) (lf 8855446079352376918102) (lf 14430052505) (lf 14430052505)) (node (lf 132507191877809) (lf 999920073085534222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88255274378863047984037892) (lf 3424633) (lf 9445732873716808532038) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9372026940224896368670) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099679) (lf 120958292803610) (lf 122610245099679) (lf 122610245099679)) (node (lf 16712114361) (lf 9445624759837960749076) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 149536802865166) (lf 70926889590849) (lf 990888685782564896) (lf 149536802865166)) (node (lf 131403519221927) (lf 1080971124227833896) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712329) (lf 8486403089496225153070) (lf 1712329) (lf 1712329)) (node (lf 131407143297191) (lf 1112511166905303108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1515673) (lf 3195163) (lf 8191246171619522560036) (lf 1515673)) (node (lf 9002857885867424759972) (lf 963880284506996808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609906966728) (lf 9150611983537613340730) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69826572574823) (lf 8707583856803861233678) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8191075032088930599054) (lf 3342667) (lf 8781541995173441486908) (lf 8191075032088930599054)) (node (lf 68723839311917) (lf 8855301932278463594524) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117015867253129368) (lf 9298240002412830916708) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023669) (lf 6051252713483388846100) (lf 2023669) (lf 2023669))) (node (node (lf 1026919682631049378) (lf 3441023) (lf 1071986468451106924) (lf 1026919682631049378)) (node (lf 96718788228421268019740704) (lf 8486367057400671240232) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1585337444088922144) (lf 999887084515123232) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16846119099) (lf 6936696432321592819738) (lf 16846119099) (lf 16846119099)))))) (node (node (node (node (node (lf 155655) (lf 70926889492541) (lf 8191075029336124031002) (lf 155655)) (node (lf 6912598055) (lf 878287699444989976) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 8855337967672552390696) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490653) (lf 1071944679626792992) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1812111379) (lf 70926621089857) (lf 7231970441589584003104) (lf 1812111379)) (node (lf 131404458745999) (lf 878300894926897196) (lf 131404458745999) (lf 131404458745999)) (node (lf 745551) (lf 8412724199592309817390) (lf 745551) (lf 745551)) (node (lf 9076870067985174806694) (lf 1153029268759904324) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10404369013426501156891) (lf 3490077) (lf 8191291207615796346916) (lf 10404369013426501156891)) (node (lf 466967) (lf 1117002671837872200) (lf 466967) (lf 466967)) (node (lf 1080987069898653896) (lf 9372062984415078187066) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110620845065368920025317422) (lf 7231862345302922264590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1318945) (lf 3293521) (lf 8781587031169715273788) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 8412471989217083588638) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8255135771) (lf 9372081028500401651824) (lf 8255135771) (lf 8255135771)) (node (lf 2056439) (lf 7674566191972782178324) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 141304224522429) (lf 8191147086930162090010) (lf 1105927)) (node (lf 11879653543) (lf 1135014318682636312) (lf 11879653543) (lf 11879653543)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 17248821409) (lf 1062947929356861476) (lf 17248821409) (lf 17248821409))) (node (node (lf 99516071190675) (lf 141304224751809) (lf 990900780410650656) (lf 99516071190675)) (node (lf 35737416605737) (lf 954870335063883822) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448837) (lf 7896044232040197341236) (lf 5436448837) (lf 5436448837)) (node (lf 6778593321) (lf 1071971072536854608) (lf 6778593321) (lf 6778593321))) (node (node (lf 1279055281669775386) (lf 3457327) (lf 990895283926171696) (lf 1279055281669775386)) (node (lf 2023575) (lf 1135024766928781398) (lf 2023575) (lf 2023575)) (node (lf 121510330785989) (lf 9371972915721065496640) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372022478413690945710) (lf 9445525677347623534606) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6510092321) (lf 3440993) (lf 8781541999571487998020) (lf 6510092321)) (node (lf 139101174472877) (lf 9150395795362336374814) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218653) (lf 120955809488910) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566549) (lf 7231916391796985692180) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11275534470) (lf 115457138711701987074490430) (lf 8707755000186771390490) (lf 11275534470)) (node (lf 4094009381) (lf 1135014318951071772) (lf 4094009381) (lf 4094009381)) (node (lf 1026937276964839618) (lf 8486403088396713525292) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 59930162520101) (lf 1112518862144634928) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10671562903) (lf 3260675) (lf 8781713116566119088160) (lf 10671562903)) (node (lf 132504104607917) (lf 1035935128759353396) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449747535) (lf 8412679166894570913844) (lf 7449747535) (lf 7449747535)) (node (lf 1126030764565946594) (lf 5903624714399380570126) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14832345237) (lf 3506491) (lf 8781541988576371720240) (lf 14832345237)) (node (lf 12953526441) (lf 1144040762276560998) (lf 12953526441) (lf 12953526441)) (node (lf 14430134471) (lf 9150611991234194735176) (lf 14430134471) (lf 14430134471)) (node (lf 70926084186161) (lf 7674737325460087685134) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1335331) (lf 3309935) (lf 990906280519008326) (lf 1335331)) (node (lf 8523358271) (lf 8855446048566051340318) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 999897533499818004) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 991351) (lf 7305793440084505690132) (lf 991351) (lf 991351)))) (node (node (node (lf 96217938911367) (lf 70927023841393) (lf 7305649331493499338784) (lf 96217938911367)) (node (lf 15906349229) (lf 878296496611885096) (lf 15906349229) (lf 15906349229)) (node (lf 5436416069) (lf 8486340039101441851438) (lf 5436416069) (lf 5436416069)) (node (lf 1062975421309026468) (lf 1071960077420576828) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10268893333) (lf 3178773) (lf 8191201135623248773156) (lf 10268893333)) (node (lf 33538930286613) (lf 900827140743299136) (lf 33538930286613) (lf 33538930286613)) (node (lf 14966972559) (lf 8486367067296275890234) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091621) (lf 990876589946519566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 122606352326807) (lf 3342661) (lf 7305793462074738245692) (lf 122606352326807)) (node (lf 35738222026797) (lf 8412580072309605793816) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711852233) (lf 9298185957018279116896) (lf 16711852233) (lf 16711852233)) (node (lf 1153054011731837136) (lf 8781650056275731136526) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 125905424130211) (lf 3187075) (lf 1071977671552778320) (lf 125905424130211)) (node (lf 17114325151) (lf 7379481348182792060968) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 1112485875721568288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389615675) (lf 9445669795834234535956) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 548899) (lf 14020102025499227553852) (lf 6493992588950267789338) (lf 548899)) (node (lf 15503532199) (lf 878297595049787416) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728417) (lf 8265105207707556298792) (lf 141300197728417) (lf 141300197728417)) (node (lf 15101321377) (lf 806241101328810020) (lf 15101321377) (lf 15101321377))) (node (node (lf 7748434236364146507923) (lf 141304359002361) (lf 8191201133424225517600) (lf 7748434236364146507923)) (node (lf 1071961176731410574) (lf 963877534184423468) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695949) (lf 8486529190285791756334) (lf 1695949) (lf 1695949)) (node (lf 6913040425) (lf 120959568076870) (lf 6913040425) (lf 6913040425))) (node (node (lf 120407194837147) (lf 3227941) (lf 999920074561929252) (lf 120407194837147)) (node (lf 1564857) (lf 1008922877850550356) (lf 1564857) (lf 1564857)) (node (lf 14430150867) (lf 9298059838636526469184) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 8191093037137563779086) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214846489) (lf 3539285) (lf 1071977670210601020) (lf 2214846489)) (node (lf 106115557187757) (lf 6420241643651337650206) (lf 106115557187757) (lf 106115557187757)) (node (lf 16846135515) (lf 806232303759261710) (lf 16846135515) (lf 16846135515)) (node (lf 2056403) (lf 8781370836397368541204) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1237127) (lf 139104127525053) (lf 7305757414586021543962) (lf 1237127)) (node (lf 12416589993) (lf 878296495806578716) (lf 12416589993) (lf 12416589993)) (node (lf 1728707) (lf 9150368781461153497132) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 846775148047990832) (lf 6913040483) (lf 6913040483))) (node (node (lf 117108525703317) (lf 141303956250849) (lf 9445624766435030515744) (lf 117108525703317)) (node (lf 62126769446953) (lf 1035935128356700206) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832771277) (lf 9150422829054728552500) (lf 14832771277) (lf 14832771277)) (node (lf 8120770601) (lf 129757137494124) (lf 8120770601) (lf 8120770601))) (node (node (lf 121506840682651) (lf 3391797) (lf 9445579739234849751088) (lf 121506840682651)) (node (lf 3825639465) (lf 1080987068958376032) (lf 3825639465) (lf 3825639465)) (node (lf 14832803989) (lf 9150666030031676768320) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946257) (lf 990895281644470286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 106113677910169) (lf 3178857) (lf 8707800059272789360708) (lf 106113677910169)) (node (lf 139100905971869) (lf 8265006123018195828766) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811344028) (lf 1071934784022142990) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 7852433461) (lf 8191147083631627206676) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13423149208) (lf 141304358887647) (lf 8707800036183045177370) (lf 13423149208)) (node (lf 59926672416805) (lf 878300893987373086) (lf 59926672416805) (lf 59926672416805)) (node (lf 98530627489893313900199942) (lf 9372026947921477763116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 1153019922709741616) (lf 6778560549) (lf 6778560549))) (node (node (lf 14429642899) (lf 3514795) (lf 7231916400593078714404) (lf 14429642899)) (node (lf 1080961229026328744) (lf 1144021519816441908) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5302181903) (lf 8855446060660679245876) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930605) (lf 7231790287708884205582) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1302559) (lf 3326269) (lf 8707800048277673082928) (lf 1302559)) (node (lf 16711622825) (lf 1135043458626453624) (lf 16711622825) (lf 16711622825)) (node (lf 14430150857) (lf 9371981927318366765128) (lf 14430150857) (lf 14430150857)) (node (lf 7583965233) (lf 8781541969884674048014) (lf 7583965233) (lf 7583965233))) (node (node (lf 1017911383462019235) (lf 3391859) (lf 9445669823322025230406) (lf 1017911383462019235)) (node (lf 4228243487) (lf 8855464062964560855070) (lf 4228243487) (lf 4228243487)) (node (lf 105785658223678075989245982) (lf 806232304564568090) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2040055) (lf 8781532965983954173972) (lf 2040055) (lf 2040055)))) (node (node (node (lf 113261375774854) (lf 70927023808609) (lf 8707601881097975398432) (lf 113261375774854)) (node (lf 7449485359) (lf 878307491728326696) (lf 7449485359) (lf 7449485359)) (node (lf 13490512069) (lf 8412580084404233699374) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 891820490371940420) (lf 1892455) (lf 1892455))) (node (node (lf 10805780629) (lf 3375385) (lf 990899681167441956) (lf 10805780629)) (node (lf 93091568007182266614972436) (lf 1026927930309902400) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510223433) (lf 9298059835337991585850) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167116) (lf 6493974567954688507918) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 87421577519247) (lf 3293511) (lf 8707746011679214305340) (lf 87421577519247)) (node (lf 33539064504349) (lf 8855464059666025971736) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101141145) (lf 9372026976508780085344) (lf 15101141145) (lf 15101141145)) (node (lf 1153054011731607728) (lf 6051225691885624573972) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 99517413531813) (lf 3416479) (lf 9445732879214366670928) (lf 99517413531813)) (node (lf 70922862567473) (lf 9150368779262130241576) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371950412022486253726) (lf 891811143248035872) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599019) (lf 8707863083279293595668) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597575) (lf 141304224768221) (lf 7674584209669826576410) (lf 1597575)) (node (lf 15503581351) (lf 900827138058944536) (lf 15503581351) (lf 15503581351)) (node (lf 141300197630113) (lf 8855464068462118993960) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305041) (lf 1112496871106445348) (lf 15101305041) (lf 15101305041))) (node (node (lf 46732801155093) (lf 141304358969585) (lf 7305793446681575456800) (lf 46732801155093)) (node (lf 35737416622125) (lf 1080971124496269356) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695939) (lf 9371972905825460846638) (lf 1695939) (lf 1695939)) (node (lf 8121016393) (lf 1071965574978715718) (lf 8121016393) (lf 8121016393))) (node (node (lf 981886983952629915) (lf 3457321) (lf 8707863092075386617892) (lf 981886983952629915)) (node (lf 1564851) (lf 1117009268907638868) (lf 1564851) (lf 1564851)) (node (lf 8043744303020015894674) (lf 8855446067257749012544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485231) (lf 6936768483318561112078) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6509830175) (lf 3490135) (lf 9445732868219250393148) (lf 6509830175)) (node (lf 139100906021045) (lf 8412499010814847860766) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070875) (lf 846775145766289422) (lf 14967070875) (lf 14967070875)) (node (lf 1728691) (lf 7231862348601457147924) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11208351879) (lf 9445872513899808129212) (lf 9445579727140221845530) (lf 11208351879)) (node (lf 1342104577880981538) (lf 900827138327379996) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 97926681115943860034904130) (lf 9297969755648862617644) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15772475619) (lf 891811144321777712) (lf 15772475619) (lf 15772475619))) (node (node (lf 954848893111279762) (lf 9482770506747171700960) (lf 8781587015776552484896) (lf 954848893111279762)) (node (lf 97318524526761) (lf 1144021519413788718) (lf 97318524526761) (lf 97318524526761)) (node (lf 15906480325) (lf 8265006135112823734324) (lf 15906480325) (lf 15906480325)) (node (lf 7449976939) (lf 140752253771904) (lf 7449976939) (lf 7449976939))) (node (node (lf 12684861595) (lf 3522869) (lf 8191237171017337569328) (lf 12684861595)) (node (lf 4362543129) (lf 1035953271707844708) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206597) (lf 9372062987713613070400) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584210993) (lf 9445579720543152078862) (lf 7584210993) (lf 7584210993))) (node (node (lf 123705863938201) (lf 3195245) (lf 1062970471492714564) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 9150449838557864919070) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1826911) (lf 806234503185203220) (lf 1826911) (lf 1826911)) (node (lf 16712114357) (lf 7231970434992514236436) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1671340) (lf 140203773386943) (lf 1062970468674142234) (lf 1671340)) (node (lf 11879686309) (lf 954870333990141982) (lf 11879686309) (lf 11879686309)) (node (lf 7896134315035445444742) (lf 7084360467899201519662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681061) (lf 936852088599216188) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7895918115861830975622) (lf 3211535) (lf 8191147092427720228900) (lf 7895918115861830975622)) (node (lf 434227) (lf 963877535123947578) (lf 434227) (lf 434227)) (node (lf 14027448519) (lf 9298185932829023305780) (lf 14027448519) (lf 14027448519)) (node (lf 110016382146554406048989228) (lf 8191020979543525720078) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044242358287) (lf 3440961) (lf 1062970470150537264) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 8412426949922274918424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950551) (lf 9372081006510169096264) (lf 16711950551) (lf 16711950551)) (node (lf 132507192107185) (lf 8707800029585975410702) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 55528894308389) (lf 3252619) (lf 1153042464174506054) (lf 55528894308389)) (node (lf 12953575599) (lf 8855473070163815612446) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162911) (lf 882803943590625306) (lf 123710025162911) (lf 123710025162911)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929)))) (node (node (node (lf 5436088335) (lf 70927023611969) (lf 7231916398394055458848) (lf 5436088335)) (node (lf 7449468943) (lf 1008913530189774888) (lf 7449468943) (lf 7449468943)) (node (lf 14027399365) (lf 9298023799943902789678) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 120959433859140) (lf 6912794663) (lf 6912794663))) (node (node (lf 1253525) (lf 3490073) (lf 9445615761434799013924) (lf 1253525)) (node (lf 134702859460773) (lf 1135014321366990912) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353743) (lf 9150593969139103825978) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298226494919463764140) (lf 7674566188674247294990) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122606218043535) (lf 3244363) (lf 990900782289698876) (lf 122606218043535)) (node (lf 35738221977645) (lf 7084333436405832597532) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008923978503880856) (lf 8855473108646722584676) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 958515) (lf 7674539170375017906196) (lf 958515) (lf 958515))) (node (node (lf 810742502202319010) (lf 3359103) (lf 1062971572614955102) (lf 810742502202319010)) (node (lf 96718788228421268288241712) (lf 9150422822457658785832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010329633) (lf 120957016891424) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114816731) (lf 9445804903823055896596) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 106663500726406) (lf 141304224719085) (lf 7231916395095520575514) (lf 106663500726406)) (node (lf 3288670245) (lf 1026927927625547800) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933595480224) (lf 9150666016837537234984) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 1112503468176310308) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 83418980840616371656237074) (lf 141304358904001) (lf 8707745996286051516448) (lf 83418980840616371656237074)) (node (lf 62125695688745) (lf 878300895061114926) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925315) (lf 9371981913024715604014) (lf 1925315) (lf 1925315)) (node (lf 7584129097) (lf 999913478498795600) (lf 7584129097) (lf 7584129097))) (node (node (lf 18143888236565) (lf 3260715) (lf 9445804912619148918820) (lf 18143888236565)) (node (lf 1564823) (lf 1026938375871692886) (lf 1564823) (lf 1564823)) (node (lf 12544308434414017740820) (lf 8486529200181396406336) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9372026984762366017710) (lf 990888684574605326) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4362346525) (lf 3211615) (lf 7674737355146901635140) (lf 4362346525)) (node (lf 106115557138605) (lf 6862999530218191224862) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890977949) (lf 936847138313863182) (lf 123709890977949) (lf 123709890977949)) (node (lf 8121131109) (lf 8191093040436098662420) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11342651527) (lf 70927023726687) (lf 8781532969282489057306) (lf 11342651527)) (node (lf 1417261) (lf 1026927927893983260) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 8855301941074556616748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 120958292983856) (lf 1876069) (lf 1876069))) (node (node (lf 1237015) (lf 9482770504547611443392) (lf 1071977668331552800) (lf 1237015)) (node (lf 132503030849705) (lf 954870335466537012) (lf 132503030849705) (lf 132503030849705)) (node (lf 1941709) (lf 9298023803242437673012) (lf 1941709) (lf 1941709)) (node (lf 15906726115) (lf 1071986465699643500) (lf 15906726115) (lf 15906726115))) (node (node (lf 121506840682645) (lf 3506487) (lf 7674737344151785357360) (lf 121506840682645)) (node (lf 12953526453) (lf 1144039662764933220) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 8855446071655795523656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8657969261) (lf 8191237152325639897102) (lf 8657969261) (lf 8657969261))) (node (node (lf 1008894837821505688) (lf 3342701) (lf 8781650085962545086532) (lf 1008894837821505688)) (node (lf 1564735) (lf 8855337962174994251806) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 891811142442729492) (lf 53332690001951) (lf 53332690001951)) (node (lf 16443547861) (lf 8191201126827155750932) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 3154239495) (lf 9445881518900173848766) (lf 8781713113267584204826) (lf 3154239495)) (node (lf 15906250925) (lf 1080971123556745246) (lf 15906250925) (lf 15906250925)) (node (lf 1646665) (lf 9150395804158429397038) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 999902483382517820) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1261038683667218452) (lf 3326223) (lf 7231970443788607258660) (lf 1261038683667218452)) (node (lf 1532083) (lf 1080971125435793466) (lf 1532083) (lf 1532083)) (node (lf 14966972615) (lf 9298239976024551850036) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091627) (lf 6493947546356924235790) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88521357615247) (lf 3178821) (lf 8781650074967428808752) (lf 88521357615247)) (node (lf 1126003273486450842) (lf 7084360455804573614104) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711868569) (lf 9150593984532266614870) (lf 16711868569) (lf 16711868569)) (node (lf 141303419347153) (lf 1062970467868835854) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88255274414894044026257412) (lf 3449251) (lf 8781713137456840015942) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 6420241649148895789096) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 806234503990509600) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249018041) (lf 990906277163565076) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 149538950348814) (lf 70926889525345) (lf 8191147090228696973344) (lf 149538950348814)) (node (lf 105015240155279) (lf 1116999921246863400) (lf 105015240155279) (lf 105015240155279)) (node (lf 647245) (lf 8855337970971087274030) (lf 647245) (lf 647245)) (node (lf 1108016365720846534) (lf 1062957276212330564) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1269787) (lf 3244315) (lf 8707755005684329529380) (lf 1269787)) (node (lf 9002857885867424759956) (lf 1008916280780783688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322191048) (lf 9298185936127558189114) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856897071) (lf 8781370833098833657870) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 9445624781828193304636) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 9298023790048298139676) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117015867118911640) (lf 9150666050922397696102) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056437) (lf 6493974571253223391252) (lf 2056437) (lf 2056437))) (node (node (lf 1026919682631073957) (lf 3506559) (lf 1153051261743923308) (lf 1026919682631073957)) (node (lf 96718788228420168508112928) (lf 8855301938875533361192) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 12987084341976450596896) (lf 999887086193197088) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9372081034554964132026) (lf 7231844337501482516506) (lf 9372081034554964132026) (lf 9372081034554964132026)))))))
set_option maxRecDepth 524288 in
private def p43168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d44f388fb090e0d54083812323a249fc7eb53759e9e4e5426284c100f64e14854908926ea26d401689e700de24649cd539d8b1612f40a38607272714bc2d64f4f8992131c26284c127264e447a78f4b1ea24e5c7a4539b891209ac9ccc35504754e5e2c5884f0c0e17aa9cac243048a45ea9c9c863098a131c26484c100f64e3c9c88f4f1e964e347a4539189824e2a9c7d38b1de94e3630484bd0286162c2f585ad0b6221543dd8832a71700b403653898b2e04529c1c48908fe47649c19178a70f12f49495385891211fc85590892707094436c53818faa1f442f7537f8926123c9bec7d50fa217929bdc64b0c9e446a9bcc3190f2a1a029bbc9b308754dd60b58173200124064e28900a6e71d6c3915371806611bc22c536f88121054194536d89224dae17182e1003d4da63ed8798a6cf230438988baa6cb1054460536382ca05a419449bd934226f22f6c4b900b517a62f684990bd14afe24d84a10bcd21763e883e1257d0e563e8885c86b30e6c3f9883285fb0b7c1ca82ff05fa0d640f4808b003d4d8623d8444a6bf0b74056834305fd4d3e16f934ea6bb1d64281535b8462011a9acc1c926af193c930535586260c3c0c253538c1216c24bec97d09194d464b08980a69f0f7c1ac534d87b6106a9a5c57100914d264f489b6a5834b0417653478afa15dc44b93458f6a1f829a1c3db113e10829a0c347008d0d5e16c810106ad4cfe16c8356a67b0c4c187817aa677254c4fbc9f913ed4ce62c1815902094cde18f8420a66b06e420f5333810e04124b0c9e912c14cc6942843aa65f030c336532d933a279c4bf495b92b625744fa532b81ee0122498c9df12614ca604b82ec928727e44a1427384e64af2993c1fd04614c961058289061e08c2991c3e305114c860db8048a63f083c341531d92aa0fd298ac3d726294c6e062850b0a814c663e885d510ba0c7c2a6531781264b2e96582eca62b082c15e8288a5771f3c95d531388fa13fa988c5210f314c3e1ec8420a61b03ec024530b87ca1c4c1058292a6131f3c1a792baa60f0f9439052e38f724b8a982c34707b60b2420d530388360c7411847e18f9e0d3c3f052f98f9e1f824c8c0b10b5924de97c899091a3234449b42ed85ae0bb2980c7d10fda216297fc9ef13154bf697680dea5f70b741d1833f0f7a0bfa961c7d325854be64fc89d8922f272c48b52f785be1fe41b052f58dd620da979c95713bb277c4ee52f18f7220d2977c0e125db233c4f1430385ba0c0a975c71305194ba63f68832a5cf0b7419f82fea5cb1ba40fd52e38dce20ca970c92f13b506060e98f7c82fb05f418f8180a5bf3ffc2319000a5bb0d5480352db91a2256a96cc0f7016d4b5e07d8046a5ab185c2d548f393be23ca49cc09101b9234e185893911a64b4e47780e0a5a3159c2b5804ca59f1f3c3d992c306221f82966c7cf0f6e0d143f052cba58a0372964c9ef11e1273646989cd0ef54b1e95488eea58b24bc47852c38c621a0a960c955125f27bc49752bf8ff2217295ec8d312720c2a921c30b248623ba95dc7b10fc14ae62b7804aa56f1e4419452b58fda1e62959c95307e94ac62b8856d009923de3f6883104ba20d2467c8cf11ed4abe16f87d10ff21e62956c2dd05f90c0616e8300a55703dc02652a993f22642147c7ed10b50a36146831d051d4a9e0e5821a91d7271447552a58b22045241dc2df06b61e1c19442fb85ba0bea41bc83b0efe20da951c2df0fe60d7a950c7b910724a7e3c68664a53b0b7c1ac529b8f7620e2336c3c307fa0c2c92189528ccf1f4c10986390d01108e33387810cd9107e211830f083d4a6668e8d6f110e35ca94bcd2f1b0621ac6c2529581160452949c14300a94a463df8662a51f04f402a528d815e0152209c413080e0ca2945c54908ad26ce4b286b11197232c4d9528984ca4a1e25f8056a50b26e4941c9d712c54a0618e841a8a871f342a1527f897a051c02a492584f20c2c49289df127911662168458a4fb12e402b527b868e0d340e1527984ae015a493c9cb124d49de1078684a4eb01b4037804b0092034c1f1834d244549ce3a1926ea4e3279c48c526f8956192c36b526d867e1072935c4270ca210ea934c42709561944012843aa4cf232c49052658d7a128a931c0ef0169498601284270876077c92fc96512272684489525d8eaa1af4379491b93d2246a919d2331235496e2cb84a2a4b31aec1378238a4af009410f92558c9e0772929c04b009249461a68230a49f27bc4e7524d896614024b4c9e712d1492e00a804aa4931cc436b52478d721b5a922c30b125a490e4fc8938a48308ac025523f89621d5491ec4db0a0148ee33a8c46a44f0f9c3f6922691ab279c46a523981d20ca291bc9e711f548d647e923393d2235a918c4b300ad243e4eb890ea45f1374037522d8c9a1b5a283c495093613fa282c505091e141a915c7a7101926a64d589a8a453142c29f52278fa2176c449885ca44b029400f52238fa6083c194522187c21fe41ae521f89d201ca0f3c1e7003d487625c8442a4370f140cc83fc8e331f4438c9219842e1a1a90bd2151afe1a8460e52158d121a3c60f52138d121a346a85211841e1a02907c54d019615fa906c32d05ae07641bb82ea9ac31f2c3e68d60a4170f041e18c68a4130cb41b283f6a40f127c902c1e3003d2d86196833716c1) (q (ReplayFast.packedGroup 6 0x4786260927f1fca4e2c092814f02e64ccc82851dd899a130c26090b7272e053c0b99003273a3f5e7c38123266514e603184cd099e132c26184c1100212f429c8f551eb2162c9ea4539897a200403184cb09860a54260853921660fb4016938b270a015402b83e3027209a40bf929d27324132795c11d024216c42c8904c8a7312f412884cd09860a54260858b0a6e16c408e814702723f949c790508a6f14dc0b9939680c7018c8bb938700c645dc03185391e5601d484445398a7212bc031917b272a185c7eb51d9a40a011a7ebc4c109fe117c9c2847904d612148b34f4d802e128a29cc0630a7245da4b1c9b713d2260229cc06322ea4e1c03d90888a6f4e5c0bc93d08a4f12d4293406380c6130429c85372792258c7a484d509a6474425991d723aa18449ae496380c614dc9e485391fae258c31191e092c714e403185371fae13b49cf84b3279213048eb861123a213448ea87590a02117c9c2826b1e9a1216244848508fe49bc32589b51372279c4eb891912c608e4002843a9faf14e425993dc9e9b11dc8d045378a72018c9ed91d90a6e201c7a682511fad476629c86170a7249fc276939f27b612bc03182950982140c7eb91d91fb213448ef93870eb242ac20f83ed274a04945bd8139208e4e140a993bc9faf130425784ff08be140c93f880708f21224242847f1fae13449d793310eb247748d453318912121423f91dd234d3f5e244848508fe468c7eb91dd804649bc32593309e9b18747a884d323b914de7a684d323b1149e21585ab0a6e149c9e948e993ae23a29edd3db0a714f762609312a7b7130430284af26254f6647d8e9193ce257a4cac9df132914e60318801052a130474891cb238e094440384bd0a7247242698f47270e42941f6802d27164e1402a805707c604e40bf929d04d241049ccc313018e03341aa8419008e2b449024539a39e12f4260858b0c0e16ac2d8811d0286051c09c8fd3208214e49c7d38b270a053c13593331206268449093988a73181c2c584c11e8e13548e69397109e14e42f24e9180c6130426484c7098a4e3c7a491d11d2201ec8534e91a79220040b5807100da00dc01a816b1d1e3a448ea91d726de0a1c30a884f1176070c1a88328a71f4e1c9c753538b164d4a9c7c4bd098a131c264806310020a54260807b21563bd485690a9271e201c0bc817327a242ba9ebc02d00954f569cb884f0b6216ac2f281390a73034c0bd83d90aa222ea294c1470b6628d429c852927a74f3c25153d18b16181c42785ab0bca1f5428785510a5a22ec20c830d279e128c2188799253a1ffa9e7c6c50d861e629e4c80723a54ece48f8901020d4b260b5938a9e9f262c8e684d12391262e26384c523b5019e964898a80c73d3c03191750966019c844929322ed019e031806700ea3caa031c06700c64ecc25993c909a64a4c8e88063276612cc260861326254ece7a793b300c54f3623e8504a7933d249e1c4b325254ede3c0878d10714e0e3d8883880c73d3c9c18062a76b1fcc1ad53a388621e62031c06700c609447a6902f80ea42aa031c0671e9e122423f806300ea3d1c7a684b30db201544da89bb13ce271448c894d205e4ed47714063a76e019c7a782950982429477a84b309aa018c26993c3215a42a4800859700aa4e8c09c841f106e34c49e98c76a76f019c7a783ef07da42bc8528ef5096613549d190aca76b04e47a4502fa05e4ec61aa8388a05f0a849cc40679e9e019c8ba84b300aa4ec4817813922ed4ec623f848900ce45ec7a79175246208fc36c89b513ce246447d84b300aa0474260938b005a01bc135814f090e4eb6082800d0471019e7a78067023a4e0c9d393b2a70704749d390a5024a4ed2033c06727064eb40af938720854eb6260938700da004c82193a982564ec402a538380ce3d3c9cf84c101fe4e440a7816b02d24eb4259928f27064ef49c38055035a06ac2818759106e03fc7a7939f253a4ea4150835519d54ea663b83ef27514e0e9db9383266648dc4da5383891211fc9c186d909a2477a9d4c48908fe47849cc93b90db1019e2608067270b00b40374067a7224e149d483ed1e9e4e7c1358067279212cc02a93cf02724f349e853d38eb21c3441b8af709454f46244847f0db2474a9e7c48908fe411c36c93cd936e27a449582b5043a4f2e23e804aa7930f8c033826b091211fc74691cb1d16410436c817302de26dc8e489e909a224ac8e693c7856a0a1410e8329277f03f402353a99e9e4efc9d453859e9e4e7c260802d00de09ac9c283ed27854f161a48418a7870d549cc93c1871224644f38948a70b1304016806f04d63d3c9cf9385136a279c48c9398a77f400409c90a6a77b121c9cd892113420d544818106a73312249cc53bba6de070a9dcd27113694ede7ed84d11fad4ed68e3927f1fa54ece9c391c6a763124c08a5333890e4cca9d7cfdb0eb23f729d6c489090e11fc8e590410db226d44f388fb06aa041a9d5c0ef00914ea685293a7896601529d2c5f10bee140c3ac91e0a74713043ac85030c3a429a9d0c23f24614e7e11f82512462472a9bac9bb071241164e2894c9e9f122423f84c9098a4e547a7814f208a3d347a586d9136a279c47d807b1dea058c7719375023a015425e8f48a6eb121c08280871e9249fc76850459e9e053c262937502d6057c8bc9383208a) (ReplayFast.packedGroup 6 0x4e7e23a804885e70bcc05a522189c2128a2c7c58f24414e6e07789c5045e089c9b1939b0379271e13d8328934326844e3539d907e1c229cdd363080a0af4194803500d54e6607d81c4936f12d4215852b136d4e4e0779392a72f10449cac02f00620ca29c9c0b70026011a9c8c43b271f4a1436b5293896a4a4a9c6c42b096a14ac220524f895e1874281493b86161dec927893aa70700dc142806ea6a71ee441c5333868202d2964c16f065148862c687989e9f3d3c26584cd23d947be08e91e1897a01528eec351117d476611d9053a4ce240a4a0c30b12ba25027f3c8bd270622fa47ec9e911f924ae49590b09cbb10ac2568440939f12b44e74e5b9cb639741944fd7885e128a221c42b08853cae16f92209d432bb457c886f15e93a463fb8394939f11dc27f49199d2224624e2c02d008d0d7616f83df06b923ee08e93a68c131e3436286830e4d1686259850289130b7c1ae447f900e3d8a1adc2df06b502ee40390c080c7018c261847f098202ec2678f2d09964b248c1447f8176018c26784cb098627147aa8f57139e058c772847f023a048c7698f53097a18242c5939288ff130c2678f530986133c2658f5502c63b940a78251091211fc25e814326a6200436c89b513ce23ec99985a0939f018c26784c3138a13347ac84cb1eaa02ec26089cf1ea5368607d81c296d304f407981be939f4e5c9c649c58176018c26584c3272205ac294d38723c5121e28787988177018c26180bb230a091403184c3017614a424391809243180c9c944878986133c796908b0996460c24381732062047c490452980c6130c05d84cb2306133c79689c502f205cc0bb85290986133c79684cd230e461472c8e57052a1304016938504d60a1419489cf16d245a25bfc349008d2da62318484939f12e493e805504d2053411680f5008d14a605d80630986132c8c184cf1e5a27140b99031029e4614244847f0a52200436c89b513ce23ec9998921a4fe3eea294c4bd00c6132c26180bb2306162c2678f2d138a05cc818817702f2053c84584cd230e461472c8e57052a1304244847f27a2462420f83f30a523eec99988fb1206279c4d089b512421b5c31f802d270a015c135828504d20ca41168239008e071c1a181fa938b018c05d848789861304267938b1e590e264e7877a8177018c26584c30176478c03184c3071202ec8f243898176018c26784c30712121c7a949bb885612e44dbc47b0881121e4db84c302e6121c495c1212095121e4db8173029e130c1288487209624ac08388fb13ce26d4244847f0dae18fc937864d2356441421584b9088e015402b814d005a4a3405591d8936f133c26193911ea525361aa905292570d548254537802a07e21c4c0bb00c6130c85843598212003411e40bb80c6133c26584c30982122423f84bd0a6e0e248f791eb1eaa42cc40382510db226d44f388fb2716053c495811d024204948268fe10b22022c297811900b616cc05d87bd06b124ae25e84cb098647821c4c6030711168693f8ed28a732ee40c78b688a6f18641c44529897a14a21c4c063099e132c2618295091211fc29b841f097a14e47aa8f571dee3d6c2c5825107da201c36c89bb138a25341c4811d024204942d885ad1dca3b4c3dd808b10661fcc08c43898996130c2678f550b1613347ac8d9f1b4212f4260838906a60d544958ee48a7312f414a841f0996130c260848908fe14e48f791eb2166201c1f782510db226d44dd89e7138a23ec4a6938b029e168408e8121024a3cac8268fe10b22022c2d6805b02321eec1ac45a18996133426191ed0982121c1c4838b05ca26dc2c8904d266604147f08085028e02ec2d08b7e936f0d4c7508e9f097a0d54826892b82722dfc51a81190b5a128c04687bb279d14e614a841f098614e485a83ed0486130c26691f10b1612f426084871256053c0b9904f024226dc40083550712041c6edd237129126de09084c3097a13042d881471fc64ccc48189a112424e6c9c2492b8bd601c4389871715e6128a29cc58b09861304244847f04a214e47eb86d9136a26dc4dd89e713d2271447d892b129a4e2c0a7817902e605dc6ed927f2661376e1f684c309820e2493f8fe706aa376c9ca4fe7899a130c82893331fc93f5e25e84c30982200440385b1023a051c09c8fe7271e414a29cc251099a130c260848908fe42e485b88070db226d44f388fb0a72053c0b9900324fe3f5a29cc58b097a17ac038806d0e2e3d3229bc063099a133c26584c3052a130429c91eb1eae47c485a939707da053c0b9904f024212f49ce85371fc6200499988fb13ce252412193b08a73018c26684cf0996130c260848908fe094429c86d9136a26ec4f389c511f6253425e91dd1b42367c7aa8f591dee162c9cb83ed029e4e74769812526660e247728353027204642d8801b011a20849e951dd88fe122412886d9136a279c47d84cb0986477474f90b3273e205c9cc811d024204948268fe10b22022c08c92a507be0d6a9ccc4bd09824e628f0d27f23c23f829cfc4c3099642cc25e84c11e564e6693f8fe12716053c8f0c055266604e482651dd88fe122412886d9137627144a689b713d224ac4da89e711f6133426184c10b1647741f691e1109e4e5c2f2817902e605dc3ea939d26620e241aa93959bb200b49c2826b278d4cc609081251eed))) (q (ReplayFast.packedGroup 6 0x461ca5885831206240493386bb091a12ac8c2826528865222a4bc02d01fa011c11694c0a77f3eeca559169206252e4796938b004613349df8177292e460a9dfd3851cae39649df9125047e1cdca5e94c1a1c652fea1d925f24ad52f611f842704ca461435d94bb8c964e429dfc02d056e4efc4e353ff884e03f4023822d21c650ec0e493fea91308fca539488a92f4fec8458fbb296224142c194ab22d2008c213949712fa438c35b8265230952e67dd9031010e52ac8b4802327f6422c0148075224a2334a5bc4bd2301233621394a724f2461446690e2a96b246421d54b38c6e11724b3c5b10b5a1eec3f78798919b12ac0e48651119a259c21d54b1810e51daa57c7f907c2216aa56c3df023152ae4db9180a953139c0b9938aa94f097c02b54a584ee48caa51c59b0b32195632a865b0f31528603a9124a93f14ac236c46d0881527625c9278a93719449245493805a271c4f69492a933180c2d55497a87650444af8007246e51daa4ac329292703d44e252498d6e4922a48c0fd01da0ca2a47c9ed277d52363b086f4a4e71ae493949df88ae277c22c49c780da271c037548b88f6520204ec1930139522692c9124a90f03f417f5485805a4852a41c17702f20ca24e3c3e3138d52060169240a8ff022c08c547d82321fec1ad547b8b1616aaa3cc1ed003d51de0a994758b060412a39c6190b5551c635d8238a8df13a403652c982e24b22a36c5850b0e14744c68978a8d71b0425154698a1614fc28e92ff1325519e1f087f906b548862169220a8cb00f41945463810e027296cc08b0a5e4b62a30c4bf00a9517e105828aa8bb499c464545b897e099402d52218d7a4882a2cc4bf04be0162a2bc8e911fd51561a38230a8a702d43e180b6a8a305ac273938aa89f13a49c19363271548262749208a89b133433a844c8d831b0435fc6bf0f31511e25d9446a89702d405b87c325594f4635d81c927a1512621584b70945511e37986f710461dbaa08c4cd282150be25b942ea88b00640fc54438392438a7ebc8291032163c7eb8798a8830f744c5543f89d24e2aa1ec4e300dd50ee231942ca5171334945543988f60122a1bc7071382270c48d896d24b250d60048450a86700b40d4816902ca50c64f68046a85f197c221542d8c9e10eaa15c0fb2801495610e9254a853097c93e54278cbe111aa12c0871189508e3f68860a8430f843fc8860a83f223c41a541d80da00d4194541b92021232a0cc58312fa241408254178d821afca0ac5230a621e6291cc0f92471504632784632821504e4b4895ea82310ec33a895f281f25a422853eb8a664faaa06c7bb1069502e25b865f281311ec221540784ae014aa02c65103921b6c9dc8238a8071444047540188de00cc02453ff919a259a9fec84f0bc94fee9c39180a7f3499c35c848d084e003c214916922ea49f401c84e3047e01bc1358238a7ef0334068801ea46701949198238a7eb050c25e8058a7e7004c02453f1839208e292dc4e524b54fbe22093ed8f7e19929f5c47b08814fa6019801e88ab152422a53e792361ae41368973001e08e29f2c48f00a94f8e07d804ea7bf4f7c11c53e1a72a011a9efc92312f94f7625c8054a7b7128438e53d5882e070a9e8c27704714f260e5801ea78f11ec02746598cb219843cc53b581d227b29cbc9a10e0d4dde019846f00954c6e0438108a51719d4228527588a21c1c914c9a112dd48561158046a42710149cb520f81de011a904c28300dd3d3e270845693f3138c01c807293df002403249ed844e08bc19449e989c600e403649e7884e4dda4efc02d24e918263c3860893af1f5490749d58f9a4c6a4e9c4df251510e62138438887b109c21e443f884e10fa21bc427086d10ee213843a8a7f1f3429f49d18f9a48a23ecc7c70fb115063e68540908b1f2442248478f92211a420c7c91081210e3e4884288a710a4229444d88521132228c42908a1272e345921493631a2c90942eb85ae0baa177c2d705dd113e214844e93570f04904498b85be4ed24bbcf4f12bb130c4c548f992ba23e24a8c9df12ed231e4ef88c6919b2544466494f92a2253a491c951124524564a88914920b254448248df92a2237a4b9c9e912e516264d58588932f26ac4cb498d93562632483c9ab120d23964e588e492e3272c4b8438993de0e224cec9ef13d924264fc8908918b275c462499b93ae26c24b6c9d712d924f64f3893c9187279c461497b93ce26723bdc9d50ef525e64e9877a92ef27443bd458993361622246c979091925d64bb848c92e725d4246493f92f6123249ec97309190c2e49f830a918f24f41854011918e0042466c8cd002123264648010918b231400848c3918600429c8c4ab27214d862159360a63f1f4c98f428f8fa20a3a982c89f260949de3e9927688bb10b422e4455885a115242cc7d110b12d8619c8b6086c30b7c1b0435f85be0d7a430c7d110c1216e3e8885a8a2f10bc28b44418856110242fc7d110bd023e171808e85ff0b7417f46838fa61a0a90cc7d324311a1e3e986868cff1f4c33f520d8f5a4832908c7d324211a063e986808d0b1f4c342445b885a116a22bc42d08ad18f6218863c888f10ac2234445885611120e7c2e1039d15363ea854ca70713a49c153798f164de29dec4dd27154ebe45193089ac31f1c6b0521d885648729d2c0f90389) (q (ReplayFast.packedGroup 6 0x560e3f28840a8cb0ccc3ec403b80765192ac0c4b90881537e09c94deaaff135c26c854caafb0ba465e557b8b16137c2f2557988fa03dc2bf493b8a161472317c62f127555de1a4841caa9b133caa6557589b213fa970d2e105dd55ce25a8446aa6f133ca9b5571810e4ce2ab7c82f105a198aab6c7a10fb155ae2ed83e710bd55a6ab48f070c963c42ab4c64f0c9a3d0261cc4bd0296016a61bc7c7067a03044634c359b760ba47074c339866310c61b8365187930ce6198c3906e230d2619c36b06f630caa34c5bf28d1249e49389588dbb081c49246d58daa120c36e41e1843e0ba40f0556785d23b3aab2c4ab0c96119c21d54f18ea653c2ab1c7db11815406a8080e0aac310ec92fd25f03c1557e3ea87cf0af15576067801eaab7033400f458f8a5a163a3bdc8d10ef555662de89d0aaaf00a4267806497532f4c5d483711749300e01184388d5b1ab460155558f520e0c17688132aa723444fa5551928627aaaa7c4a1093235463e987d10e39307e325864d1c2530266be8cfb06e23352356cc09183e1ab434f8c18983f302460f86a71af5302635486af0d46305a603d3950099300e6018c071a8a1a946a84c078d421aac6a34c03980e302434e8c02aa9b132c7b2554b89b61d6427e5373909e4dca2e6c14f0a7a17322dac14f0bcd114601484508b5f16bc24985b4aa9303440638048aa8f0124025820b24a1551626e802d270a422c23e95438092012c1059490aa831374989553f89ba13faa9ec83f0b9554ee26c9312aa73052c12d8058a54b05b40b389ec825f04bc95255378052113aa9ac46f13bd54ce23e923eaa6311cc27f552f8c4e103c0e2441186aa25f4491823a81e303c420881c4a86303bc202840b0822512c9ca8089286110e62538438aa5b1ae411e552b8026164409c8119254a016c2d883df0736262aa94c61709fd549e024804b018e27b29f2d3e527094e6620b86272731529e25f94a6aa4b13a49c25523805a482237cd2cd03ed1bc637884950df15486388951f842e1a02a8ec20b0461546e061833101ba23bc47892a9125e14fc3ba82ecaa33007c9b5821106511fc6060819301c11fbe3f787f10945545e1e88842aa2b0a1c0b48070aa2709bc11d5511897a050c2d6461f895e187c281550f8fd64cfaa86c1b907421072a1ec0392879542e3f28842aa131e9c19b837b2651541e01984570ab20122a82c89107ca1c4c14755038f420374a80d2ed0fb153fe1e383f8a9fb1c3c42f54fb878a0fe2a7cc3af26bd53de06094f5812e03721aec10d06b93016a7a8c09180a1a2c60154f5a9ea1a9434c8d42a9eb35343478d46a65b131427a932d0b8d53ce43e83390fb24bcc1fc54f18d7a1bd2a77c7ed072953b625884fca9d7162c27284a292eb10a44ba54e987ce2182a65c6192995535e09594d6a9cf16b42da8581100224f44da86d8a9cb126c95fd2bf0bca0f9c42d54ada95a4a52a71c1190b660f7c4c554e1825e537e2c885aca9bb051c02d54db8a4214b436054d982624a52a2cc14328b1535e0b181bea7fb13949fe46bf8df21bcc3f786be82d7139c0b5806ca9ab105c16a54d3927a25faa68c249299f12a43a086b90c9a533636b9419122b24544df4975a5161adc4ba54cb904616aaa0cc1c903b946060439418a06310b48184919804a24648c054c9804a193c92b925f0875531e213864b0e864e42935c59703054606255926a8013002408e91e1230151f6a3e84a2a1c71f0487154c5845a089490280890651530ea4982b7018e27129cbd397127d53061358720a97f506c08454b98fe61222a50c24f294152ae0e494aaa96f03dc4e254ab804a52faa50c6b727a6526a9d6c6b912fa241449193aca92f12e49f55489a4be0772939c24524e5504ea09843aa887271c9ffc17700d919562ca85930ca94fee35c82450dae4f4e4de893ea4ab139c0365183804a194421f5175806611d4995497592da25d28b4c13100a900268c0927f001124862c581471241438e0fa92ac9caf1ae44b9405f909e1c72004ce57295645a4004845f00be277c2319174a1174e2c1f193849f77139c0bc938a80bf52dc02f4f2d8d7224f202fcf2d27f6422c02f91751f765282818c4e127a53eee019800908be3eeca55916900464fec845927900aa015c02590e3047e072492a890d119a48dc8c194b1230204e481853f98d72091411c53bf84da449635c82389cb3053402a405fa95645a423180099cae00248ba94b700be2e5623a89df89c600cc4ef405f9cb2017a466c033085a11d44e9405f9e5a00248ba8033085a3eeca55916900464fec8459031010e054423a89d302fa4fec8458057009601d489288cd056e017c5ca5187897a461609c8054801352dc0048e5980aa04e48c04009a95645a47dd9031010e52e47969181097a015c11f944327164e140a7826b0012120424184ab020a4614481826524ce4fc487140099f7652ac8b4903129723cb48c084bd28864e2c9c283e300ae08fc01680870046461c1428283224a39649ff8009292d39660168fbb27f6422c72b8e590652031c0bb8047230608c4a58858309960994481890127f246128c3cfbb295645a481894b91e5a460425e944300ae021c0119187277e00244669489224952f6191828aa913072487187372979510e02b94ab22d2109c7dd93fb2116130427384e92306) (ReplayFast.packedGroup 6 0x39ac73690e923124e9ca9d8f372b3a48c407d8625009e1414162964492eb596c81b90e9231212ccaba91970b0639ac736953b1e6e56748bf8029099e527c84a963f00ea590c8b9912f09b6529c8ce919b095625d2874d65b1cda39acb358f37005a4f5c024821d01f603dc84a963f1f8a566c03d9173091e44bc011805724f2529c11f90e9299e466ab35c0772ca158fe25c938d27d605349ee549fac7e0024b2d846508ce45fc8b984b9293e4faca0093dd01f60532b1fd65b09664e9cb1f91732b024e349f585310a46053407d8625009e012427f87e1005e55fc2be566989be128ab33c46124d1596eb2d8055097a4642b32c47b22e5598e92b9661921e2472b2fc0a7003d27ae4e689eb1019597625193a3885e4e8aa71c139274d536625e814701161644a7194d8a963047ca585463823e518ab2dc1392321596626b846b0a01595e3ae923cacab176c1ca565388ee4872a13c4b7284d527e25a949ea9bf12f4a6f5489a91210eab28d095270e4642b27c4d90a055936256802d277a11e4a9f81b1009152ee21394baac97119494556498eba591e23c84ad2479590e7358e6d2a763cdc91884b30a02591cb21804aac8f12cc2808e6b1cda54ec79b815509a648c411f802700ea44bca53959f0eba466c874919d0d6e0724a525643858a590ab22d12f023a12cc8bf95e902563f1481b80872bbe465c1369234abbf1364aef564380ea44bab20c271246954ee01693bd2a7656dab1fc4632b3a45fab1ec087246951060d795768e4b0e6ca20471f8e4a126c38f405b897e016aa5fc3550d7652fa9e4c08b02251c6e216803d27910ee642f885d07b60ee238bc7170e36128ab1dc7e7101958e62df80e2ac6f026449d40b18f8602c4a435635870207641755633867a55b2b18c52f05fd57ee1e695faac5f030c070562d93ba1f62b15c1a9008d58a63128502ac1b1e8cb0656278f520bb24adc3390f3a0dac3f383f912b6202ab12c7a305d5588e19f96218f7a4ab2b0fcef106aa3b72b0ec88928cb1e8ca32561b845607e2b0cc7e7267d585e1f2885eac2b21acb09c7e51089584644083feac1f0f74391560da5e65192b05c8cf0fe158264a989f71085581e3f288d113ea2032b02d271246e08ec11b848b001a0422b01c33714024b6c1fe52a5a54a011aa79c79d29e5580641385b0abff1fac42255fd86821f040f98300abf71fac2e08844abf30f6420e55f7868a0bfaafac3450f6e4ab230fc75d0c3d57ce13582d2abe31f0c05992e6abdb1d8441286f4a80b092435d82772809570e1ee929caa8720bc37a53a9839249829a6c34b11364d320afc15f02564ea402a80132a83123c036553b87c6550aa2bc13902f913deae191c12bda515c89c93a70966047427b95412bd204ac7e6903d010e57c401680331e82469413892352a7646f291ac159267248d4aab55f1abda550423e930caa8313dcaf684b328ae44e484f80752a823d0227bd5ed28ae44e473f8e8109f613dcaf9909f00ea3d04016806d2b6e422c9eb80492a92082c1a68328ab87515c89c95f11e8201d4ae155f38c4a57b2af8d5ed09b639fc74095f109f6566aaf8d5ed09665502af7c3a5083d57b6a2b9139235e01ecae155e38296578aaf5c13900b549660e49258905b20b43cc55e989664a3aaf3c26100ad579624f8726abc7098402d55138d76544aaf0c62509fd577e30984feabaf12ccaba55d586860beaae5c07b213d515ea2b95cb235e575423291a48e1700e44c3870b1342122c382445589be1152abdc5492af556fe019804aa8af572c8d795bf28ae260448d952323821aec8db84bd2a7249e402b805522de43cc11f8139039240f41aa823cab8300a49455457ab9646bca2b95bf9e8256ee03b95c2a8af572c8d795d72b7e1ca473f8e812b82427c016804728ae13d42fa91bd09ce03f407689c6a8af00b4adf804701b2120425295bb24f201548db82bb04b643cc08e927f027201ac8b78fcd207a053c01082e9010e026ca2b8104abbb00b49f281a900d5575623a95d4abaf131c26484c323823d04aeb91a4abb7040c0c88386abb3127c00f55d7850650f2aead5bf2b9646bcaea93e3213d534ea6984f4abab01dc9eb8f40aba703dc02755d1802a199c22c55cbab960aec91855cb8eba4704ae587292b6e3d0426a959f246243cc11f82770d764f44ae7c7072b9b248c4e455cb8cde19d48d295c989ae11ccae3c03308b15716318867eaa63135ca9855bfab7e570e84f95c1a70e46daadfd5b9235e0b1415f80771e824e14adec48f00ad56ee2528056ab730b1491855b7805a48baadac02d045e089c9b1806aab67240cad8d267047956be0a0825b00a556b61a082faab57050402942f585ea07daad4c225039607daad3c08901ca02e2ad2c65d0cae1e62385c4e3130e25fc4d0897b0b96171c0a7853d00e61174135866f0e15250616c83cb1281568e1d38836927f18946d0448d8d72092c1aa848d127e24049338109001a54b2ad0c4bf04ce0162acfc4b324f155d63059574ab3b11f426b95072b11258e4b186d6ab3700b49c29599a116550a2dac53d0b69565e257861709f9565626b86172a61564e01294c6ab23181427f558fa472070aac6c6230a09562e9229508ab1312cca985587892613faac2c58b299712eca6554f5866253d2071c0c513a1036e071830701b5)))) (q (q (ReplayFast.packedGroup 6 0x2f5c022818f16e1300e3b584a7296e01ec8b1915d1f621cd42fa8023182210ea003c4a7029e001c701908121561d3ca1d84c320de300c86386752dba430cb708225045a4b2480491ef2dc727048e456e1a15650ec837802d084e4f5c02394b70ade15a47c690bd097a578ca6f80552122402408e96df8b06021ca5f56dda156431c33a876b287641bc701802d09ce3eeca3b93852b36011ca5b85731f1a5b741454c03894e42aca1d906f1c0600b421984e92706422cb6b9491045a5b4c96480cd2012079485e84bd2bc649fc02b9091253a3e34902835518062ae404b8a12a3df160c47e91ef1f1a49fc85e51ef810e42f48f78104800f001c03d9144a8ef139c7dd93ff2da505de012942c800f05dc03d84a7287643648b186750e6a39143b596df22ba17d4b62898112fe23f44b494cf0002001c21d8c11045a089493b92c91a9640a4022947703362dc2608c02d27ae011c2b7857318221a946b556df9c8a00b421984e71f764ffc9c2959b2da6011ca5b96d70ae63ec4b6ec2171afe008c60d86a5087526160a2805282ef129c016843309d24e0c845807b1c8a50ec86c96d72da603340bb816f22ba2614b6dcfb124fe455a0f2c1e503de007cb6cc49100ad261681484a7004652c421d9157120212f4af1898500ae44ac94e96c5240a0d543448431263e2b72b6bc04729225b5616e82e10f0a1e5433181fa8113039404480b6ada708b41128328ada3031c19456cf92d24a2ab66c6751a955b2e35c824927e14fe632586b9048a4fe4002938ead931adc9c756c7ac0a26d29fcd27327724fe2b62c4c50bea13d2b61c3dd0515472635d91c8ad83178c45d4019803207dab5dc42d2d3e2e52b4dc4e32d3539b673687d30faa117c016845b2d765afe2318e8cad771f543e9845f005a116c2308df100f638e214fc24f137a1ae414f9247848a491a14fd2671226506414f93f09cdb39b4b5d802d26d610b4b5ec4631d155aee23096b91c6e01ec6f756b9805a5ade216936aad6b245436d537584a21d1c40393750db1253e4a789bead671ae40e4893d2d6324340ef54d98a5e5362af5c4bd2bd55abe48696ada46e52c290fd10b220e405c83496af1f3505e61438179243d5a9612786b92d49528621394a0ad4b5ab4b5256af8d6e506aa4dc26f048a526ab56d3b927e15aae121812106aa544c829967a8b93054c2c185c8a837160ca0d94b0ad53048424656a78272164408b458f8c32163aa4dd4712772526ab52c651049e1b5ab51c9e921d250f28e4c26f0e0d39b622f96a30982138c27384671cda109c231913f239647243a184ab0c964fec2c190410272471ab51c45f2b355a8609b80528b1f16c42c785aead3f00b49b553ff806a4ffa1dec40b07795a7624984a10de95a6e3e987d500721172b4cc47501f65a52b4bc27f02d201aab4ad55b009d5a4e26384c523f15a4607789c4ad1f131c26190acad1b176c2f1857881af022407380d6ad17432c2f990c4ad1341c4327968783925222a49d55b287a09fc13d89e909c610b40169645138a4dac07a94932cca5a163e9845caab708bca1e827f04f627a4271842d2a4600b49b5966508ba1f4c333955aa8e30724a385599891e5662b41c4c70e6a13d2b40c583127959fea4280fd288559f607b89c5045e510e273802d288559ee2c18153020d0eee16e82df077559e617182df023159de2fa85f923f559d6036816f138d042608481030b06056ab39c4e702e601b2b38c22d008d59be00e81f6acdb125c00f566b8efe1e34334541da6c65072b32c7d501a60ca29cec4d12739556e016955b13d9596e3dc8668acb303dca425651921e077ab22c0e5138952260129488ac0f21a4b0341e1804207829f3c24527cd0ee698083b8ac6f1ebcb1b5405895650124adc87d12b554ae25e952aaa070cf4a8154f7866253daa83c4752a0d50460129410ac6b1e94b1a550d867e5432b21c34f2a3950ee012943aa93712aca4d5191897e4642b1fc4ad2cb151061ec9440ac4b0cccb125615878e5852228c4cf08a157fe1e695feab13135cac45539897a54e28c1c4ab2305543e1e6950eaa2b13a4a8a4921897a24829c7c4ab271e10eaa6ec4bd29b9578e25e95e2abe30e84af856238746588aa7cc7bd29f136be3d987e085b70b6c6d7559989361bd2acac6bb0479550e25d9542aa7f118c21d54cf88c64a2a96cd351087504d609a92d8a793031c0c153078c2e1412955c4d708e61402908c3d705210706094816127920f540e04ebd8f82198a4e9c42d13a53ace983871c9c9318c49084e2b88ea4aaa703c4b727d50b6e16d8057097a3aca16dce0705b639226e6c46f08850b6e11f82d905b60b5ca5382571d7a38aca96864d123a243c0ef80211b9a49fc7594e0780ea381c9c38eb2a93f12bc30b953ea937093ca4d53b58b1652629c8c591027616ca8cec4a7098e1cd4a1d919ba6a213d28cbd19700924ed40255197806200bc91c89ed009d46461338056a313051402a517f895e56528b9c6050a0544be9de95b721d30f8c1455095a922013281bc02d26193f164b089c09e6f19d44f3497592ea59944ba8f3708fa462279bd0371f8a008c213897508be594403b807b1e6e44bc01694a72412466c8ce86b90e5e192c9c89191047e12f402b5037a4fe4642736c02d00aa4f9424795989cd7135c22b497592ea) (q (ReplayFast.packedGroup 6 0x20e445c40079cda001c0f2914f1822454435b864b0e56452c25e927f00ae3eac11f8023271d3046a92826b182224648694c11a87e13a483d8fc5243e031c8a5864b1821487e274908b287e05fc8c3914a9f8b13a484593831c7600b4a3b8485a922011a0f2c0071cda12140f24c918b061232242d3f90e0a324424284ab084e4f949c284c1091e015c7e2823f04d204dc35c9593243d47be137843699231c14242876b005a4f949c2806b091e015c8f78c91296d47be9c2848f005a015c03593e50ed64a9c648c22d03e247bc325874319214a9e9c2848f2bce015c24c8497005a4f943b593d7008e03b407e943d0866192c3a192a6a7f3139c2429384a1a30a7c4b2491992325b2a382d525090b09ac21b444dada65b5a21bc74327f10bce07a82f2844b0eac0fd41e5800e07945eb91e483cb42d40f291f1044a47ac8f295e3230e0024b55904e844b3a8c016843309ce3eeca3b93852b36011cb6b856f0aba15a410890d123c9079675190b5005a10cc274943f2706422cb6b822d2da64b24066904f23ca12f4af180570012106494e920507da0d5456840079cda5aec0038485044a10dc0f29060886f49a4012865112ca499c21b90830e5e1adc9c7823f00ae12f483e4437aa4a09acb6541e59cda5aec0038485044a41e426184a7005a01743a0864b03ca420c3b586b70cea01f447188f3086e41fcad380f71efe008cab2896512be4a0c4d0896913061c1422685bd09e9569e023821d24ee279c5b8802301b510de6f1802d0866139c7dd9477270a566c02396d70ade15742b4821121a241f20f2c64b1bc6129c0168433084e13a4a1f938321165b5cb6994770d7203340b7907f03ca3fecb40895f2aca10dc01185192b4e3dfaa5ec31f29795a264b289bd0da908963a48485044a2f5c35c8c0320d547be1ec83a5083108968f787492d921dacb7380f701da03f4016843327ca4e14112848f092e12649eb80572bce192c953d36b00d64a9c1ec8171192205340f5944d003e1ee404787930cc54a9e1948419254e571464851ef894e12143a4802d008e5ba4b6d91ef043a4e142478057047e5a24b75c26f27f1466e8cd9268add300b402387492db61dac11296e784d61d249fc4225844a08b4016938500d6123c24b805726d648140f880cd06520f643258c90adcb160ca5f4c9199220a8469056db8e925b268f79524a3b31944b644fc580ae46241344dd3a3b2040a601c0250ca2093c9c74b6f85ba0b840fd448580f612145b7874101ee129c21996db0846192c6018dd313022584934843b00463e4a601c0f701da12f402a8057027208fc6018fc5093213a4400876b289a3512b6dc0f7094e5b6c6e9898112c25b76ab280231f595b6e07b80ed097a015402b8139047e300c24c84e90ed6192c7e28801289a4f5c0f88d44a89b15bc2b485aa9f8b129c36a89b9137a4a0c4c3843b2d8a008c7d74bcf898613148a14b6f8e8201ec24284a716de2f5cb6e8dd296df129c5b78dd313024d244b0864b087610dc01185191f8a2f3c2478057047e4c3e35c926e9f8b0b8c16e80b91b75374eb629154979f4e2c845802d008e5b4c06681e501723eb25b7c64b005a011c25e805703e208b460884e90ed62dbc0d181a1031e35946908bcf0c324c3a608c02d008e12f402b81f100aa04e4af1822d21164e2c6018419019a481450f81a115dd12162738fbb270a121407e874118223f1410582311ba65b6a608c4c70986451c71b8c109f8b121427393851f7651345eb8e3f01ee09aca4882851f895b863258b38a89b12149eb85690aba15bc07b84e7270a09ac7dd802d08665b5c18c8285042243447e2d14122b23eb435c867500461c1c7e29564a1a312f42c580550b561794a7c828f0fda07ec4108663274618cc251448589ce4e14135802d008e1d04a2684c31c6e51dc8688249090951362739385005a011c10584a708665134b6d842304620d1c3258b6709ea5b764c0896124d243525b3c1a703462d9ab6dce3f28ed5136016804717ae374e25e80550296015ca54802d28ee07c416f936b1ba638bc325835515b547be13593f89b0307bc1a083ab05f530469c194909807422c0bf938a800f5aec736800697af12f402a805703bb052c1344007894e001c4b2895f2506244c4d0923712d2260c0ee908121561d3c26184f517ae430c85e84bd24fe01547c6811d027240242c18087020a053c2df943f289a431a5ebd0ab1c0600b42738fbb270a2f5c023821d28ee41bc012864f048250625ebce0329220a1486385c38cea47220eec0072506260c25381dd271650fc273807b22ba458c39a96c483bb001c941898312be48dc4b28913094e170c03d915d0bea5a0c8b18bd709d24e0c10e908b180608c486c8313004a193c0e4817f03ba08fc1238053026e44aa601ce4512be48dc11692c9205252c4b6d4bd7805a4f5c02394b70ade15a47d894b122ae537c81445c3800e25944d085c3043a244c03d8e4528ee4364012864f0392077411f8057097a455a2e1c4e7270a09ac7dd802d0b860a1403d914522c6130c39a86750d761c1a2e1c047292201ec7224007894e00b42138007271650fc03584c109ce1dac1358c03210242ac86390c30e9e19d4b70927704162f5c14586bb07ca4e5c2e18d8098074e2ca1f876b09ce300c93b807b228a458c39a86751a96) (ReplayFast.packedGroup 6 0x3f6413d827f233a1a145b684a726ad2db60e88433084642d48e58ea50cea193c0238b6d057a068468f53579fb209ec13f919d04d6529c9ab56af89ce4ffa9abc4c70e6a05dc4b289a124ce1aeca388707047e19d402b84bd23a54676016842d2d365a549b594909fb30094a53802d27ca01bca1e811d0982123c2738057047e096c7ec84a71fc642d48f5800923ca072432782e9230e077cb57904e9fb33f648c391e5217a47dc01285f5233a474a7ecc4271fb23f8c85a91eb2efe413a7ecc02526ae3fbc7ec97771f194d5e21386bb03925e04bc1941b26ae464abc1c025208e5ddc82e5781a1864244b6f9008acb70924b9551d9804a4762379c4310922127c37a965b0de55dfe35d941aaefb23f44cf85caa96b193c79b4911804a52d4a3848eb91d62442bbdc565009d4d5e1749356aef3260cb41569588ea5a52bbbc5f523395dd6aea804ea4bf05dc327925eaee711f4a4f4ec1903220a4372965c9d7f3afc7608328aee31d2cb93564585d249829eac0fb0c4e4f52a4ac61b1add188620b862103893a967518ea529214e46b2294949c0b380c7028328905b20bc25d93910ac220b2034c49900d2046a9d4c2e927515c0e837864f218e42ac39a8f36905b20bcb81481d903a20b295bc787256d5dbe41987810d8d5db60818107001a5dae245823c9c5700cc715526ba4d60462bb4c3ab01715d9ea0995c0aea35d4421d57098052504228bc5210a2d08a62c59708844708a411183289cd725b448e4473806611cc73557658ec65d7abb1d27127e15d86a8c821506515d7e23e9306aebb1f842bf44fd89ae13f2badc7ed0f6220d2bacc08b02520462babc9750bf217cc8474d9d9b3636743cc571b894216caa18c0ef2e3650c2baac3d505a55d4e26784d322f154f626a858302b254f2ba8d6cf12bd5d3e1ed8722ae8709f4ba1574d88fa1402614cc2900c22e42ba5c40d05a95d2616e82e103ed5d1e3b2958caba711f4ae955bf88e656faba2c47d2ae95d0e1408328ae73135cb9c574182a25ccab9fc4db0e455cf625786170a055cee3058504ae7311c4acb5173895e45cab9bc6230a0513f623884fcadd70b74b7557358c1a4ff2b99c3552a5a0034081438b900e0fc41c556bd88ce5af2b98c5a910715cbeb30941883cb1df43c387d103c95cb62ce84a2ae571adc325872b271d58a63ae96288db3201c36c57298ca24a12b93c5f309e94c76497931cae4b4b340fd5723802a0122b90c7c1290d5c7e019845aae3b18949e6571ba4264852af9c6b92be61ca49c7461f89b6187ab8cc14f02055c5e24c84930a0157ceb6595f328315a26328968924d15c563a284f48db31cb436c571384564f8ab88c7cf0fa222faac7c1672b1d5c2e3b2970aae1f1ae4382570d8d6e1cbc36b570b8c52141245ec98b28ce22f2b84c54909be179ab83c28110a21c7aaf9c21d2be55c1624b84910a054c462969310ae07164409d85b0a8f712bc302947aae030d54b02544f805a03e4a2756ff8d6e1cac937553f8c9654fab7ecfe112f23ddab7dc4cb2d015be60e494c8839b10c40e6801eadef118c8e656f5842e1a12b79c54d0ae95bc63dc866aaddf143c2a656ed81ee14bc2bf56eb867e0ca29ddc64f29111c163a094ba800f001c9cb8704a3df00e4271845905e350f410b96a2817b0bc405e497989a25a02382c705000e4eec4bc938723ce47bc8a556d786aa544a382d3bb000e25e43825515827a02d2382d3870e0a452a9ddc979000e4e1c8f24535805a01aa17cc53505f202e24bcc00712f24e5e22f9036a3b31cbc8ec4bcf8d724e3a4d7c627277525e600393972d0e5454016945101f64e1c0af9037008e11d410e8bcf0e82129c35c8427228245644bc864b0cea26bc3585515ad0e545401680fb270e50fc0238165043a390471f96d32dae4352b43d38722ad4e5e9cb96872dd64e1c81b847523de4752b75d387206e11d48e956878e0a5a1ab73c2612b554e5eb739396add31f543e885e8adcf1c140af938728a25b9cb7491ef20b15ba63a484c3094e109c2c1864b27f55b9e8f791f8adb707bc05e56d7804a5342b64c8010a3216baad3c26f0d7607249ef5397ab4e5a1c0af938720ae1d3c9c384c3094e160c21391fd0cea4e5ab43c02d270e3abc07d8047043a59ec758943f02ca545401680fb008e4e1cb699110acf7129cac955a7a8a24e1c8fb539784de1aec9cb55938c9e0904b43428f912a0a3a07cc0f92ce153061eb841aa9331f3c2be547f87ae0a2a942c4ab08764a1436d547787de42e249ec6b7099a24f29fcc72929814dd630c85b0a54f0f6c42f521f8262014a4bcd1552d0240922c4c58912f13f163fd835e9d53054c2c185ca9cdb04841aa967a9c7325044cc4de787de4dd236cc6b70db137562c5880129313046098947e800f39b40038c111d4a375475491ef1c79375671e87051d4930460038e6d18223754192832105160c84193802d270a01ac2738de702fd375672384a7084e54941358dd51f8a24647084dd589d2391c3e887cf0f0e1df419083151c6210646ea87290e8a35447288495117e22e402a85a710713756a92826b287e13a4b4d8e39098637546f3d1871c8137561258de70fa20c8419387d51baa05fc09083552d5258142c0897f0bca17c427a4fc5abc63902608cc110e925b6c03d96eb1c15304603d8e0483cb))) (q (ReplayFast.packedGroup 6 0x43ba2dcd545294e07342dc8c47172a467c8d286bb0e6a193462381cd005a467c7e39097049212a401086d729a226f410e898727ae011c22f80fd16e2510c8d145b98b72311e93e825b27ba00b423d89b727ae05341178227056e4b240354b7189525b122dcc449294e073401695230cea16e48d78fcd09ee427c39a846516e201bc24784e700ae46f411f825b0bea311c8b782e9198e011c117927705f63362663c56f2baa333a5b8c6bb08ca1cd433a84cd0892548c135827b04fe3ac43838685292208fc4d08b7100ae261c0d184a52d0516e633a8449294e108c2668429039a00b4a91872b0c9a3cdc9f2806f00d6123c24b84e700ae096c7ec93d7008e15bc2ae95d51ac642647c1909d210e12a401082e9198e33342dc823f2d65358e7ec80470ade3e7c18e83d90d0a347c0d38d629fb349dc1628d769f3f03b42b7817f0216007c3338d771ac60b1c0d38d1e9e6f00b4a91827b04fe1a14a488d77057e011a2e4c5c9134724144d14c47809649dc6a582c5188d38a623d8e289d631aecae794709d4b11e4a9d4e29a9220122713c47b0095387e326872b182e35dc34c8d7a950f2a1c0eb8a929c3748e413d95dc9b9709248764db980420494174809a96db0724aca499b8b06048c1aa86b183921aec12395b32635113617481de839b0734b2c81cd2a4649fc358899b089a2db4889498584b626125b6c025039a1ac44cd844d294e548c6dc821d16da192c934896512263726124941896db49fc8fe499b839a00b430246b1ad2204f49f282b700a511360e69493294e10cc01695230d62108c4cd844d16da37243e98e1f1c3656dc918864b0e5619d415d8d7696db4de470c936b0c962db26e4c44d0d62266c0e6927f19aa44126dcd4b703991136358899b039a49fca49802d296e0874117844d09ce4ffc752927f1c41113639784ab20d643ec887864b0cea113266ad5b7277a1374918827f2985266e012965a8d630734a5384330d6256dc9de84dd246209ec13f8423056e266c7148e272721266e0e694932a4609ec342827f24fe529c0168cd51d62530a358c1cd24fe529c88881cd294e49fc8f2802d294e0734a4984330846548ca5b927719aa009410e927f0d623ac44cd4cd59d2a4dac3278b6d8cea2cda4cdc1cd24fe524ca5391d3045e510c0e6927f294e47dc01297768d63129cb81460588be4caa226c6b12d8a266c4c141cd889a5214a039279091e07340d4938a889b2db466a844d005a548c6dc910b2b6e4ef426e8ff324624e9c259827f056e096c15d80470a06031c3029187222536e6a918b6d19aa1134a53911b1f4636e435c80230e0936e611f8057097a444a66ac45f29024f5caad96bf138f119c23190f8889b00b422689c7280e49e4a4281a92a81271e226938716da3e74a538b6d089a4e1c7f9911100465a64882802d25ae2d9c35b84ab0e5e271c2478057047e1c125b3c227045e00b4b4b831b064e56d4a0e82b72b7911367ec844c93cf27044e1896112da10ec000928a889b2db4a53844d039a44247cd80232e5608fc02b84bd220911365b68427005a129c6e486b70e5e07345b38f7d1b6e36e422693a91f3d1136b628cd512fd0736016927929025214247849326da57cc93c848f270a09eca42938b018e422c016936d04ae08aca0394a7086605fc0858137039a03f4226877d05fe198c0ff49c7a70a00b410e822f056e015c9b6864b138e279c33a8e1a96cf529c219842300461cbc253802d272e011cb4a821d1e6e372c02b848f0c964e14ab282bd25062d9cbbc4f378c963cdc8335397805a03f40768dcb00ae123c25e936d1d4b388c4e34dcb80463a926e4cb6d294e4e5c7d08dcb1b92523e93c9485091e4e14845827b29214e5e5b694a7005a4e5c93c9485091e12f49b6938b270a422c13d948eabe759fc2b7937ca91f031c2198eb108994e5e26384a7294e00b48378e291c4e1aec9cb91172753139c9ff8fbb291d4e5e213941b2222461c80d535784965cca66ac9791f3a461c7b74b6da94e00b4a91802516da4e1c7f9939719aa47f4328926912ca244c9338919049209acaf993e5035601aa7f9c02d24624e9cadb93bd056e58aa66acb6d02be56bca28842719aa12ac32886b724d2257c12491d900124ea4b7e4cd596da335413d9387005a5a5ca5392d7045e0adc02b848f26da3ac4a0e4cd596da4e1c01694a700de125c96b936b1d6256d25b6c02d2a462db466a845f0096556c23396bf2ded33565b694a7005a548c66a9231274e56dc9de84dd09660adc12d82bb04d609fc0238503018e1814a71891923f933565b680252a463354255865124d225944de89131fe63f940e486b912320924a0c926104d61b5c10e82e90e52002412d82ce9fe733547f99356a91f523ca214ff399aa00942478057047e5c3a66acb6d294e548c8f88ff3094e07243278cd500ae12f48fe4cd5847e096c93082e923312db60168b6d08be012c66a96bfa4620adcadb4cd5805a2db422f804b2ab6089c02496bd19aa09fca4884672d7d3356a538b6d005a117c025955b2f0219440e8843308460124037848f00ae096c16295d508ce0024395846319aa0ba47e9578188ce118c8e54b6d96da3f6691895b7056e11f49eb4605829a18140bf4b6d96da3f649abd38504d624627ecc025091e015c752c23f2e552db6a53802d2a46) (q (ReplayFast.packedGroup 6 0x8c416f82dd1b2e36546c98d8b1b1a087c1aa82e917e9375e13f82df05ba39fca538e3300f23664944932b02be00b47098e531bae4dac70f83551571387e9cd8dbd2656387a931c2dd05c6498a0b1c59705be0b8c0b153e992d211429f2c2dd05c654529d4c21f2b254e6e25f928ea72f0b8416e826503ed4cae0a095a0a5931af425d94eaa57f01a400343b385be0b7412d83b2a51712e48efc12b00a936d617483551b690ece20583b282c7058c08d51a78f524696b0382ea986b09bc61a51a390c222da6efc21f1c3130d61368db084ff30d414a84ed04fe40f403d80791bd637bc6c784a708c200b4003936d2512015c6ef823f2df1467616f82dd05662b241b28adea08b1e543c282e105ba098433181fc9c0700a49194df98dda19aa13fcc3500f609fa656c37b06d632b26cec265208909fe13f8c35005a01e46c74c35a33a367403b8c351bd626dc6fc4c35a33a367403b8c351c0637a4a9c8df89c0746746ce8077186a44046ef94a71c0640f46f7966712ca499c2308651004a12a412986b903924a1493083712a5946760348c34a32f243c0ed517da8ba54b26cecc350f2a1e443c28797294e440481e8dad1b2636748be8d9908c2599c4b2891324ce0924328802509521ae40e4891928324a149c792612a5a09ac10e872906e20b3c12d8d96a2fb1e543cb87850f2240f46ce84292202364ca538dad04fe49f4013823f04b6365c8be8d8d1e6e36928bec1c906aa54b46d2891d24fe362c0109424a24b14ccac0510184ae39f2878c1c9089b008422650eb84b60532824c2591cf9411617082dd0cbe07f273ec22b2e91387e1748e52986b387c61a8317063639f4a1f817f230e38fa81ec2e105c610b49f44f3782723cda7f9c02d04fd3f6696089aa986b38fc3018c349f3f1ea4b1d4c35986a49fc71f4c359f3e38bc18b830d0832378c27682dd1c3e00b413f936b1c66001c9448c351586069c55d4f9f89da3e7c7199191000e387a7cfc2e105c610ac00f802d1c3d3cde2c896788777052c4178267077539f618c831705c20b8c016801f092e0a2c9c24e1f9b2a01dc6f14e1b8c6e1a026e5c7c10f3102362a3808c9ac75cacb7f80012d9e26d2666c25b24f9145e0e48ccc811b023428b45458936180c2a292be99b3139c9da858b1d813356b4e94ca999f054ca5885832ef90e2e09282e904a6201c1c54ccd810e0d54462891d16d9258e1238962998f0ba4043835516da312e48e891f11d2240482295db1b712e560a7925492c70d545b6438b8716253c36a40d789ba4932034c0692916035a0e6c6b7099a1c1c4e089c3123625b4a1a912481af035c0e6806924f212f473c40d792c601a411580d7291e01a24b1d48b00d1035eba482592da901a603480d72a4607344b18e8496cf11ec81b40d781ae258e03487890efa529c0b8c4b90cca502206bc069039a035c9c38e7881af01a40e680d71cea5a6c73884cd1c2e529c740872f049205c473e84e7270a09ac13dc6751d6105c60e68e75294e3a042548ded2d3639c426685f508ca16e206bc069039a56dc70b87cf0f121df43e98669294e48c474082b70576387a034c1cd005a548c03480d704fe3a0a06bc069005a548c06b8b6704f654d488094a724fa258c8ef823f04b642b425486b90e8219340e4917d0dae26d44de9271130e5b2ca96826b06aa01bc035904909ce05c4a9391db08be5b1213dc06901ae0734a9191a709c650f4845827b23392d9e0e6952316ce469c8d8955b2b7d2d9ea9a8ea52399035e01680d716ce035c5ca8963805a258a623c9150dad16e612485b8972b311c06b45c98b9252c24b1d697172916e635c864d0e82258c27a40d780d20734a9180d71f9e49fc8dc40d7aa46073403490f50b7246c406b90a1270e46e22dcd523039a0724a5391c104920084adb923104d6096cb6591710c9a2474174965081af548c0e694a7238200b406b91bf09ce4ffcb398fbb270a27b481f826b008e021cb6580d9123a46e447495391b7245c206bc4a909861ae4214941b207e461c8dc4069839a00b4034827f01ae5adc73740d7839a00b413f80d724fe39da13fc42b26d5035e16e81cd005a384c6de80d71ce6529c73f936b26da1cbc24b8057270a096c15d8e5305d22b2206bc1cd1c260c643ca952308921a1c3c2802d2b6e529c9188e7f0cd64dac15b82bb2e0a011c2b88e1e80d3073401685b9292659f406b927f294e335403491a124fa312c11f845f238e2dc413f91d096e312a48e9427fa3a6429c39796c513024d24b8681338c9a43ea034c5b924fe59f40e6802d265611ec8da81cd0b7249fca53802d265611eca91949319aa52dc13f893d00d2117c06b8132927b12a48db4133927a427c81e85f50d7604ca49ed03b0b0624f484d427fa4ee108c87691af0c9a372c395867504fd24f6214872f16e224f44bf4c4ba7ba0124057958081af00b4b4b80ef27565a449cd89ed2b6a50cc15e80d70aaa070a5b3c47b265504ce21481332d0509fe7ec8c4a82675bec4bf4069844e08bc016808b259259d40358497093201a413f801f252a073c099878d06b516e601685b92d2e2d9c70d804696cf00b4b4b8b6713d92e5623d91968b7355142dc94a7039a2e5462390f2972b16e40e6802d0d6e311c5ca90ed20ca3e5c87584c70852331c9d490f0998f12a4a0d9013230e) (ReplayFast.packedGroup 6 0xd6c045859b28f94216af4927f218126fe1ac89be9f6b372448a92468cab10ac32a946a8dbf206436f88292cb93c9e391871d042e1a0a728c4b708d923ee23c923e91b7236c7da927f22b5236e47d88da9c9f11dcaba48db91b644f472795f322b5393e727876f22a6236c89e89bb08f648749b991650e6a4524ae290dc9c9f454c46d913d210a393c72880771e4e4d66a1f9525005a4e0c1f18e28a2c313a4acd50dd88ca5b32816c24927a1236e8ad88db22a6129c25e902d029625d48b08f271cc25aec86e805722920ba411f846126b1458647d908511b601dc8a9502da3c2456a47dd38722b5236e46d9161295a456a46dc8fb22b6236c8c3902c91b7021c2c188db2b22041246dc90111b6456c2579387210a56740a9914908fa5dcc30b8f2709fe555c26d827722c9564699c814f277a3c9aaa8c47d2bad552e25995deaa6b12c48c954ad88fa1662a47c52d27695206027804b00625242a1ad3dd24fa050413454338f7e14ec3c99290a67f1f9c4059551267d508e1a09620a7b7082cad3480f901e1dcc40953ad868a58c21ffc3e528450fee4479300860b0ffc18283faa74b225caee495592ae2554479899d01b648ac048836305fd4a5e69a92972b6634ca9b9c03308de500402585531c925c7a92cd231000d466623780330099397e3138e5e9a6b20f469a519590e256427cfc3711f3d464e26d94809ac7118c6b146f388561bca8c6c4292df5462e254970c92b70f044ad49dfad72277a8bdc24124b145e61a59434876705041d951738966595a8b6c08b295942463d794328b3312bca47408d8b32023249ec4a712793a967f98ea49e6713648b94ea39fe654d26f9c27f1be539965fa8ea28e17134438549678942259a731ce631cca424400495451e6544ae3fa84a29e674244004847d1e6540d626d96289917322cb0b8d6e9e67424400484b31e653f06311954a9e673ccc8488009225645ec8b6823900aa04748c691870c2e49fc81a84ff1f82021c26d923504ee46628b7c2772c7945b68489575001144ae848959d001144a60f895bea1cf09dc91a5091a1ce45bc8948f3300ee4244949918ca253439c8b78069225601ec5b390908ab315642f750e789da4afc799807721224e1c8c6508f8b7e08e27dfc66f0a7a213c9fe84e527b5002e13684d302b24f9c9d688d700160192798c04f27e6512c0f780b49cbf10549d24ddd89ca4dca11cce5f1bba423c79880692252462c8c984bf2512015c873823f039209bc35d8239123a243c7df91792a6a495c8b64fbfa11e3cc403491291bba462c8c984bf00ae09bc11f928921ce3efc00484c70e7a09ea8c5d08f1e6201a48948fbf00121b2495f916d00f6596a847cfbf2cd20022730d289257d37766ee91951f7e0024730912904ae01a47988077211e4fd48c54e619f7e00247308e5f00f201ec798944f211d37767df800921ce3774b33916d257e59cab33cfbf0012439c6ee96672ce73cc4b34c077211e4e1c8c5566780d209a493e4dddacce45b47df8009094e529c89484bf00ae08fc0e48ddcaccf529c8948fbf001201e403d8f312cb72d9c8475659827a501a9e9c13d00a5492635b93d324915946aa095b6a6bb136c9ae562b8a0a1ba490e560787e625d2a91c49b0ddd53b63af862329d9538e26d85029f7f3efc8c5523388ee5602819c4ad2a453efe7df9387211d3efe93f8fbf2ee63cc27dfd59d22f210a4918823f29c640cc7df8087095e054403a9753005244a4acf94a721ce464c01081c90d72230c919895f04ee4654b24965722da117c93456018b4a5602af9c47727195786af091c30e9a44e2af0c7430e7e44f2914d5c124521c1a2dac493091e555c2da95368e0f1cac33a86b7099a1c1a112c22503f1577638983e510b5576e009804aab9f0f5c1f181c2ab6b56cc94b8d89ab66362269acd35252e56ccada4d3590da21d44338d34ab7b0f8c1484d8991023622ad9c88710e256caadac86d10ca34c2ad9c87d1b0d569e1f19664ab2321944378d1aaab70af41a394c0aa8303ec23e804f0c4a141415f820b2a8240dc144554187ae0f8c49f551d857e5472a93c4bf23bd397623b85331cb9548e23b95e0a9e300f470d47158e2a085c70d537590464dd2a64c54d0af1530eb4e85b08c67110c22087bf0c661992a55c597085a59a2a49c2671871523e26c9590a9174a8494d8446a90b37349f6846ca9031d54281494986aa58144a48386a8e3084c31c8682a8870904ad3543591624be2a19c331012e0bba32fc65f2ca5500ea0194331a3221d46b9543390e6222c69b5403910e22144368d1c8193031c064806c8157033408580ab2805509603783e300d917662ec85d109454ffe25d882329e1377623394c89a7f34fc5df85c11aa9144e259964e819f144c067808e9baf1864b004359920a248c1ac4dbb84fe39ca6dbc6750399367601c84e308b12fd613f8bf500f24e1c75794a71c7d2fd613f8bf51b1a375c2538d9d097e4a249958e1f294e015402b812b047e36dc6ee8dbf1b7638826dfc319062e0c3418d8e5a9b770b8416f82dd05c60ba41aa8ab9003e00b46d24db7a07a36ec6db94ab1b7d387e9c3827e9b3b2fd46eb84ed257e36b26c6c13d24c5362e25c928e97eb09fc5fa92931d5d2fd6a1484b71fe609fc6ce928b26564a3c9c38bf500f238fa5fac319061a))))) (q (q (q (ReplayFast.packedGroup 6 0x5547744bf989ae137426d84c117f2411c82f8ee916ab1aec5aa4bf989b247dc5dcc35509b639b448192672b2a47f24f0d0bd2b3e12cc05d906b200a1d948a486b903920d5485d823d0b06247c480810702b23be44e5c4dd2e6d0ffea5389851cc648c411f927f1cba56748b591771ac6463c040c47d22e501c613b9228807f12ccaf4959f294e48c48b4808107fe00fc30580691cba27845fb403fa79a00fc4e583ff00e212cc8b48985294e567c72e84f70c9a2ece86f835520252e6e5dc806118ed02960528d1b032a2f2a052c1a7032e2ee201fc3ff0c7e020491884b300aa45a44c294a72b3e57a494e934f07aa594c5fb8539014a2e6c1af878d253a0c740e79153008a00fcb36850093970ffca53959f2bd2272c72e8bf693970ffc0409231139634143508bf9058633ac0d081a716ca33e42b78d050d3e33ba4e5c2c7058a33ac5fc81a719f213ec3538cee87ff02042599169130a529cacf83ff17fe2ecc4e54c1b8efe4a7a4e5ccff253a4d3c1ea89ca97ff01c4259916924fe261472e916b06aa40ea5dbccd306ca346a3c9c7930f1a16721ffd4a72b3e0ffc5d9ce5d08452eae3b29148974f1ae40e486db277208f21ffc081096645a493f89852bd20ffc67f8fc5253a0d7c9a783dd0ffa2f4c64a8ba700c23be21ffd27f130a57a48468071096645a4af4965305df0d547ff42839cc60d548044071abd2567ca5383ff16b210cc2118427010212cc02a811d22d248c44c282ef17a62eac2558bb319fe0a0c64a80612c3e13740384bb3967a3f1494e835f07ba1ff464a84a3174e018426084d91df63bc46488edc9757398c804835519fe3f1494e835f07ba1ff464a8ba700c23bf25acc43317ed0bbe2599169246257a45ac82ef17370b14ae94b59896645a4af4860b00d205f2177c4b30a06144c17743ff96b202042599169246257a4ae982c300d211f407b974502fa0ffc6874b59810212cc8b492312bd2117caba806913c305f4ae980f7058614e24e5cd25032a2f4a4acc0252e5114e61ff85388c7700740e787930f1a18ecb9643ff832a06845ac4283856e574a040c4b322d248c493f8985294e567caf488370eca452404083ff050601740be93b7106e1d9495089e112b2272c28184db09ae19fc5cd82c3114e485c6bc4b9b9766018463849cb915a22945d549598cde20dc9db92a113c21d945cd82c3114e272c4ac4b9ba54201740be88370eca2e6c3448b9c975731d40308bb6973b31bc0308bb093c31d9415c82b7173a278460d8d210d1e2ffa5cec4db0a0622946978c010d42348a4f0d51f173a34a2141d4a7130a49fc9db83ff010220dc3b284b32462567c4f082b9056e4a845d58c690506547c5cecbfd0d42347a141c76509b60a0c13e8503173a1a0c4528d2a98d320dc3b292a11756306e34a868917f52eae9db88371a5e34845ff88a50a06136ca8f868f1a5127861ff8081294e261493f93b7106e1d94259959f254201a44f08b9d1756538c33f4bab8eca22b444982d3263e49dc31b973e93c312cca53927f130a20dc3b2806913c2136c38f88930a052e7626b963f0a0655a445688a51a452786acf927f294e261495088370eca452491884b322d257a40be89e11cba55a24f0c959111e229c4528d2718de2ec46908d150e02065c77f49599af6348c6bc82c30d8f1a5460c43ff810249fc4c294a7106e1d948a484b3246245a4acf95e9254225644f0883929161e0c3c0859d0d8e305c33f8b9d07fe2e9cab48083058634843488d1e974f13747a6922e87ff1f5c3b282b907fe2e9a5ced2a1175601740be92a11739305e216916497570adc0414b9d81060b0c5cd86910d3a347a5cdcbb500c231ca4f0c9592b3e49fca538985254220dc3b2923109661e344f088ad0586140c26b867f01052e6613b8b9d17321bf45cd4b5584ee380a041c08316aa305c3458c1a96ab1a9434c8d7693c31fb493f94a7130a1f5c5d54959a4fe2614a5384b3106e1d9426d973681071aac348869d1829020604087d707d649fc4c294a7106e1d9404188390fda2e9a041c95901020ce43eb83eb24fe2614a5388370eca218c14a84b309da1e6c3bf8c690a26140c28288bf09b60ffca7482d3008a1f644f088e50106069c0d08b5498d32614a53927f0c4620da62fc7eb10852566040833924fe2614a53883710c60a5427683c5032a0ff44ac88e501052fde8ad906f0c9e427a040d27f130a529c41b8765096645a491895e90122020441c8bf7114a4f325fbc7ed07d649fc4c294a7175720dc3b28ba78c4622fa177c4dd02f9020695188370f061e6c3bf87b90f621ef45d38caf19fa02040d3862319ed020619683eb106e1d94431829509da317c7f38d070c220f1c1fe895712b224c447282ef0102075c02e8bf702fa0adc5d5806118d1317e25988930a26140c67b84db09ba21841ff94e9063e31a45d5957f00c251f46794ba78f7a1ec43bf8783106e1d942598fd906ca51ac44985130a06334426d84dd034e21841ff94e9063e317c5d3957f00c23324a3ec5bf1df551ae1f587650c463f9a8b2c4d70945456e325864d20c93f663dc87bb26c21ef43d8879b0eca218cacf82950966398c7ec86230a06334426d84dd034e3bc48319087280a424a7ecc32d1fb1454e94e83dd2ea918e61098639039d45263088512a27b0514ad050dda53a) (q (ReplayFast.packedGroup 6 0x53e405888b719ee4a2402b81ef13ae010423e84750aba01ac3b586830bd21bec5c28b8b170e2e345ed868f17a92e2e6b98c130d4a35a25c3c1971a952e165d689fd13ba26545c28b87032e17045c4d0b320fe01e477d4b87970e2e2c5e84b878fb20cec5c3868b17112e165ec8bc517921a945c24bd997b21f6419d8c0d01c6303a5eccd5f01c635625c5cb8b0d1e2f625d6d50b1086211c3f58bad19f216fc67a49d78aea576c025811b0066165c4eb4d4d8d06301267bc5910b551b1e3638cf69a9741f485880791df1351e32f800900f23bc2695c48f092617aa079c3430e3603ca693c71b06860f5c079c41901e65baa691c28928de0a2a60cc1af07b205fa10ac3d7042a5baa053c343014e306268ac4bd24f13056248849d0b5926c624a971a81c717140714667ae3e115c27086668ff745ac40391b68e371c6c3fd87b718291fee3fd87c1068626c2683c7ff0f3133f637386628ff71c6c3fd80ad280d30763e883db2dd51fee68382c70e361fec29b924106860bfc3be8d07058e1c6c67e82dd2c36072cb75841307b611f460e4d0799fa1fec38d8257059d33f63fd82c11a0e020c3e0935f19f9341e1eb87d3042e5baa67ed4070e35044e089817a936303dc17f40f38efa03cc17f47fb84561c6a363c9b10ff6353434e8d4a841b18fc363820c983b11d4a3894a700ae1d9c24784950e4d30569af9406980b30546024c1985fe1e0c0474c15982a1a3435386a31839305660a86970d36306260acc150d5e35e267bccf719fa35dc3548d7899fb1a5c3498d7a99ef351c6a186911a891fee34f86a31afd1c6e07b95d4822749ac08946c78d4a1a7453e420d94fe2d243508b3a82230d0c1ea811119ee4ab2041c083242e35ec3638d7882230f541a182dd06b61e1c9ca8d2306860f541ad92b719fa106468a8d07253a04443bf82ff0e360b743c382230ff61e34a339577041a597c10d84971a4e1c8c33f4d27858e1d6cae281f89a470d0c1ea835b256e1dfc17f82dd19fa10643c382230ff61e344c5820d0572085416081f92cbe10ac2488d1f8dea198a68accf726bd341e1a183d506b64a743bf8d0705fd33f60798cfc9a0f4a5424c849d0926437267ec34307aa0bfc67bc77f06b533ce679913b0e5e44ca679c7490e6246c201bc03700d520ee2ae84590a9908360e5883a841308341044ceba68e179266cc0fb278d197e32f9075270e449a669c34f046131d602793f326663cc24efc0fb00664e7a32fc65f001231d4669912113be448c32f9127230e407493f8fa50012129c2618cd9085238c4717959b22c2139c896977f0471197e66c9127095e185c27f84db225a277c891949f1e2e197c73186b719a6448425585990472132c214927f230e3e94a0d901c99b311f489384bd001231d422f800919a644844ef912300ae08fc8939187203a49fc7d284a71c6238bc0038e61005a4334a1d864f0392257ca449237043a52c402382390ad23362669c9b7224d277e23a912722fe00244ef8c7580ee3c5a32fc65f18e93346389828a99931b142514c75a47e44b232fc4cf00524a24918865f219a08fc89094cf1cd64f4232fc65f219a11e4b2984b7246208fcb1586e90a02072426c85d1047205543129074982f07bca1142098412007a4a5c1c906aa25241c3829d232e252a5ffc7f510b12fe635c95b096ab1d7c27e49e184160a424e5c4e924c9059e07d93e3045e089c4e5816d02ce5994a4c89ec939703ecb7481c324260122235c85d07ce05f40c18e91019a04621ffc5a7075220da083c6232a6100feaf484b3294e49fc918916900aa08fc08e803f07fe27840838807139601a45aa8bff246208fcacf84b306aa0724a96891d25062fe42358765058a56fc8eb446b89b212cc8a4850123ae117c2358c1697f30d540e4952d123a4a0c5dc91d117f2135c3b285012c7e117c63a4bffab3e445487d8f0d0eca4524b1f910f21de160c2698427095612325aac3ff007e041c93f80691396567c918823f2bd2529c259916900aa04744f0880716aa2ffc657c47d2b1931d693491b497ff2fe426c8bfe982f49a48dd4b558eca1d747b19115240207240a884cf16a92ffe25985030c16188c5fcd1fb222a2ee61aa8e6d0392414ca9649cb87fe00fc08388072bd2529c93f84b322d248c411f8055023a2784acf905b20321d948a490551772272c7734bb98392134c0aa973709b6135c82c8b552085041ea53927f096645a482b94a724fe12cc8b48055023a00fc1ff95e9130a48c411f89e12b3e2ee45fc8bff020e47dc11f81c9182e01a47af4c178966054426780290ba247f43ae8c688ba31aeca52410797fe08fc25985d1020e053c0a891d313d23d7a2e8c1c906aa08fc240848b0b0208f48e9891d182e4a0c7e285d10eca1d7415d82c723fe47f4a1e83f11ebe09dc63145d18a0258fc22f8177236d041e5ff81c906aa12cc083890324ce2db411b823d04d61ad48e991f723fa305c3ae87230ba2140a634c60b0a052ffeacf911097f30ffca53927f096645a402a811d007e57a4918823f13c2567c1aa8e6d120623fc933928317f2567c8888e6d1206499c1aa8b6d23a647f4238917297f344440e48e5d047a46dc241943a977308fc26b84dd09b2136c5dc800d0392406c88d8f1121fe439c88b4bb989ba13645fc8bff177205447b24bffa0ba) (ReplayFast.packedGroup 6 0x1db4170830d063208c45f384f92bcd2fbe72586751c6d2f9e3b6831902c60c5c1488be717d330d472582771b292f9e18683190462058c9bc82e10f0a2f9c3b48bef17e230946408c7d03e22fa25f8cbf117f61a5c61781f119252fee61581f1191d2fc634686a319352fbe1b181d105be0b7445888a3112e22bc1da81f117e22fbc3468c5d18e2327c64e8c89065a1eb48d24bef98de32546438c9717de316a5f8cc5918d632146418c7917df0cb48d34be78ebe1f843cbc79717ce309464086e917d31a2c63d4be78d1a1a5c61786e919251e5e63e8c2b19361ba43518c8e8edb0c343cb83190ed91e5e170847d05c20c3418c82310f2e2f960f892308f2f058c170830d06324de4ae48769062e0a4418d965317c61e5c4588be51d7e3a0c74b864b08c634241508c7a97cb0b7c16e8be51b3239bc72982710cea31c4633836518b92f9616f82dd17ca3a546cd8e550c9609c46378c6506ca316a5f2c4630cea31f41508d0a97c7392c7198e451ac638da3cbd65306320c5c148830d06361e5c75f8e831d2e192c2318c3518f51e5e3cb8dad17bf36646b18d9a8f2f01d43cb8cff17be358c6f747978f0a1e5c18d95e92a964e1c314854d0a7615d25efc319062e0c3418d8dad00ea3812170c16305c20c64186876b0edb4a2411842e197be1db40b182e10ed52f7e0b18bde8edb058c3b68bdf97be38ea3b6c1630eda2f7e5fa86c90ed52d6e0e882688edb058c3b581631d4e1db40b193790d92218c18c831705be0b74137828b17c22f8c5ef8bed0dd61ba45f88beb0f4a0dc43f3868d0d16202c5f38bef13e222c42b9856712622f945ad950917d11db60b1879106320c5c186885b0eda1b245fa8ea71c763aac145826f17e62f7c70e826308362fec0044bf382c61ca418c831704de45ec1458bdf17e649c4375892917e221ac15a4bfb87de2f92170c6c917ea0b8416e821d043e387497281f6970b118c9c7483188fa30123c5c22b19b1058e3ca878506320c5c186903d0d06058c36494a7097e1d543a9919125122fd402b92f9083600241188e1d1c763aac37483ef043e30045fd868b17f9058e0b188311cca136c3ac878b1bd2273a3c5cec3061a1e1497c903d1cca0a543ca83190d060c5c3c5831b05c6198c5c28e05084201d41f98dad2b6e00b4a8c8d9795de2bd466bc68b15e12e169c38eae9063058c14a87950f0a0c64186883109b61d6425992f919ae11f427f86251bd2198c6cb904504622e126f4c47d24621e543c29653137619940f8977a9b2f1e143ca8663052a33fc6f480751b663ab46cb4de99c1a37a4756c64b1e9937ae23e95289b6b4e9c4e784792c0133fe6cc80751bd5335e3ac97730f0a1e547f98663061a1e2c18d831705c600b4adb951904d64be418c903d0d0639dc3258437166e2e6e34b8b3a906320c49c38b9b00f2335c95f8ff31ced335e9c38da497374e1c74d483184fe37cc03a8d9f257e3fcc73941638f221e1418b830d06363c5c79880690eba39940b184bd2a724e1c79b80571066107413f8df302f60aec7558d9f00120fc44038b9a82c71e143ca91010cca399481e879106320c5c186831b05be0b744188eb71d363884747827f0952130c232864d0b720ecc2f98e5b1d5a201c07d816319ae33fc9f28db49f4b11ec90e4f319e2e1e543c288db1c8a1dc426d93a71e6238cc331864b1e9a197c0a58e3e9e9b1e443c28317061a0b7c16e8363100e106c4198d2519ae0d9467f4f31a74e273c23c95810b4a38fa78bc75b0eb239ae71d827f270e38fa718c14127b9380e26d90329aff364c6d295e31b2d300e2308c029af71ae43288461271d178e2f183e701a60e543c7854c9af30f3c06092bc8cab196c32a4d698e42216a5ecc031009507b60f687c105ba51e4aec8bd91ab1357e69393430ed21dc426d87269ab31ffc9d14d4d89b214026a3c31d044e1082695c42b09221bd433549b19362550a693c3d70582108267bc3db072930c61ed889b084119663ff8658983b22d43b84c1387b20f5c29a4c0faa8e48ba5c5c22b17150106020839f0742014a606d0d90c96433a5edc00722712f6624e801e975b001c71a8e7500f637b25c6c0cf011e14442ba4b8b8a6e012a4ebc491093e1bda38dc4b7088d0d0e0dd88b5084101061a1871b00820c7407d841886af03fca8741e987960d5a08bc5c107a6584a088c3752c7503ce51f801e816328dc00f40a7892e5792028c7012a2d010602880a70e3602c407984bd022206d4a7c935f015a107c3c187b72baa18649da9473093a010400f81e900ad010601980412de504468f080f38e3603cc07d841e81e703dc1a1805105ba03cc190936f00d6029caea82ff0f021edc3e080550922044402981ef009600cc6a641118082007c0f4805280d702b40a6405181e60f646938c1d0e3604440358493022e046c9af80ad0f021edc3e095d5091e004c03981b502720144a2280450966107c2478b8b171a34ac4eb8f1f1a9601dc8a549d793ae3d4c5c7c07b1a95275e03a89d717112e3645a9507263e1b1a5c5c4b3170f002432f807b1a8d01ae07983d9077e349c60e871b022201ac02a4b85ab3a11f46a649d7848609b45c78c310b82309a356c1ef00ad01ae05695d526be1f043db81b5083e01ac45a856f00ae07bc356406b815a5754431935f0f821edc3c0879b0f06))) (q (ReplayFast.packedGroup 6 0x2fce3d4837b05d52fc628580970a3d25c684892c529e91de63d883b10dda4edc33145098ee61de428e446991de23d495489710a8211a428484330a752fbe2e283d301c6584c4ffc99713fd2fb63db95f697d704349a743458f6e0d1418040d581aa55725f4c0ad07421edca434be7858657ba0c9c0c1032653d206fc0c301bd2f8e061850b012e150496380de873b0e74a5c480d8f4e0bb449a88d1131a27d428e877910192f7e5ff93010de92ea625392609723099c0a5882f298520c635d84cd12f91b1e35b84d512f90c6e12582e38392194435c84ab24d22564930896506e22fe2021c6c706360b8c3b180692202529c81e8e65008608fcb5e88311b3e387413b891880870b8c37d83190f2a40f434386c70ec6529c7328bdf0f0a4404335831700d20a4c18d816300ae0b3c9b68043183e5af46a28d430dfe31ea363c47d05c61bec0b193790f2a1e145ef8ba90cd20c345c892f90d8d2e460b1958c86370c6c3b1806917be366417186fb0f2a1e1418c831705ba4404a539231007e19ac7098e7f04b636f41498e5305d209dc60f8c5a86372f7c5b742e386362f7c1718b6f9b764e1c73b431b8ec60c6c17194a71cc90b8e171878b82c60eca18dc2e302c60c6c1d9c47d2e750c6e364876300d22f7c3ca8785062e0c6c1d9827f1be6367c880866b1c3a19441248b6f02f637643c581510012096c5c84b6f84fe2dba1d9c763220240f46c683b3270e5af46e284ab06320c5c186831b1c42396c0e482490ca25912171c2e317c64e1c74d8763294e39943c883b30f0a4e1c41c8bdf0f2a2ea4335816305be0b7460f8dbf0e8230225f1c1632e3a0b8a5f0d03d1d152ea65ef8763209208acb6a42e38ec60b8c6f980811c110b8e3b1827f17be0b8c73d8e9f1d764404a539231007e45cc7128eb9047e096c6e3845f0ca20724255964504710b8e18d876300d20c5c0c1827f17be1e543c8878505be0b745f0815517c60b8c88094a70cd63874732865104922e4412d800917521e2c79b883885c7058c16f82e32ebe11f4b8b811b24624e9c01f90ea97c72f7c3b18e83010236ea5f0c76300d2367c0408db097bf05c43b14b9f8c26593a332c5670ac223020b8c1710cc92e6641f8cce8ccb058c18b831b05be0b8c25c8b99285200fcacf927d00aa096c3328b9f0b4a189423b9575029a1404b8b84dd0306046a5cfc163173d19963ca87850cca111a5cfc4770a092e665cc92931d352e6603491011c3a49f412d80090f162dbe79b8e9a8f17367c6f9831706360b7c16e8dd902f605441aa8e9b173e49fc1748dc082e31e2c5fa86c90f2a1e140b8478b8f1609fa3b1ce6b02c61e543c88319062e0c6c3b18de3207a1d9426c84dd09b6390c0c18d951c962184148868702aa2e623b2c4b302c65d323b1c62502c64f3227cc4b32e9911e669a95b51a710b860d9806c82c711e427c82e102c608fc122824b0cbe48c4ad5827f1c7513e60b1823f2462399223cc4f908f21b245fa8be289f30b840b187630d922fd43b284f9048238ea3b2c2e102c609041238e2e89f31d8c995830d0ec61d7c18b875505c2058c11f831905164de40e8823105be0b7421083b50dce1d9427c8be88ecb0b745f381d503b22f8227cc7630eaa0b8418c831709f11d8e17081630ec6090472247638492058a170c2e108f34e840b142e1a94e0b840b18e6508f2399411f827f27ea0924710447984923872170c163047e39f20b1c2e100d22dbc9188b6f02c60b849bc95c9061a1e143b292f9062e1e4442d876308f20aec1638bdf1b5a3b0c74a867504ee31c464f887119352f7e1708b6f02c64de4ae487850ec611e43ca8beb17da1994b29827717bd2fb688082e097d70b8416282bb16de058c9bc87650ec644043ca87850cca594c60f8be7861a1e1497c8beb19261a646474b6f96de11e417087291b3e135481e91011d16387413dc27704f52f8e9448e1c96df0b8423c9101106340f45fa86c90f2a1e143328fa517ea13b460f918b136a26e44b4928317be1e5c73796bd24d238623cbc0292c9511e60b184791d4e09fc9c38eb488f30b840b18785061a1d8c3b292f908f244049bc87950f0a19944184479ab720b860b182e1062e11e418c84f88edb20fc2fb8bcc8dab219457c44f9851656da23cc16308f213e417093792b922f8c4db8e3e89f311e46ca81631c96135427c82e10e524de45f486d51c1e2dbc37497488dab392c75895c917dd11e618c831702c60a441708785061a0c6c5f38c3508f21b5475f875f25f211f43cb46d588f2058c17084f917ce30d418c831705220c3416f82dd274e48c436a867517da319c62e82ad18e20e9420d875f1156398c1b88c9c8dab11e41708be72b9213e418b81630f223a543af939710b63a6470c8ddf17e511e60b182e109f22f9cae486d5186a0c6418b82910d921da423c876d17e201d46f74bf1a70e3a3a3b6c67524522fb435782ad193622c463844798d920c6418b829117e20c5c18684b324620984b6a8e6708f2110466c84191c120fb43b64bf18d921e543c286651c5a087c3268bea8dab0b845f395c909f20c6418b81630522366c61a81631b6219d439482df05ba2fb46338c5d1856087c6c98b6f0c7e1ba46d6870713824d2436a83711afd2f9e0b193788edb1e443c282df05ba315c631837106de31dcb988b7689f3) (q (ReplayFast.packedGroup 6 0x42c78efd08563bcc3258aef0846578c77c400188563bcc2168ef508c6163c77e8ef12db220ac777842b1de610b477a843118f21ca464a8aef0846198c0f886d50f721ecc537838515ea49cc62c87590d3226d40008063281d32562c78c839dfa10ac3258ef298f3163c77e874315e520ae2158ef3190231e22c7c58f151220ac7778c8304863bc2641d4931df120ae2c7849f092236446c7882b10361bd43ab86d49057163c24f8491105652341c2482b9b22363c40a8f010b1e1b543ab8af30e96207e9188ef68dab10b477a84310da9163e2c7825f1ddd163e2c78d911b1e207a2c7c2670b1d207e3758af3102a1d347804815902a207c9d1458f9df20e142168ef50862163c13293ff0dab3bfc33f867515e1163e1c2858f0272051c7788af710562aec17d8303061e1dfc24486d515a1163e24884311b22363c2c7482b87020e0c5448c9714690e164158c83192a0e1264bc265028e3bb41748ec6992b3bc47808eef07de107c1b88ad108563bcc2168ef528ce2be4434886515da2bd42318c938ada2b9a1c2cf011de220ac77c8c831dde0fbc20f838515a20dd436a8a34991f1a9457a46d58272587a1c2cef11e02320c77783ef083e2aec1c2882b100e3bf413295f528ce1b521c2cef11e02320c77783ef083e20ac77c8a89070a0e041b98a3515762b4409c94dd17da3cac36ac6d515e9320e7808ef11056201c77e842d1dea127c248843104be1bd43ab8eff0cfe19d454a837d07020dcc5788ac715ba0f54936482b9de210ac779882b2db2320463c825f1df932062158ef3085a118c77a482b9e023bc4777841f07de2bda40dc81b10564e8a63fc7550de931e611f825705c63bb2637c7bd05fd31ae327941898b31ae412294c6984b02b4aea483b819620ea5c5c4670e091fa687287e9270e418a3f4c0691e0a12f48c390110fd2002401f8f95294e567473190e10d7210a426795f32e8a437c11c84ab28351fa60348f05270e01dc83141678c1e059a2cec47b261913f61158b8b2496013c0fb87c126bd135e127865e88e30e9420e4459847e0a5493e909f08b2496477e445980f248c485a428780f23bf20ffd4250515077e0ff82872006116462c8c6b050e400c25887e903be402c3aa86bd0dde4e9c8c985a72009077e63c8edd08e240042678c8103be3fec39b95c10cea25bc4d091c888e30a1c80184b108e255d4143900309ae11c4a76900d096213f42168c8118f23b740ef8ffb200e16748058271107e31bc63f8c25190a1b8442c87f7094531fe63c81df051931be63f96171aa91676143900309ae11c4a7684b109fa10b464087e908b23ffc3aa86bd18de1bbc6a2973924421fbc327859d1ff21e0c131883499030a1c801845918b131f6a12817e98f30a1c80184dd08b23ffc0ef8ffb25123fe410f80250c9e5064486900524e245ec80587552e7931be258925c8fd30a1c801847d0fd1120e2419763121931ae80484591ffe0a1c80181df1ff610dc135826d2b6e3b723f4c459050e400c3f48c59ab3a4b7a3f4c287200611643f484230962316426b85010dd248c262cc4590fd2108c1439003247e400462c8edd099e1fa47fc81df1ff6402c633c7370b7531668008287200611643f4842309621374280923f0dd2402cae2923a8fd311643f492df08b23ffc143900303be3fec6e88dcf2a763b749449009186b09b421b47e9850e400c894923088b30a1c80184770fd21ca422c9001050e400c6e88dcf2a763b7461a8ff918b2402c26d8db52009316626781df0b763fea61ad21d0fd20a1c80192310dd240246e78dd12a763b749d3958108b2400425681df1ff6579c0f8804f251a09b40a68db5186a136c914900a8fd3487422c9001050e400c0ef8ffb1ba2373ca9d96471dba402cae2828d0e6e19d41388c988cfb0c3c1484459850e5674801403d807a19f422c44fd850e400c0ef8ffb0e521d3427e86232019149e273959a850f077c7fd85271ffe01e476e8ea32002130c1438ff90e9e37446e785bb26b2402a2ddc67504de3ac2293c1df1ff60a1c7fc821f08ce59ea143d2890b763ffc25c842b03be3fec3a78dd11b9e402403c95e700aa015c76e802d1d46400423287e926c20734805943f2a4a4e0c29380ab050e05349029390839b19d413781cc8fd3077c7fd80791dba00b40f88e268a4f13a429345bb83be3fec2768e6118b1162623084a7098e1cf4012842704de45ec35d8eb12886244448e9267123619e43299283130e270421c84f50e1214342dd87e90b11316603c8edc83bf077c8018c6718b2119c7ff89b718ad31666338f6d18b23fe40ef9003294e4024254864d0e8231ac93e823f04b63ff40e486b9188e1132635cc6b03ff08fc0ff805698d7077c80194a7201231647fc8fff18ce3db4010970e98cf49fc8024c65806611d49204c59a4f207fe25e900480d714dc0ff806b2429149e2d285a30b52149a0efc47d03bd315e93e90eb27b9077e0348edd2b3e3fe4a539009007e12cc8b992311eda402c11f825b004207249e88ffd123a0ba448781df0c7e19442218ffe986b117c9c64c2f85ae0f149228bf298574bb4a3249378706026440640e38f42038c49b87d8983f0ce43d0819129ee4b149944c09833a025443e94f30612540a600c34b25f10e263d0850b07112ff62de961513fe150a5fdc3e32da1) (ReplayFast.packedGroup 6 0x55e31e828d0ed2188c431816108fa48c4ace84b3274e09a427f878307560ec41d283632312055a2bbc4230e521da431185770cb218f40b0847d2bae1e0e4ac82312a920c740c146598c9618f414687690c46218c9d0816108fa30a413483632b3a12cc9d3957509fe46241d583b1074a055e09b814b092e196445d87df046208045ce8157065a2e940308c5a82af055c359c195034e2f120abc1df02ae2e5c150907c82af53ec1e2815902ae255c6fe8dff118d196644b865901da03f45c6820904611966b9193470afe0354b7745778c7a4e8410e95890aed18f6adb820b225d15de35c926f1372243c2928f091ac63c4a292c02518d5141e25580251f6911a679186b90ca253320b6c9290569058607d862508fa3154027816124f614140b189df19061aca0b0c62508fa03ec02781070b1e3204b858161046200c40244161820e11a40b6847d01f6013c312858f0a0a15f4640970b2a92314c3c188b1038a11cc3ac9277114615dc3da934702c6141cb918c552ca25b4c49f81610ffe196431e87990a4214940a0811d05fe35fc0fe48cb9ac6118c7bd902b0046316232cc47d01f62f94027446988fa03ec312804f0a0a3204b85857d11464d1c2c7857702c6141c62993f318aa10acb2994390a4608249ca8231127e19620b6c47d01f6013c31281070b1e14142be8c8108e61d6493b875f1162228c0b185072e4631542348e6302da1acc31e893f084607c40f993a118651e0e26c8cea88d3189423e850501f6013c0838c811a8a15f20b6c62508fa141407d804f020e11cc640875924ee1d7c431857d1162228c2bb87b5268e163c0b1850718a63154aa0818709da398c359893f02da1ffc3cc94150a42149433182ff0f06232c4b78365065a33d46808cef16ca58bc22580c308d125be6928d0f0d1a34b2465ccbf1962336c6308ccb16c60cdc16c87cb040e0a8499747838f06232c1b58cb9196a1a3465d48cb994e32946518ca916ba32cc655844b01862ff23c1c37106f633b46728ce718c6338c38185bd24051ace9ca8048820f189423e80d3020e1e0c64a4107896635cc312847d0a0a333c3af87592e16326c2a888a31162342c6298d931b2203ec3eb853d0e52013c10e93f32ca2041c27f8497246209a40f892052ca6009c27b91d308c6350c4b788cb0d6619d48fe4d93895e51ca6c8d5e901f618940e2812b023a5944918959d137635fe11f8d7f208640ec6b190589aff35fc8d084ab23a23d248a0800b8b06002a6bfcd7f1ac6118c7f6802318b245626bfd1b5226a3f2c8dc8f3d1aeb021cb204d7381f61894667847d0a0a326c6a2c8b1028207126a1d54d08c6113a685c47d2a95326e23e862501a603ec64d4ccf81a6189423e80fb009e1f8464dc57f0a1e3256abf8483896613fa1c2c4830709320e3128c53063a0c5c190831f038626bc1ed8c8119061e0c287975c99071534abf85ea990315dc9a2857c927f0f541ef893e98ab1f54a4c4c538932561a5fdc20b17f531466b58d6d10fa345a622c4750cf6571a621c4af1bd5310610f94b4936335cc6ba887d1a392566189830f030520ae04c82ec903f21ec7cf458f869a0d3c2be44838906310c4328c40890721c44358c50870b3154622887d18a50b3641789b085475da405b429f870a3bbc166829f0c7e32042158ef305463bf4255848304c23bb40128cce89070b3461c8ef8870b0b34248858e859b0a8c77e84911de20b344158056859b3bc41518efd1dde094413c841f093e12742188497003610b41c28419063a0f541ec83d702360b34b0f8eff04de2a821c2c2a31dfa09e42158ef3085a3bd424f8431092e0c441878289059a358c77f42cd8d061c8444f8726853f0a8c77e8279002e0e141668eed053e3bc42418253152620ac20c93c526810a7e248829f1dde163e12d8056853f10ac77982a31dfa32041668eed24d22594012838509560a7a166c6df1dde163c13082cc8b1f1b7c00e82790b1e120c20c46df892249e22c7c33f068e07ea241c38504f2127400d83d507b22b6c08d961e870b0a8c64142cd85463bf4122858e855f124424b974c854710ac77996d904be09947778eed19020a8c77b84a727510a8eb6c827904be099c20f89591df109e62158ef3000232547768c8119360b3436f838505463bbc12f82788547072401282af05465064241948884f309e440f4d09893e12441338cff90361bd236fc24723223bc21c2c2cd04f23bdc24e8491092e36446c78ef9292625641c28ec10dbe2a5a4acc4970ebe493a493c2671de10b3664d8c81192a3bb42158ef31dfa12ac9348965137a0b3448cc6b904921b5a166c72908563bcc6408c951dda3bf49348965122612ac64d8025053e372412489191dde0874171826b1de2096c1664279993632042158ef3192a3bb40128001094e10ec4b289bd122633fc6848efd1b921ae41248919066a256436b91d905c60f0c1018279124e5842684ccff294e3bba67fc42b1de6000464d8c81192a3bb401284a708760ab44b2891319fe3bc4126941899ff33fc8c88efc99ff326c640842b1de632547768025094e333e868843a993f206c13389d6993710ac7798c950c9e3bb264bc0170095325600096d91902099477e82571dde10ac77982a1086d31e640d826313ad1b5633a8aae8b1f10ac779864b1525018e2318c588003)))) (q (q (ReplayFast.packedGroup 6 0x2641a5856b083a157c69d83631a7a1ebc1768781926a263449d44718332302c19785711a820f5c1ec83d5190a2f0c67882030ad6157c64a8d3b1a7a58e43e68e38833306641aec107180106660838811013215c44538d5706ba2f4c4538d5706ba1ea44318107102235542af856b1a7a34ec285851d131a27cc4098f9f0d9e066467840998ad6041c04c82e7914e300204ccd3b01322e042b88d5708e20cbc1738c0b020e20443c08bd2902322c43f047819aae35041a583a50722312467887811a921b4411a8c8507ae0af421088b11aaa141437884f30556453a3c0cc491aae350408391791b5e3554282840d09e61b3c155914f19aa452a238cd3b01322e04083857108e235248bc878105d22f4c08883a51b5e302c0e98c488f03041c8bc8d550ae2350443f8d3b0f5e1e0417588d113ea3e7c678839117a51e063e7837106ba33c416f83d5290114260cb80611ded11c669d87af020e300443188b1116604446aa86cb08e214241ae86458d42302a284c80f2aa60baa238c2e917a50d761b1838106e20e0c6248cf117020b0c1ea8c0e86a3030ca7a4199871e3122083c7b31a921edc66287b51a761ec46ab877f0fb61f740cc8b6b06a23444083836307020dc41c18c4919e22e041ea835d083a30a45e18187181632540eb897086a31edc662819916d60cc43da8d3b012e1ec46ab837b2a1224d44c689d50aae3504441880c83331f6c3db8cc50f6a34ec3d88d570ae2157c6a08d3d08e22f0cb1c899925b61424688832d078a0dec1a8819907f114263da8d3b0f6e33142388bc30f62355c3ed85711a82157c69e879b192a51a404c8b812c72264c49789970b7e17a43e682d70f66352464381b5190a0f3c2849635061631241018be71815142619782e7181608e45f3850888e31f6c3ee87b31a921edc66287b51a761ec46ab879b0f0a031c3c086451a220f640d7944108420d8c238832f1816488c1648d4f0d123552238d635105631242388b808c8b1ed469d87810abe34f428587cd0f62355c3ed87b7198a0b5c3d98d490f360cb41bd835117e64834415897518922e041cc8cf10fce19144f54781818e157c69e850b0fba1ecc6a487b7198a1e6c3c287cf126a23444c689f52c6e146c5c088110f02321449f8bfb1a9e1a3c60547818f0220463ed87b7198a1ec46ab83d907be344467883511f3d1e063ee87db0f6635243db8cc50f62355c3c08d1106f60d44325880e8f0306a4a2084710a130e4460c8c48820f321c64287b7198a1ecc6a48d570f4e0d2c5b5809706620bb4496893511a2233c4c689f50f022f0c1ec89d50aae3504284880d102221fc36486d11aaa31241638771020e10824eac7a7127634f23c0d2a90f6e331419882d70f022d8c0c98d4f1a82155c69e87cd13aa35e422482010d05325606080c516d6157c69e4c87a59a33143e783d7069630043c287810f6a1ecc69d8c8718160af41058421065208c491c8187017e07444b88b6a990f3524350868f1aaa54846a7435186a215c495d8d411106355a641c4a9265932060cf830498f71bb49a94c6b8342036a5f5cbeb1785318e2d4929a98c3030c4b84c17821a0f7c1ce43ad875a305a62dd62503a208c262ac39917d5311e15083c307f930ce0f795ac98530d1c161841a981f06d49e24bfd868e0b0c20c4111881a218c1b188b1114e35546ab87a9022231243678c29181e32145c0839119e21f9c40589f112620bac0e881d32c86302a088c7a906c60e941c78b8119e204444f889312c4e20ac0498bfc98531b3c6078b810722306611a8cf0981f5554049809917fb2dac2b58d3a97cb0f5c1d382b908312f4e6aa8d410a0a13cc0044bd18f6645e201dc03b08b92e5e3da8c00971b1f3418589970a852d96198962696c71f2c1038d7896bb1e8c98b496f867e0e7c20d493f8fa6085c19447838e3a085c391470584b648c2359c84f0eb64ff42ad88be888312dc2204577a8e21a0c218801e8a4b031c60c450789724622241d1b70c9a43ba234c0250d72092438241578e52108c0ab84db0eb205b423493a1043a058423e92312b3a12cc9d3955104d237ac8c495ef026e120c99287830a0e4444786826d086e118c03a90668a0f108c29285770c96141a2bbc57700ea2d622bbcb9d054231ec03a846321551496ab4893f0a0e243477e8f651dd25ab476c44698eb2136c9d0821d02c61ca423e85250aee12ac3598025090611a2359cf031c22566a2bbc4db02c63c8c723959a8a4b236c0b085252102436432785768a4b4e8410e872902c21acc292493f804a5062292c64b0956418435c8c470a491ace32588db0aef0174992816108fa48c425993a72aa209a427f95ef07621e0c5ce81a1032a2d5c5e9857110fa2f420b6c15709b605b42bb84b31bd644d22bbc16100ea12cc6f5909a82db055c26d847d02da120e0168c0e82db11f424186171e79055e21193a1043a1ca40b087690c4618f414681570aee3c1c7a18ef31e3255a48bd826f24e2321c0d3816c8aef055c27b863d051a1da421193a10e5215dc49f95510d6524fe0b0907721421354ace90650b76425a359c62302c211f49d08783185209a49d383a50d662e722bbc16117ee193403a90ce82af18f421193a1043a15dc49f955102ad24feab48f111ed23c8c012972f22f5055e0ab816116b2193c32cc07521b1) (q (ReplayFast.packedGroup 6 0x2d344358b4a999f2be44368af49997332c57b887915e9332e4438881169d33264438b30997f32fc43c8881148a06e457a4cbf948e2d3c0dc888715ed32ee37987ed2b4931fe24f8491103631fa659c8fd12364d5a04cc3470131329e00b8048970312745c04559893a125c2ac85ea929b10c42158ca714f61a843558b37129a2d0a653c43108561a4434a868914fe253453c4c858d221a5453f4c298d5629ea4a6c7b304b1252e2b78a2285c7083c343415782ae30a44a691f3085a473c642849100ae08fc4a5927904b644344ba846305c5252e0ab8c29129a252c85c8c8511b6001c03a8f5a929b30a40ab894b2172124400b849700ae0154a539191194a236c4ba83ed00ea3d6c0368c5515a225348c391e8994b124402b8055294e57ba157c7c30605055e6429231055e25d4382919104c2329c215842311b60acc1568ca508562ce40ab8a78994f0abc4ba8c9b246209848c88cbb19090abe91893a7190a252c65388db2bde33241328cb307da10c421682af0eaa1ba433f8aef15e2193c8818675223d32ce9188cc904ca4e9c4a58ca72bde236c6428431085641cc65f82e919661ba433487c115920acc55d4cc9994e236c918823f190a252c2168cc9215e432465f86b90046118ca634cc9a74e252c9188ca72bde236c2488431002e125c21683ed08fa012402584ff15ce15c498f8af50d2e2bc2662cabb06e22b4265fd0851f2132ee215842315de32963258ca49967024410f864f1966360453c4ca7a46208fc9d38c85093e10c42158497085a00fcacf94a7084632e415b931f1b020b143908cbb1966329c8814cbb9fea3f746b18ff69973005c9e54cb5967229e43558b3a99670ba43278ac4990b30a4215801723664e9c9188c8511b600fcacf94a704b63f4487b8423238625d4174864d158a30946c08046990b10ac4a590a3190a01d47a24c85985210ac8d98e891d0e5512614cc8511b6529c64288db12961244215842d00ae49e411f825b12ea32cc65a8c2921920b8c8394cb580ee01a47b58f511e2a11841714cb3a14601dc0348f449963127c24b8cab8fa60c8419287d105121c9a64dc49100ae0e9402a4c8580f632144a5842b214630a42539289275241ca642c29509da252c215807b2146001c03c829e9853252c215842d215e1184851494b8856321461488db093e12442188017092e10b44a584a7270e015c93c94a7047e4b5c0348c9b263e0adc1628f630e4200a465394112401329e88e8d63223d3296327911c99470adc3904c49893e124412e8cfe92970584624490d86aa07244a582ad0542076cb02890c993710b49c391d6992b16dc2a64c87ac660cf406192ee985310ac6148c85a70e46ea614c161002e4b5c624821d094e119c03c8161270e3d8c7309593185131269c391e898534e1c88a4c1984d61c1a605c141274d301e3dc866297f728d4568837515ed2fae27385951991195625b865497d3030c19e92fd0fb12f9e189933697a71d1439c91628c6712543194b81803604541cc811a96d709dcaab4b6586220bfcad449f5898a5c9a4f9c4c52ee127ae3a588da93ab1e0c961871c934f44ec1368f4292fb1f3c2ba4857863a1a0c75946378d061a1431b885709ca1c8a151c0b9054657d212cc66904b2198a49fc2c3009d20ae18e88510d01089e415822f044e4e54714482b88f65202409c427094e25f2407c6eb114620da406c4cd24e91bc61a68bfa8c8b1fb43d8888f106517a62de89f72552584c18495588b5f16a4a06455187b206ac20c451f812e2d92238c34705924d0a1cfc8650fca48aa0c5c82b03164c721c1c3a311560cfc16094c0870342d484c8c351ded0dce3d9866286bb2ad443e8ab283331e74a7987d906124bba0c9d2c10609037e06083c52579019e28580df00ce147a0c6c1a301c104463ce887b0fb100d60838035180102661eb82bd084100d601a88b111662f4c0c688b31a8222c46aa88a71aae218c01a8099198a0e7c62486cf101e27cc4d484f30c01026604c8b6b066204420c6c8b31a8202640d18b6a806b06341b1803501322dac1a581a3031e35045e188b32bf106361b1803501320d744538d57031a33141b8838119e231241ea8bfd009d06361ae88b11aaa229c6ab8363006a0d2cafa818d08320f546788373189207d40f786451a9106361b195f506ba22cc6a088b11aaa229c6ab8035080e06345fe81f318921bc428286cf09e642d20c6c35d080e0b7404c834b0f9e301a075c33101261ea41c192ca806b041c01a8c0081cf0e8497340cb931e23e406d4035830e02645b5810710c6229c31388b1081e355c6a08d5517a613cc30089a711e600d45c08383198a032c973403590c6061c3138d41116235542798601134e23cc2078bd3114e355cac6841701322dac3e781ab1786039c5f68cc506e2064c6788d3b006a154469e85e90b7e4532073c1870197024406d403585be105c20482b1054a302c642820b26de348c01a8288813302640d78bc3036a2e042b88d410abe15ac0758d3d1a760104b1c8cc513264bfcb1b40998ae2350404c8cc517d201045c080c701962f0c2f48d3d0b7e06342b580e725f616bc85d40998ae2350404c819918160cbc23888a70222355c3d48863065e157c2b58d3d1a76142c28e880d126e26241b88b81255233c4b1c8bea88e311c40cc8c0b065e) (ReplayFast.packedGroup 6 0x4c7c3878a7f1502219454140678de6529c0ab8431085a019c33f931f0d06548438792cf06220c7495d92f9020e1f742108431085a4c7c00b92d68fbb2bdc5378aef15f21a9c4348ae70ada2bb2083d2cd003a07ec0ab842b0fba041c59e8ab50536433c0eb8acc820f055c441886b166a2cfc2b686a7020d1f76540886b1505019e96687cf0de6058c35f842b003a2b1c03386eb0dce4c243d8881b03f22a5453d82e703a637045784067a59a1afc5638157168a1ea43ee8b4710d22cb42b885630aae2884589806716411f7635f8b450f9e1bcc0b194a70fba2bc49a68bd1193d1f769668ac70f52055c215801b065a220c1bd8b2d0ae2158c51080b916264ca404b89351f4e233c1f983510aae2c82379c6bf294e055c24f84310856125c2168d4914161d343998e3322761bcc696831106961f7434193a30e3a2bc43f6888116891bce21594a702ae282c3a68e331a921afc218842d1816332c667881b1a2230a498f820d0de62bba614cb430d3a2cda605d4a70856055c505874d0e6644ec42b874b22661afc218842d18160c441a3868318522d0a42bc49f0862125c21688569817529c2108c0b0835282e0ab8d490d7e529c2188017085a2d0498f868306320c4418e8d2d041a1bcc57984210836206c67681bb008d1afe50586bf19de32ec0ab8a0b1a921afc6778c850cde529c24f842b092e34ec3a6874b0d2238cc6c8913315ea2cec7598721068e106c1058c7f1ad307c41184d3b82ae282c6a486bf19de321433794a70d9210ac59c8b4915e61a5c1a38b051ad234ec5fa847d1ce535a60ab849f092210ac24b86f5169607c4432966b04622d3418e820b1ad1352624f84971aa2352269dc6ed152e1ee440d93a32ab61fcc558823515bd32166428d3b169133be6968cef06962bcc34a8a6e8d7f282c0ab8d9b0f9e4b346928d2d19de1f7435f8db51b7e1a544408a790dda2a026dfcdb5167229f4376869b16962c14441856d165d36d6344868f14f9366e50586f319771a2c3448b488de70faca5381570de632ea677c34f1a5932ee215842f1692332c59d874d199e1bb47198e3519751bce1f586c902ae10ac21787d7110e22244388ccb16722cbc5a686ed0fa21fb437995a5062e2fd4739860b0729282e0ab801d02c636d45058cef1bb2275c0fe93090f7a366c6f18dbf0d1621c459f8dc58fa21fb49d14dbf9b6a282c6ec89d72612366c6f18dbf294e055c6f48dc50edd37a63aa82a91b21378e57a8ddf8d162bba6cdcdb51bb2282c4eb8cef003a07f433794a7074636646cd4dd984ca33ba6e8cd4f157a2fce1968bf29b33556c98280a69a9f2cf43468b0899df282c6da94a719de353c3aa8d989b7f2a643458a929b333644215863d264a3664556868b1565353ea538a0b1b6a33bc0ab876f1a9e1a2c6df8af51b8b1244215805723221bac5a7886b16a21c4ca338ab315c20a841b591209b7f529c6df4d4fa94e055c59d8d4f15de36fe1a38231063a464420d4d4f892221f459e86eb00ad351e24f849708e20d1c69387269737351c5cd8b009a8f1a346a74cefa94e282c6da8157093e12449d7834f0dee08c4677875502c211f46c88d471b7e0fcc577868d15cd36fe215842d212e19d48504cef869e08c418e951d0fc21ed43bf879b275e4b3433781570922005c24b801b085a1dbc0538395276a37146e38dd1158a33bc1518a1f1b7a36fc2f1807299df10ac07d857119de2caa6e8c42b0d1a2af46e88a1701f615c46778afe9ba3006c06c82a32a4a36fa6e3cafb0d1a2c426e2c7e10f6a12449da92cd02ae12742158017092e006c022856d0ab601bc15185e71b8a371c6df8b0f1632220c6778ae91b9f06ac02a4dc7892210ac5668ac3110633bc02a81ab15753716248842b144e28744418cef00aa06ac50a4dbf8856025c7e48fa700f23b3a6decac51622287c58f80678662019a505cdb51b7a1bac505868f0d321a6c59e8b3b16024b342b38ac516220cbc3d4855b0ae62c7c0338a1e9417007453c868d0d1629c453f8567259a07ec5358a73093a1244215801b0ada15cc2d582a31416025c7e54dbd9b6a058ca53842b003a275c0fc8dbd1b7e29e43458a7f0f9e4b3495d881b14d60d2c0ec8a6f1b830ddc86f4dbf88561a3c34c8b3b259a4aec562834b03a62bbc15390ce9b7b2a4c3478a669b77025c7cb4067812e019a6dac6e92db136b65838b0910ca2c2a6cdd2310edd366613789a69b2b0d745514d91885610b489d86752261342e6858a809aff10ac21691670cea45c26bcc6af10f62c0c5968d738ade011a37cc4310856007437c87b30cd1355e00b868d0d161a3c5388a7f1aab15cc0234d4f8d162c1a6a4c42d086219fc2158e711d0a19d43998b409a8b00749668d439b5e07da6a0c69116a125364a68d3d96922d0469dc69914f91afe2488431085610bcb3786690d7d34b624f849125764be43d986ee9a4b0c343c292f89a23127c2488431092e3f5c3f692f09a0334045a24d0b94de21f453f4d01968621f45784cff969e1a645404cf5a9224852678cae7160e21f45844cefa35617e484d4ccb99962d2c5a4887d15e533b66738b31166621e45974ceb948e290c43c8a4499cf339c5a58885169d339e43f887b1691338e57f8b0910fe2c1266dcac310ee2b3a667cccf10ea221c5a84cd599aa21d44408b5299ab))) (q (ReplayFast.packedGroup 6 0x2bc428d823900121a5c286850b19050a5e0b68e4b10ae019c24e8491086210ac14b83b104aa07c453782f70cc64a443b887b30b5613ec57a86af15cd0bde42b80670856578457942979c9605b409d885700ce10c4215829719de0bdc3314cef95ee055c00e83b503ee36bc57a88651bfa2be214bc431085655ba0b6ce4b02da215c14b8e7b15ed0a5e42b806708560a5c211848315dd0a5e14b815700ce200442b8ccb15ea21ec576886515f22f4457886990d2e342c573822b09f61dc214bc42b00ce10c41b9815700ce10ac14b87fb259a215c00e8aef044a07f410e82c5020e1dc4346847d15cd0a5e0ab806708561fec966885715e6019c215801d2bc209546a281fc82db392c0b682970856055c03387fb19de096c89a4cef82ae019c21587fb07e6050484d4a93802e4ac214bc1571102019c215829719de353c6dd84f721de19341248a929b77353c54b8b391d061b4473e8ac899df055c43e880110ae019c2158ccb153213dc12490ee852f10ac0ab80670ff6007414b8e2704490a5e00e82971b5e3a1a14bc15710fa200442b842b19962a646df8e8506ba0a5c115913482db392c73d8dbb1c96215c0ab816d1d163a546778257085609846884cef9bde2ccc0db8cef144d3a565a78431085a07c498f8e8f967a1a2c6804e8b82ae2d3c4388b5300ce10ac42b8ccb09ee2a6c6968e8506ba0a5c115824b046a448457181371bf93a161f28713057f0afca2f4d2d80ce10c4215801d03f23af40fb416d8922015c0ab8b4f10e22d4c6f78b3310ae332c00b84971d0a0b140b683e50e26082cab5806d052105b60ab885719963a141628b4f10e22d4c6f78b330856005c24b835d02da06b40378a63054234b20b6c2c500ce10ac73f82a11e3241dc03b816d22653a160ab8b4f10e22d4c6f78b3310ae332c0338cef144e06dc73f8e8506ba09e453183e71d13031c2ed81829d0b0aec38987689cff005c24b806d00de1c4cab54cef81b239ba619cccb0756309473783ab184a289c248842b18660b1494781a119de421a6ddce4b1cfe5b645f88dbb075657d26ddcbf1159a3a143f080671a9e2cf4215801b0f6a2c647448a271b760a8c04b864d1f993a26218842d0ae64c7c584868d16893a1656680671a9e2cf42158a8103ae43ba6ddca270856006c58c82a31b75353e218842b1d092fc6033843108560dcc0e8801d167a4b3456681fb0f5a353c5998563163215c45139091126a26342ab8bf1164d353e0ab8431085a222c43b8b4b16a61f8498f82c50efe1ed45a293a5156a3a242b98d4e9d132c64566842b0036289c05c809705423e9a743d2cd03f93a163d9866a9d0757d40a283449cff39ec7254e7d885613dc87981d9152d39ee033883707625b6213cc19500c209e273bc163103a1912738cb49169a21945a54e6f802e011a735c2c31c65399e24f849707ae5d3a72dcae110f22b8a72ac6cb1525392e24880549c8f2a6443c8a969c8b04040c481de9c87124464d80571c7f0b1c20f4e37818225c242bcc9b10ad2dfe2ed885c90af124442b8b7f1c4b0b1c02b4bd1886210b45e84b7f80ce215c71280171c6e2dfca604e3b883e055c2488055270e4cd441b8e1c9c6f10c42168a0b0d06215c03387691c4a127c00b84970e4e0f6c5bf841a9c4b10c4216931f1b320b243b44857892238dc42b8db58586015a42bc15700ce10ac6da874b1c6e005c39f87332382215c7128e33aaee011a712c491206936d671b96d905720b0c218842d1c66389433f8db5168138e63dc8cb49c6f019c21595e1083e38ce0338157092210ac02b93872b461fec5a54db59b6a321459c8e2f8f663002712c49f0862125c21688570e42389420e474b8e7e1d2c8d74e2d95022c243538b3c9c532ce43688b4a996b083465a4e27886210ac00e84230cc60bdc0fb4d3d886210b418883470d0634f2712c3110d0538860da80469c3b38747108b3510ca2cca710c86f10f62d4a70ecb4f16a221a459842e1802e125c1704e1986920132707c0c101d51c46218842d0e224862706c00906aa40e2543ca8703a607545624e0995ee055c2168ccb15e64b3c43f8af115da112c2ab8aea9c0b37fc5a98877166537fe441886b166937f61f092f69bdf220c4448b4e993f327c5a78889166537a653b888b10ee29f4a828a829bb3025c7db4dc18ac22c520adc05d02b536fe5a8886b169d366e0ab8c9f10fa21acab58b509af3055c57b8af510ca21ec57c956b15d9269e4d3827704de3c626a4d13504da3cf269dcaa305662ac2696c0611e313446677912107e6421a677c3ef07e241da65dca7d068e2bca64fc87d11062cc263fca2510fa285263cc7ff2b4a31e2605c3e528bd1bce581931f14e1019e37980670dd65b625e8c70f0cfd282e18892808d7f10c42168b47263e2a0a083c431085a2bc498f8a6e80cf1bcc2168431294e1afc0338107141619fc3878683043a055c6058b4f16a221ac5e88af4981710b421894a70d7e1bcc0338107141619fc341831d06221c3c3e9821d02c6055c3578dad17a2302c2b793e0981746544d88b5311062be25e8c31d0622005c96b8420941708740ab8017168635e45a2410780ce1bcc35f94a702ae041c5a18d01168a29ec432887b068e2d1c5969343260a06e4ad04107886210b4083867e8fbb10c42168b37263e29e2083c431085a) (q (ReplayFast.packedGroup 6 0x55c218801d085a07ec98f864110fa3a3c4448431085a4c7c2d38c8f0e95190627b8149003a07f40fd8225052e05b47258157093a10ac32085a70b520ec45988cdb058a54446884641886210b40a484f7003a07ec98f8225168607f414b885700ce055c6658c9f058a1dc427d8b9a89ef089414b816d1c96215c03381570c8e332c27b8d0b0c8221f46df8bd11a021eb43478b3a8f5b10c42158ebc8c83055c112885700ce392c0b682970c8e13dc6858149169e34b40fa861b8d4a2cf227bc0670856055c11288571c9605b414b8647199613dc0a481f303de3a2c43e8b3b0da22a62112c14900ce0074112972506e710c421583728a37263c4458875166908969668157044a0a5c10e89891b5e05240e8816d1c960bdc5f888811106146a112c22502920a5c0b68157093a124421593af259a1f8417b87b5058a16ac30d8d10844b1904725814900ce10c4215801d06e60892320c149259a0bdc12a88d102da019c24e849119ae36bc14b81571c9623440a492cd05ee2fc4441888103a205b428dcac9165e2ce43d68bf30b4a155c49a8b1516462634285851a85ef00746a181fc829305b472582f70c8257d40a483448c830bdc14b816d1c96215c03381570922190443e86471866015a323c1570b4e0ebc323464185ee0a5c0b68e4b00ce055c0a586410b4e191e3de92e9180d19060ab806710ae0a5c17b816d1c963094737842b199613dc5a795ad100a04fc3688d11058a2a6217bc29702da392c42b806702ae10ac17b86410c8e332c27b8cef169e2b2c36888071532052c86f81d71b76342a677c64105ee18fc3238e4b02da055c14b8c9f0b4a1f1442b8ccb086210bc43e8871159a2d4c9578ae306ca052c21590df03ae07645408dbb1535191e320829702da392c0ab85a70c8e332666d8cc9165d336e44588891691191e0ab82970c82392c0b685a7180e1f442d482f7086210ac2178163103a336c4448acb19de075c0ec8647153236ee16281431a2133be60384910856437c1f8836520ca2b84a708f2a99b72cc466d86a514ed336e218842d263e323e3458b2c980f301c59a88711661301e444887716a1191e53b888914fd190614b816d1c96019c0ab86410b4e1ec432388d10c8a1f8453b887715052626725816d0b4e0a5c0ab93091311263e5a68877165d262653e888b14ed23463e7816d086210bc692881c8c8f19043d88e4b02da169c17b863f052e019c0ab842b0c8e1e44709883307622a1a323c7b10f9e10c4215842f103a4e8c32287f319b6075c86f836515b221dc572464185ee18fc32086471c5a301c0b6464782da127424885670ada16aa320c2f7052e05b4725806702ae127424886470c8223446ff85ab0d1e1a9c5e885671605234610e8a929007087464b46418f4a220c440842b15922cbc2ab82d703ae169459190f31c2a2fcc58a850b100624b432089cc8c8f0bdc3d2829702ae220c440816d1c96191c5648b2f0aae16945918b150a16146c4c788d12a1215c4511464785ee1e9414b8157110605b47258067085613dc4018c0714d629dc16b85a50aae29cc53a87cd0a16146c4c4898f139a23443238bf2980f127424887e10f6a16ac5d9c56d151315c465342f7852e05b4725806702ae143417b48058856108c59e887d16751436218842b0b4e1434b78874b9656222459d450d886210bc3e78d4f1656222c43b8b391cee2cfa17bc29702da392c0ab82f7167a2b1443e88830f522cec59585a50aae15c46de42f780ce10ac211429780ce10ac14b842310ae10c42168aef05ee143457b874b14de4c7c9d78d968e97215c577850d15ee019c21582f709ee058c14b816d1c9610c4217874b0762201440e8a871c2d1d2e42b8c8f052e215c2868af71c9605b42d38aed0e962aec0eb80670f6220cc3f98ad10856461c5d9474b90ae019c0ab87bd2bea20cc57a87ed10de2be2286c06708560bdc27b885702ae201c3688a890a1a2bd4432887b15f22bb4641816d1c96052c162816d1c9610ac8908e7f02863ca403a90868a1b215c033842b05ee13dc3688a8902ae201c14b816d1c96124424b850d14de0b146f587708a1b052c21590df2bea075c55d42f782da392c42b806702ae2bcc17b8af71996215c0ab8af310fe2bb4033842b092e15b4acb874a85ef169c5768873110a2be457a814b0c890a5e725801d052e0bdc603850d075e0ec40fe4c079c96007414b82f7044a215c577816d00ce1274248842b09ee20140fe83b104aa301c57a8cd78fc21dc43da92d4900b0ebc1d58af70da22a2217bc857052e2bbc033842b05ee2bdc28684f70da22a244028af5180e07bc641c6a514dd301e5778431003a10b40fd931f19ad201617b829702da1274248801d100a16ac3da93ad0fc207ea402c42b02ae215c17b8af700ce143427b880702da392c00d85a515d24b342b88abb142a02e46ec450d90ae2bdc0b6815715e621fc576806702ae10ac30b874a85ef0a5c0b68e4b10ae019c0ab85a715da0bdc5798873110a2be43228af485ef215c577801d05ee2bd4984972485ef215c0ab886f15f22f4466b429782da019c218842b052e301c42b806702ae10c421582f706e6332a17bc85703a2019c0ab8af7085613dc40288070e52127424884310cc64a443e087b315d216ac55d8af50be22194b128af9126a2f444c686030c2e) (ReplayFast.packedGroup 6 0x15b42b38a1d0ab64b345878b1d02da2b0a102c15710d203cc00b820515122c3c2b587b506e72044026435d802e087402642058fca055c43487c900ce10d41028afe85371f3c24f849d003615c43db93a30ffe0f541c6950d016e2fb2102c067086a1e942b892cd0aae285c55e8afd02db142c16b864f0c861dec84840f3907a01cc033815715ee1904433856315e62ba406fc1910ada2bbc21a8ae680e7019c0ab83eb00e620f4435864102da33542b6856303222c2458c8435167901ce1f580df00e603cc14d8c968407332c10282031a021c446ca429b969e055c6788431085a4c7c0d2c6971a0103ce03980df169e0ce43e38157193e0fac6658b5317a215bc2aa85611a02289c5938b190186142c0d080e111de4aa42a089d10b6e19dc42e8ae305b20f0495e40df80e610b406f8daf259e06445408b450d2a2d2a06fc07300ce055c59e80df01e60d7206fc073167a019c06f8b3301e715b458484350ac62c6206fc07316a62f445a287cb259a2b3416b832d015a2c242b38b1901be1f842ad85730efe2c9c51393a50186069455a94f50786081c92140df967a1a3c54040ad967a019c22f843516321ed43f08e2c80e7055c441813b015a01cc06f8e0506ba57743bf87e10535037e039813b015a019c2b180df01e615b438882a70aae0f9438995dd2ad6217c3bf87e30ff216dc2b887e106e60d841e2862f14e62c4c50c8b0d0c162b52317c43514f22cdc50f8b1f15b6182e19a82050186112c16c8b8c86e729c457d8b01142e2bf45698b03066a08143d380c30f9a142c16c83c10c5d03ce06f81571102019c32380f281bf055c4408431085e10b46d787b3259e15c40c88cd5162a29f45118b410aae4abc3d383350f9608145918adf01860b641e0836b257a24b499492cd159101ce09d80ad02ae019c03980df0ac60dcc3058cd50ada0644153460b82ae2204033849f092e10b4ab5856d0c164b3c0c887208c17182c5828a7116021c3c3478b028c17191c387860b086a1b4653c869b166d182e6e38b1286e7019c6d7856d054e06743bf87e0854f2c2c59f84351635037e0ab888300ce10c42168e051556178c1e18b1d0f9a037c6d792cd0fc24c7c5958ac30f6a2cb416b832d161e081c21a8aff0ae62874061958a81bf055c1ae829b1c0901ce09d80ad02ae220c0398e0506ba2aac52c80df05370a6c595819186e6064214dca7717a21a3c59640df8786055c4418067086210b46d792cd0fc24c7c5958ac30f6a2cb416b832d161e1f2c103843515fe15cc1538a1c80e704ec05683eb00ce10c421680df0ada01cc11f837d0322275c2b1829b259a4c7c2b886f30da2398c1da86f9086a5e0458d860b10b91be65528a5516062af450b87cb040e0cb40ec80c1185d1bce5888aad14b62cdc5628a1f07861f2c10382d7065a0a9ea8480c124890a6e09d8a93015906466d786f881bf02b40ab8881086210bc66a8ab114be158c2ab83c3162a2c8c3e682a7167236bc3d98a7d0ae24abc19a82030536288c56f819105b20dac06f92b2854f055c4408067086a03ce2b68b0480e704ec0568067003a005c00d856d00e628bc51b837301e610d42b18a3880e704ec056856d054e01ca1b9c6e906e501ce00b82bf0096005c24b807307d6019c6d7856306c209e45568435154d0d8652d843514ad0afe00b849700e60fac552827914a90a9e09d80ad0ada005c990415b886210b4379412d8732519a056c15710fa0fac00b8497148a332c0b6880514c202b457087f92bba01cc1f58d9502da0f843fc946706c204b413c40ad900a055c0b683eb199621f41b5815b18fe0a9c19a832d1a162b2c0568d8115323a1411a8d94854f055c46882d907d6298466582bf054e2a6415d8017092e0fd6036828c854f055c0b68c9f2c2e175459280c507d610b421887191a02215c1e28ccb1d0a342c10282a7118e255c0ca83f4857f327c0db8a6107d6005c24b82be91a3327c0db8a6102da0fac6658017092e1c4c15fcd9500e609e20adc2d907d6055c43e8c9f02da215c4028a61078a332c19b80c102b6231c100870f0e2634041038d94840308040ab8ccb086210b43438d01040e08146ca8d0b07ca0afa42bc157199610c421687cb0f9a3404592870f0d0e175418e885e82b7055c43e880514c203040c8833706d60f140b683eb1996242c4ab83f5052a215c3899617051a16dc0ad485787d60a846ca480582ae05b464f83eb199621f421683e7035a366c5bf85db0bc653f43898ae1164a34046b08d9524160b641b58207100a289419b80c3118e2514b0c80ff1cfe05f2402c15707d6332c64f816d0bb60f9c0638e7f030506761f3965481d7067406180ea8e9710d45954647967210d458a46419c0a2be457b886915d913de28d8af910e62bca1aec35d1696222c599435d9102220c59742978f7a3712112cc071d41088624e801b02322dfc08a416d9b7e21f44388b5282931d1c021413b823a392a033c4f7044a05240e8829702da392c42b806702ae10c421586410cc61dfc3dc8ccb0c8e2b2c5a78dbf065a2fcc5e895dd126634041ae89170442342c0f88a99046a2b84a3383e102760d82110c20705360882323c0670856055c11288570c8210c433187b919960a5c0a48e4b10fa21c47458b5303e22f4468586991a01190627b822502920a5c0b68e4b10ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc3d482d7015a2be42db85d50bb62bac52980c503d22b443f38371034a28540f68cf104062744100420380e62bd41998993125e4ca4100c56115d107b60398af505ae0ccc0f48ad1018a1f1c0ab81ed133225041018697020d07b6062806708c6150a0f4c0c500e62bd43e38157199602b457c8431085e1fe495794af2bba1c3c6ca8d01079e081c18589970d16274457787bf15d1069603980ad15f2055c57a887b15da175457585db14a603142db811315760ccc3e38ccb05ae159457489d1132626641c4894117a219cc6804113a59a01cc0ab8ccb015a2be408987c117a2378c68041138fa20b749d18ccb15ea2f446808de3085659ac0f986991a1503865e881a481970384966807301c2044c0ab80cb15da21fc57981b1030e06720d8c19115de019c2b58ae9086a15cc573419d9576055c43f8af303222bbc0338a15033a2ba421a8ae70ab62bac3278c60833b064457787b50ace1f8457386a714dd032e039811301c2155c575819d0ac62ba40db8a150a161e9c0c392cd1576025c065419d822601cc070856315d21e9c2ab8aeb030e15c451a8ae90a16285404a80cb81961472089c11301c202b424e842f092e10b40ce831f062e0f6c1ec83d50686100459a8ae514ca17ac3db854d159e2ca41b8908e833b0674070834b1936106a0cec0172db2392c1618e2081e72d3443f8b3481c3055c07980e1022633b416396d8822706e47254101802e0b2402340e181e6055c089887b015a01cc218842b19962be457680e11af2067438787570efe34043318dde81c301cc089815710f62bb40808a1503622b4416c833d015a2be407982950f8e061c52980c1079607a410083cb01820b6419e87c70616233c07041e999961bec389870f1b2a340403086dc836302b403981ed15f104060ab811310f601cc57680ad15f2061c0d881b7044237f408040f382ae044c43d80ad00e603cc57c8aed03d207b6307885c83d3055c089887b00e603cc57680ad15f2332c3e38187085a2b4416c81e91af2178c0d887130e1e2bac50a8d951a02030c19e83c9040e234a0f4c07301e62b440ab811310f62bb40c38a53020206dc0f48a1481c30cf407041e981820cf43e392d301820f2c16c80ad00e62be40ab8ccb257a0804389870f1b2a2d8c680410180e6294c56887e7146a2fec08040f382ae044c43d849d002e125c00d813b01e607a470e8ced147a06ac52c806d02364bac56c8aab00c207b476f823506aa2a441d2865e83db0a6414e8a9114ee0e9498241e98f8e02b40ab842b036606e40dd8a2b149233ac5198a07079607b40f482d9067a030437d870f146229040308207124a0a6414e868b145e28b451f86e9053707c421140f3815a127400d829b036606e408a80f314910a6e0ab8e1d147a0e44a3341eda54e184c3b741e987b60b840dd80170e260a44093c20b008d044e056807315ea2d441ed8113024e25bcb6c412780e62bd4089833f05ba02b45a883db0fa2055c72581b9036a0d74676411382ae01cc57a80ad16a22b2c0f48ced002e044c64d9305008d044e0398af5092206d402a40f387b64bda056c07302ae20f40568e1d01e639c4089886515ea049c5658e4303d3061c0d981bb037229845128e0f1489049e056807302ae044c4328af5107a03cc7388e1d024e390a0b6c33f07aa0e3420e412782ae219424e801b030e06cc0dc8a61022a29140938ae107aa0e3494e41278fca0dd4080c1e90202251c48381268227055c056883d1c3a01cc2488af7022606e402a411382ae02b441e80f31ce238740398af702da124408983a11c4a4cd2089c60b02ae02b441e80f31ce201cc57b816d067e349c70e81ed09f60a6c24e8491002e125c00d85b30c5615542f783d92bf20e3403781128c17055c056883d01e639c40398af702da0cfc70e81ed0ade058c18f832717ce0d7616493e083db0a6c58c807315ee05b419f8157015a20f40798e7102c6387403384310856005c00d8dad086a2cf43e083432a1a0d740dd8041083a0c9c334838d03d90d7600b801b016e57f4026429b907a055c056829b1c390d0e24f849d06420f546ac416d815a055c41e8e1d02da2c6414dc561040b005c2b2804882db05b4566807315ee055c056883d01e639c470e8343040a0a6a1a1c16d168a02b467f429b80e62bdc0ab80ad107a03cc73881631c3a127c24e842f068e0b2411881d10536357c210841f06420f5463c429b830e06cc0dd8a631c6e289a102c49f092e0c4418e82050592082c21087270c4a1dba102c31d0622007400b821b05820d0c023416d815a2d3c0ab883d1c3a10c400b842d263e2a043578d73161103ce4368867169d02b641e815701e602b40b6856306ba0a6c3058acd00ce10b42ab856d0ae22c9c5848a27086a0cc459e92cf040a2d1214dc56305ba0a6a305c15710ce02b40b6856306ba019c2168ac90aae15b42b88b23160a288c3238331259e08145a0435d9632219c58a416d82da219c4348b2e82db2d2c4398b32815b20f424e8491092e006c0b680ad0ae615b42b38a270ab62ccc9668b190b562c9c2f28acd017216f404b8fe8815b06440b680ad161105b60c8816301e620f40ab886902da2cac2b1829b0ae20644562856d0ac62c4450f83311602155c58f835d0fba08162258be282db1f940ab88690f92019c3d282050ae6) (q (ReplayFast.packedGroup 6 0x1a6434d8b3b1aaa2c0210bc0b9006a083424f84910856085c12c842308d2253437a425996721a5459b4217817200d424f84310856125c21686830cfe085c39182d3113632d4a538422841b127c2188497085a1a9434786a70d4209641068b410d0619fc10b872311360b4a12cc431002e10b43ad867f160635545a140b9886210b45408259167a1a3c3508b45169619fc3ad80b884b30ffc5a7849f092210c421587b308d60964331948d1a8911ae1ff8b4f08d31ecc218842b0cd10ffe54083ff08d611a4216875b2b8a1212235c0ad16a62a042358bd1090b1a645a2446b950211a63558b4a87ff186c54041a58b1a06921e7c4a129c90f2e9319430871b0f94668434387b60d0a1c4c5f109ed0dd644e8e7e86e721a42f4435d8ea22f4a1a5c0690c790cbe12196d68617119c234425d84ba57b217bc37f18110bd6214883085cf00cc33342e589622d520b9c87502e50b060b1919c822f21a408b428f89c23112114c6030451080e45683fe840312b472741fb8f620b9a01ec4e1007907b61ed828e806b200401a41e5848e145a08fc11f198d0786125974083b31e9ca3641d589a25b920d2c78f0a89067625485b88323009492f4189895652820c0c49512cd05ce3948d8882db58ac93e41138f9e0792080c4672ded03ce25596a4818b09340f040b9806a005c05c807315ee02b45a983db1c96326c0dc8e32817300d40398af7015a2d4c14a804301722d2c0ab849f09222ccc67380c5057a0ae437a970509e638bc54d8a81003a2cf40fc86cd03aa4422062c03500e62bdc0568b53052a010c05c8157006a2ccc673849f092e1c8406580c51695032e218842d263d031601a842d259e2cf43508a8081730f6c3e8801d002e0b04164870f0436024e00b8484806b03140ab80350126032c7218cec812702e42b780f3018a032c056801d0036044c0c88a290202107c0b98a9d033a0f540b6839108422b3c52480b5068e024c0c48a8303ee06020cec0ad019603140898191145203cc05c84fb020205cc0a78067093a006c572811b1c8a29240d283d71a4e067418880070511069654e8235156d05ce20f814f2bde0e3c5c08a491c8a2b92089c0f3018a032c00b8113034a02e407984fb018a032c05680671452299408083d9083e10840b989590bae2ca40618c1d015a03140658421067e2b3c20f8363006a2d4419e819d1492066c5ae4173800e05cc416862a834b02e407984fb018a032c0568067032229941ec810117ce107c0bd80072b42067605680c5019610841a38a83062200d45a8849f092210b4af786f725861a645a3419181e603140658017022711c402340f3817200d406280cb015a055c00b80f307b6044c43c8191033a2b240b6950d15be33ac110856f1446391452f956b0bb64824235419d822602e40ab88791296044c05c8157015a00d4079855510f22c8c06280cb07b6069420e83630f3a067449a898d0ac22c5428580970a3906960898157006a21e469e80c4833b147c6e0419182ae21e406280ad006a03cc1ed80cb1a7a1082089c0c502ae02b401a80f307b6032c089842106220d1c218842d190a1a0c5a14113852a010c0ab8035018a02b407983db0fa2032c24f8491002e044c37a8c491cd5044e0ab8035015a03cc5a480c507b612447258c9b00ae5434565812d15c20dc439f8e62817300d406280cb015a055c00b80b901e60f6c0898421068e3862089c0350172044c5a48b07018a019c0ab849f0922125c216880314fe0b0c2808e470dea1b3cbc04113817203140658157015a00d407983db00e621e4582811319361072089c6af197503ce5a88879169902e601a80c5019602b40ab8431085a325c238931f16a236b434b8b46806b00d42b680b881c32a1c53c8a6b03b2299a05cca89006b03145cb8157006a02e467180cb018a0d2c05680f318621f3c1ed841d052a010c624801d01c2353c12a8daf05ea0bdc3d980e71c95038603381570c8e21fc3a58b0e817315cc2b38157006a02e49668ac310fe2b2205cc2e5019603141a58157015a00d40798c310f9e0f6c20e8295008631241b1849d0922006c2d580b901c22c3c50e8b2f012e1cfc7f540e18f5221fc58a8a230a3e025c49a898d0ab624ec5914035818a032c0568157093a124424b801b01c2044c1728191166a00d42b985671452156c2d58b1b0172025c2f28f890bee3fa20c8c01708e2012c00b8d54822703141a580cb0922044c7129342822702b49668ace81c30314065801708be038408984710095044e0c881630f9e031406580ad00ce127c24e82a7159e1ed40b68d5881c3117c06280cb032202b403380e10a3210d4153847117a21b42070c45f018a032c0c880ad00ce03842b582a7162211c45e88a730d1e2c4a070c0c5019602b407082e508be06441a58067003a10b43bf87b5054e0f6c9a1847110b60b1c3ae81fb14e62a1c4e340e188be031400b8372818b01cc062815701c22bb443f8af30362285408981a303390386062807302262aec649807301be155c575856315d2019c21a8aef1b5e38245378571065e2f8c50a40df8ac62ba406f8066818b01cc57a8157015a2be40898abb0f52332c199887b15da031442e8ad106e206940708cf083d305640ef41a58aaa2bac2b78561142a2ba404b878126510316039815715ea21ec57681131576) (ReplayFast.packedGroup 6 0x1bec50d83c38b7a21021c6c7032a2d0e063f2803510c610bc216833d022227644f189f7119e0634b1780bf06122114a8585b70df61c0c2a68aa90416484214dc03510c60874217842d053622c445a889f16a22cd435f8381071a0114514833d0222278c46789a9031a58bc05f8b290a9a16dc2fe438d8d2e2c2a1c0c21d0d7e068c1c08a28853700d4218842d263e087414d838d112e22742eb80450786041c57a869715cd0f0e0d38b2d16621a5c57f438d843a2be435f81a703422cd451488af16a20e0634b804516150a6e1c68035086210b498f8163043a024c1e18af90d7e16e410585d5008a0e0414d820b006a024c313932303850a6e10e86bf092210ac216907720f219d484180570ea64204325829b167d0e06215842d02c6087435f820b0baa011422f8af905522a742f7829f00f2429433a90b70ea60e022f7c49f093a10c42178627038a070c45d8c550f9e1f6c68345d5802e2c2c024849f093a10c4217868d0d2e2cfc5a887b30f9e1e64a4883dd0ffd16e610e86bf093e005c24b8ab70e4e0a842dc8b0b0092364423385d48b732adc01a8863008a28a419b85e9188e2d444ab855b11e658bc59443c3806a218c44b889d261616e402283c315ea2854576879d067a1f644f188cf2c5e1fc457584fb14a50f0e01a88630bd22cc45598a2505420f0c19b83fd12ae23ccb1787f1164a13ec53045e9806a218c19c879d0fb2278c4f288cf25b6311c507819901b60df41bf837b01222a145188d81153d16e69858035113a225c218842d263e024c00b8049006a218c2dc85e916862bc45578b2d0672311c97981108bd317a434b8af48bd31a5c5988ab309de0a842eac0fb20f516e601a886315ce2a9458382a107860ce43ce83fd2c5a255a1c6c03502c6024c00b849700de082c2dc85d50bd20e3424b801700da01bc10e842d0d7e2c2caa38049045a1bc49ed8b29206e112c6f845e9843a17a457c86bf1616069c59a88af0d2e2d422f4c497002e01b403781630fa2227437885d68bab024c2dc8497002e01bc105838d0ba9175e2eb81a103462bb22ebca15034e28722eac045006a218c57c8a2903420cdc2ea88af0aaa2d44594858d8f3a16322eacaf9092e005c037804514520cdc0d0821d0d7e1f2c1059425006a058c24e8491086210bc21688bb166a1f3c1a785670fb6156ca0e83290b562c6c3cc8b29017e1e9c28587e3031a37dc85388ef0ce227322dcc497002e01bc036803510c6058c10e8347116222d444f93db166a1afc5a88b290f3a1a5c585804514520cf40d1858d818654022abc20b2d85151600b849707b20f5ca128a650a122ada0ffc1ff0519147610595bc8a033c642308f1c89f701cc217842d01a6153430696c0854707fc037407380e600d457b4193806a02b45a940938922024c0c982c500ad064e049821d093e1244218842b085a4c7c2a282a30456140427d804503262d146148b43144221e42ab4193852a127c248843108561a443448b4f144a2cec01a84230cd2218c37a879b0f7e1f041618b171596064c57a42a3812608ac24f8491012611a437785450a3a015c2168431263e087428084fb0ae6159c14a82c300360a8c1a285b90b1a2cf22dcc6890c96193c5108b13158e025c7d0458d806a218c50f8b1115de2b143d3819383420cdc0c945458a3a10b42188093263e127c2488497168215145a484690dde2ce4325864f045643fc33a937b1946015a234c49f092210c421584690f6607c468f4545969600d4431842d0862024c98f8b41093e124421586970d162c1459c822b0a891476216843101264c7c24f84910856019c431822b0a3a2d2c5a0858d16921a5c3458b051672151602284230cd2288c37a87c1067a0b0c564854515e51636216843101264c7c28e8b41169608ac0338863052a006c2348b390d1a1e9458280450ace288c58a96d905860a8c579834503420cdc564819386f6025c0c9451d812608ac2168431263e0874248850109f6011428e86910d121634234856700ae2c4450f849f0856125c00d82b705461c8455683450dfe2b1404b8fce8b1b019c2168431263e127c248842b092e2d3c59d84230cd2097437a87c105860adc5658af50e420dec6bf451d812610b4218931f0456087428084fb008a019c431849f092210ac5a28a210a3a30a45a18557884619a419e86f50f820b0c5638af10a8b0dec28fc1a103311476049842d08624c7c115821d0a0213ec5a28067093e124423486ef0fba1b2c12c842b235e15b428bc4f31659140634986a90d3e2d0c23487dc89f72c0c3488689160e11a458044f789ee2a6c72a8a9689ef38a436786cd167912863149704890b005c6aa804a88d7005c95c8e6e85730ae4555421b8dfe2d1a106c37b06d62ae205cc6cb23e1024e05c8035093a124400b820d04361d840258047289a49e402a805704b63094163809321ca0ffe535837b14dd086e10680b9006a1274248801714fa012c0238cb901da15cc2b780f7289a230453b840d008213cc53580091fbe0ba436f9104812710b421880b9006a1d6c33f8017003a0aec10d82c702c610ac0e88423085e012c023856901ee03f42b9856f11761f44049884d0f321f1412d82fa84b3188cb82420d892249e41064217966e1a6459d420d817200d4218842b002e10b410682170eb61d8433f8423166e))) (q (ReplayFast.packedGroup 6 0x289cb1980c303424bba1e1c11116a602b41d08b2702b622d44588b33169e0f0c1e9c045144d0f0e2de80ad10c6068c19e962f018623bc47c92a913ca14fc3ba82908743056c08880930aba156c2aa854f144e2d3c5998b1903460cf41e18acd06820f4c70e81572c6622ec4f188cf0fe2036c5318095148e0e842a843d38222056c2ae8a270ab62d3c19e854f1632155459983d310c6227cb1984fb13c6582c53143d38222056c2ad85550aba289c2a78b191666068c1e18acd085a01cc2f18471260a0e840df43c3969e1e8419e8b33012e036c47888f9125e2794176956d2c3a0d8c70e930515ed056e0888b09086210b498f8b4502c6024c248849702b613fc59984ef07a6112c59387d507850f4e2168e8d07a5056e0888b09086210b498f8b45002e01242b88697169d044601a81110c46056a1efc09717d10f7619992e128c90e06217842d01a615321bfc49d0036046c2a8811885ef10c4215879b0f3a1e943318b3a85372d442de8b3085230cf43ec41c3867a0cdc57a41998f521e74565415b8222124424b9312822300d4218842d263e058c049849f093a10bc24b829b107a04440ad8045052206640c386271176070c0e2834f0ace1f6c2ad87990bca1ffc1ef810d030a02fc191823103a21f9401a886305ee286c5758b0d066e0f1c4b88ac112aa07bc1fe82a9151d0bde2a182f72c2a27f4479899513a2286419b962e830b005c24b92b7030a082c03742f7806a218c5768ae906e60e020ccc42d02b60114088829b006a10c498f809307ea22bc2aa856103320dfc17b8aea86ff1f9401a8863086210b498f83c7034206545108a2514120ce43ce87d913b227dc1c6950b141e1bec10590e885ef00d4431821d020e2bd450a8ae90f3a2fa40488097157657f46f14199806a218c0cc82f715ea28546438ae885ef0f1c1ee82f7144a53cc1b5837f14250f7601a8863162e286419c858c86ff0f1c01a886317de0bdc5128a0929e60df41bf8a0d18aa281a17bc50b078e00d44318337018658bc47788f913ee4aa44f2950b0a8258cc33a8b42833300d4431801714362c945758b0d066e17a40cc82f704160df41b58a3b151e2b5c62a83dd1a450fd6148842b085a056c0228111053620f401a8431263e058c049849f093a124421784971176175c1a785670fb6156c2d587990bca1ffc28e854315d641f41508d4b21360fd455445438bae1f9401a88630b7a2bb45968a1d078e0cdcb1788ef13ee0e34a858aab0df6155a28ec42b002e125c5c4909d00de0fd600392892a390a46088829b107a00d40498315064a1f3c11888bb0c4e10ac944876b175a32c20adc431085a4c7c10e80930922056c18a83250f9e08c4148830583e2015a0adc163086210b498f829b022208740498017092e14740ad83050df61c0c5528ca70de20fd2182c01700920a6c088809302c610c4216931f0a3a2b9c1e3803510c6542c4fd892f107a127c2488017092e0d342a1830500de1c9c5528f2522a2018403b8a55210606a402a4305869a280496d89fb125e00d443181632a3a1bc40e88a5517e6065455e830503de0df45454543843a056c15482a115162a94a8e81d103e207bc6e8451d8856005c02483d308c611941e1913301f62bc484c8195054229743788aae87a7005c2168049092e0f4c23380fb227e429403a959b1e8d0f4e215842d233e44c403d80fb212d0f0e00b80490856118c2328675226646c407d9161213201d479d41118222005c049804907860f5c08b43c38222005c049829b107a0124218842d263e127c24b87270ed60f0c94492508787024c00b811100920c2618e811685232e6c3ee8b030d462d0a08bc49100aa326c6074111885a011401a88b511620d1c14d8431263e058c0498017092e045c037806d284a082ca8e93db03a215e4148830916860444510430981260d1c01a88b1116a011400b8497022e50940b1806f00da4f6ca8e81d10af20a4414d88630612289459285bd01860f0c4fb92a92b0619d42a143c383460e064d285fc8613024c1a38035116222d40228017092e045ca12816300de01b49ed951d03a215e4148829b0416218c0888a1b0b7a0c244ec94650d1628440f98a1e861300d443189f72bfe560c50986fb2d85044601a8863067a04444ec89e313ee233c0c683092a161bec1454291806a218c5988a1d163a1e7419e87d913b6278c49788cf2c5e061c0cd8419147a0d8caf882eb1585045e215842d008a00d445a88b1068e0a6c3f2886308624c7c0b18093022e2cb45988a1d0f3a0cf43ec89d913ee0e34555820b07ae0a4437d87532a160f4c3458a5916564f6c9488578822f10b4022803511620a6c3f2886308624c7c2178117168628840d1833d022227644f189f7119e0634b1780bf06122c8464a8844822f011401a88b1068e0a6c3f2886302c6024c1c085b9022e0e345308ab30a3a4f6c37d83c3164916e60228035116228940d1834705361f9441e809313fa23cc06d80910baa16e43cd87a906022b2a2eac49103a217543568aca8bab27f447989fb125e42441988b172c5e153c59245b9885a00d44fd899d068e218c218931f093e125ca8e87270ed61b244044381868e16e40d183808b7300d44318431085616e44fe89dd28ca1a2c5088a1f03e61f0433445b98fca00d4431811714120e34507851d27b6) (q (ReplayFast.packedGroup 6 0x2fe05c8431085a48645a280ad03762d2a05cc0ad093e125c05f87230276046c2348207093e02b4248811b08d21bbc24b80bf0e4604ec04980b9067a066c5a68b47156e0e8459f419b815a02fc24b849f0e4604ec08d846901720cf424886ef012610ac0cd81c316822ce4381913b0c96458a0e1c093015a125c24f80bf0e4604ec08d846909221bbc05c833d0336064c38091630e8209648a8419b95622abc55686fd06fd02e624f84910dde064c24b8723002e01bc04988b32e0a066c0e18ab115562abc55686fd09e602e20e1d705092e005c037809303862d0438182728337125c24f8723169a2cd40cd8ab6823702fc0c980ad092e127c391813b0126124445c88b702361bbc103835d169a2d1c55b8b3f054a0e8637f837e86bb125c00b806f06ba2ac45578aad0c4e1bf43658f6922c60e3603a90c686bb0d745a08b37054a1c041bfc6cb22c50d7616c82e396920b6e3458b3885b31a243488b3a853f01dc841420796962d140ddc6891679046e0568497093e02fc391813b02362d2c5a2815b8d222d3a08dc0bf015a22dc4318497093e1c8c09d801700de024c08d8317063a0d0c1ea840307b21f0416c815b169a35045a3415b8276056c5a08a5d054a1c040d9c0611e49056e3f283470e060e344fd892f02b62d2456f8ac906e2316a0adc34706fe0a94348865f20560d54570411b90c6125c24f872302760b6424b849f0e4604ec00b806f02362d045a48b4d040e1f9438183d1071a0b6c4fe815b037606cc5118c3714bd056e1a3815a82370d1c09d82a5053e1bfc3488f2500c2046c530429f854a2d1c3808f2500c2297408dc1b302b502fe05f83db00e60a7c44c85f110a621441f0801b093a0f9c08d8497002e01bc0568093067a0b8c1ae8aa315622ad45598a4d154206543a0895a86bb10b44ae813b0036127408d842b084a269c253835d00c23c847928f1b1dbe1aec23081530b06534c37f872f168a2bc45a1895b15b90d7609d8a5f14ba1a4453042e3867a125c00b806f04b2408c8a88f1d229a05641488a4c853f1f4405f8317086210bc1ed8073109a1e640569562817f02b424f8431092e10b41e980be8223044459784ef1609044627884f315fd02fe09d80ad022200d405f88a111360a7c16ccab115661a44557429f827602b4b828347092e005c0378093038609cc14f806114be326c04984910aa2015214fc0ad01262d0424b801700de10b413786751e350a4613b826f1e3909ce248829122a23d6403a806104e642da148c2911e4a01ec14f93871ec10a46248807900ee018484182739b9e297a0e1c497002e01bc0498491054a066c59686ff22a23c9403b80612106373c52c419b854a13cc8a882771e3904ee218842d05c502fe0888035092e005c03780ad01260cf409d835d08e202fc14f806114a6066c0be918720f9066e57983a10bb641ec2798aec817f024c02180350fa202b4218842f07862bcc01a821d017e3c8412c8f1d0bea2bb444c81070d222bd205fc03510c601845298381030605f457580bf018e1f342eb8a151132066c0e18af5146a1e74148810d13b22b4416c83c904e511c61ae80ad067a04ec08880350126096424b801700de10b423884a10a023c6c03b913e8a0310ac280807708c644ca250c4710342125c00b806f093e128478e80cb0e4209dc8a844a1892e005c037849f00ee032c3908f250942011458286ff1605128651186ff144111c624b801700de127c218842d053e09dc84183d3a63e1c821e1c84b0f321834ab143a18c225c121aec0ad067a04ec24b801700de024c2168aa3074241e40ca81a707a60d721d0caa3015a0cf409d811101260f0c1d08195034e0f4e52685db15550f0e24b801700de0d741d0c42b20ee2ac401a825920f611842798aa51556011444c85e915650d760d08195141e4f24526433d9a760a841528af28277044401a8627012602b424b801700de044401a84a10276127c21680cb0e420cf49c39140867b02b401a88c101960d74049849f092211a4377833c86bb145c5a0433d8cea36448b187412dc104ee24f8497085a44fc78e80cb0e42454413b86d48223125c00b806f015a024c5a58ab5022201cc09d833d09422ad45a582a5093e125c0658721168a1bfc8a8433d89e6189c599413b95ee01cc43180ad16960a94049842d04f2298c09d825920f613c42798b091666155444c85db008a2c9c5a78183144e030c34e8323067a2cf49618b44827706840d38a271d122cca088cab5015a2d2c1528497002e01bc049834702222284b828b3309e63c740308a630276056e64d8418827712446e74111868e2ad40568b4b054a125c049849f0922055c2108111169e032c6d78721168a1bbc42f835d0dfe2e7c8a8411182ae2d2c3eb8ced027632fa056c11102b60f4c088815b07422c9c05683c3169e10c4216931f168a024c061847100e62bdc431833d156a1c4c061833d18162ad219ec1a1067a1f2c10382a1188e19b44ab877713ba0a42238c0ad07eb326c98243c38ada159c2b9889716662c645138073259a30040d19305159a1dfc1b1809719ee16dca8d40ad82220e84593815b02c610c42178b53015a218c1e18af7078e0fd45a787cf0ada159c2b987db16662c6451387990b7a030c3f189d113fe21121facaf716a602b443187d7067222ec2b0856f1632) (ReplayFast.packedGroup 6 0x15a4074886301262c3c5868b1716362afc2de946513b227dcb0983bf022d064e04c8017008e012c2b98569032629cc58886a5162d064e04c8017008e012c2ae80ed0ae615bc074807310c600d40c98a7514ee29fc53c820d0513227c0208a8314d60dcc4ec9464841b026400b8047009615bc2b98073006a22ec5e88d5714f5064e04c8017008e03b4025857300e615bc01a8193008222ec5e8820c844300d404c8017008e012c2b7857300e622ec5e886991659085e0d3907c841b026400b804b008e15cc10b86a51aae2d0a0c9c0e90f4e026400b8047009615cc2b4803502c6024c3e28193041a0d0c08b420d95ea1a9457741938132005c02580470ae615a43e2856f08fa03a40398863006a058c0498431085e0fac19a88bb0fa22f449578799041a1f8c424876b0d92202c4f889dd0fb22d0c6ab8b3a81d3026400b8047009615bc04c8017008e03ec59980e915ee069c04c8a81055a01cc00b80470096024c24e84910ad251cc83e40e996660264540807310c6005c02380350126227c458834916a62d3c0748193044210641b18289018e0104566946513b2276c4fb892f2bfe589457181d3071e2a6a144c19300e600d444f8b3316a603a404c80170096024c24e849700da17ac531819708fa2e22110cb3300e600d444f8b5301d202645408093093a005c24b83d7284a0f6455a85eb14c60a740ffc0611e41064e0398099002e011c0498409022d01ce04c8017008e00d4049807303260d2407d9342833729bc540842b14fe0bdc19c868b0fb229e44ed84230f5a24bc0e88a6b05120baa0adc5b70b7a0e0453a40e98b6e17042de8a6307022c9a01ac03500e6026400b804b008e121416c4035993600d404c80e9006a0cfc0498419063e01040ff40e9802e011c0748040815b001c7924035815a026465a80ad0132024c2188017085a00d405c8047040e0c2434140359c96026401a819b00860e94039815b1a1200d4248842b2bce108a0cdc49f09221bd47134035815a024c32f82db02ae00d40c9819b19da2d2c5668a4704420dbc7958e5a85b702b404c81ff040e02b4218842d0d060c7404c8093002e012c96b93c505b315bc460428987fe2a0212ccab315ea09e45304207990a29ec5a086ab168507fe04c8e6e8337055c039933519d904b6218842b0cd24a2433140eb893e005c24b801b085a1e0c2bb871c817302e453e82ad15e502e615882b314dd02b624280998126127c24b80ad0172082c04c8035025a03ac1eb96d903e2066c065889b0e3a0a2a0cdc431085a02fe0cd931f017d066e218842d1692046e98f819a81d702b404c803502b604b408d80eb0d92096405c820b0126127c2488431085610bc24b80572bce07c41bf80cb03de3acc38e828928ce2124003820d1ca64da20f7c017092e07fa096c49100ae03ac364812d012609a2096c2e30172082c0498cd3025a0c4c0f7811b076a02e40568099006a22e41f288c10416024c00b8497051201b42ed83c283df02b407586c908560e6421184f6825b02e410580930461046e07580b9041602b40498341023607bc118411b893e10c427b81f30f8234aa075c0ad093e12441ae86ef0dea03ac08d834121c5046e24880ad093e0d7404c8035060a1bbc23488b901d6519c106825901d6024c32f8099015a127c248835d0dde11a40cc8305023602e401a88b907ca056c431820b086210bc00b8d2328be0b6c27d88490f321efc10382b30741046e16e82df17ea083400440eb817202b404c8035060a127c248835d0dde11a445c83e5085a10c438c88c10dea056c08d88630416024c21780171a46517c27d8849025a0cac0cc83b705be4abc16d87bf040e0e8416c8b25159628940758a44865710c421782dd1b9504b62ed812d04620eac0cc81ad06c600d44318431085e0c4c186832b069a05fc3cc80ff0f7e0e841e48ae10a3e284a1e4c3c1267d0e8650a8abb15ea2bac1ef8ae886bb0c1404c80350172082c05680930922005c1ae83a106260c3c1a783411172230469185db00ae0f0e1cc83b7026e05040bf43a18172082c049811b04610e66248839900a90d7608d809304d25b62106c20d19890c1608d82e38172082c04994548237124418280ad013200d41ae815b093e124437782590172082c049849702360dfc065834f1d660b8c144437f806a10c421688b90e32070a0adc7cf0fa222e208dc431085a4864105842b051a001c17191c1235e046c1a7815a82371cf408d435d893e02b424886ef04b202e4105809308560d1c1ae9211000e3a04171435d868e127c05684910dde096405c820b0126125c6a8931505c739942158017092e01b400393632272572c8d742db8416127c00b84971a46517c6a886f084b3026401a80ad04b10b663488b21158e2c4c1ef8a20840f2d245918a2315920f7c58a41c3817e056a0cdc0bf05b62d020adc2e3168102fe16c8c28813302b45a5842d086202e405f8719168a024c04c82b315ee056c64d934c817f02e40568497093e02fc1058431085a066a04cc0bf015a02e4105849f0862125c216809903371a0c38e4099885a10c405c8719168a0f940498043015a125c24f80bf1aa22d2c105819b00e602641a381bba83a0a220cdc043086210bc42487990fb6056a08dc00719e644e205fc0b9086210b490c8b45015a2d2c05f846902b5)))) (q (q (ReplayFast.packedGroup 6 0xd41d480930922015c070927f016e1eec07285f101825c142188017092e10b41a382c317fa04ec5f2831d284a399c5588687032609ca09dc035027621cc0ab88a70752024c2488057018210c421682c317fa0c8418b831d1cce2054343826903e2070a09dc0350752024c248805701c249fc05b87bb01ca17c40609705251a39bc279854517f9039644a88f7083d030601a88ab1c8502de24880570be2024c01a83a90082030405b88ab114e5c1458a8b1709e603941ec8bfd0d5629ca072c83d0be2127424b80e481c317c40498041006a127424b92fb01322afc060883d016e218c45588a72e0a2c5458b84f328ca27644fb80e101cb295c2f581970b8242ca070cc1715aa57fc2db85bd07022c3205bc04102ae390c05b40c1812600d41d48041163622540ab8e43194a04ec4428645162d02de4398b1481331eec0534093806a06ac0da81b9030e0ea4020809301322cbc5878a1d14b257c43dd85a9014e030456180910662037447c89e501c220d43f680b71669038643188a728ca2cc205bc041161e055c4368b310ace083204cc093036a00d405b809902ae21cc43781fb1691026600b8035086210b44538047263e026205bc041006a02dc16e95f10f7a371458d40b7806a06ac0da8187008202dc4318895114e2b3c0708c2b16a102de01a83a9008202dc55f80e5159d02de01a8041075202dc09dcb15169a03963f685ae816f055c0d581b5030e00d41d4804109e6221405b88f901c21fb42d78a1914ae0304198818c81c32c6c5328a290f76029c0608331127102de0c38035135a02dc0fd8b50816f0f6ca7785b70bf5024e01a88ab02ae06e41d4804101261eec3dc87b1161e2c4458b886f16364c143528a72812700d4455815702c606e40208dc50126029c5878b1b10de2c5c9d78484814f10ac21785a90a75024e0b180351b8a22ac24b8017035601b40da81b90752010400e813f25ea20dc373809303fa011c01a88ab068e0b249814093893a125c2f5801d0166588c1c18b0f14ae2c6c54681f9154e1704164829903fd0106049821d002e029c01a804129f2011a020c035014e4bec28c801b016e039402040a7892201540538093043a00d4248813b1156229c0708ac9012e288c1a481b500ae2f94558829d0086045a09dc13b02b606d4721415b82d6024a09dc093043a005c023803507520d240da9441083a0f6c2ac815a81c310c421588631156229c5648b490f5e0f740e880e103ae04ec59c415b87b60f5c18e8497002e01b40c280a7086210b45588a5f1cce2d345979705032e1a1c0ad968b0a110616049821d08d505ae10e8e6e81c3087400e81f7086210ac07087b90cd61b9c56481d3152d04ee3dc8df8822f10c42178207196a1f4c07587b92569029e053809305621ca4021821d006a045c71c8dc4822f029c0498729043a045c075c431085a03ac33f41178e52081a053c093043a1212049c49f0862125c216809310c6045c053813b02d60af41e9416b9cce0d1c01a849d002e006c20d842107520e4c08c819b04164c54691816b02ca061467b80ea8337125c24f8431085a0f4a09dc8630276066c3eb803503da0d1c2488057193638ec50582650461066e2488db4827712446da813a8327056c10d8b4c82b71c043818b40827704ec1eb945e827700d409d83a70726056c5598ae1046a2a620add309006904ee09d803503da0d1c00b84972982106c03783d926122d245a18b511566298437e82a50365029e01a8117275e0b24218842d263e058c04988630a32005c0ad8dc5032636646a380a70802082c98a8d2302d60b841c081af0af1064e01a8093022e056c164834710c6146400e81bb0336064c1d183a7064a4c9a0ddc6e70ed1064e049811702b6218c28c81930337058c01a8dc5275e0b241a38863093a00742178497003610b420d819b063e0f640dd81fd00824b9c05b93350bd65322106c017275506ee0dd803482b700d49d782c910c600743be87b90f7a0fd40ad8193033607f40ddc6eb1c75066e164886303330d1c98141938592058c01a881b0ed1056e1648431085a4c7c0b18347092e36646a380a70802082c0dd4117812600d408b8a8303da11ac0ad8a7714fa22142428a7e82b71fb43e88431085e058c387879914f61ee43d88a790d1629fa08bc0350126045c2358a76822f21bc0fd8a7e81d3056c2e08a4a8127024c0ab4099838601ce0398034812710b4218803511562254075867f114e070c039c7b9025900d624e8491002e024c04c80350096011c039886301d215bc2b494730ae603ec076855d0326045c53a8a7714fe29cc1448a7710c622ec5378bd1034e29ec83e819b05521ba45334117806a026400b8047009615bc2b98073022e22ec5e880fb0ad2127424894730126083411081990d322bc2106c1170132005c02380fb009615cc2b48073093a1244a39856f01262cc457a8199855a085a08bc099002e011c025855d01da03f407d85730ade03a40398863006a024c248889f0082066408b820d164a2d445f7805519361544530420d893a125c2f2833b0fb227644ed899d05b208345608373159d0b6658e8b3517de29641ec841906c60e7a106c937103e083456b8a3b07aa0e44607420da55258e41b98a6515ca29240868524822f026400b8047009615bc2ae8073006a227c07680410ae6) (q (ReplayFast.packedGroup 6 0x184000812b06bd014601a849100ae01541d8805115860cb404c81570222025c4078b310f461f644ed89e5125e4b6c0578ad9182e1c9452c8aab032a311a057c32d06ca26ac175829516b5025e04c8157022200d4248805700aa0ec4b828b2f012e2b641b28e630e82002204bc09902ae044401a849100ae01541d880410fe6025c7f34099806a124402b805510c606c40498b2f0566010a028c0350922015c02a83b100a2218c43b8889111606c45a6975b169101460d380350922015c02a83b102ae044402887ed111e224463188392e0a07fc196809701320f041b283f90012255c27989dd03da2d2204cc0350922015c02a83b102ae1fb463d8891111e2b8456f869d15b5025e01a88910922015c02a83b100820f8445e4051834e00d404c80970efe1f8c3f981d700a22d840c681d313b227944fb92db07f202bc1b28acf108a57ec2db85bd149e0e0456040af95ca21142db85c10b7a05ac528405180a200d404c80970fe6075c3f181570222069c248805700aa0ec4020849f092e203cb8280af040e0a5405c80cb04161c740f74207865a00d4248805700aa0ec440781d7034e10c4216821b07fa0d944a98adf15ca27dc1108842815f2b24508820d0566580a028c0350132025c3f981d70fc6055c08881a70922015c02a83b10082081c4079705067a086c0288a11153e083419b933b188d01460eb832d06ca02bc99d8050843700d4248805700aa0ec4407842b1cc6002432f84f324f21fa43bc864d1671014656f8ae500a22a82106c20d1591081e01a80970fe6075c3bf8099034e2d840c680af12ae27740e9c7d928ca1e7c0968ac4815f0fe46238a9f06ca2a8204bc09902ae044401a849100ae01541d88041086210b46318c7b10723f9c3cd87b1012e0a840e987590cfe02bc5598aad0d162aba057c1570222010401a849100ae01541d88fe70132318c41c879b0f62025c0e9875909da0ab414a8b61034e1c940c687d913c626a42ff80af0407082c0f7409796c2069c04b872503ae0ff44ab89dd0fb2063204bcb610406025c4ab420387fa311c1e38ab6812f2d844ee88f30fb22c5c5658a25012e31aa0e9c1570222010401a849100ae01541d88fe7086210b415082ad03a61c4498f8a6883a7055c0888041006a124402b805507623f9c14a809910721e6c3d8876b0df62d8463d81a7093e125c393872503ae074c0c6cacb031a2b820e9c7d913b227dc0e9868b168e317c56e41d3967e317c56d41b5962e2c4c3458b108133055c08880990369044601a849100ae01541d886c90dd6081cb82804317ea0b040044099806a124402a809902ae069c02b83b1008210c421687e30fe6075c0e99705117e086c196811104062b7c57283fd12a627dc02888431542088637d86fd24322b7210dc1a715922afc56782b3036627f4500899525b60ff418395590abe2b02088c365001215cc08841d3834e00d4248805700aa0ec440781d304360634565421b8fe6075c3c88787034e0ce40fc89d913ca27dc96d8c4707fa0fe4156822083a700d4248805700aa0ec440787f303ae1f8c0d38431085e005c24b842d15c22ae4572833928ca27640e989f7263e21142db85bd10762b5a0dac1a7006a124402b80550762010400b8497107231ec3d881b5159606345708c170e4a01b412c812b254506361968b5106ca53fc4a989f72bfe57ec2db829b031a29820dac0350f361e143be849100aa02640d383390fb227644f289f725b6311c0da81d707fa0fe4156823504362b5211ac7850efa08861b28a6b159e2a7cafd86f1149d086e24e84910856125c5508a6d15b62b9402286f109fe2b4c52885eb09de10d42e091ac836b0ce40d380350922015404c87d913ca4b6c6238057086210b460b8725036a293498f921b055a29a210bd31f1b2d083656781b3886210b40288843153e1bec37e9219158d024e02080350326024c0d94207808200d4b8888148407010401a833d05661c9456f41ff806a1ee43d887bd158a2b2c34e8ac883fb0d5481141fb95960ddc54c41f9813207b6a3287d90f422afa0ebc3c707822b920e9c3c713b227944fb92db108a06ee1fe82ad015d06d600b8497085e12742f5883b06721f644ec89e513ee4b6c0dd81b5188e2ada0dac339078e16f40da884716261c0c55341bb988e2aa20dac5bd01c6211c52e8703149906ce6648aed15ea221457941b187624bd20d7c2a1055a37a4534419b802e06c402341938712146c576418d87022c920c2c2a905662a5a0b5c38115ad056e2db8381016d04ee128845881d31f5c0208035044a04ec6e28885111203a209fc1632e0a37ca09dc04115da00d41128b311b8a221c0b18b2e81d3058c57940e581f637ca070c7cf0fa2089205bcaeb0b7a2be2057c0e91505029e192828a80831244020805481271ec46e24041806a024c0538041194a080a020c0a7016e024c01a83a900822c3c2d48ca5106d029e05780b7006a0ea402088631156225445688a7080e2cbc59a8b0f166257c43dd80a701322b0c0488a1d066251943d189d913b627dc49782ed01c2262c56c40e18fd60db402882b9152102be05b8093006a0ea40208017083e218c45688a7161e2cc4af887bb014e02645618091143a51944f188cf01b6063c52c93410aa102660578098818322ac71f40b78922038405b928d1cde) (ReplayFast.packedGroup 6 0x4b459f4095812601440b1804502ae00d42188017085a1eac023931f01320254438868b168e0a5c5634095806a2b2c5128097068202540488c6f075e291204cc04500ce193c04980af0d162c9404c8a24815f024c5908a2101330684630409781262c9451281a10186037447892ff1275024e0288041008a000406f8035086210ac04987b919f9024e57a8de315de1a9408340518082024c579803500a2024c5a48097008a055c0208017003610b44388b4d1b8a0c3418c80430aee0a5405c81851ad2070a04bc431085a1e143dc811b022d024e028804502ae010401a8431085a1d3466780431b8a045c3dc80be80a32ecc0004045806a000445488a500a201143de866f086210ac64281c303e619a2022c09300a2000401a8893115201143488b4c808b00d400088a9008a010405c8295092e127c44980510cde1c74101833c808b026404b8045078e024c19c8001006a22a443180af15be02dcb0683fc816f067c0ca8a43182e297a057c0930d22014204bc09300a2000401a88a9012d026602283c7012601443378001006a229445488630fd602bc5648099036502be218842b06ca26ac4ab81c312621ee433481d12c49026650092db1356025e3488ac8812701440228001006a224c45288a910c62d245a882b30dfa0f1c0498acb012e2b843f596091355025e0228001006a2294049889316a201444548b490dfa0acc24b849f0cde1c74218842f05be1fcc04c839b012e1e643dc81c281331fcc16f8acb065a0f1c431849f092210c4215842f03f62a641fb895712a624c44fb920d10862cec3b987b905d61e640e88e4d1cd209743354093800200d444988a516a201444548b490dfa01141598863086210bc16e87bd01262b843f983970f32025e190835a81270f1c3f5884314024b6c0498335066e29fc51283ad29f22a64522836719010146000803511262294454805101d62d0a049c3f707fa0da40d08a4529f22892028c001006a224c454805101d62d02028c045000200d444988a9086210ac34e86ab01d61f7453d87b90cc619a437682b303e6209454a822b158e0ddc32f4045800200d445288a900822bcc57a86910d56041a000c041006a011404981570002228c0288af4800300d4000809302ae205c4108099008201145768431085610bcb828af32e2213cc3cc8e7300860a5400393871b3e01d409f405180820114049815700a22aec3d18333006a000440b882115da1274218842f092e10b40b188910f322be43ea87d326fa2bac05b8af11d2602bc3ec844b13b2278c57389f7135215a404b85fd182a2b440cb8c1714a5024e0208045000200d4218842f10c603840498163103a032c1128af50fda4b8c5778c83008a010443180350126058c065822508620004070842f103a1fb4971842d042d032e04988630195024e04c804500825c14579809302923992065c041008a00d49d7819a813301140008041006a127c2488431092e208c414815701d2038457a8d251fad011624880550862127c0008041008a038424b8491006a02641f780431fae4e1c09c80ca81c7194483040cb87e2077c1b192a306aa2b6443b888915ca19145704099808a01040708001006a127c2488431085e125c04c80cb07e6010c40e8fd70cbe398c4318067006a124493c850d0ca21fa2065c099008a218c033804101c2000401a849f092210c42178497019620740498fd71cc6038c32f80e524f2418c328850c81cb000401a85a9093a5442071c045008200d40d782a1275e0894a828aab11122aca065c001006a16a424e80ca81330104088809902c604fcb8280e50389026601a8001093a12442d687bb0082011400b8dc5012608949d792d0808b000401a8491086210bc0ab8821102e038c3cc8099008904460cf81a71479038e0008035104e058cb8280430582387c0044045800230540ab811100a200d424e84970faa0c9c19087cf0fa24df40228ac3161e2cd458e8b31065a519407189d914b2250c60b81a915b205fc1b28356808b055c3e887d5022201440008035034e04bc19c81f913c627944d492db0bfa1804277815b16522bf41e380450375056e0d385bd0b7e2c2c5328045182e2a0c0eb82ad07f904be24e849726fa1f443e783210faa006c5a88b25031a16f460b839d025e3802088c111015f02bcaaf4111815e01042eb80350002205c410849d086210bc3cc80cbaa2204fa057c001006a124404cc5a900a9014601a8001102e20844138431085e0b743cc831518de0144297955e80a3127424894f91321000601a800109220154a7c8057075a39ba000c04100a2124402b803500aa0ec40008af90fda31ec577809915ea032c41b8891015d032e0208051006a124402b80550762000457c809915ea1fb463d8aef0dd602be34e8af281331fb43d8941e80030104028800115a22bb42488057006a127424b883d01321bac0c98157012e22fc4fe89dd0196179405b80ae813320f4020805100022b4455d8aed006a124402b80550762127424b883710c6025c4fe89dd0196179405b80af0131032e431804100a22aec00b946515ea156c2af8048815f010457680350922015c02a83b1101e5c1457984f323c50266a328af4812f1fac1e6883d2bf621140ad8a528003010457680350922015c02a83b1002e125c3f98c170e4a01b45298aa3032e))) (q (ReplayFast.packedGroup 6 0x38402f811b280e04c484d908d1f12060e125816b8d72056e0118b8a8237046c84d40e98d72091c074411b823600420abc30b0fd1017e00880e10056077c84d811b24f2501c12b806b091e125408e863f211a118425484290992092c24683550b0642ec02f90bf04ee5b1c8c5405f86aa1ae41258157000a54b448e927112da26d422886db0dae19bc02f80ba82af0d5435c824b08764a144af80bb2c0a09ac6ee411b88c2423418d906a8023038401594a7005210a484f8111097a49fc8c3805524f2015c7c681df05060474837823f0046021c0e48011118a240448e976b2635044607094a7217901ae115806a81bf17c42da402b81c200ac77a94a71dfa037c93e949d047e096c77c927f230e044206fd4a71dfa3be425e953924f2037a02fc72900bd038608d80e1005626dc09f411b805641e403c8ef481c300ac08d807920ee038409f84bd00f249fc7bf802300ae08fc35c8b8a81c300040148079085213b484080e1097e46440128055170e04740e48d4b24fe461c7bf81df03ca021c84180112592240499c8b8882930d64409411b9de6046c77e813f24fe3b1c77980231dde118462c413f89da352a096d6d327c1046e7778461094e4a249d48eec82233b1c778961f1dda1ae40e4864d047a598487840df9de63bb423080de8213245487840f384da03ca083c3032bea3094296857e817f071c0ed402b80d200aa041c087039200848be402b817e26dc05f84b90056141c8c895e720fa41ac85e8f890042087ca68402b800200ac274802d2a4a50fc05f84b924fa4f7408380e5021e042c13484a32bb2481c38a870d03d6011c223856b0105041e05f93dd029a525c05fc02b09da50fca92814f04d602fc25e927f230e015c02a81df047e04740a580eb000e427c8438f830d720bbc07fc0871ba503ae000918709d2422c016943f27064a24964817f062603249ad40bf89da02fc8c880ea817f41f401584ed017e0394075c00721350396000943f097e272c0878054817f00ac27681df00025494135943f029e426c84692bf1cc2090c1aa84bf20d6272c02a81c90b0204749d9823680fb1ff41af402b817e00ac03e89b7214d01f64db907d217e1d2403e40bf89da00ac3648007212e41dc67990a100fb091423281cc80575a3c07293dd005642ac84080bf218e42f48c3814b020e077a015c0e527ba047493e823f2d1e01748c880eb20f2420c070865f00fa10a483e88e10cea1cd493f918712123ac47bf81df04ea021c01081e506aa00ac5b69053021103ae07289b701ca5a3c85f90a70e7a4a2493e823f0b7641aa072c4ed02225a3c25f92892322015c02a823f023a039483c90972112419c01290a724fe461c7c280ff03bd039625f8055023a015c11f919100ba10a40728de11bca420c07090770cbe01f40e484a708c2238c83e927f230e3dfc0ef808705d252fc93085870b0a194c324895081cb12fc02a811d00ae08fc8c880e501d649fc8c381df02361aec39e917b123a499c4919283130e04b48438f83025f008407f412d800208fc2538461004a204c21c84f50b02160c28c85f10b561b9441184a309ce3e2c07f9756823742848498f8f004a03fe174890c81d7039425f8057047e03ac137873d1d6219e408d909b08c212fc02a919101fe0534048917b123a4a0c39e8057047e09bc75887cb12461aec25380251222204c21c86531bee51b208dd09b0e7a09bc75887cb1bee1622075d0a1094e11849d440e5885212fc02a811d23224a2401680e520ca418c253906b24fe461c7be81df010e0cbc1aa81d5123e03ac8364117804a310208ac2e902462432088d2bf213d041e731832f123619d4b7140eba4aa2404b8c40e9ad6a43c2072d0712512431a070d0812512418206fcef106363bca06ec24721e1034677886b904961b5a065c52b26c1031e1228458818712a485e40bf8e921cf486340b98f860d0418040b7841e4b0a05ad3ef088502c62cd9030815f1efc24340a38242078204fd137000e3c8204cc0010116304408a916d0306256406380d128a60bf405a4097a7ba077493e40038146000c04f409594164842049c0010426086400f407380023a44895839480cf1ecc298844480a312b423b8fc0808b00cc270847508ad010612984d6806b052c6eb401d8faa25f200dc92b0011005e186831700860a542104001812601440b1804502ae000402080350036005c2b68561162e21c458d92272a0a0dd46e28a57154e1ee413c860f26021c3c0da40178002005c9a5801b0126014402281570002010401a801d162e21c458d92272a0a0dd404c8a57154e02bc2bd401d840a000200dc5190126011403381570002025404b857100e6006c1538871160e10d459d401b812a00d400080970ae2024c0288163003a005c00d92272a0a37143cd87bd016e2c1c52a8aa5057e2af419c83c5054206dc0588379031502de000805106ea00d4a8292270a320114033809700e6024c020843506c22ab4057c0fb04f102660228001006a10bc21687ed2631025e6538095812600042b685550ade025419b8339144902560498051008a055c0008035012a025c3dc80991676287c58f82d7034221c41a88b3f11de489ca828a5b155a2f445b18b36812f024c028804502ae00d4218842b012e21c467e8b3a81331ee43de8ac4812f01440b180351b8a) (q (ReplayFast.packedGroup 6 0x4bca53834d806611d401e9252866318e422e431992b257e2179c2e9024a2de2097d4a7025e00041798f47227e01d485242f3800204bc00894a7056a01ec78d42b580ee0042097c9df097e015408e932b251e4e1ca9394a7000243ec15a8009227e41040978fd2856b3d2403c9140842b03ec23d837319b250e4018802f046215342c741f380f23cf208ac0250c9e129c23392d913e503963a789ea812711bca009377007a4942037c4c509923d2a000d289042a000408a938309d20bcc22486bd005a01bc036942504d612fc07280eb00aa015c8c881db055a047411f800901ee52dc10e8231069e0c4c0bf85dd0bbe174c2bc80ab01260c6438e81650e52452c15a89292e02412a000c21505e61124008807b022a4e0c274802d00da509425f80e501d601540f9919103b60ab423d80f7296e08c41a78347062605fc00085930bba177c2e985790156024c18c88db066208842fc89b1232a346219ec02d284a0c4c064823127c108560348115a51204520e9c22b042a33d208ac2f308520db425d81d3294e461c02a8057232249fc08e823f170e0454014834106760d3417480210679074e1b682f308921bec008807b00ee529c78181d3230e464493f8edf170e3b2c7368903136e244c78c864f01b90dce23d852308810db61b68f5305e60db4a5390b100ea452a1b7c6e9060d0db61798449002201dca53836780f63c7a1a4c281080a0b42179d2890691070607d952e825303bc0948627025905769a889f2825b022c17981bf038205740964361824604ba1a4c349097e4e1c947808e86bb0dec6a94349a94e0d221acc4b706061f0c32d844686a30184bb64349a70e0d2478f932b270e3cbc25f8055023a4e1ca93835106af3c340978ee686a312fc94793871da90d2625f8057047e4a3c99593872a4e10a436480290692197c15ecfad057a008415f434da1a63eac14d9022869312fc02a811d251e4cac9c3952700f20d22050c02105d2031447580a0822b0454004434980120d0e882914b1fbe04bc825431f843e09340c8c2e9032104be120812e822b3c2c769831f00423c2c78e8ee5022a3b4a15cc07b00210a6e01081c906aa091c14d808705710af681282bd057d0d06869807520d10cf603a890d03bd0cee7d580751f0d0ce625d83030f8620a42d940eba70e03aa02cc1390976016219bc2672a8507a60aa81e8866b022c094944a811f0394156932b097e023c0ed4333879606f2198c7bb281a44f429d432d8f26064a142d4a303250596004822128ee41ea047c4e9005a54949c58055050a043c0a6945102ca18ec00f8515011d0cae121914a864b0c749618eb2863f3c74121800886331af43a9871c861b21543044309a85e1584a134093812615da183c4b728110c160348f608603021c09180a085fb01a478742f780d23c320e9cf2103a63c920b4c1690a690bd61398f5e85db04aca0342eb9ede3dd418d8f7285c75494a1f826b029e374a170c6b90492044216fcf111e8255a45d442dd97b63c8a16dc92305e90b660a5805485af4c449da42c98cea046a160d4a7293a444215fd1572512435215ec08706aa072414d82b99192122cad842b1a4fa11ec66c81f124390ab625f91911cb10a9e0348ec88537048c04381c906aa231447f931a852f529c7f5428984963cba141c0ef2db64e4a13ac4e504e909e679a831b1e25085600a802f042a07da0e3c13101163044179916d06a64e54a9681c7003d09d62ca86c5032509ce00391b684bb0c9c190817b27010966034809684ab23f448d976c846f23f480f94b11f4d08d611f8c39008100d625e8034844b09bc4a4422183f2236c1f8865e843705f45d74219a7164e1484594bd02fd078618881e0842f12f42c584e70325084e6098bfc841f57349ce420d9052523a104c7e90cbd081e7838069219d081612d96a084073d04034913883ff3c4495f90f283f704dc9ee40f589ca553c9be40bd847a0d54812408981120ca407a80bc83f30fb4b0341f3805a551ca9241ef82424ec20f6c467285907ae12a974a82b700a40ad41e78246077a000c00117d5079600093f683c30004bb040d5800203520eec0010411076e00089ca83af00042ec41d380024b220e1c0012d3d06ee0008716836f00049b541b580021fba0d9c00129d506be00094c4833f000492d419b8002079a0c9c00109450636000922483170004902401f8002007a0c2c6b92d964ee4088415b84ee1aec406411b848609bc35d94368213091c9e840e1ab5a5dd206fc1772776257c34a93e88023038400894a72156037c93e949d047e096c83390890d72046c7c2864d0212044208dd3dd028e429a06fc011212e038406f906724f212f485340df80220384a53830b21550046070801101be26dc08d41118952044208dd497095249f412d823f293a42348358f890d721d0432681090dad04463a0922c81bf00444db81108187132402fc73504f5004601580e100be0042041c8d512d216d202fc25b00a604dc0ef8057294e54e40618985217a426c2308029085213247c486b9010e008c3a08b8b2aca257c94188d512d2230c8c68983046642ec06f84f480230044070802b005210a402f84bd24fe461c93c805703be08fc08d9065210e0bbc0418f828237038402f84bd00ae08fc93c927f002211840ab831b0d72056c7be405f8022) (ReplayFast.packedGroup 6 0x485b883f041e04bc83d873b053e05941eb412f812a016c10784bb000242dc41f8863025e0a7c004825f07a2091c9449068853f37d46f982cc841f218c3158375000242dc41f8225025f000439990b680b7016c03d812e82bb0f7c1ea412f897e016c3a882950be6025443180010022057441f820f09c609040978d6e84832ffc42c87f70325083e0ae883f012a016c3a882950be6218c000820f0c56524c12083ef170d090614a841f1a665084b0b956b2d4e33a463982712c3d083e25f8863078e35bc64583ef17be09c4493415d812a016c1b6815c825f0bc4097415d8002023e03c8efe80b702544318001048212ec14f82a5294e016c04784a70976000402b826502ba436a047d493107e197c20f82211a66217ca108bff26022f7c18786ef21c60bf202dc08f0002420c4318eef2926197c20f805b04ca083c830405b907e12ec2f9886317be313c6998d6f06fa0f2402d42fd87e20dea152c29f048217cc04a827f10c60004152883f294e41dc71a831905fa0b3420f82211a665084ab58bb52d4e054c80f42cd866e052c13394db05990c6683b80011e320554a49841f04420f545da956b17ba0c6469943df89762e42120c5f3012a218c000862b053e090417e8069011e46441eac41f0442345a047c4a700020044841808f13ea117c8f742fd8be6218c0349077227612fc41f8d6f078e2f7c1338220832b35bc1e3885f07ce06545e342418be6218c120883f04490a7e04a886300020a7c03480e4854b529c89d429f8e720906a53829f1e49023e2718039107e13142f9897f011e1c2c4bd826b0cde27e42e6845c844b35bc9539301022b0edc1524095a70e02540af811500024cac11c82fd07de47e482a939b25123fa4887812305d2090411242fd822a529c8aa424d85fa435a08ac24d07aa1cec08a883f10c6000499583dd80120fbc1eb427da6020c3c13e90e30ddd0f5e14a826f07ae585c6998a0b07b907b6882826f03d90f7614a826f28fe32821ead387022a0f548a541ad8b06412a047c4e300721ce42f984d1107e261c4bf870b134225ec337939d08ba122c0474115812a218c0008169022a093439c85f3107e02546b7802d01f62dd425f939b206e015402b856d0ac2011c0d681b91b0236146ad8bdd1a6633841f78c1e822b0f7408a824d0e7217cc41f809510c600041ef816929290f7e04a806922690f7604a928900d24e1c86a43d197be313a1e4c5a71b0d05a642f961702d1093604a800107920f44995800907de4a24885824d02be4e6c8288fe50b06048c174835526360e1e6ed838687a30f2404a800126560f4408a917102be4e6c81f83611f9d0f469c383d087b3304c20d43d1a512444a1e4c09500020f2403491508793025400083d1022a0f221e8c00107a20f56034809487a34a2486d43c980d244ea04ac3c90a520f24a5383d107aa1cec41f829110c60004995800907de0f5cb0b80951a650f5e65092a718e50f561e494a707a74e1c8a543d187924e1c1e6c00123cd07b635d81ed22f50f269c383c91eba01e4a53915507934e1c25f9289079201e41abd32b251e3cbc76a80552a4e04741ab43c9a94e3c7c1e487392512529c86a932b0cbe083e35d8277041e04221e4d387294e00047b0807922b10f1e6b792a71a2d0f1604381d483db5734384415d804a119c0ae81ec80cf019c60043c3800203941e1817310be0c74187823119b10f0e00083b7071e158c2b68440877f35bc5e385c51ab90de6a018379077e222443b8d84877f0de4a018d3310de34ba072c0e5077d0f062f991b4877f1ccc3a6915086bb34341ae8cc2876f217c42c830f0efe4be21dac48f2a450aae7e282aa861b1cdc2e1425989ca0c32075c0eb04b10ec63a48c02839b09140e643af8482319a075d4a701d507b625381ec815f1f540574185849206121d6c4bb26e9070e0e1944e825f138c09743a78eb65c1a037c4c300dd083625d820c80cf11ec03340c1874e0302172c62305c90eae121890c87530094ab043a38c1a1aca0e6c7310399002e122800a823f091c08f43a18002511a1cfc31d0c6d0e761248ba6873313542e8437784922ee2189c60f2b1d08b611c8377001106be1169395035d078e00890a4819300b4036942506260c9c06481e503c64f821cbc0fb0af909f61f7837a83a709f40e940d581aa15321bac375072e0e648f1439b89c200cc1508475007a42521c4cd6b071235b21bac37523d10e662fb90b0872f17e42f990ba872745542f9914a872341f42fa9154871f35bc6b6886b1a2d00069448000815310649e29670803302a400c438990ca35ba1bdcce9197a0dc469842b3819e007a155d4672c1e4a72152cc51054a35c44438d1a854b220443f88791a310a863ea968485330a8415582a9053231ca150c2a5185a0a8461f42a585660a94611436b86d62edc67c436b86d60dec1b88ce486d732a41b58cb6870733746c183711a050d966568cdf06ca34121c0c3e707c61c8a1bfc84f0c2a22fa1bcd403253235ac4388d1682e734d423c929702e621e469b43778bea42321bad677218104be01c8d9d0aaa1172047c53d0b8d0006000812f00d2023c07596bb238d0cf6016806909d24e0c19e834e811f04bc0348001097e03ac047928f06ea00aeb5d805d00f600aa1bac0692d7645021b6d6bb00210d3e63e806c825f))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6005812d11b507060ce90ce82d704f40778c7500a504b60c5938707a6197c0e09135000e092c9c389df228239046b19159025a05ac7d641c788ca119c89841c18c4e4e1c0e0865f226a0c6c86a41c1884613c42778d650c9a3032054c0930c4e03ec66c847b28725c8c0188cd30151062e0a081c081931f4c22d40a18046048c043956527b24ce2005c00b038e02840c581ed097a4e1c13f807b00f2461c0088ef309c6032410c420f80f23bca0c5c00b038e028402d8e7303163cec9c3909903da12f4af191870192002481c96ab236107b65eb81c68317028400581ed041d002e0c5800b000e071c9c381be8317062c00581c700b6001c12f807b094e131421395e3270e09f677884bd230e01540ef8263823a324212fc18b0016071c003807b270e09061858eec831701e4005c00700163d5c0f6818a801707b40e3805b000e002c77b927f230e3b4c77294b1120626f4939400b895601d48c381df097a015408e800a83db4e1c0e3c1c701420bd403c91e4837f01ec143418b80ea42d2066c0fb0c4e397c0df81c508124e549f0818b019a5b4a0e3c0a100b607b40e3824100f6426a120ce79127a131403c8f3d02be40ec2c1822521de0904b7381c304ab46848b591b905b60cba112c2450d72095421491a1044a061212ac1c927be510c135952523710906b5d81f2844b09aca1e8d48838f07b40038b8f044a001c0f680a100b624f4b7380791e5e094435c8da91b4a109c3a484c50c9649cc5c593fb136a008c2c0858324e23b540e38ee6835f09446b1412d81f65b9c947813d1b1a123c24a8053050631d42b0812d16d24d541c081af27c1089600381ed00f6352c4ef80791e1a3d2435c83b0815315fc054857c83db02840f691aa841f01d484c41ed800e3d4c03a90b10357277c0ccd1c708c630d20cac463275102e646083db116d02a628780d48143024c05482b9015202e4049819500f238c473193dd023a4a2c6c580371e223b647748087014102e6054809301724e1c15c40b98126016c054819509721d2423d89bb0a46487405a863501aa0ae425c847b016a1e543c4921d183600dc9f589bb27ba4a2c07d8cd9028250e49f980b903ba4a840178231061e0d1c9aa8489135e25d41ca83651a662ed42e28d12832b0ac415c41658c9a3c32090c0330a22143c173801e814311ec4dd921d0a3218fc05040a9815211ec4db80fb13be0ac44dd804919b25c8c291803101aa334c2be862723d1024e25c846d1b9a49f49bb809326e504566098c0e815326dc01b8f5300ea352a01bc47b243a26ec93e93dd005a4f5ca1c81f124a2551c0ee80ab006d024e0f8809280cf4b0c05b8bd880b7016c03380a9013e01dc83f938722a902a603389b722a9019e02d806700f202a4075d3871eba4e1c00391b48153016c03c8067270e3d745b38066812f00cc2a980cf03364662033c05b00ce01ec5c44067800e016c033807b2139019e02d8ea30571016e8a691e300ce46b40038f55270e016a033d1e323d6019c8f68165270e025c8a68743216604548a6823921660fb48c38121005a304c0544067a3c645340b2819501d6019c0a182690bd906560ca8f5500ea4a4c8594195896a3a7c94980c989d250fc02b908b230e03240bf4165abc6025a08ac0751ea9019e7aa805b80ea42ca02cc06700b2045443180670c56016c995886300ce18ac2f8819880cf0654000886300b603940338165107e1344097886306ea0e4c00080e500b212dc0d58bdf189e4cac19580088357218c00083dd04c607b20b2c00123ce019e0b28067022a01620b2c00110c6019c980816500b617cc02c927d27ba4644376871b243a159c1bc841f0356153c1df415d896e37349b98e50822b0454376927c822b1c6c2b0921c80cf059402d85f300b2218c000919100ce107c0ae811480cf17cc02d816523220164000819900cd05a602c84b710c600040b9885f048205a418e830f09d64a2411893768333016443183090786066466c416580b605920cac9b700b105764db862a825f218c112406790c604549538067071104564318115071d016ea14805990c6000404a8059294e016c8f690b3229a1cec1f991e3041e08e420f812f02722df493f81251fc104be00091ed0243413411c826f06aa04ba02dd4a700b20254431805b032a083c11c841f0442095439c8121027253645be812500f63eba090c05b00f606544318095294e016c2fc82550e7205741078221083e016411c84bf0002409c090835516fa01dc67485a71e4252bc7e286ef02e615b46d793d684ab016ca538059000201ec8af419580b6529c02c807b22a9016ea538059012a218c00090c520fe1ce402d820f0472107c1f781950b2204e4a2d906d24fe3e2c19c957c832b08e496e826f025f33a4ae18c7280b7025485d8059812a218c000805b025e065425d94a7041e002420f822104aa164409c945b00b249fc19c827d107e097c86982f31f5509f688582f31fc909564318221001212ec2fb800104fa08fc132829f107e134412f902303fa04840a98ea904aa267a14fd15120a2442c1b0927f1fc909f625d8056841f20bc1dd82cd0f9e083a12fc8630e7634cc42f942117fe09f2107c863062a0c843e8842102e5065602d812f012a218c31594a700020f3441f85f7032a0596431800101c904be02d809510c6) (q (ReplayFast.packedGroup 6 0x2e40034117824e50f205cc9df0171025602c80950e5200048d589df1ea6479c8e380eb8cea118c0ad4095812a46aa072c05900fa062c0b1813d03f9033632883a8812b025402c876b00fa058c4ef80cd23ca3f7c17391c6819b4a3c09e848f092a014c65580cc81b7012402780310461025602c872913be02548f280f31ea502567859109138e30d203ec77100021dba02fc463022d016602f805900fa00040ae405f80b201f402f88cd01290166075807d01ca016436493872516362c71880db24f903e6014829a81d72d9c072d38700fa017c04a945100b21b2425f952723224a3c02b80db847e450432f8f1f0852085202cc0db16ce01f406d940b00fa1b2402c8bf50002017c43180db096e03ec23d830706e6110432d943919b200c43f0945504620c54187941713c20a64376817302d2075c32a85e1072d016603e80db2816039403e805f01b626dc02c8b671e8e3c2c0a083ae81cb036c072940b00f9039603e932b00fa036c02e80eb04e2000402f886301ca00241f780fb287233640189455046219f463940eb80024a2c6c58e311fca046c004405980023d64a28805923d9036e9c3807d2512036c03c807d00be0254a2884bf06ad036e03e928900fa12fca93932b00aa4a3c004811d068501f616d80db270e455c06d807d00ff4e1c89a407d80be036c03e96e7270e218c41b807f01f6017cb73865f100e1d149c3864b1afa092c35c8c4d171607d40f8802325ae3eb4009951480fb01fc02f874501b64e1c4ef807d2b5608fc86a9141004a35ea03ec745270e218c32f8837100e01f206dd38701b646dc06d807f257e4e1c03c8f5e81b701fc02f93870ea2036cb7380eb0ff6218c41b8199005a03e41ec8d3107de45aa0ccd38703e503ae95f938700be218c06d96e7106e01fc3a889df00f20b34797864b04a2201c6be8c4d03e2308414e843681b7017c03f80db00f24e1c0cc903728a2117c07583c1098a06748774199a70e3cf206dd2bf00f2036a0cac8071e5d036e4ef9387127a0b349c393a91e1901fe1e9938723ca4e1c8d5807f257e277c06d8f4705ce3b4a06dd387035501fe4ef938700fe5b9c25591c7032a441203fc09101f6277c02f8747270e218c0c38009106e201c5b980db11ea23940cc807e80fb192c2118d7c80e3235caab405f80fa0a9402f88db270e01c202fc07d00be185471882b105e6077202fc05f11b64e1c152807d00e3514403c8f6280bf01f430a9387054a51444ef80fb29ae062c03886c9000212fc944928f00ae08fc02f82cd1e3e3cf417ec74f094e3d247b081171e19017e26480790cbe0af4898913b00be433a15ec4272282085601482bc80e301f49c3945100e23c7c03e945113be4e1c10a80711e7a3d247af8ed505cf008c03142cd88ca0b32038c07d270e085415289df05ce450417e81c7270e455c038915885fb18540e382fd12d6258489a96dd22ad0bf62288fbf2a6d0b9e03c82a4859b119c79c42a5a70e0a948a541dda70e03ec23d8cd927e648740ee82cc842b1854077813d038a103c10a42a580fa0a9400082e685e712fc02b928901f60c1c23d8cd927e61bb40ee8cd326ca08c2178c4572ba20aca173d451051a4e1c4ef91c723ce19d439b829119321a1493b803125ad0a9615282db856250d2166ccd304624a849b242a5a70e01f4a2889df23ca3d4c0cc91aa842b03ec30a93e5251e04f49bf81fd80a60334134414189aa13347a3407d93be01f2093c033051a27a4b5181a9024d02a6b4982cd1fd901f60fe800b097e01540a0811d251e4a24a93800100fa236c32f8977270e02a48a0842922aa44d48ac8fad204a129cb6f41b9a31e444c7f6836120b101f600584bf251e4a2402a8141054a0d640fe80572a4e000405489bb060e11ec5b382150e9e25d42b195c50dda1b8c27581b928920d7403e836507061a5c69442a5801600044bb81fd097e01540a0811d270e4a3c944952705b60a9216ed05506c2443a16dc4bf00aa05049c3928f2512549c16d9177075e439216dc11d270e0b3416491a12086474421384a707890b2639e846505910b367e58fe91f3a3de421384a70b06510a0eac6bb04de510c9ef90fd202a00340ea42a5a31e46e48898fed20b2008c17483aa83fb002c25f8055028204749c3928f2512549c0008009035a277c15241ada2a2453486990231f5607f40d686b0854b02e4005411ba0a20d8488540b9800225dc25f80550282047494792892a4e02e40f691f5239e0ebc88640b992ee00249c391e7238e478c39b86750236117c231903720723f2479d89a72c79016e05c91a28017016c0058286825b002c02d914f2d0e04b48404287ad0e4204143914f00ee00dc7914287a29e04b603b82dc80b7016c4db828700b604b40058093006e004414fc0771e3d0a1e02d89b70016452a02dc05b0016236c096829f050e0a94b5d80770bea3c7c23a91870c3205f476f8153178e13c45dd42a5a0ee41f400384bd1dde49fc7bf918700aa077c0a580a10cbd0a1e83d91332296109c00384ab1e3a134c143429f853e13142548011054a001c8989135085249fc7d391870506407a152c29f002217d403b8f1f230e18640be8edf02a61d045e3429fa0f644cc89f914b084e12ac2658287a30e49fc8118fab05071ae4a0d425f80ee3c62096c00b11b604b40f6c2b10151) (ReplayFast.packedGroup 6 0x240404d818f0205048601b908720ca3bcc7c181df05de008417481c903322fdcb5840b784964c3a04cc4a9013102b69c380b709da04840ad8007015a023e03d808e815b13b484180770159056e01b8133a14201ec89d412189da048400384bd00ae08fc099807b119a0042099c8cd002201dc6b18f1a8243233425e8057047e1cbc13f8037002201ec03b8e3522623c6427393850a4e09ac22f8db6821704e42d840b7aa7202da080c6d32d9210fa05bc8cd1a2a4e1c008806909da461c93f84bd00ae08fc05b810b020201dc0ad410b8c96119c8c589b9250612a421d91d900ee008c15340b780d200dc05b80771e0e3d0c767811f1dc1030e3329472816f01a401b87e922ce45c40618f2881633c1cab38f28815f072cb0d97212b51024e3a08011270e024c9c3830b006e13b400295af0c9a12a48d0916b0852130c12982e1039226d44dc92711e5a243ca96858101ba0d4c1aa8fcb2eb240ea049c011006e13b400290ef21f611847118093015e008c7ce80ef027a0f2c30781c4815f00dc877864b179d024ead78126806f02dc04984ed016e0164008807b016e00dc08580b7136e3c7a04bc4e126e219ec019846f01923d3c25c921d2b02198405781210162449404b410b80ee13b405b80590126004207cc54b01f102de66680b681f327b41cd40b7a93a02dc4db84ed00d2042c00084b908f602d4099828f01f20042099c47b243a449462b84b909da05c4034810b000218cc05a819f0f120a3c318806f044e00441d3837500ee3d240c08f0c81f301dc7af40b793be042c4db84ed000202dc6c5949d23a613b4085800116e21d048bb8fd521f604cc06e8915123102de08589b709da05c403480011b1612e493e91df293a03ec23d859d27c624fc0b3921d016a00bc16282b7016e1e244f6871f07ce36842f881a501f2398a0d2c4650e8212a4261842909ea26040c08e572032160c88740f9885200047af8feb222203e482b419d8eb607aa0ccd23724e20d44b02419186aa092c35c891b1966018411d410b936e042a0c6c07b00ee3c0c7659187023e3b7a0c5c18b0211042e085818580d200da085c17b031a042c8ea8f61231e10a4014807700f200448ac928b1b16527482c8fed0536444a085c18d02f613b40c28f2f021601649458d8b285252747738ed51ebe0bdc0b289630317598406e410b802201ec78f94a7293a49f47af82f7047e1adc0e48165021626e4487847b224a113476a418582f606340c5818509da01640c8928b24fa5274160823f0fd2406435b827706aa08ec48e896d0f2d06460bd818b030a49f411f80c2830b13b402c9429293a474c0c290fa831b38c40bd801100ee004403d8ccd1e3d062e0bd82b4830b09dc0c2418188ca06720bdc46f243a4dccac04173a97a0d3a0b7d4dd2bd6033a04cc5f92e29014e098916900a6124c04c416989da1324262809e82bf162c10b84e70c0608340d2937d0d8105060a08ed882bb3e347c0831b1ef9056e13c8f6881a7160c20840398072138c4f4834f01a60cc40f241138eb6105c1bf811329aa0d2416887df04160c4cba141419d920c6c766408dab9e0a4a01dc08d007504a60e4824927a20084a2e41278492092c3f4411785c2245406e41158f72306c41941118902172a046c1390b22023425e84df0a92180ca55952b26fa52cc0c0403b897a137c2a4858b04ba08a40728193267a0f9c01d817b0646386a085c25302210396301957a81931f5406440db8072138c4f4943d2d4650940b7810b03c1033627687290e8a002a05cc02d04260454023407f89ce00b425f94a91f764e1402a82ad0516517c4e28211031901660028e3100b1017e10f864d00424fc4b308dc880b30014a15805f000a01643b5836f24f9017e00289b700b201f4000800501f611ec313805f109e1394158921d01b6019c31992a1082a1f7c9b3872680bf016403e81ed000b017c03f80b900021b24002945100be4e1c25f952725124cac9cd805500ae197c08e823f035a129c9c3802d01f640dc023845f043a0afc0c88fac817b5b4c02340b9800a4afc02f807e8153201c8ab404182460564043953d134651d2002c05f00fe4e1c00286c900be12fca939191251e015c78f865f047e277c15e4005800a01640c5807c800b4e1c02f915700b20104054805f0cbe01f40b187291c821ae41258b8b24de001401189b51f5a49c409480bc8083017c8ab80a901ca017c78f84c9094e016439490d502ee4a0c4c184f50be2257c91b8965122600940208b8b0916192c32f807d02c602e47d682e9089a0334006821d25ae00c40178e4126de03ec4d781c5029e047409581052049039602f89df038d02a61e9805fa70e017a04ad66322f5017e04a80e528a2057c02f8e79207646d42c180a921de4a24b5d96e7038624f412a40a980be03940af903b015246449cd916b06c23f2a054c09501ca514402f91b5098a057c81d8583127a0894139405f81ca057ca28809500b21ca40038e61000212fc8c8939b00aa015c08e823f022e25740dc80a9094e109c093917700be4392093c2dd0592410c2c181d481cb277c072411b88fe3cba072c09503e60254233811b00024a24072411b81720254233811b00f2008c62c82f4823701e476a40e580f20bf205cd28f092a123c02c876b1956039204ac05900fa218c8d5809528a2))) (q (ReplayFast.packedGroup 6 0x27a037c65f0152236a035c5910215001e00384ed00d64afc04880cd013201bc03b83670952119cb62898112c25594011807700f649fc765406f800e01ac04c806f09da024495f84ed00b2023477c84c5084e12a4af1827c811b0234af184ed00b202b40508b8680df02642628091019a13b495f8467015e17d403b806f00f63c0a057c08d09da016412084bd09da016405680a105b22e1a056c4ed00b249fc0a040a18142027e8c381de813313b495f8091013201dc276803700f6027a04cc4ed00b22e22048c0ad09da4afc0489279097a02bc04c80d1016626140b340b3a4f212f405940d1a4f212f404c84c508ce1d0425480b301da13d44c09349016d02ce7c480771da902663a080988163319400840afa4f212f4057409188ce1d0405684ed257e00dc21180b1098a024407780b301a22614076806f0fd103be262864b08ce1d0425484ed0046559494189832d8a13d400880b3045a3be4102847503d205f45de40b3aa72055a048c0b1098a119c3a080ad09da4afc04880b301a203b4037815c81db17d48ba801081a3131423387411f3a3e242fa806e81670d8c2628427095200dc25e918724fe015413182ea8123119c3a084a90122008cab2928313065b140bc87410952119c01195652506260cb628965137a0d8c325918703be028406840b1815a0a54185824d00ee41b2057cf5d00ee42ea056c0af2b5e4e1c27692bf09521d0423380ad0456501c12b82ed2cb2047405880fb242a005429b81f70f820bfc9aa93d512ea27d44c089612aca008c7de40b18e82131421384a9016232447bc40ad8c96119c3a080af098a56bc01b8423016605ac077813d27a6004c16180ad038a1fa42f8806e802703bc9c9920f0ac2004c078944a815b03bc11782c3015902cead78157270e060c1858f9c8163008cab28965137a02da057d5af04724e1c14a804309da4afc01b80af0456095c176965925ae03ec00a8031005e14dc0fb8bed0f820bfc33192e70d72092c18a830f26aa1e349db8b8b135e0e541c280231fe102be23395af04724e1c18d910e815b06f416283351a424d3c5c1836919f5026632584670952008c21d928318ca260cb62801080df12a48cd406b80d601bcb5d801989da0a5402c801880df13b414a8059057101ae003803700d601bc89a87410131026e14081d2813301a40579407023a01a404d8257045600dcad7971305da596496b845f002a14dc0fb87c105fe4d549ea80b1015a45aa037c06b095200dc9c384bd24f2033489b907700de5aec12f406fa70e00dc83b81c72d8a26048c3927f046d01ae04c803700de02cc83b8169072201dc78c96bb038e01aa059c09900de01a405740b1806e0f048dd406f93be02c401b84ed000a01a403780372342060487740b1806e13b400295af078246ec2419399027a02c204cc4bd270e010c01b84ed230e49fc02a814b0132033483b8e35219e3e9c32f80770c9a0e2c78c812d067a1daa04cc4bd00aa052c08e8057047e49fc8c3938700d20262057c03702b63cf2056c4a909ea260401b8f3d032240ea04dc037098a132479f40998d72026a049d40704ae13f200cc07b0031009e01b9134803300dc107400789da00640568027000e23342768059002201ec14f408d89da01646a54027803202b4013406b806e0702013c4ed00b200dc84d807b22690066056811701262334a03811d04ae08ac2138069095200dc01380912cb2261407b921f0032004490a806b05f2005433181f70c5a1e349db80b306be01dc6d38da31e923cbc77384c306aa12341258c3d03b230ea013c8cd08ce49e4249848f04ae501c11580690952023400880771e923b543a084c3004655944b2895f250626844b48983013213d47b185f1004e0674206830518320b2a013c0691b520a54021814d09fa009c90a80ed01fa1574057832902ea179a013c8cd00d23d246d482950086009c018802f299e104c1d18f60811b2334233825724f208ac14a804300d212a401b95af01f6183c96b937f002a009c0188537242607dc31f94331b420b2c3e08bed029e09ac04686632d1a15e408993b70a7a063c7b182890709063e264806511ae23644b0896d0876113c0118fd482f33e243a0864b00461ae4125938e8127233408b8069015a024c03b830b1e19059e84680771e5d057617b807720d5045e056811700d200dc79e8e79280e047412b822b052a010c46691a100ee426cad782ed0c1e4b5c8b5903b242636841658191029e09ac038415b80ee426a090c2e91981045e01b8295008601a40568e791e7a120c03b909b012656bc01980b101de04f49528332816300dc877916b022e3f2a056d387015a02c425e81b30d6a13b493f805700aa08fc0a582690242001c5c5802302823b1c03d8eca828301dc03c8f7e824312f402a814b023a015c11f927f230e06cc35a858b04fe12a401b812120ee37b4843801100f20bbc0198ef31bce05e4a1f952527065abc05c90a3017a520c0dd870d0c0e4772090c03700f601dc7d3865f203e3c641aa808705c502c60569387097a54e493f92790366015c35a823f0162048403b806908ce2e2c0118140824306cc35a84671716008c0ae40b1897a015c11f81b30d6a461ca9c8055023a49e493f8069013700dc09080771e0e3ca40588ee11d9e0d540438021039208f448e891f11d2) (q (ReplayFast.packedGroup 6 0x594a10fc21f0225017e122805e8523080c0ba80cd00120ddc09f428b8496201c942428983ba03440ab83770331037e35c864b004a09240e480df271d0a160e480d084ff425c844808320cd09f68c1896524ce40b2099c15102650216042938881730e9405c4027804a009a03fd4a700fd025e81e80968027118c009427b899a0c32120c8fb0001076e12081da84f354d40004273a47e0002131c7550001097e25b828484bb135413d4255a60221643fb85aa849b07a40e042418962000211ec07503b104ce0aa8132846f13341d7423180ea03ea10cc247043108b626a872b049209ea114c4ab01a50896004831b01b9086e68a953901ba461c93f800903be0a6c0c1421983920e6210ac0f11336056a002c0050681084e002833a84230014148420f800a4cc200dc005003508360028e0c840f00145f04203800a47c20ffc0051d390026002800883fb001485b41f3800a44220f6c005239507ae00291ea83cb00148f941e1800a42d20eec0051fc50766002913283af00148a841d5800a452a0e9c0051c79072e00291e4838f001474d41c5800a47a20e1c00523c5070600290b2837f00148d741bd800a467a0ddc005235506e600291ac835b001484c41ab800a3cea0d2c0051f91066e0028e74833300147f04191800a3f920c7c0051fbd06360028dc2830700147c34181800a3eaa0bcc005236105d600291ec82df00148f34169800a45320b3c00520f5057600290b082b7001481c4157800a3dda0a4c0051dc90506002904e827f0014828413d800a405a099c005209904be002904a825b00148114121800a473208bc0051fa5044e00290f8821700148e340fb800a44fa078c00521d903be002910681db001486940dd800a41a206dc005220903460028f9a819b001488540c9800a3b4a061c0051eb102ce0028ef6816300147aa40af800a3c2a056c0051ea502660028f46812300147ab408f800a3c7203dc83f025d01de26f858b03250136259923125560b14adf4039800a5274a148e31220a4794004864d031500de7c18ef320ca062c843402b8e6e03aa013c64f043e26cc21e401984e248a2009c64b0956279a008c00500b241ea003ced529623b9a002c019000a004c013807b09da01a402c80070d922fd40008e0b0022138c25f805500fe036c10c402789da01a4003800122b1004e002801300f613b4034805906d9004e0028069004e119c253801909da001c0008e6124fe524c86d80131f66197c327896512260372002c019000a13b40038001294e01640478f24804f006400284ed000e000401b8f4300d20164099401989da006414a8059005613b400c829500b2009c03d80051df10066013801909da001c0008037294e016401c8e6100fe5aec0e384ed00b20e442539683130225840bb90d48073001ca538027000a3c7a013c4ed004e01a402c802b004e01a400c80372d76071c00384bb00ae08fc03494930cbe461c93f84a7098e1aec01c864f02ee07244b2926124ce0ba44b18f70807313b403480592d76004400384bb00aa0474a498057017208fc32f918724fe398425384270d922fd40008e111f26403c1aa941b0292435c2c0815f042e149c41186e10185009e00c802700f613b414a8059000e004401c945b028e013201cc4ed052a01640028467000e524c77884a71dda0c7c93f8ec6804f001c25d8091000e529ca49865f000a4e1c777927f0319006603b801900d200e403d801900d201dc01340198032026203bd38700ee00ac00c8077a70e00140038037015e0264034949300ee49fc8c3865f040e3e9c08f901e813300140038037294e3c6201cc4ed00b2001400386c917ea000401b80111bda3bcc03f84bf00ee00e406d80548123099402b404d806611d4064800704ca1b245fa84ed000230e4af582f10932126c1d0865d0cae2d94340971f0a8e05bc3cc819b10320134acc8553299601f2002c00500ef4a24003400580ee001203cc2210435004e0bb90da800b004c00280b100f2017409f407989da001c000807901220264003949300ba13b45c380ad230e266c0ef407980f241fa058d4a7000d004e46680128107193c0c5401380220016003803709da529c002400789da001c05992bf00260a5402c81be802713b405992bf000e004c05880b309da4afc0668007010634547af409b859e026c16a40cd80ee004a041c01309da02cc95f8007010602c603b8f228107004c27680b3257e001c04180770161020e27680b3257e001c04180071cc613b405992bf006e01dc0ff8f5f05d212f402b823f0392119c16f40b1aa723d7a041c0771ebe49fc76c4013819a004c04196e70161020e06680130126020c23a80108107501c08e809308be49e412b8007045613b405992bf094e0bb4b2c8c6525ae005429b81f70c7e1f0497382cb04d612f47af9057052e474c0438023246a10ec8fb895f0c1e020a009c0cd000e004ca9c95af2179004e0668013000e398c0598037002241bc23a917508462d640708f8d08ce0482009c0070166119c9c38e63094e4444327817712ca244c0e4824701ba4eec7f5821d02d604f400940cd800e13b402c9080816700dc00384ed01660a5402c95ca816700dc00395bb040502be01b907700d23bca054c75b082620ac45f406b897a01aa050c4bd05b1026603c9082812301e4830408d8b06) (ReplayFast.packedGroup 6 0x2d2039c00b005e014423b84db2ca648ccb248073139e48c404b8565009e07c4134407380e640f412f4097826e4e9a045c9b702b900be0059497005e0004005828f0972025ca42402f8102003c00589bb0a62148c23d921d097200040b8949d199a315c02a8303001202d495080670f1218d411380d5061e0a041d392f906ea18ac2be808b01ce00ba045c10d28820daa040c9b70015014e00081be8037058402c400b8036058400d80590002002c00d93872b5e0024b2c816b08be0ab40e5401b80a6020400d80e100ea037c89a4081801600fc029c01b0016012693f81ba8037006c27280490002098c2588c688093006c0249551001624840074049801600fc00d892100a6072c005803f124205740058049124200fc4c280090e521d6c15a812f038a0fc412580b7129e07ba024c00b130a139446682ab007e248414a8043010203d404d804881030024306883700df0ad409781c50e7e0d5468240538036002c2cb813122da022c08c8053119a01ba029c4e5119a014a037c597026245b4045811901ee081490f940728960d6c15d831104b1014e02a8205092a0d6ca33878d1e4d006e04080df003612cc005803f09b611f407b93a7246256749268fc1036257bc03e805d0016014c0be84b3231200fc037805d02fa42ec853908d03d2118c05d8bc080df14e403a806e8037037c00d80d301d2079421384ab001a00440e081df09a6160c35c824504da4f9c9ef88d713dd03a6005805d00a5039e15a81ca803701740058053130a006c0e581c30956002c4c28009084e134c648812e8137095c04d40dfa4fe002e0058081aa660002022d539001100ce311935c801700cc005808101be0114070c4db1886058484d40df808a005403a9134810300cc0058081008b011402c8286819f01d40d64045837a00a421481a5008a06ea04dc22b0135011668a9539230e03c4004829b02b5002e005801501020114054cfad02c2027e03a8f88808b002c0408015008a01f68ab806b82c201d485e4045801600cc0408015008a0584011907d00c6429a022c023096611f491e8729052648c411f864b08c62f3a00ac4db1885002e019801500160164007c15d001b01d40ea400b80b2034c02c821300b2008c04f800f0c96008c00580a1001201f407d8113043e0a9a005c00f014208c40228619008a218c0058729001202a403a81250c96008c25580ed02d20ba40aa846302ee5a249c7926112be2004245800d246e01ac082812c801f008c02c800f013f004403181e2801f578c0048023001e08c403ec1b30d8612f413a858b09ca092c301937d00ea1d8c03e93111ba9003eaf180090956461c03a8169001e04b203ec6b90c96118c942404580b2017403e841f0442002c8c3813302fa1cfc5da40158066011400a81cb0956036c085806188c6037a024c0090216118c156402f8c560dd464680611795005602281cb031e00cc00a810b24f21294325822b005e08140ce96e70052008c213815d025e071435c8463010e054439f843b271e257c46a88c30466555a017d2790046124c25280090126117c325843b12be25a4a9b853d2e6a071435c828a802b00cc08582950086095c93c8023094a501c1158049013e5c4cb7392d708be002400a802f0a6e07dc31f87c10876198c07389650f12088c4de8729016d027e267815d084e070c141812e8093008c93c8495094a123c17682050012024c22f864b087625944af89bd11aa25a4228866f038605740aa955727f202da022c427006601140ee81ed1a2a461ca9c802903e60a7c0a04045852a010c2558045031a345425e9387230e54e4068818302ae0024328835505120e740d9827510021b0c16b40458066345401184ab052a010c211864b008a13942c5860326fa12f40d9953900ae09d435a86c3001208fc98893b510024a1407489c6808b345432584ab00ba4e1c8c3953902fa002401e82e903ca2e9407095d505f6117c5ab833f044a06845d8403d81de003c09e4033ab3a027c2248207084601240df80f10c9a277c0d6823d08ea00f44ef8045051e00cc0e782b3019d0126211804906990796099824c81f304940f340a984a208d40764049808a152c29e84e108ea571c01e828f119a00cc1508449040e0adc0ee81eb13be134c07c9507009207842af80a903ca17dc2e48141230e072a15bc64b056e11d401e828f039e277c2248207019f01142a584e108ea571c01e828f119a00cc15080f9003e541c02480cf0abe0814054800906ea20dc15a8d66856f11d401e828f039e011401982b3a30e0aca04fd59d18ca016404f8287847a06b204fc0590426016404f80d383c2031e03a8286813f2334255842700b21ae415b815d0022070406395e304da134c00480d3013d0ade35c84ab084e01d40ea8169230e134ca0d812c80e7000426d84b104c61af44ea832500e506ce25e81b2856b201c0e242b18c96193407842ad83760c6c06d400f86aa160c12584d3010e048c99c848d1206003c5fc42a7849e07246e49661277d0a9625e81fd09b2162c0c986b524621664799823f08be1ca4a5d429f85360022112c1e11a2a54e4112429d80ea44ea13cc6bd000212c426d827903250a6635e80010962136c0c993a704f3167c13c422385a20b541408222852f01d40eb429380ea450212fc6bd0002136c1318d5104be)))) (q (q (ReplayFast.packedGroup 6 0x8a47c0405b82964e9a026c18f009a02a2005c00b00b63eb4026c18f2b3e3e74002802f009a3fb2040c72d04b9016e02d800ba70e002c2db80050d92060c04f8107008b0204022409f8426002e017800b2b3e4f0caf9816d013e04647d9416d9f4e01d47c1409f8016567c04f811f800a48c4ace823f1ac63ea204fc00500164f0caf1809f00ea45fc6b18f84801757cc005811f029a3e4c0b080751ef9047e005811f029b48c4163975e80c30014255802f22fe01847ed411f824e00bc0a6811f1f65053608f8141800a12ac8bf97091f51049e0938073800a00bc0398fce824f57cc7cb41079a2a063a04fc00504a201d47c0400b8016027c083805a823f01d4042410782964e1c9d380c780ea060a04fc00b013e063c3828fac813f002c0a59539274e0602005c005005e002c0048fbd1f8657cc7db84ab013e197cacf87e922fe5c247dc409f9f7a01d49c38f808017002c04f80c7020e042625e8109023e4e1c7be411fab3e4f0c7bf41078016031c04f84bd0b6e041c084c18124f20342083c187005e0174073959f1f66461c146861702fa09dc07e40e7800a00bc7c98fa32be645fc0938f971ac63e62063c09f00ea4e1c14a85b7005e01747c78271230e0a340be81e91725027e0c78f9d2b3e3eb402dc0c7013d002e005805b1f12031e0b0818e810b00bc04281611f1d0216af984d3000a4e1c8c38f8303be160c0c4405b800a07442db86c900ba4e1c4db8f83230e19440be81e908462ec2005c07500b600140058fad031e0136026822d1fa9016e00281d10b6e1b2402d8081a30e0a2202dc005001657cc02d8073a2fe08b47e3405b800a1944af98155030e07442db86c900ba108c5d8918702f9002e002802f03223fb4af9917f1f9e3f6c2558060800b02040058617000900c6af984b310461d7c8a4958d0a0612641da94cb2cd6159c02d4005800a002c01880812be6031c09c8073292602140c3805d2462529caa8847d051a05f4282875f0dd2088420f8b9d01ce03f65c9819718d9039e02e864f134d031e9d3800a80e70204018827900e502160408031000a0a64a539387230e464493f81df010a424c84183611f1d0216040800b270e5674918823f24fe00c48c8800503a257cc30b847d0a0a1ca412e827f1f090206018800b000a0204a5381612b3a41f40358237214d020603a802f0062002c00294a72aa256748c8915922aa450432f815500f901ae01790be806300c4040915700d6002a040c08122fe002a040c00b0c2e00c400281d100ba02049d3955108fa05848c3927f023a052c083915d210240a40be81e91f6255c4731808711fe0ba44748ba3034636e2040c00b01020584017838d001609c403a93a72aa2461c93f811d2186077cb1e8f8c8103002c0b0902e8063002c259974500160584017800b007e001401891f724063fbcaf99539237a020c7314031805e00c485e91fd02aa002c002804d0e0a474c731807d80520862018c00b08fa002c30b85052e8e314caf9800503a2108c8bf802f24620086162800f8096013c01880fd01ce1a14602400b800a002ca538021001e0106a5380588057524c0044021a8c2529c01781430296051c09c80090042084c03a81d7023e04b2010c14b001204e40a38143023a529c0c181df00420ba41d58166801700bc10181cb000a4e1c0f0800b03d6031ca9c927f230e00240a681dc8017072c4db81bf270e078446681ed0052002c0049539018d002e0e5892103ba00140128427039200bc1018109048e0a6c48e8399028223140a7813901090016002800b2512072c25e805700160014944802b03c2095c063402b80160014944808080170014944800b2b3e01f49e1959d205e4512005d59f00fa4f0c03e927f230e4e9c08e802f2aa2002c8b190291f6245bc8ae400b80ea430c8638f8d1aea077a002c00b2aa20012005c00b000b07cc06d9387294e0012005c04100164444015938720dd00ae02086590017002caf9800b21aa05b4312802a8017002c86a8161005701d4835400b801600ac86d938700ea41c2015c1a1270e56748339065005641820d0c00b0c2e01740c3918708fa46440be8505051a1d7c110841f0342055413b8b92834301d486b4041807e00bca53911b1f42444488b95390fd20584837918701be406c88e85f70081067e11691a8833b19341c5418d879e17940bbc5950fea064a0b6c47702d905c62138429212d05ae13b8706829b266c0a0401380261c1a099d3c10475024e102809282630a5400d411980ea3e3a070d5d308fa185c29796ed0a0a314c9d780e0821b38ac72495c8820b17dc5cc40f5805e42b2074c00b2141039e95d856b01c312bc2d540df88fa5d1a06ac00b02f1034e22a89d329e201da05ac22d0215026e0c880d1046e045a033c1b92d56056a017c00b005e380c0008067005e02069c381ca80df4e6402c4067805e0164005802f285602040058171005e002cad78009293a49f425c809b000211ec66c859d088602d411782c500ce306c9508789272a0d7c1d3806e813700bc945800a805f00bc00582010016022c04d800b136e003204dc00b005e026c25684770eba353204dc00b013602de23d89b7224a315a04dc00b005e000423d949d097218cc0cf4073a7ba002a017c073001600bc72e84772be612b426d93a704820534af38633065a) (q (ReplayFast.packedGroup 6 0x36005927f001600fc72e800d000a00bc8ac9135246245d401e400d8016525c0068075052a006c005927f02b9003600595e9001a006403a909a803349fc005400d801657a4006801900ea01aa00cc0e10015003600284ab084e12cc00584d30d6e1cc4006814729ba185c009c52f047e539a006c271001657a400280752b3a004c853400b8032461c00c800d001600dcaf98161274e567408e80610b0655c447f890525060194011804500de01cc03a80f480e7008c00284ab2a7d01be00284ab005e54fc8a34065801a4e9c08e800b006e0064af9816100ba0184043959d005e019489889a724690196032807501d1019603a827100c901860ef806100ea407a030d231047e567403a8005005e232c8104045800a109c25586c6806f003406f80368073050c31085692a2100de00c800d0b6e0014364805d007200dc21980452b3e461c0be81e900c2185c3258423178a069c0a68bb080c3001435c803903be07a40068019008a54e4acf8295001600dc01180050956109c269802f00de4604b40909312ea082408e89b512be185c39686510201011600580370046001425584270072006400684d300c21adc022861700f2236c396807303d2077c037918112f2197c08e89b512be578c071810080f3011400280610d6e00dc255842700720064269873104e201e49ce89c1011a25ca03cc045000a018435b80370956109c01c8019001a002c269805b12ea01cc0f4806e80e7461c00c4045801a4e9c0308039003200340a5841f0c2e0112030c039003200342db805d00c2055403988db0c2e17dc91893a7230e57bc0a5807880e701d4030c061006e00e4002802f2106432c838874701e50186030800d09660154002802f0032578c01c9093006e12ac21384d3023a04e464881de80c300e400c95e3083e003400585b700ba0554110807511b6197c30b85f7024a2ebca2b8b7a806f00dc03040458b6e0014017822100ea236c32f883f100e17dc68e93011a3500de01b8039003200342db802f00ba567c30b95f3230e43dc83290f502fa0112030c06100e6003201bc03700325d7c006403780720064006800b000a00bc36487290ed254e401b95f3000a00bc85091c5033a45c201bc00d0032001401786c90ed254e40e880390b6e017430b95f322fe461c0be807d008a2fdc01b407d833e0012022c155005e0112039d3a7001a0064af980390016134c08e813900e6236c83b8105203d01ce01c800d001609c403a959d00cb077cb1e909680c300e40178061053a4282030c0192be6003201cd387003300340b0801900c200e400685b7000a00bc364806b20fa430435b873104e220fc9ce89c92b3a237c8539231274e555caf781e9026e20dc84680bb07de34e4b0b8c76803300e4006801902c201aa00cc0610072003403280052b3a058483e8019214d0196006862302c2003401c959d00c2134c002802f00ba41f48538271005219d43838463051a270c4e4909b12da237cb29845300ca57142df8c8880c30034acf8039000a037c0b092312b3a01ac83590c1047e02048534039801a00e406f800d0072002c030959f000a00bc88992010e0a463c39f819c80c3003401c959f052a48c4382823f2b3a00140309115045a475a030c15509a600142fb883f0e5a01841f88807111a2814501934912f6044436c4061841209748bb403d847e358c8a04039805e00e403a915880730034ace8005007223744d0807502d6450201cc15500ea2dac8a0400d807200f40ae8061037601cc0fd80b7001901ce01e8061037600e40ae807300ea52740ea4073801200f403081bb007205740aa802f02de036c0bd807d02150186002802f007a05bc35b803902ba002c26984270956506c0978023000a00bc0b7807503aa08140048061010a036a030c005095600bc0b7809318ca117c085864b2ecd00f60028061097a00e4005802f007a07f435b80a50012461403940a5abc654e406e949b002100f625e82d90b6e00bc01e8297000a00bc3648d15230e0a4201ec00b0012001403084ab084e134c2db86b72836027c03a80a51a2a461c01e40a5897a4614096409f800a0024042c651031501ce00284ab084e134c2db81e500df077c07c918080c3018401c89b7050d018600589b701aa3454a9c9187042a002201cd3870262018400584d3000a00bc0ea816f025e1adc0ac95af13be00240858123007210a40dd84ab2301018600d806100de16dc9c382ed00e64e1c17680db038a04ac002802f10020ad4004825b08160ef41dc834504920e12039c0db000a00bca02816e80df4e1c94581ba80c304ac037404d805212ac01194cf0c96118ca0940458bee16dc3b692a726020edc5d780a510fa2f22005c04d005e0214022800b2b3e57cc7d9811f1f4d002e0228085009a00bc0058f931f6657cc0a08fa680170114042804d000a027c255800b021201848bf81612e123e12005c04d008a021400585b702aa01ca04fd5f3024d01ce0c3953900ba461c073817d013e57cc039409f800a1b2421986510846069c30b8bc4808b021402685b7000a1b240c0809f270e01140c1409f810a060468a804c810b0134005802f010a06440b093a71f1e052c1f68fc2810b0a54042801b018d0216026938704e2001435b804d0016134c1548075010a3df4af9917f230e578c7c1817103be) (ReplayFast.packedGroup 6 0x2bc30193b50206099428c809d184d00e6002919100120004061802f00b202cc047813512420524b5580b0806f00dc058402f800a00bc064800524fe02b2017c005007202bca53809100760024129802f05d2049405691870292021c1aa81c9189654b201dc00504b630e40564039800a34540564037919a026201ac9b7035500be00280b3270e0014056401b802205ba00cc0190021004e00897730026006639493068027166400988db003220f40028f210036461c76f817d000a26dc78c842700363bbc30e84d1005e3c8c35b84ab28360384765402f800a0b943af8f1b08c634fa00cd1870026236c0b080051dbe3bbc0be80051e42054c26886fb136e3c64213801917ba2f0c3af8f230d6e12ac325846328362f5478d810d1d95006600289b71e323c840a985830c3a00647658023296223fc47e88e9133e173c29e84731e3600bc2ba857d0a320364a31402f912e118c5df40198c3a14bcabc889707f6565c24c8d928027001479084d1095e1bec431883f0036185c77785f7230e05f476f8153020a2f34765852f04a900460058011000a3c7c0ea8e4100865512008c00500d20044a538f5e8023001403480ad01be3d8c396959f000a01a405680df1ec6058477c82f7007e1c1476a8f2f02ca0e2a005c00b0022004c0e592892d76036c11b810a8027004401684dd284a56dc37d8019002600a60b1800c80330a540534013aa8a0046002800b015a3d7c944959d1e1a08dc7a4400b80161bec00892312b3a08fc00c8013003a426c6b190a6803b4ef401693a703520d2c0234019800a058477c4013ac9a37ec752400b800a1bec00892312b3a08fc005801900263d2200cc47d0031002e0c280050df60044ace800b2ca65714364829524621da40c38f490cea0a3400e826f1152030464481a718e100760028675047e0a5437d828d04de08dc13d8c9d1e1a270413081f512363cbc62e83712a2500661a593d6801700140058011001a32bc7b1400b8df60044398800b003a006441f800d000a00440c3886300320fcc14a9231274e57bc699956b26022ed46988153032a025c773401d8766004200cc005001a3d72009cd631e79002e39880130a2600140058f5c80271bec2db85f700f5004600286c9015a4afc0c281ba801b137427c400b89ba1682002c005001a0a5400d800b00ea0572005c00d052a006c002800b2aa201d485d4005801a0a5400c8059003200144db80cf001900160089551270e00140098011005e01740f18df30075001600e80a1001200140d7800c803b004400e9551005e00da00ec00d000a00444908295005e00640c8802300b201d41524019aaa200460068295001600bc008801b00ea4312008c00b0022006402d823880330044af9800d052a002c00c801b00ea427200cc00d000a09440098011000a003414a800b1ac645fc00d90a8802701d40064011801a0a54005805900ea0702006c005003a0044005800d003205a4af991370956109c30b84bd0d6e135439580291f5e051c00994dc805300740058011001a00640b495f3226e0014ace804d2285007600286c9001a007429580292b3e108c8bf8617097a00bc02a923108fa037cbaf85a3004100a6006801d0a5614bc28c8011097a0064005800503720664255864b004610fc4b289bd2dfe08fc02b401d8022003425e800b005e01749c389b7008649e4a9c805724fe461c11c817d0052185c23e80df2ebe0534629801d04aa0aec16285ab29024a8c1f440298022006400581b901de020c0cc4011808a003401a8011136e0762008c035002203b40068603000a0064014812d29be146413e4029800a00d400880ed001a24840c08039005210a400c8087025100460068921006a060401c95e300120044092803d025a054400c800500ba08446598070807b461c0064035806a00e42248019001a001401786c90e5619d43b3803d00ca01842118d772dea1a1493b9387073e0c4416995390839018600684bd000a1b2429595732a7204549da4035801a12f493c8039005200344908019000a019401a80d100c226dc07840618956008c2319750806b00e4032800d0b1600d44908009003200141298061136e358c0d24065801a001431f80cb05610186004818b003100f668a800c8073018401c800d0b16180c49084bd000a00bc36480652a7213645d58599032601ac2a7803d28f501ae0c6819280cb003408b8065136e06f2032c00d097a006493c9539013e044a01cc00d0b16180c25e802f00ba137c2a480e500ee05dc1e78043007600e40694061801a00bc02e8763008a03ec02c803a808b52b4006403d836a5dba00cc00b005e00640eb955122bd0066006801922fe006400684bd001600bc02e804302ea180c2c584df007601dc2a480e501a600e40bb83ce803300340058005005e00640ba91db2be654e4acf91bf04724464231831a8033003401789212aa206440908019006f26dc0bc4019805210a400284ab08c6008c325843b12be48dc4b29267000a00bc9c3821b230e54e409f80a300110036005802f001a05bcaa891f8801b002c002800d096600648aa959d24f24744116910e80335544006c1d5001a036c00581c3000a233405a400d801a042ca4e81bb006e0012006c00b119a070a005c00b292e00340058005005e00640b781bb22ea042c01bc72b01d5))) (q (ReplayFast.packedGroup 6 0x6400680952d56398a00ac42700c6023405380ad0956160cb544013805e11f400a802f0026022201dc03b0016030a01dc02f0032005403b4039802a00ba018d4ad005d00ae00e8098805313740c94021800e078a008c011010500760b0800880371e2c00bc01709b61d9200bc163279a0c5c3c888610c4a188c01480c7007600e4022883f02c6010c00b83f300410036005801900d50026018805880074a2400d8001001a0024001801d008200d40fe81df01ba008c4b182e9123a23a41808519006d0076001801b000200340048183034a0644142815701a2258c123891d121e007492b8180803b51640c740038006002200dc001230e006a006c18500150026004802b00165dcc004c009003a002c91886e10019007600e8009a322002200ed533097e002c26e8193001613749c593a7294e00b49c2801d00fe043c0b9400b801600f4029923104ca099c02494a7011202b40308083230e0d8405340538092002c041927f011d01260059533007b0004040400ba94e002a018c069005d002e00f802f02c200f4005802f230e00f437d959d04ca099caa8861702fa00c420f804900ba08dc03240498df60a34110826f01f900f6017847d0025008639d8d32803300bc01e8021005e55440b0847d003e08fc9d3959d0022004c09c814b0032015c024864b00e101263258049013100660178011188613049d38139028e11f401080132aa2007c11f959d0032028404880b3016210a425585832491006601793a7002204e423e80192aa2058400f823f2b3a1adc02b805f00a602646b1806480bf01c403a80231709015e0548d630149014e01793a70022052c010847d0032004c00f823f0d6e52c448189bd0dae12ac024d6ab00f90086017847d0df6567400f86c904ae5d1c21180110c2e5d7c6298020807b57cc008401fa46200ba003c187000600240179191257e001a001c003003e00f40178037030e39842958034807b00bc016806906c603b4121927f230e12f4068813d041e015c1aa808704d20004066826f0d765aac6e98b9501dd00962998036803f000c06d802f030e3984003c1850069000e00380030a5e00da001c02f005a06dc0178187000e26dc01a92bf000200941b181d1006e0abc296852100d2461c8f096bb250e083c2d280b9047e00f4174800307da075c0e9812d0d82266c10b8168800714640168cb70346065c5af8003174215a447680ab27ae244c00f821d017d00f60178187136e00d495f800100d2026c0c04007805e071c00d81ff00024afc9ac8006806b06ec00380f1006a05e401b81ad03362dbc05b95e3097a002493c81d9005a461c03385271f765abc2b480bc806b001c01a80f0800f01240d2800703b200f402986b9016e5494135805e807b074401e400780d202da002c005000d032e002811a81930014b0f40c7800a36aa062c0051ebd030e0028f408183001477e40bb800a3c7a05bc005035502d60028ed48167001476b40b1800a3b12057c0051d8d02b60028f348153001477040a7800a3baa052c0051dc5028e0028f2e81430014768409f800a3d2204ec0051ddd02660028ef2812b00147744093800a3d8a048c0051d9d023e0028eda811b00147b34089800a3c92042c0051dfd020e0028f6081030014061407d800a3ca203dc0051de101e60028ef880ef00147a14075800a3d2a039c0051df501c60028f3e80df00147ae406b800a3d92032c0051de9018e0028f6880c30014789405d800a3bb202ac0051e1901360028f3c808f00146d44045800a36ca01dc0051b6100e60028d8e806f00e400d80370072011c066802f00764afc03480ed00b203748c88009230e011409e96ab01dd011e017803b257e4644004803900d2011c0eb804d24fe461c0228181025a266c0b4404d8072006a023c039003600bc01d92bf2322002403480590072011c0fe83ed097e015408e9287047e49fc8c38045032204fc0ba82e906aa0e1c7364047805e00ec95f9287047e072404a4045805a06dcac2815e807726ec017806900725aec0de8179006e00ec078403d82f203c401796bb037a01a401dc23703b100e601b802f137601a400092bf007209a402b84bd037500e601b89bb005e000495f80f1037e549413586b900d207640cd84e921164e0c01681b70072017c0d24039828a022201bc9bb005e01a473081d9251206fc02c81ad006e05e435b8039001209441f6803b23c2461c25e811d00ce08341378dd5026500ee0178e61037500e60178e6102f201a40ec9289037e066c01681b72bce123cb5d959b037a117c0e64037937600bc7308035806a578c0dd4035805e01a473081d9251206fc12286b92a4a09aca1f814f00b206b400481bb230e49fc0ad820f041a03fc0d2402f8076001401c8091005e023c02c80b3006a02b44db927f230e06ac0648149004652c40318036806b001401a802f011e00e40488743120626f49234035800a00e404884ab006a02b201dc0050072024431f864b1f4a06aa01cc0052322002400080c3005e023c01c81ab060e381ca05863f019202bc062966122f500e60028001005e0a3404780c304de0164059919100120fb405680390192008c092803b029204e42c883ad083e2dda01dc005024a0004061826f0d76090c25f83ed065e0d544a496ab2e02021c48f813305d202c447389011002) (q (ReplayFast.packedGroup 4 0x1200cd5b70009005e9c18004802b002c3b440138016059a008c02d0009003e0368004801b1374002400b80d20016005800501c200ba005c02f02c201e400884db08fa001407b800b096600fcaa884f9274e007c0628fc122d24624af781b102fa032c29c4005805e5544009800f001a01340378015013e00bc23e8273001a00bc0b0807908fa118c05a802309b60314255864b0876257c91b8005096645cc9d3801f09f2025c7e080bb2bde4bd406581f91a1d004eace802e801f003c006802f0026005426d80b52066148c2988047279e01e401796530c7e0144049847709b612b400584f9003e273c0c980c50e52159402781f127da01543c9838b012e028a00ac00d0021004e919802e801f005c017400d936e003c01797650076003c006802f0026187c060802f0c3e567ca9c917300ba01ec22f831a802700340178013003205840604013a70e0212007c00d0056003c017800d02c20272007c00d0016003c9c380c0801f0034005800f270e00c40578073002601ec35c918703be03e406492730b0626fa009c05b005d003e11f800f27ea030409d824f00f6578c02e400f847e4fd404e400d801600340178617095e54c423e8c532cae5d7c06f92312b3e0b14211800e801b002c017803b0062004c01c9187274e052c62184c1002a) (ReplayFast.packedGroup 3 0xe0004139800280030014000400788fa000600080038012007c001801d0012022c0038009803a12cc006801b274e004400c800508fa00bc0078023002e00cc0189575064e05fc087800a800b0034008801908fa00141058008801700a4005870d00290026008804a8007002401a40018002000a005c00d005a0012000c001001245d401040018012001c00080250069000601b8519003e00040fe801300161cdc33a802700560372005c0110c09001600582a3000900a601480048063035c002402faa8a0012016c1db000900ae730800480475094002401fa57e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43168 : (runProg 6 (evenMask 217) (s43168,get4 s43168 0) p43168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h46 h52 h68 h70 h85 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s43168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,Z7298,(R u1 Z3 1)⟩,⟨Z936,Z3886,(R Z7842 u46 46),Z936⟩,⟨Z1635,Z5370,Z1635,Z1635⟩,⟨(R (R Z2461 u44 44) u46 46),Z6332,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3279,Z7431,(R u8 (R Z377 u6 6) 8)⟩,⟨Z1183,Z4308,Z1183,Z1183⟩,⟨(R u37 Z1875 37),Z5548,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2642 u116 116),Z6560,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z621,Z3446,Z7537,Z621⟩,⟨Z1357,Z4568,Z1357,Z1357⟩,⟨(R Z2060 u72 72),Z5700,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2815,Z7081,Z2815,Z2815⟩⟩,⟨⟨Z774,Z3690,(R Z7706 u46 46),Z774⟩,⟨Z1518,Z5156,Z1518,Z1518⟩,⟨Z2276,Z5865,Z2276,Z2276⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3196,Z7334,(R u1 Z43 1)⟩,⟨(R Z1010 u4 4),Z4104,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1657,Z5413,Z1657,Z1657⟩,⟨Z2477,(R Z6378 u46 46),Z2477,Z2477⟩⟩,⟨⟨Z484,Z3300,Z7451,Z484⟩,⟨(R u8 Z1209 8),Z4376,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1901 101),Z5583,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2660 52),Z6612,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z674,Z3524,Z7633,Z674⟩,⟨(R u91 Z1389 91),Z4632,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2144 108),Z5739,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2855,Z7113,Z2855,Z2855⟩⟩,⟨⟨(R u8 Z794 8),Z3756,(R Z7735 u46 46),(R u8 Z794 8)⟩,⟨Z1538,Z5236,Z1538,Z1538⟩,⟨Z2361,Z6140,Z2361,Z2361⟩,⟨(R u57 Z2949 57),Z7212,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3232,Z7362,(R u68 Z176 68)⟩,⟨(R u21 Z1096 21),Z4172,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1760 u66 66),Z5461,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u52 Z2542 52),(R Z6472 u46 46),(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3316,(R Z7478 u46 46),(R u27 Z518 27)⟩,⟨Z1236,Z4440,Z1236,Z1236⟩,⟨Z1958,Z5611,Z1958,Z1958⟩,⟨(R u101 Z2734 101),Z6704,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u70 Z711 70),Z3579,(R Z7654 u46 46),(R u70 Z711 70)⟩,⟨(R u91 Z1422 91),Z4696,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2194 u44 44),Z5773,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u52 Z2871 52),Z7134,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z826,Z3820,Z7766,Z826⟩,⟨(R u27 Z1554 27),Z5275,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2392,Z6202,Z2392,Z2392⟩,⟨(R u121 Z2981 121),Z7245,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3263,Z7399,(R u8 Z308 8)⟩,⟨(R u70 Z1138 70),Z4244,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨Z2587,Z6516,Z2587,Z2587⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3392,Z7513,(R (R Z590 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4504,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1996 101),Z5649,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2783,Z7058,Z2783,Z2783⟩⟩,⟨⟨Z753,Z3633,Z7681,Z753⟩,⟨(R Z1499 u85 85),Z4988,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2260 108),Z5829,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2900,(R Z7161 u46 46),Z2900,Z2900⟩⟩,⟨⟨Z909,Z3862,Z7795,Z909⟩,⟨(R u91 Z1592 91),Z5327,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2425,Z6301,Z2425,Z2425⟩,⟨(R Z3100 u116 116),Z7267,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3179 u46 46),Z7304,(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z4056,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,Z5379,Z1642,Z1642⟩,⟨Z2465,Z6342,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z434 65),Z3283,Z7435,(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),Z4328,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1880 37),Z5567,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2648 52),Z6568,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R Z643 u5 5),Z3460,Z7543,(R Z643 u5 5)⟩,⟨(R u27 Z1372 27),Z4584,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2064,Z5711,Z2064,Z2064⟩,⟨Z2830,Z7086,Z2830,Z2830⟩⟩,⟨⟨Z778,Z3707,Z7711,Z778⟩,⟨Z1524,Z5203,Z1524,Z1524⟩,⟨(R Z2299 u46 46),Z5872,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u121 Z2936 121),(R Z7196 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3201,Z7340,(R u1 Z101 1)⟩,⟨Z1026,Z4120,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5425,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2481,Z6392,Z2481,Z2481⟩⟩,⟨⟨Z491,Z3304,Z7456,Z491⟩,⟨(R u8 Z1215 8),Z4392,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1908 37),Z5591,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u52 Z2664 52),Z6624,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z698,Z3545,Z7638,Z698⟩,⟨(R u91 Z1393 91),Z4648,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2150,Z5743,Z2150,Z2150⟩,⟨Z2859,Z7118,Z2859,Z2859⟩⟩,⟨⟨Z804,Z3762,Z7740,Z804⟩,⟨Z1542,Z5252,Z1542,Z1542⟩,⟨Z2374,(R Z6148 u46 46),Z2374,Z2374⟩,⟨(R u57 Z2953 57),Z7229,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3239,Z7368,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u21 Z1102 21),Z4188,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨Z2551,Z6485,Z2551,Z2551⟩⟩,⟨⟨(R u91 Z546 91),Z3325,Z7487,(R u91 Z546 91)⟩,⟨Z1245,Z4456,Z1245,Z1245⟩,⟨(R u37 Z1962 37),Z5629,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2753,Z7039,Z2753,Z2753⟩⟩,⟨⟨Z716,Z3598,Z7659,Z716⟩,⟨(R u91 Z1426 91),Z4712,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2201 108),Z5778,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2875,(R Z7139 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3825,Z7771,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1564 27),Z5295,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,Z6222,Z2404,Z2404⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7249,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z346,Z3267,Z7403,Z346⟩,⟨(R Z1143 u85 85),Z4260,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5529,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R Z2591 u116 116),Z6528,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u68 Z596 68),Z3415,Z7521,(R u68 Z596 68)⟩,⟨Z1324,Z4520,Z1324,Z1324⟩,⟨(R u101 Z2000 101),Z5659,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2792,Z7065,Z2792,Z2792⟩⟩,⟨⟨Z758,Z3642,Z7689,Z758⟩,⟨Z1503,Z5010,Z1503,Z1503⟩,⟨(R u108 Z2264 108),Z5842,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z2907 u116 116),Z7170,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z914,Z3868,(R Z7807 u46 46),Z914⟩,⟨Z1603,Z5331,Z1603,Z1603⟩,⟨Z2431,Z6306,Z2431,Z2431⟩,⟨(R u57 Z3117 57),(R Z7278 u46 46),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3183 u46 46),Z7309,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z973 91),Z4072,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,Z5399,Z1649,Z1649⟩,⟨Z2469,Z6356,Z2469,Z2469⟩⟩,⟨⟨Z459,Z3292,Z7441,Z459⟩,⟨Z1199,Z4344,Z1199,Z1199⟩,⟨(R u101 Z1890 101),Z5573,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2652 52),(R Z6580 u46 46),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z656,Z3493,(R Z7554 u46 46),Z656⟩,⟨(R u91 Z1380 91),Z4600,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2100 121),Z5716,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2839,Z7092,Z2839,Z2839⟩⟩,⟨⟨Z783,Z3716,(R Z7722 u46 46),Z783⟩,⟨Z1529,Z5216,Z1529,Z1529⟩,⟨(R u101 Z2311 101),Z6112,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2941 121),Z7201,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3205,Z7345,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1037 u116 116),Z4136,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5430,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2516 121),Z6452,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z501,Z3308,(R Z7462 u46 46),Z501⟩,⟨(R u8 Z1220 8),Z4408,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1934 101),Z5596,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2670 52),(R Z6664 u46 46),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u70 Z702 70),Z3566,Z7643,(R u70 Z702 70)⟩,⟨(R u27 Z1397 27),Z4664,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2157 108),Z5748,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2863,Z7123,Z2863,Z2863⟩⟩,⟨⟨Z810,Z3795,Z7746,Z810⟩,⟨Z1546,Z5262,Z1546,Z1546⟩,⟨Z2379,Z6162,Z2379,Z2379⟩,⟨(R u121 Z2973 121),Z7235,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3246,Z7375,(R u70 Z293 70)⟩,⟨Z1110,Z4208,Z1110,Z1110⟩,⟨Z1788,Z5506,Z1788,Z1788⟩,⟨Z2560,Z6492,Z2560,Z2560⟩⟩,⟨⟨(R u91 Z555 91),Z3339,Z7503,(R u91 Z555 91)⟩,⟨(R Z1251 u72 72),Z4472,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z1972 37),Z5635,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2771,Z7044,Z2771,Z2771⟩⟩,⟨⟨Z726,Z3613,Z7665,Z726⟩,⟨(R u91 Z1430 91),Z4728,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2252 108),Z5783,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2879,Z7144,Z2879,Z2879⟩⟩,⟨⟨Z883,Z3837,(R Z7782 u46 46),Z883⟩,⟨(R u27 Z1571 27),Z5300,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2411,Z6236,Z2411,Z2411⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7256,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3271,Z7409,(R (R Z350 u69 69) u72 72)⟩,⟨Z1158,Z4276,Z1158,Z1158⟩,⟨(R u108 Z1849 108),Z5537,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2597 52),Z6536,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z603,Z3433,Z7526,Z603⟩,⟨Z1345,Z4536,Z1345,Z1345⟩,⟨(R u8 Z2030 8),Z5671,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2801,Z7071,Z2801,Z2801⟩⟩,⟨⟨Z764,Z3656,Z7695,Z764⟩,⟨Z1507,Z5047,Z1507,Z1507⟩,⟨(R u108 Z2268 108),Z5850,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z2911 u116 116),Z7176,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z922,Z3876,Z7815,Z922⟩,⟨Z1622,Z5338,Z1622,Z1622⟩,⟨Z2435,Z6316,Z2435,Z2435⟩,⟨(R u121 Z3137 121),Z7286,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3192,(R Z7314 u46 46),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4088,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1653,Z5405,Z1653,Z1653⟩,⟨(R u108 Z2473 108),Z6366,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z478,Z3296,Z7445,Z478⟩,⟨(R u8 Z1204 8),Z4360,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1895 101),Z5577,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2656 52),Z6598,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z669 u69 69),Z3517,Z7559,(R Z669 u69 69)⟩,⟨(R u91 Z1384 91),Z4616,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2117,Z5735,Z2117,Z2117⟩,⟨Z2850,Z7108,Z2850,Z2850⟩⟩,⟨⟨Z787,Z3724,Z7730,Z787⟩,⟨Z1534,Z5230,Z1534,Z1534⟩,⟨(R u101 Z2320 101),Z6130,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2945 121),Z7206,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3209,Z7354,(R u65 Z127 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4156,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1734,Z5443,Z1734,Z1734⟩,⟨(R u121 Z2529 121),Z6460,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z509 u66 66),Z3312,Z7467,(R Z509 u66 66)⟩,⟨Z1229,Z4424,Z1229,Z1229⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5602,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6678,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u70 Z706 70),Z3572,Z7649,(R u70 Z706 70)⟩,⟨(R u27 Z1401 27),Z4680,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2162,Z5752,Z2162,Z2162⟩,⟨Z2867,Z7128,Z2867,Z2867⟩⟩,⟨⟨Z819,Z3813,(R Z7757 u46 46),Z819⟩,⟨Z1550,Z5266,Z1550,Z1550⟩,⟨Z2383,Z6180,Z2383,Z2383⟩,⟨(R u121 Z2977 121),Z7239,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3258,(R Z7386 u46 46),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨Z1134,Z4228,Z1134,Z1134⟩,⟨Z1814,Z5511,Z1814,Z1814⟩,⟨Z2577,Z6504,Z2577,Z2577⟩⟩,⟨⟨Z565,Z3385,Z7509,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4488,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1986 101),Z5643,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2777,Z7050,Z2777,Z2777⟩⟩,⟨⟨Z739,Z3617,(R Z7676 u46 46),Z739⟩,⟨(R Z1494 u85 85),Z4935,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2256 108),Z5799,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2893,Z7150,Z2893,Z2893⟩⟩,⟨⟨Z901,Z3858,Z7788,Z901⟩,⟨(R u91 Z1585 91),Z5304,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2416,Z6262,Z2416,Z2416⟩,⟨(R Z3075 u44 44),Z7262,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3275,Z7425,(R u8 Z363 8)⟩,⟨Z1173,Z4292,Z1173,Z1173⟩,⟨(R u68 Z1857 68),Z5544,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2606,(R Z6548 u46 46),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z608 68),Z3439,Z7531,(R u68 Z608 68)⟩,⟨Z1353,Z4552,Z1353,Z1353⟩,⟨Z2049,Z5691,Z2049,Z2049⟩,⟨Z2805,(R Z7076 u46 46),Z2805,Z2805⟩⟩,⟨⟨Z770,Z3666,Z7700,Z770⟩,⟨Z1512,Z5116,Z1512,Z1512⟩,⟨(R u108 Z2272 108),Z5854,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2924 57),(R Z7182 u46 46),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z932 u66 66),Z3881,(R Z7835 u46 46),(R Z932 u66 66)⟩,⟨Z1629,Z5361,Z1629,Z1629⟩,⟨Z2455,(R Z6326 u46 46),Z2455,Z2455⟩,⟨(R u121 Z3144 121),Z7293,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3160,Z7299,(R u1 Z5 1)⟩,⟨(R u27 Z941 27),Z3887,Z7846,(R u27 Z941 27)⟩,⟨Z1636,Z5376,Z1636,Z1636⟩,⟨(R u108 Z2462 108),Z6338,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z3280,Z7432,(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨Z1184,Z4312,Z1184,Z1184⟩,⟨(R u37 Z1876 37),Z5549,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2644 u116 116),Z6562,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z639 u5 5),Z3447,Z7538,(R Z639 u5 5)⟩,⟨Z1358,Z4572,Z1358,Z1358⟩,⟨(R Z2061 u72 72),Z5702,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2824,Z7083,Z2824,Z2824⟩⟩,⟨⟨Z775,Z3691,Z7707,Z775⟩,⟨Z1519,Z5179,Z1519,Z1519⟩,⟨(R u37 Z2291 37),Z5869,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2933 121),Z7192,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3198,Z7335,(R u1 Z44 1)⟩,⟨Z1016,Z4108,Z1016,Z1016⟩,⟨Z1658,Z5420,Z1658,Z1658⟩,⟨(R u108 Z2478 108),(R Z6380 u46 46),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z485,Z3301,Z7452,Z485⟩,⟨Z1210,Z4380,Z1210,Z1210⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5587,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u52 Z2661 52),Z6618,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z677,Z3525,Z7634,Z677⟩,⟨(R u91 Z1390 91),Z4636,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2145 108),Z5740,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2856,Z7115,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z795 8),Z3757,Z7736,(R u8 Z795 8)⟩,⟨Z1539,Z5240,Z1539,Z1539⟩,⟨Z2362,(R Z6145 u46 46),Z2362,Z2362⟩,⟨(R u57 Z2950 57),Z7213,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3233,(R Z7364 u46 46),(R u68 Z177 68)⟩,⟨(R u21 Z1097 21),Z4176,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1761 u66 66),Z5462,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u52 Z2544 52),Z6474,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3317,Z7480,(R u27 Z522 27)⟩,⟨Z1238,Z4444,Z1238,Z1238⟩,⟨(R u37 Z1959 37),Z5613,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2738 101),Z6706,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u70 Z712 70),Z3589,Z7655,(R u70 Z712 70)⟩,⟨(R u91 Z1423 91),Z4700,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2195 u44 44),Z5774,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u52 Z2872 52),Z7135,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z828 u72 72),Z3821,Z7767,(R Z828 u72 72)⟩,⟨(R u27 Z1558 27),Z5276,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2398,Z6204,Z2398,Z2398⟩,⟨(R u121 Z2982 121),Z7246,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3264,Z7400,(R u8 Z310 8)⟩,⟨Z1139,Z4248,Z1139,Z1139⟩,⟨(R u52 Z1821 52),Z5521,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2588 u116 116),Z6522,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3394,Z7514,(R (R Z591 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4508,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1997 101),Z5655,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2786,Z7059,Z2786,Z2786⟩⟩,⟨⟨Z754,Z3635,Z7685,Z754⟩,⟨Z1500,Z4989,Z1500,Z1500⟩,⟨(R u108 Z2261 108),Z5838,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2901,(R Z7162 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z910,Z3863,(R Z7803 u46 46),Z910⟩,⟨(R u91 Z1596 91),Z5328,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,Z6302,Z2427,Z2427⟩,⟨Z3105,Z7269,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3180,Z7305,(R u1 Z11 1)⟩,⟨(R u91 Z967 91),Z4060,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,Z5381,Z1646,Z1646⟩,⟨(R u108 Z2466 108),Z6344,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3284,Z7436,(R u65 Z437 65)⟩,⟨(R Z1196 u85 85),Z4332,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1885 37),Z5568,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2649 52),Z6570,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z645,Z3463,Z7544,Z645⟩,⟨(R u27 Z1377 27),Z4588,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u57 Z2067 57),Z5712,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2831,Z7087,Z2831,Z2831⟩⟩,⟨⟨Z780,Z3708,(R Z7718 u46 46),Z780⟩,⟨Z1526,Z5205,Z1526,Z1526⟩,⟨(R u101 Z2304 101),Z6102,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2938 121),Z7197,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3202,Z7341,(R u1 Z103 1)⟩,⟨(R u68 Z1027 68),Z4124,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5426,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2485,Z6393,Z2485,Z2485⟩⟩,⟨⟨Z492,Z3305,Z7458,Z492⟩,⟨(R u8 Z1217 8),Z4396,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z1911 37),Z5593,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u52 Z2665 52),Z6626,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u70 Z699 70),Z3546,Z7640,(R u70 Z699 70)⟩,⟨Z1394,Z4652,Z1394,Z1394⟩,⟨(R u108 Z2154 108),Z5744,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u52 Z2860 52),Z7119,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z806,Z3763,(R Z7742 u46 46),Z806⟩,⟨Z1543,Z5255,Z1543,Z1543⟩,⟨Z2376,Z6150,Z2376,Z2376⟩,⟨(R u57 Z2954 57),Z7230,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3240,(R Z7371 u46 46),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u21 Z1104 21),Z4192,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1773,Z5494,Z1773,Z1773⟩,⟨(R u52 Z2553 52),Z6486,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3326,Z7488,(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),Z4460,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1969 37),Z5630,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2764,Z7041,Z2764,Z2764⟩⟩,⟨⟨(R u70 Z717 70),Z3601,(R Z7661 u46 46),(R u70 Z717 70)⟩,⟨(R u91 Z1427 91),Z4716,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2205 108),Z5779,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u52 Z2876 52),Z7140,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u65 Z859 65),Z3830,Z7773,(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5296,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,Z6224,Z2406,Z2406⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7251 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3268,(R Z7405 u46 46),(R (R Z347 u69 69) u72 72)⟩,⟨Z1148,Z4264,Z1148,Z1148⟩,⟨Z1845,Z5532,Z1845,Z1845⟩,⟨Z2592,Z6530,Z2592,Z2592⟩⟩,⟨⟨(R u108 Z598 108),Z3417,Z7522,(R u108 Z598 108)⟩,⟨Z1329,Z4524,Z1329,Z1329⟩,⟨Z2009,Z5661,Z2009,Z2009⟩,⟨Z2794,Z7066,Z2794,Z2794⟩⟩,⟨⟨Z759,Z3644,(R Z7691 u46 46),Z759⟩,⟨Z1504,Z5020,Z1504,Z1504⟩,⟨(R u108 Z2265 108),Z5847,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z2908 u116 116),Z7171,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z916,Z3873,Z7809,Z916⟩,⟨Z1606,Z5334,Z1606,Z1606⟩,⟨Z2432,Z6310,Z2432,Z2432⟩,⟨(R u57 Z3118 57),(R Z7280 u46 46),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3184 u46 46),Z7310,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4076,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z5402,Z1650,Z1650⟩,⟨Z2470,Z6362,Z2470,Z2470⟩⟩,⟨⟨Z471,Z3293,Z7442,Z471⟩,⟨(R Z1200 u85 85),Z4348,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1891 101),Z5574,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2653 52),Z6584,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R Z665 u69 69),Z3495,(R Z7555 u46 46),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z4604,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2106 121),Z5728,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2841,Z7093,Z2841,Z2841⟩⟩,⟨⟨Z784,Z3718,Z7724,Z784⟩,⟨Z1530,Z5224,Z1530,Z1530⟩,⟨(R u101 Z2313 101),Z6114,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),Z7203,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3206,Z7348,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1043 21),Z4144,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨(R u121 Z2519 121),Z6454,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z504,Z3309,Z7463,Z504⟩,⟨(R u8 Z1221 8),Z4412,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5597,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨(R u52 Z2672 52),(R Z6665 u46 46),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z703,Z3568,Z7644,Z703⟩,⟨(R u27 Z1398 27),Z4668,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2158 108),Z5749,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u52 Z2864 52),Z7125,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z813,Z3799,Z7747,Z813⟩,⟨Z1547,Z5263,Z1547,Z1547⟩,⟨Z2380,Z6166,Z2380,Z2380⟩,⟨(R u121 Z2974 121),Z7236,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3247,Z7376,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨Z1113,Z4212,Z1113,Z1113⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨Z2561,Z6494,Z2561,Z2561⟩⟩,⟨⟨(R u91 Z557 91),Z3341,Z7504,(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),Z4476,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1973 37),Z5636,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2774,Z7045,Z2774,Z2774⟩⟩,⟨⟨Z728,Z3614,Z7666,Z728⟩,⟨Z1447,Z4732,Z1447,Z1447⟩,⟨(R u108 Z2253 108),Z5784,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2887,(R Z7146 u46 46),Z2887,Z2887⟩⟩,⟨⟨Z894,Z3840,(R Z7784 u46 46),Z894⟩,⟨(R u27 Z1572 27),Z5301,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2412,Z6246,Z2412,Z2412⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7257,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3272,Z7410,(R Z352 u69 69)⟩,⟨(R u21 Z1160 21),Z4280,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u68 Z1851 68),Z5538,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2598 52),Z6538,(R u52 Z2598 52),(R u52 Z2598 52)⟩⟩,⟨⟨(R u108 Z604 108),Z3434,Z7528,(R u108 Z604 108)⟩,⟨Z1347,Z4540,Z1347,Z1347⟩,⟨(R u8 Z2031 8),Z5684,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2802,Z7072,Z2802,Z2802⟩⟩,⟨⟨Z765,Z3661,Z7696,Z765⟩,⟨Z1509,Z5052,Z1509,Z1509⟩,⟨(R u108 Z2269 108),Z5851,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2915 57),Z7177,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z924,Z3878,Z7816,Z924⟩,⟨Z1626,Z5339,Z1626,Z1626⟩,⟨Z2443,Z6318,Z2443,Z2443⟩,⟨(R u121 Z3138 121),Z7290,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3193,Z7317,(R u65 Z32 65)⟩,⟨Z985,Z4092,Z985,Z985⟩,⟨Z1654,Z5408,Z1654,Z1654⟩,⟨(R u108 Z2474 108),Z6368,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z480,Z3297,(R Z7447 u46 46),Z480⟩,⟨Z1206,Z4364,Z1206,Z1206⟩,⟨(R u101 Z1896 101),Z5578,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2657 52),(R Z6606 u46 46),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z670 u69 69),Z3519,Z7564,(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z4620,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2138 u44 44) u46 46),Z5736,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨Z2852,Z7109,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z788 8),Z3739,Z7731,(R u8 Z788 8)⟩,⟨Z1535,Z5231,Z1535,Z1535⟩,⟨(R u101 Z2322 101),Z6134,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2946,Z7207,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3210,(R Z7356 u46 46),(R u65 Z129 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4160,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1735,Z5445,Z1735,Z1735⟩,⟨(R u121 Z2532 121),Z6462,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z510 u66 66),Z3313,(R Z7474 u46 46),(R Z510 u66 66)⟩,⟨Z1231,Z4428,Z1231,Z1231⟩,⟨(R u101 Z1939 101),Z5603,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6682,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z707,Z3574,Z7650,Z707⟩,⟨(R u27 Z1403 27),Z4684,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2168,Z5760,Z2168,Z2168⟩,⟨Z2868,Z7129,Z2868,Z2868⟩⟩,⟨⟨Z822,Z3814,(R Z7758 u46 46),Z822⟩,⟨Z1551,Z5270,Z1551,Z1551⟩,⟨Z2385,Z6186,Z2385,Z2385⟩,⟨(R u121 Z2978 121),Z7240,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3259,(R Z7387 u46 46),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u70 Z1135 70),Z4232,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1815,Z5515,Z1815,Z1815⟩,⟨Z2584,(R Z6510 u46 46),Z2584,Z2584⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3386,Z7510,(R (R Z587 u4 4) u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4492,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1987 101),Z5645,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2778,Z7051,Z2778,Z2778⟩⟩,⟨⟨Z749,Z3619,(R Z7677 u46 46),Z749⟩,⟨(R Z1495 u85 85),Z4938,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2257 108),Z5813,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2894,Z7151,Z2894,Z2894⟩⟩,⟨⟨Z904,Z3859,Z7789,Z904⟩,⟨(R u91 Z1586 91),Z5306,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,Z6264,Z2418,Z2418⟩,⟨(R u108 Z3090 108),Z7263,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3276,Z7426,(R u8 Z373 8)⟩,⟨Z1180,Z4296,Z1180,Z1180⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5545,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2632,Z6550,Z2632,Z2632⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3441,(R Z7533 u46 46),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1354,Z4556,Z1354,Z1354⟩,⟨Z2054,Z5694,Z2054,Z2054⟩,⟨Z2806,Z7077,Z2806,Z2806⟩⟩,⟨⟨Z771,Z3668,Z7702,Z771⟩,⟨Z1513,Z5141,Z1513,Z1513⟩,⟨(R u108 Z2273 108),Z5857,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2929 57),Z7186,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z933 u66 66),Z3882,(R Z7836 u46 46),(R Z933 u66 66)⟩,⟨Z1630,Z5367,Z1630,Z1630⟩,⟨(R (R Z2457 u44 44) u46 46),(R Z6328 u46 46),(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,⟨(R u121 Z3149 121),Z7295,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3169,(R Z7301 u46 46),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),Z3888,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,Z5377,Z1640,Z1640⟩,⟨Z2463,Z6340,Z2463,Z2463⟩⟩,⟨⟨Z406,Z3281,Z7433,Z406⟩,⟨Z1193,Z4316,Z1193,Z1193⟩,⟨(R u37 Z1878 37),Z5550,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2645 u116 116),Z6564,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z640 u5 5),Z3449,(R Z7540 u46 46),(R Z640 u5 5)⟩,⟨(R u27 Z1363 27),Z4576,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2062 u72 72),Z5703,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2827,Z7084,Z2827,Z2827⟩⟩,⟨⟨Z776,Z3692,Z7709,Z776⟩,⟨Z1520,Z5201,Z1520,Z1520⟩,⟨(R u37 Z2294 37),Z5870,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2934 121),Z7193,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3199,(R Z7337 u46 46),(R u1 Z45 1)⟩,⟨(R u68 Z1018 68),Z4112,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨(R u108 Z2479 108),Z6382,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z486,Z3302,Z7453,Z486⟩,⟨(R u8 Z1211 8),Z4384,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1905,Z5588,Z1905,Z1905⟩,⟨(R u52 Z2662 52),Z6620,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z683,Z3539,Z7635,Z683⟩,⟨(R u91 Z1391 91),Z4640,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2147 108),Z5741,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2857,Z7116,Z2857,Z2857⟩⟩,⟨⟨Z796,Z3758,Z7738,Z796⟩,⟨Z1540,Z5241,Z1540,Z1540⟩,⟨Z2368,(R Z6146 u46 46),Z2368,Z2368⟩,⟨(R u57 Z2951 57),Z7227,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3234,Z7365,(R u68 Z187 68)⟩,⟨(R u21 Z1099 21),Z4180,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1762 u66 66),Z5463,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u52 Z2545 52),Z6482,(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3321,Z7481,(R u27 Z531 27)⟩,⟨Z1240,Z4448,Z1240,Z1240⟩,⟨(R u37 Z1960 37),Z5616,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2740 101),Z7037,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u70 Z714 70),Z3593,Z7657,(R u70 Z714 70)⟩,⟨(R u91 Z1424 91),Z4704,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2197 108),Z5775,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2873,Z7136,Z2873,Z2873⟩⟩,⟨⟨(R Z829 u72 72),Z3823,Z7768,(R Z829 u72 72)⟩,⟨(R u27 Z1559 27),Z5292,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,(R Z6210 u46 46),Z2401,Z2401⟩,⟨Z2998,Z7247,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3265,Z7401,(R Z326 u5 5)⟩,⟨(R u70 Z1140 70),Z4252,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u52 Z1824 52),Z5526,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2589 u116 116),Z6524,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u68 Z593 68),Z3395,(R Z7516 u46 46),(R u68 Z593 68)⟩,⟨Z1307,Z4512,Z1307,Z1307⟩,⟨(R u101 Z1998 101),Z5656,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2788,Z7060,Z2788,Z2788⟩⟩,⟨⟨Z755,Z3639,Z7687,Z755⟩,⟨Z1501,Z5000,Z1501,Z1501⟩,⟨(R u108 Z2262 108),Z5839,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2905,Z7164,Z2905,Z2905⟩⟩,⟨⟨Z911,Z3864,(R Z7805 u46 46),Z911⟩,⟨(R u91 Z1597 91),Z5329,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z6303,Z2429,Z2429⟩,⟨(R u57 Z3106 57),Z7270,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3181 u46 46),Z7306,(R u1 Z15 1)⟩,⟨(R u91 Z970 91),Z4064,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1647,Z5383,Z1647,Z1647⟩,⟨(R u108 Z2467 108),Z6346,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u65 Z450 65),Z3288,(R Z7438 u46 46),(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),Z4336,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5570,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u52 Z2650 52),Z6572,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z647,Z3488,Z7545,Z647⟩,⟨(R u91 Z1378 91),Z4592,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2070 57),Z5713,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2836,(R Z7089 u46 46),Z2836,Z2836⟩⟩,⟨⟨Z781,Z3713,(R Z7720 u46 46),Z781⟩,⟨Z1527,Z5207,Z1527,Z1527⟩,⟨(R u101 Z2307 101),Z6106,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2939 121),Z7199,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3203,Z7342,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1029 68),Z4128,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5427,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2488,Z6394,Z2488,Z2488⟩⟩,⟨⟨Z497,Z3306,Z7459,Z497⟩,⟨(R u8 Z1218 8),Z4400,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1932 101),Z5594,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u52 Z2666 52),(R Z6654 u46 46),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z700,Z3563,Z7641,Z700⟩,⟨(R u27 Z1395 27),Z4656,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2155 108),Z5745,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2861,Z7120,Z2861,Z2861⟩⟩,⟨⟨Z807,Z3764,Z7743,Z807⟩,⟨Z1544,Z5256,Z1544,Z1544⟩,⟨Z2377,Z6158,Z2377,Z2377⟩,⟨(R u57 Z2955 57),(R Z7232 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3241,Z7372,(R u68 (R Z191 u66 66) 68)⟩,⟨Z1106,Z4200,Z1106,Z1106⟩,⟨Z1786,Z5504,Z1786,Z1786⟩,⟨(R u52 Z2554 52),Z6488,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3327,Z7501,(R u91 Z550 91)⟩,⟨Z1249,Z4464,Z1249,Z1249⟩,⟨(R u37 Z1970 37),Z5632,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2766,Z7042,Z2766,Z2766⟩⟩,⟨⟨Z720,Z3602,Z7662,Z720⟩,⟨(R u91 Z1428 91),Z4720,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2222,Z5780,Z2222,Z2222⟩,⟨(R u52 Z2877 52),Z7142,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u65 Z866 65),Z3833,Z7774,(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5297,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2407,Z6225,Z2407,Z2407⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7254,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3269,Z7406,(R (R Z348 u69 69) u72 72)⟩,⟨(R u21 Z1151 21),Z4268,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1846 108),Z5535,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2593 u116 116),Z6532,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3418,Z7523,(R u108 (R u68 Z600 68) 108)⟩,⟨Z1330,Z4528,Z1330,Z1330⟩,⟨Z2011,Z5662,Z2011,Z2011⟩,⟨Z2797,Z7068,Z2797,Z2797⟩⟩,⟨⟨Z760,Z3645,Z7692,Z760⟩,⟨Z1505,Z5042,Z1505,Z1505⟩,⟨(R u108 Z2266 108),Z5848,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2909,Z7173,Z2909,Z2909⟩⟩,⟨⟨Z918,Z3874,Z7810,Z918⟩,⟨Z1620,Z5335,Z1620,Z1620⟩,⟨Z2433,Z6312,Z2433,Z2433⟩,⟨(R u121 Z3132 121),(R Z7281 u46 46),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3186,Z7311,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4080,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1651,Z5403,Z1651,Z1651⟩,⟨Z2471,Z6363,Z2471,Z2471⟩⟩,⟨⟨Z472,Z3294,Z7443,Z472⟩,⟨Z1201,Z4352,Z1201,Z1201⟩,⟨(R u101 Z1892 101),Z5575,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2654 52),Z6590,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R Z666 u69 69),Z3496,(R Z7556 u46 46),(R Z666 u69 69)⟩,⟨(R u91 Z1382 91),Z4608,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2109 121),Z5732,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2845,Z7094,Z2845,Z2845⟩⟩,⟨⟨(R u8 Z785 8),Z3719,Z7725,(R u8 Z785 8)⟩,⟨Z1531,Z5225,Z1531,Z1531⟩,⟨(R u101 Z2316 101),Z6122,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2943 121),Z7204,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3207,Z7350,(R u65 Z125 65)⟩,⟨(R u21 Z1044 21),Z4148,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1726,Z5432,Z1726,Z1726⟩,⟨(R u121 Z2523 121),Z6456,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z506 u66 66),Z3310,Z7465,(R Z506 u66 66)⟩,⟨Z1223,Z4416,Z1223,Z1223⟩,⟨(R u101 Z1936 101),Z5598,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2700,(R Z6666 u46 46),Z2700,Z2700⟩⟩,⟨⟨Z704,Z3569,(R Z7646 u46 46),Z704⟩,⟨(R u27 Z1399 27),Z4672,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2159 108),Z5750,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u52 Z2865 52),Z7126,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z815,Z3810,(R Z7754 u46 46),Z815⟩,⟨Z1548,Z5264,Z1548,Z1548⟩,⟨Z2381,Z6170,Z2381,Z2381⟩,⟨(R u121 Z2975 121),Z7237,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3251,(R Z7383 u46 46),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨Z1132,Z4216,Z1132,Z1132⟩,⟨Z1812,Z5508,Z1812,Z1812⟩,⟨Z2573,Z6498,Z2573,Z2573⟩⟩,⟨⟨(R u91 Z558 91),Z3382,(R Z7506 u46 46),(R u91 Z558 91)⟩,⟨(R Z1253 u72 72),Z4480,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z1974 37),Z5639,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2775,(R Z7047 u46 46),Z2775,Z2775⟩⟩,⟨⟨Z733,Z3615,(R Z7673 u46 46),Z733⟩,⟨(R u21 Z1455 21),Z4930,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2254 108),Z5785,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2888,Z7147,Z2888,Z2888⟩⟩,⟨⟨Z896,Z3841,(R Z7785 u46 46),Z896⟩,⟨(R u91 Z1580 91),Z5302,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2414,Z6248,Z2414,Z2414⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7259 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3273,Z7423,(R u8 Z361 8)⟩,⟨(R u21 Z1163 21),Z4284,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5539,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2600 52),Z6540,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u68 Z605 68),Z3436,Z7529,(R u68 Z605 68)⟩,⟨Z1350,Z4544,Z1350,Z1350⟩,⟨Z2032,Z5685,Z2032,Z2032⟩,⟨Z2803,Z7073,Z2803,Z2803⟩⟩,⟨⟨Z766,Z3663,Z7697,Z766⟩,⟨Z1510,Z5053,Z1510,Z1510⟩,⟨(R u108 Z2270 108),Z5852,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2917 57),Z7178,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z927,Z3879,Z7817,Z927⟩,⟨Z1627,Z5340,Z1627,Z1627⟩,⟨Z2444,Z6320,Z2444,Z2444⟩,⟨(R u121 Z3142 121),Z7291,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3194,Z7332,(R u65 Z33 65)⟩,⟨Z989,Z4096,Z989,Z989⟩,⟨Z1655,Z5409,Z1655,Z1655⟩,⟨Z2475,Z6370,Z2475,Z2475⟩⟩,⟨⟨Z481,Z3298,Z7448,Z481⟩,⟨(R u8 Z1207 8),Z4368,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1898 101),Z5579,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2658 52),(R Z6608 u46 46),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z671,Z3521,Z7565,Z671⟩,⟨(R u91 Z1387 91),Z4624,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5737,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨Z2853,Z7110,Z2853,Z2853⟩⟩,⟨⟨Z789,Z3750,Z7732,Z789⟩,⟨Z1536,Z5234,Z1536,Z1536⟩,⟨Z2325,Z6136,Z2325,Z2325⟩,⟨(R u57 Z2947 57),(R Z7209 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3211,Z7359,(R u65 Z130 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4164,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1736,Z5452,Z1736,Z1736⟩,⟨Z2537,Z6464,Z2537,Z2537⟩⟩,⟨⟨(R Z511 u66 66),Z3314,(R Z7476 u46 46),(R Z511 u66 66)⟩,⟨Z1232,Z4432,Z1232,Z1232⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5604,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R u101 Z2729 101),Z6701,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u70 Z708 70),Z3575,Z7651,(R u70 Z708 70)⟩,⟨(R u27 Z1404 27),Z4688,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2170,Z5767,Z2170,Z2170⟩,⟨Z2869,(R Z7131 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R Z824 u72 72),Z3816,Z7760,(R Z824 u72 72)⟩,⟨Z1552,Z5271,Z1552,Z1552⟩,⟨Z2388,Z6194,Z2388,Z2388⟩,⟨(R u121 Z2979 121),(R Z7242 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z300,Z3260,Z7389,Z300⟩,⟨Z1136,Z4236,Z1136,Z1136⟩,⟨Z1817,Z5516,Z1817,Z1817⟩,⟨Z2585,(R Z6512 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R Z588 u44 44),Z3388,Z7511,(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4496,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1988 101),Z5647,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2779,Z7053,Z2779,Z2779⟩⟩,⟨⟨Z751,Z3620,Z7679,Z751⟩,⟨Z1496,Z4979,Z1496,Z1496⟩,⟨(R u108 Z2258 108),Z5819,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2895,(R Z7158 u46 46),Z2895,Z2895⟩⟩,⟨⟨Z906,Z3860,Z7790,Z906⟩,⟨(R u91 Z1590 91),Z5309,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2421,(R Z6270 u46 46),Z2421,Z2421⟩,⟨(R u108 Z3094 108),Z7264,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3277,(R Z7428 u46 46),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1181,Z4300,Z1181,Z1181⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5546,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2639,Z6552,Z2639,Z2639⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3443,Z7534,(R u108 (R u68 Z611 68) 108)⟩,⟨Z1355,Z4560,Z1355,Z1355⟩,⟨Z2058,Z5695,Z2058,Z2058⟩,⟨Z2811,Z7079,Z2811,Z2811⟩⟩,⟨⟨Z772,Z3670,Z7703,Z772⟩,⟨Z1515,Z5144,Z1515,Z1515⟩,⟨(R u108 Z2274 108),Z5858,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2930 121),Z7188,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z934 u66 66),Z3883,(R Z7840 u46 46),(R Z934 u66 66)⟩,⟨Z1631,Z5368,Z1631,Z1631⟩,⟨(R (R Z2458 u44 44) u46 46),Z6329,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨(R u121 Z3150 121),Z7296,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3173,Z7302,(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4052,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,Z5378,Z1641,Z1641⟩,⟨Z2464,Z6341,Z2464,Z2464⟩⟩,⟨⟨(R u1 Z411 1),Z3282,Z7434,(R u1 Z411 1)⟩,⟨Z1194,Z4320,Z1194,Z1194⟩,⟨(R u37 Z1879 37),Z5566,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2646,Z6566,Z2646,Z2646⟩⟩,⟨⟨(R Z642 u5 5),Z3456,Z7541,(R Z642 u5 5)⟩,⟨(R u27 Z1365 27),Z4580,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2063 u72 72),Z5706,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2829,Z7085,Z2829,Z2829⟩⟩,⟨⟨Z777,Z3694,Z7710,Z777⟩,⟨Z1521,Z5202,Z1521,Z1521⟩,⟨(R u37 Z2296 37),Z5871,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2935 121),Z7194,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨Z88,Z3200,Z7338,Z88⟩,⟨(R u68 Z1021 68),Z4116,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5424,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2480 108),Z6390,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z488,Z3303,(R Z7455 u46 46),Z488⟩,⟨Z1212,Z4388,Z1212,Z1212⟩,⟨(R u37 Z1906 37),Z5590,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u52 Z2663 52),Z6622,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z3540,(R Z7637 u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u91 Z1392 91),Z4644,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2148,Z5742,Z2148,Z2148⟩,⟨Z2858,Z7117,Z2858,Z2858⟩⟩,⟨⟨(R u8 Z797 8),Z3760,Z7739,(R u8 Z797 8)⟩,⟨Z1541,Z5244,Z1541,Z1541⟩,⟨Z2371,(R Z6147 u46 46),Z2371,Z2371⟩,⟨(R u57 Z2952 57),Z7228,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3236,Z7367,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u21 Z1100 21),Z4184,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1763 u66 66),Z5468,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2548,Z6484,Z2548,Z2548⟩⟩,⟨⟨(R u91 Z544 91),Z3323,Z7486,(R u91 Z544 91)⟩,⟨Z1242,Z4452,Z1242,Z1242⟩,⟨(R u37 Z1961 37),Z5626,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2748 u85 85),Z7038,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u70 Z715 70),Z3595,Z7658,(R u70 Z715 70)⟩,⟨(R u91 Z1425 91),Z4708,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2198 108),Z5776,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2874,Z7137,Z2874,Z2874⟩⟩,⟨⟨Z830,Z3824,(R Z7770 u46 46),Z830⟩,⟨(R u27 Z1560 27),Z5294,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,Z6214,Z2403,Z2403⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7248,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z343,Z3266,Z7402,Z343⟩,⟨(R u70 Z1141 70),Z4256,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u52 Z1830 52),Z5527,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2590 u116 116),Z6526,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u108 Z595 108),Z3412,Z7517,(R u108 Z595 108)⟩,⟨Z1319,Z4516,Z1319,Z1319⟩,⟨(R u101 Z1999 101),Z5658,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2790,(R Z7062 u46 46),Z2790,Z2790⟩⟩,⟨⟨Z757,Z3641,Z7688,Z757⟩,⟨Z1502,Z5006,Z1502,Z1502⟩,⟨(R u108 Z2263 108),Z5841,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z2906 u116 116),Z7165,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z913,Z3866,(R Z7806 u46 46),Z913⟩,⟨(R u91 Z1598 91),Z5330,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z6304,Z2430,Z2430⟩,⟨(R u57 Z3112 57),Z7271,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3182 u46 46),Z7308,(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z4068,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1648,Z5390,Z1648,Z1648⟩,⟨(R u108 Z2468 108),Z6354,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z455,Z3291,Z7439,Z455⟩,⟨(R Z1198 u85 85),Z4340,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1889 101),Z5572,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2651 52),(R Z6578 u46 46),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z648,Z3491,(R Z7552 u46 46),Z648⟩,⟨(R u91 Z1379 91),Z4596,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2093 121),Z5715,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2837,Z7090,Z2837,Z2837⟩⟩,⟨⟨(R u8 Z782 8),Z3715,(R Z7721 u46 46),(R u8 Z782 8)⟩,⟨Z1528,Z5208,Z1528,Z1528⟩,⟨(R u101 Z2310 101),Z6110,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2940 121),Z7200,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3204,Z7344,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1032 68),Z4132,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5428,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2490 57),Z6450,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z498,Z3307,Z7460,Z498⟩,⟨Z1219,Z4404,Z1219,Z1219⟩,⟨(R u101 Z1933 101),Z5595,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2667 52),(R Z6662 u46 46),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z701,Z3564,Z7642,Z701⟩,⟨(R u27 Z1396 27),Z4660,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2156 108),Z5747,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2862,(R Z7122 u46 46),Z2862,Z2862⟩⟩,⟨⟨Z809,Z3793,Z7745,Z809⟩,⟨Z1545,Z5261,Z1545,Z1545⟩,⟨Z2378,Z6161,Z2378,Z2378⟩,⟨(R u57 Z2956 57),Z7233,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3245,Z7374,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1108,Z4204,Z1108,Z1108⟩,⟨Z1787,Z5505,Z1787,Z1787⟩,⟨(R u52 Z2557 52),Z6490,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3337,Z7502,(R u91 Z554 91)⟩,⟨(R Z1250 u72 72),Z4468,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z1971 37),Z5634,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2768,Z7043,Z2768,Z2768⟩⟩,⟨⟨Z724,Z3604,Z7664,Z724⟩,⟨(R u91 Z1429 91),Z4724,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2251 108),Z5782,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u52 Z2878 52),Z7143,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z878 u85 85),Z3835,Z7775,(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z5299,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2408,Z6234,Z2408,Z2408⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7255,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3270,Z7408,(R (R Z349 u69 69) u72 72)⟩,⟨(R u21 Z1152 21),Z4272,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u68 Z1848 68),Z5536,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2594,Z6534,Z2594,Z2594⟩⟩,⟨⟨(R u68 Z602 68),Z3432,(R Z7525 u46 46),(R u68 Z602 68)⟩,⟨Z1331,Z4532,Z1331,Z1331⟩,⟨(R u8 Z2029 8),Z5670,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2800,Z7070,Z2800,Z2800⟩⟩,⟨⟨Z761,Z3649,Z7694,Z761⟩,⟨Z1506,Z5043,Z1506,Z1506⟩,⟨(R u108 Z2267 108),Z5849,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z2910 u116 116),Z7174,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z920,Z3875,Z7811,Z920⟩,⟨Z1621,Z5337,Z1621,Z1621⟩,⟨Z2434,Z6314,Z2434,Z2434⟩,⟨(R u121 Z3136 121),Z7284,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3187,Z7312,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4084,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1652,Z5404,Z1652,Z1652⟩,⟨(R u108 Z2472 108),Z6364,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z475,Z3295,Z7444,Z475⟩,⟨Z1203,Z4356,Z1203,Z1203⟩,⟨(R u101 Z1894 101),Z5576,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2655 52),Z6594,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z668 u69 69),Z3512,Z7558,(R Z668 u69 69)⟩,⟨(R u91 Z1383 91),Z4612,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2112,Z5734,Z2112,Z2112⟩,⟨Z2847,Z7107,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z786 8),Z3722,Z7726,(R u8 Z786 8)⟩,⟨Z1533,Z5229,Z1533,Z1533⟩,⟨(R u101 Z2317 101),Z6126,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2944 121),Z7205,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3208,Z7352,(R u65 Z126 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4152,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1733,Z5441,Z1733,Z1733⟩,⟨(R u121 Z2525 121),Z6458,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z507 u66 66),Z3311,Z7466,(R Z507 u66 66)⟩,⟨Z1228,Z4420,Z1228,Z1228⟩,⟨(R u101 Z1937 101),Z5601,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2703 37),(R Z6670 u46 46),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u70 Z705 70),Z3570,Z7647,(R u70 Z705 70)⟩,⟨(R u27 Z1400 27),Z4676,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2160,Z5751,Z2160,Z2160⟩,⟨(R u52 Z2866 52),Z7127,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z816,Z3811,(R Z7756 u46 46),Z816⟩,⟨Z1549,Z5265,Z1549,Z1549⟩,⟨Z2382,Z6178,Z2382,Z2382⟩,⟨(R u121 Z2976 121),Z7238,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3257,(R Z7385 u46 46),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1133 70),Z4220,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1813,Z5510,Z1813,Z1813⟩,⟨Z2574,Z6502,Z2574,Z2574⟩⟩,⟨⟨Z560,Z3384,Z7507,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4484,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1985 101),Z5641,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2776,Z7048,Z2776,Z2776⟩⟩,⟨⟨Z735,Z3616,(R Z7675 u46 46),Z735⟩,⟨Z1470,Z4931,Z1470,Z1470⟩,⟨(R u108 Z2255 108),Z5788,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2889,Z7149,Z2889,Z2889⟩⟩,⟨⟨Z898,Z3854,(R Z7786 u46 46),Z898⟩,⟨(R u91 Z1584 91),Z5303,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2415,Z6254,Z2415,Z2415⟩,⟨Z3052,Z7260,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3274,Z7424,(R u8 Z362 8)⟩,⟨(R u21 Z1164 21),Z4288,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z1855 108),Z5540,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2604 52),(R Z6546 u46 46),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3437,Z7530,(R u108 (R u68 Z606 68) 108)⟩,⟨Z1351,Z4548,Z1351,Z1351⟩,⟨Z2045,Z5690,Z2045,Z2045⟩,⟨Z2804,Z7074,Z2804,Z2804⟩⟩,⟨⟨Z768,Z3665,(R Z7699 u46 46),Z768⟩,⟨Z1511,Z5104,Z1511,Z1511⟩,⟨(R u108 Z2271 108),Z5853,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2918 57),Z7180,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z930 u66 66),Z3880,(R Z7834 u46 46),(R Z930 u66 66)⟩,⟨Z1628,Z5360,Z1628,Z1628⟩,⟨Z2445,(R Z6325 u46 46),Z2445,Z2445⟩,⟨(R u121 Z3143 121),Z7292,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3195,Z7333,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u52 Z1002 52),Z4100,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1656,Z5412,Z1656,Z1656⟩,⟨Z2476,Z6372,Z2476,Z2476⟩⟩,⟨⟨Z482,Z3299,Z7450,Z482⟩,⟨Z1208,Z4372,Z1208,Z1208⟩,⟨(R u101 Z1899 101),Z5580,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2659 52),Z6610,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z672,Z3522,Z7566,Z672⟩,⟨(R u91 Z1388 91),Z4628,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2141 u44 44),Z5738,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2854,(R Z7112 u46 46),Z2854,Z2854⟩⟩,⟨⟨(R u8 Z791 8),Z3752,Z7733,(R u8 Z791 8)⟩,⟨Z1537,Z5235,Z1537,Z1537⟩,⟨Z2359,Z6138,Z2359,Z2359⟩,⟨(R u57 Z2948 57),Z7210,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3219,Z7360,(R u68 Z175 68)⟩,⟨Z1095,Z4168,Z1095,Z1095⟩,⟨Z1737,Z5460,Z1737,Z1737⟩,⟨Z2541,(R Z6470 u46 46),Z2541,Z2541⟩⟩,⟨⟨Z512,Z3315,(R Z7477 u46 46),Z512⟩,⟨Z1234,Z4436,Z1234,Z1234⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5606,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R u101 Z2732 101),Z6702,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z710,Z3578,Z7652,Z710⟩,⟨(R u91 Z1421 91),Z4692,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2193 u44 44),Z5770,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u52 Z2870 52),Z7132,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R Z825 u72 72),Z3817,Z7761,(R Z825 u72 72)⟩,⟨Z1553,Z5273,Z1553,Z1553⟩,⟨Z2389,Z6198,Z2389,Z2389⟩,⟨(R u121 Z2980 121),Z7243,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3262,Z7395,(R u8 Z306 8)⟩,⟨(R u70 Z1137 70),Z4240,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1818,Z5518,Z1818,Z1818⟩,⟨Z2586,Z6514,Z2586,Z2586⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3390,Z7512,(R (R Z589 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4500,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1995 101),Z5648,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2781,Z7056,Z2781,Z2781⟩⟩,⟨⟨Z752,Z3632,Z7680,Z752⟩,⟨(R Z1498 u85 85),Z4980,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2259 108),Z5820,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2899,(R Z7160 u46 46),Z2899,Z2899⟩⟩,⟨⟨Z908,Z3861,Z7794,Z908⟩,⟨(R u91 Z1591 91),Z5313,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2424,Z6294,Z2424,Z2424⟩,⟨(R u108 Z3097 108),(R Z7266 u46 46),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z375 u4 4) u6 6) 8),Z3278,Z7429,(R u8 (R (R Z375 u4 4) u6 6) 8)⟩,⟨Z1182,Z4304,Z1182,Z1182⟩,⟨(R u37 Z1873 37),Z5547,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2641 u116 116),Z6558,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z618,Z3445,Z7536,Z618⟩,⟨Z1356,Z4564,Z1356,Z1356⟩,⟨(R Z2059 u72 72),Z5696,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2813,Z7080,Z2813,Z2813⟩⟩,⟨⟨Z773,Z3689,Z7704,Z773⟩,⟨Z1516,Z5146,Z1516,Z1516⟩,⟨(R u108 Z2275 108),Z5863,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2931 121),Z7190,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z935 u66 66),Z3885,(R Z7841 u46 46),(R Z935 u66 66)⟩,⟨Z1632,Z5369,Z1632,Z1632⟩,⟨(R Z2460 u44 44),Z6331,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3155,Z7297,Z3155,Z3155⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43168 ok43168)

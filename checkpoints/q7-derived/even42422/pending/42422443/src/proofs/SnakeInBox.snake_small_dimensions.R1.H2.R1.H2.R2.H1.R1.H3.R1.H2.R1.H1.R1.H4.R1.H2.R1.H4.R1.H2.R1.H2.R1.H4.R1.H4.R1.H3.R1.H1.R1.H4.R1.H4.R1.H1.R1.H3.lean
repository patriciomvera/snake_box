import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s18739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 806241101328810020) (lf 57349) (lf 57349)) (node (lf 131403519221927) (lf 1152999578522910734) (lf 131403519221927) (lf 131403519221927)) (lf 131407277777063) (lf 702645112269930520)) (node (node (lf 3288457229) (lf 666607518889443336) (lf 3288457229) (lf 3288457229)) (node (lf 16711622809) (lf 1071953475720151088) (lf 16711622809) (lf 16711622809)) (lf 70926084202601) (lf 9298185919634883772444)) (node (node (lf 51129237069845) (lf 1152996279988355080) (lf 51129237069845) (lf 51129237069845)) (lf 11953940559313576148996) (lf 140204578824415) (lf 8265006135112823734324)) (node (node (lf 11745435815) (lf 140746078846988) (lf 11745435815) (lf 11745435815)) (lf 15101141145) (lf 3260741) (lf 1135043453861691504))) (node (node (node (lf 1409392645) (lf 122057803939908) (lf 1409392645) (lf 1409392645)) (node (lf 864788446912544936) (lf 1044913186124136462) (lf 864788446912544936) (lf 864788446912544936)) (lf 66527500754985) (lf 6346391615862070296604)) (node (node (lf 83418980840616371656237060) (lf 738665111853760520) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106115557187757) (lf 127550328897604) (lf 106115557187757) (lf 106115557187757)) (lf 2056403) (lf 1008893185466564638)) (node (node (lf 1302559) (lf 792714901499052044) (lf 1302559) (lf 1302559)) (lf 57729259970569) (lf 70927023611969) (lf 9298167925027583557696)) (node (node (lf 128104447402121) (lf 1071984262045827084) (lf 128104447402121) (lf 128104447402121)) (lf 68725718556701) (lf 3195229) (lf 98415418245128))) (node (node (node (lf 11208302727) (lf 140754065293420) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 1153002877057990676) (lf 134702591025317) (lf 134702591025317)) (lf 136904835915945) (lf 9371720694350722990108)) (node (node (lf 10671546515) (lf 7305757404690416893960) (lf 10671546515) (lf 10671546515)) (lf 8523341871) (lf 16443416757) (lf 9371954888128416448552)) (node (node (lf 2080612377) (lf 792723697592205324) (lf 2080612377) (lf 2080612377)) (lf 5302181903) (lf 1157563659344150720) (lf 9298185943824139583560)) (node (node (lf 8560118009301034107016) (lf 693632414114856974) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 123160269340830) (lf 3309933) (lf 12013043724))) (node (node (node (lf 7379454317793297612932) (lf 5682236760618164142088) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564823) (lf 1153011673151143972) (lf 1564823) (lf 1564823)) (lf 13429788191944845590572) (lf 864776897878818844)) (node (node (lf 828746454143238280) (lf 891787500258377736) (lf 828746454143238280) (lf 828746454143238280)) (lf 141300197744817) (lf 16980598971) (lf 8412616112101741101100)) (node (node (lf 1351843) (lf 1071953475719790604) (lf 1351843) (lf 1351843)) (lf 14967038163) (lf 3162395) (lf 1026943867859796064)) (node (node (lf 59927477723173) (lf 8560081961807954444302) (lf 59927477723173) (lf 59927477723173)) (lf 59930430971941) (lf 3383707) (lf 806241099852414990)))) (node (node (node (node (lf 286727) (lf 98418102403120) (lf 286727) (lf 286727)) (node (lf 11745419407) (lf 891790798793261070) (lf 11745419407) (lf 11745419407)) (lf 9076843046387410583718) (lf 7084306412609045069848)) (node (node (lf 106505) (lf 693629113969360904) (lf 106505) (lf 106505)) (node (lf 16845873339) (lf 9445732861622180626480) (lf 16845873339) (lf 16845873339)) (lf 62129722695729) (lf 9298194926834138529820)) (node (node (lf 6241361941) (lf 738668406630367244) (lf 6241361941) (lf 6241361941)) (lf 98530627489893313900199942) (lf 9445881518900173848766) (lf 8265006138411358617658)) (node (node (lf 1384489) (lf 1071965570347876364) (lf 1384489) (lf 1384489)) (lf 1117010369560772760) (lf 3211591) (lf 74770213339144))) (node (node (node (lf 4630814725) (lf 130853897093188) (lf 4630814725) (lf 4630814725)) (node (lf 105564995961000) (lf 1152999578523238414) (lf 105564995961000) (lf 105564995961000)) (lf 62129454227497) (lf 8412426952121298173980)) (node (node (lf 99516071190661) (lf 8781388844198808289288) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100906021037) (lf 1071984262045827140) (lf 139100906021037) (lf 139100906021037)) (lf 1728691) (lf 1144001175227334686)) (node (node (lf 87421577519247) (lf 81370034634764) (lf 87421577519247) (lf 87421577519247)) (lf 15638012103) (lf 70926889525313) (lf 1116998268758130752)) (node (node (lf 101716168319113) (lf 1153052355081388044) (lf 101716168319113) (lf 101716168319113)) (lf 12839492372788973043740) (lf 3342685) (lf 1112516660436992008))) (node (node (node (lf 13355835527) (lf 738665108095467528) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759956) (lf 846761398515499034) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1117020816129196200) (lf 7084360458003596869660)) (node (node (lf 14429642887) (lf 846751503984590856) (lf 14429642887) (lf 14429642887)) (lf 17114341567) (lf 2040055) (lf 9298185926231953539112)) (node (node (lf 253977) (lf 999889283538255884) (lf 253977) (lf 253977)) (lf 1843401) (lf 3195149) (lf 1135017065582559304)) (node (node (lf 11678351522) (lf 7305649321597894688782) (lf 11678351522) (lf 11678351522)) (lf 6510338141) (lf 3244399) (lf 16576643084))) (node (node (node (lf 122891) (lf 639585918440816648) (lf 122891) (lf 122891)) (node (lf 3825639449) (lf 846773494217146416) (lf 3825639449) (lf 3825639449)) (lf 69826438291503) (lf 900805694897848348)) (node (node (lf 87421711769747) (lf 1044909887320719368) (lf 87421711769747) (lf 87421711769747)) (lf 141300197695665) (lf 70926889492541) (lf 954857686519414828)) (node (node (lf 1351717) (lf 103360267517964) (lf 1351717) (lf 1351717)) (lf 14430036119) (lf 3227941) (lf 1135030259722092640)) (node (node (lf 12685025453) (lf 846754799835119630) (lf 12685025453) (lf 12685025453)) (lf 134705812644005) (lf 1008916274136809483) (lf 891811142040076302)))) (node (node (node (node (lf 1204359) (lf 1044933531652653104) (lf 1204359) (lf 1204359)) (node (lf 16040452239) (lf 1044913185855602702) (lf 16040452239) (lf 16040452239)) (lf 62129454243941) (lf 7379562404179991855128)) (node (node (lf 1812111379) (lf 8559982879317617229832) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 1153018270220910640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2007267) (lf 7084360459103108497438)) (node (node (lf 33537050976269) (lf 891790796242665484) (lf 33537050976269) (lf 33537050976269)) (lf 117661167575174) (lf 70927023841393) (lf 8412616123096857378880)) (node (node (lf 57727112224777) (lf 7248510988) (lf 57727112224777) (lf 57727112224777)) (lf 6241869851) (lf 3195211) (lf 806222407751811080))) (node (node (node (lf 90169886703749) (lf 108863664521286) (lf 90169886703749) (lf 90169886703749)) (node (lf 1532083) (lf 6936768486617095995412) (lf 1532083) (lf 1532083)) (lf 66528037642313) (lf 8486258964412544385052)) (node (node (lf 7822230218758660702340) (lf 7305703361494888349704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996946589) (lf 9445777909713082318918) (lf 103915996946589) (lf 103915996946589)) (lf 7852564533) (lf 8412616109902717845544)) (node (node (lf 122608365592731) (lf 1071938082556772364) (lf 122608365592731) (lf 122608365592731)) (lf 1646729) (lf 70926620958785) (lf 9372062987713613070400)) (node (node (lf 128105521225897) (lf 666610814739972110) (lf 128105521225897) (lf 128105521225897)) (lf 52232909938719) (lf 3277151) (lf 1112519958971924488))) (node (node (node (lf 2751668233) (lf 891787497707765768) (lf 2751668233) (lf 2751668233)) (node (lf 1564857) (lf 8191147092427720228900) (lf 1564857) (lf 1564857)) (lf 59930565189677) (lf 7084387479601361141788)) (node (node (lf 10330428896601853558792) (lf 74772965261320) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819226783) (lf 2039929) (lf 1134999473396514856)) (node (node (lf 6510092319) (lf 1153011673150554124) (lf 6510092319) (lf 6510092319)) (lf 1744981) (lf 3326221) (lf 8412724220483030745172)) (node (node (lf 1417261) (lf 738668411462385678) (lf 1417261) (lf 1417261)) (lf 17248821471) (lf 3482023) (lf 16576774156))) (node (node (node (lf 3154370575) (lf 8559928836122088685576) (lf 3154370575) (lf 3154370575)) (node (lf 12416622761) (lf 999895880608284720) (lf 12416622761) (lf 12416622761)) (lf 140203773452463) (lf 954848890426392604)) (node (node (lf 102265185861787) (lf 8560289124092278980616) (lf 102265185861787) (lf 102265185861787)) (lf 1153027620231151792) (lf 140754468946108) (lf 1116987273641852972)) (node (node (lf 88255274414894044227608580) (lf 1071960072789655564) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 15101255881) (lf 3391797) (lf 9372081019704308629600)) (node (node (lf 1433647) (lf 846754802519474190) (lf 1433647) (lf 1433647)) (lf 1099005867797004452) (lf 1144030862041055243) (lf 1044933529370951694)))) (node (node (node (node (lf 872488965) (lf 1153057306105086000) (lf 872488965) (lf 872488965)) (node (lf 26941189365801) (lf 8560289127390813863950) (lf 26941189365801) (lf 26941189365801)) (lf 66528037642343) (lf 9298185917435860516888)) (node (node (lf 1220629) (lf 6493992579054663139336) (lf 1220629) (lf 1220629)) (node (lf 68723570860085) (lf 8781695117560772362300) (lf 68723570860085) (lf 68723570860085)) (lf 2023651) (lf 9150449838557864919070)) (node (node (lf 103914386186389) (lf 78072573444108) (lf 103914386186389) (lf 103914386186389)) (lf 1646665) (lf 70927023808609) (lf 9371900858127027437632)) (node (node (lf 92919941079177) (lf 122053039210508) (lf 92919941079177) (lf 92919941079177)) (lf 68725718605909) (lf 3342667) (lf 806241099449761800))) (node (node (node (lf 4764917767) (lf 1071978769118249054) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 9445525680646158417940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 108807456308923179341512744) (lf 7084324429206577840156)) (node (node (lf 10268893331) (lf 792708308456046600) (lf 10268893331) (lf 10268893331)) (node (lf 9298023808194401697948) (lf 8781695136252470034526) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980549861) (lf 9298059825442386935848)) (node (node (lf 999886538786652302) (lf 891797393312530444) (lf 999886538786652302) (lf 999886538786652302)) (lf 745483) (lf 1157564759124410592) (lf 9298167929425630068808)) (node (node (lf 8560118009301034123428) (lf 666610817424326670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105785658228184424395685918) (lf 3178861) (lf 98417296834572))) (node (node (node (lf 110512261243017) (lf 74774038544392) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564851) (lf 9445525689442251440164) (lf 1564851) (lf 1564851)) (lf 68726792429613) (lf 7822284264148849655836)) (node (node (lf 101715094446217) (lf 1071931485487398920) (lf 101715094446217) (lf 101715094446217)) (lf 8657575997) (lf 17249018041) (lf 9150449846254446313516)) (node (node (lf 6510092313) (lf 96763197653004) (lf 6510092313) (lf 6510092313)) (lf 16443416725) (lf 3277077) (lf 1135023662652325972)) (node (node (lf 33538393350157) (lf 792711604306575374) (lf 33538393350157) (lf 33538393350157)) (lf 15504007331) (lf 3473785) (lf 140754065293324))) (node (node (node (lf 11678236815) (lf 6051198663690790535176) (lf 11678236815) (lf 11678236815)) (node (lf 12953526425) (lf 1153018270220582960) (lf 12953526425) (lf 12953526425)) (lf 139654017630382) (lf 8412724189696705167388)) (node (node (lf 1946378261) (lf 1044909887589253128) (lf 1946378261) (lf 1946378261)) (lf 581699) (lf 70927023726687) (lf 9372080991117006307372)) (node (node (lf 8412526037914533249156) (lf 122052099473420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15101239497) (lf 3350935) (lf 1135032458745348196)) (node (node (lf 12819243183) (lf 999877188910612494) (lf 12819243183) (lf 12819243183)) (lf 61029942616135) (lf 7084252369413516525592) (lf 1153019920428040206))))) (node (node (node (node (node (lf 90117) (lf 98417297096740) (lf 90117) (lf 90117)) (node (lf 105015240155279) (lf 891790797719519246) (lf 105015240155279) (lf 105015240155279)) (lf 128108608413863) (lf 9297861658262689251352)) (node (node (lf 122889) (lf 9445399573259522048008) (lf 122889) (lf 122889)) (node (lf 1531963) (lf 1153018270220779568) (lf 1531963) (lf 1531963)) (lf 62129856913457) (lf 9371972895929856196636)) (node (node (lf 51129237069837) (lf 9445804897225986129928) (lf 51129237069837) (lf 51129237069837)) (lf 11953940565910645915652) (lf 9445881521099734106334) (lf 1008905280094470196)) (node (node (lf 15503532199) (lf 108857825738764) (lf 15503532199) (lf 15503532199)) (lf 16711950489) (lf 3293509) (lf 1144050653250650224))) (node (node (node (lf 2483134469) (lf 127555362160708) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544936) (lf 8781695092272004923406) (lf 864788446912544936) (lf 864788446912544936)) (lf 57731273269289) (lf 6641539521041959993372)) (node (node (lf 99516071190675) (lf 8191093033839028895752) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115557187741) (lf 7248511044) (lf 106115557187741) (lf 106115557187741)) (lf 2056371) (lf 1026907583976079390)) (node (node (lf 2080595983) (lf 846758097832804364) (lf 2080595983) (lf 2080595983)) (lf 1646791) (lf 70926889590897) (lf 9371954901322555981888)) (node (node (lf 101716705222821) (lf 1153049056546455564) (lf 101716705222821) (lf 101716705222821)) (lf 12839492374438441861204) (lf 3244381) (lf 135798813589512))) (node (node (node (lf 13355786375) (lf 639585914816921608) (lf 13355786375) (lf 13355786375)) (node (lf 103915996881045) (lf 6493992588950267789338) (lf 103915996881045) (lf 103915996881045)) (lf 1117020816129425608) (lf 7084333436405832597532)) (node (node (lf 14429642899) (lf 846751502910849032) (lf 14429642899) (lf 14429642899)) (lf 12953575611) (lf 9298276040562678857908) (lf 8486529186987256873000)) (node (node (lf 253981) (lf 846766893925957644) (lf 253981) (lf 253981)) (lf 7449862223) (lf 3318163) (lf 1035937872975020104)) (node (node (lf 11745468579) (lf 6493992582353198022670) (lf 11745468579) (lf 11745468579)) (lf 139653010940062) (lf 3342701) (lf 108863664209932))) (node (node (node (lf 900812294652502150) (lf 6051171642093026263048) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1368215) (lf 846773491532791856) (lf 1368215) (lf 1368215)) (lf 13429788193594314358828) (lf 9298023790048298139676)) (node (node (lf 85232590831888008332066826) (lf 8781541966586139164680) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115557171377) (lf 17114816699) (lf 900814490990870572)) (node (node (lf 15235063971) (lf 1153018270220419084) (lf 15235063971) (lf 15235063971)) (lf 14430134471) (lf 3195163) (lf 9298185957018279116896)) (node (node (lf 59926403915789) (lf 792711606990929934) (lf 59926403915789) (lf 59926403915789)) (lf 57731139018789) (lf 3178881) (lf 1112485874513608718)))) (node (node (node (node (lf 1106053) (lf 135801497747504) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 8781541969884674048014) (lf 16040452263) (lf 16040452263)) (lf 9076870068535266164902) (lf 7084324427007554584600)) (node (node (lf 3288440841) (lf 7305604282303086018568) (lf 3288440841) (lf 3288440841)) (node (lf 138001394393243) (lf 1044931877821808688) (lf 138001394393243) (lf 138001394393243)) (lf 70926084186161) (lf 1116978477548830748)) (node (node (lf 4093878285) (lf 792711602964119564) (lf 4093878285) (lf 4093878285)) (lf 98531217785703672605851654) (lf 9408965512754617893054) (lf 1008908578629353530)) (node (node (lf 26940786647049) (lf 1153030364848504844) (lf 26940786647049) (lf 26940786647049)) (lf 1117015867253129368) (lf 3227975) (lf 98415417589768))) (node (node (node (lf 10000343173) (lf 140749501890628) (lf 10000343173) (lf 10000343173)) (node (lf 105564995944616) (lf 693635712649740308) (lf 105564995944616) (lf 105564995944616)) (lf 66527500738633) (lf 9150296715071022415900)) (node (node (lf 6641530511650192507012) (lf 9445471630853560107016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115557073053) (lf 1153049056546455620) (lf 106115557073053) (lf 106115557073053)) (lf 9224480056518695862450) (lf 9372062969021915398174)) (node (node (lf 122606218076311) (lf 999880487445102604) (lf 122606218076311) (lf 122606218076311)) (lf 13490512009) (lf 70926889394241) (lf 1135012667536048192)) (node (node (lf 128105521160357) (lf 6051198666989325418510) (lf 128105521160357) (lf 128105521160357)) (lf 12839492374438441811996) (lf 3162463) (lf 98415418376200))) (node (node (node (lf 13355901063) (lf 792708304429219848) (lf 13355901063) (lf 13355901063)) (node (lf 9002839869819446395028) (lf 6936768495413189017636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1117020815994978472) (lf 8264952078723155656732)) (node (node (lf 7895918115861830975622) (lf 8781496930589865377800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325103) (lf 2089207) (lf 1035920280788975656)) (node (node (lf 4362330137) (lf 1044925280483049484) (lf 4362330137) (lf 4362330137)) (lf 1835208) (lf 3244301) (lf 1144024264971518024)) (node (node (lf 12483674284) (lf 738668410388643854) (lf 12483674284) (lf 12483674284)) (lf 8657838175) (lf 3260783) (lf 127555362160652))) (node (node (node (lf 221195) (lf 7305550239107557474312) (lf 221195) (lf 221195)) (node (lf 8120639541) (lf 9445579739234849751088) (lf 8120639541) (lf 8120639541)) (lf 110621361578709332567834702) (lf 9150485866255372320796)) (node (node (lf 102815008792731) (lf 74774039199752) (lf 102815008792731) (lf 102815008792731)) (lf 869299194305118384) (lf 70926889361469) (lf 9150539918246993887276)) (node (node (lf 55528894308389) (lf 999902477677985804) (lf 55528894308389) (lf 55528894308389)) (lf 9076798001593970114710) (lf 3309861) (lf 1144037459111051360)) (node (node (lf 12684992677) (lf 846754801445732366) (lf 12684992677) (lf 12684992677)) (lf 134155989721314) (lf 109958679560203) (lf 98415820898318)))) (node (node (node (node (lf 1335431) (lf 98418102730800) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 78072574083086) (lf 131403384938639) (lf 131403384938639)) (lf 66527500755045) (lf 8265006119719660945432)) (node (node (lf 10134659219) (lf 693629116653715464) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 103360267583548) (lf 1548349) (lf 1548349)) (lf 2007251) (lf 7379508364282998194206)) (node (node (lf 51129237020685) (lf 78071499702284) (lf 51129237020685) (lf 51129237020685)) (lf 126457260597382) (lf 70927023841377) (lf 900825486107148352)) (node (node (lf 57727649128457) (lf 130849266434060) (lf 57727649128457) (lf 57727649128457)) (lf 6376087579) (lf 3244363) (lf 1112467182413004808))) (node (node (node (lf 1105927) (lf 122057803939932) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 792714904452071444) (lf 1466531) (lf 1466531)) (lf 66528037642281) (lf 756690506821730332)) (node (node (lf 7822230220957683957892) (lf 792708307382304776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139100905971885) (lf 127550597431388) (lf 139100905971885) (lf 139100905971885)) (lf 16980582645) (lf 8486403086197690269736)) (node (node (lf 122606218043535) (lf 1153002877057400844) (lf 122606218043535) (lf 122606218043535)) (lf 15638012041) (lf 70926084087873) (lf 9372081002112122585152)) (node (node (lf 128104984289417) (lf 666610816350584846) (lf 128104984289417) (lf 128104984289417)) (lf 105785658228184424664186958) (lf 3293535) (lf 1153019920025387016))) (node (node (node (lf 4899151881) (lf 74772964802568) (lf 4899151881) (lf 4899151881)) (node (lf 1515687) (lf 8560081973902582349860) (lf 1515687) (lf 1515687)) (lf 68726792478765) (lf 8264979100320919928860)) (node (node (lf 84122774184073) (lf 999873890375729160) (lf 84122774184073) (lf 84122774184073)) (lf 17114325167) (lf 13872496543863466164280) (lf 1144006672785473576)) (node (node (lf 4362313753) (lf 846773490995822604) (lf 4362313753) (lf 4362313753)) (lf 51132995510293) (lf 3162383) (lf 1008922872280514644)) (node (node (lf 33538393350181) (lf 8781388847497343172622) (lf 33538393350181) (lf 33538393350181)) (lf 17248821471) (lf 3252619) (lf 130853897093132))) (node (node (node (lf 81605370723245044522893318) (lf 639585921125171208) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622745) (lf 1044931877553078320) (lf 12416622745) (lf 12416622745)) (lf 17047609574) (lf 9150539909450900865052)) (node (node (lf 102265051635858) (lf 999873891315466248) (lf 102265051635858) (lf 102265051635858)) (lf 1153027620231119024) (lf 139105000128700) (lf 1144008871808729132)) (node (node (lf 6641602578041397330052) (lf 1153024867290284044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16711950551) (lf 3424567) (lf 1035953266137808996)) (node (node (lf 61026184060943) (lf 9445579720543152078862) (lf 61026184060943) (lf 61026184060943)) (lf 134155788370084) (lf 139646433361931) (lf 98415821029390)))) (node (node (node (node (lf 1409359877) (lf 1044938479656304700) (lf 1409359877) (lf 1409359877)) (node (lf 3288719405) (lf 999877189850349582) (lf 3288719405) (lf 3288719405)) (lf 62129454243913) (lf 1116976278525575192)) (node (node (lf 46732801155093) (lf 6936714436824497684488) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311925) (lf 108857825738820) (lf 68723839311925) (lf 68723839311925)) (lf 2023635) (lf 8412616104405159706654)) (node (node (lf 10537353364) (lf 1071934784021839884) (lf 10537353364) (lf 10537353364)) (lf 57729259987013) (lf 70927023808577) (lf 963875880890449984)) (node (node (lf 128104447402149) (lf 1071978764487606284) (lf 128104447402149) (lf 128104447402149)) (lf 68725718605853) (lf 3391829) (lf 1112485874110955528))) (node (node (node (lf 4765048839) (lf 1153043562411065438) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 846758099980615700) (lf 103916265447589) (lf 103916265447589)) (lf 108807751488355205353373736) (lf 8412490002516081475612)) (node (node (lf 10671562903) (lf 8781442887394336833544) (lf 10671562903) (lf 10671562903)) (lf 9298023808194401632412) (lf 16980549845) (lf 963862686750916648)) (node (node (lf 999903581552459926) (lf 84668569567244) (lf 999903581552459926) (lf 999903581552459926)) (lf 12175328519692063621130) (lf 9482770506747171569856) (lf 8486529204579442917448)) (node (node (lf 8560081976655523119240) (lf 8781316789903305113614) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140202833862815) (lf 3195245) (lf 98418102239244))) (node (node (node (lf 756688309476966532) (lf 1071931485486940168) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466535) (lf 846766897147379748) (lf 1466535) (lf 1466535)) (lf 13429788193594314408036) (lf 7896071240443822080028)) (node (node (lf 10268876937) (lf 1152996279988027400) (lf 10268876937) (lf 10268876937)) (lf 8657575985) (lf 16712016057) (lf 9298023798844391161900)) (node (node (lf 794689) (lf 999895880608120844) (lf 794689) (lf 794689)) (lf 134154714497172) (lf 3326229) (lf 1144030862041284692)) (node (node (lf 59927477755949) (lf 7305703364793423233038) (lf 59927477755949) (lf 59927477755949)) (lf 126459139874978) (lf 3187075) (lf 1112470481350590478))) (node (node (node (lf 95668115988614) (lf 6493920521460625080328) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711688377) (lf 9445624775231123537968) (lf 16711688377) (lf 16711688377)) (lf 62129856946281) (lf 1008892085954936860)) (node (node (lf 1946378253) (lf 8781695088973470040072) (lf 1946378253) (lf 1946378253)) (lf 55531042054213) (lf 141304358985951) (lf 9298059828740921819182)) (node (node (lf 8412526040113556504708) (lf 127550328700940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16711950549) (lf 3178821) (lf 1144039658134306916)) (node (node (lf 11879702671) (lf 1044913185855406094) (lf 11879702671) (lf 11879702671)) (lf 131407277777123) (lf 7379400274593406222360) (lf 806241100255068180))))) (node (node (node (node (node (lf 155653) (lf 846775148047990832) (lf 155653) (lf 155653)) (node (lf 131404458762415) (lf 8191246159524894654478) (lf 131404458762415) (lf 131404458762415)) (lf 131407143297191) (lf 8264852997332330070040)) (node (node (lf 3288457225) (lf 6051225685288554807304) (lf 3288457225) (lf 3288457225)) (node (lf 12819341499) (lf 999895881548021808) (lf 12819341499) (lf 12819341499)) (lf 70926084202545) (lf 1035913683719208988)) (node (node (lf 1946329101) (lf 666610811518697484) (lf 1946329101) (lf 1946329101)) (lf 1630279) (lf 9445881521099734106302) (lf 9298167918430513791028)) (node (node (lf 15503515811) (lf 999907975236206604) (lf 15503515811) (lf 15503515811)) (lf 1117015867253227720) (lf 3342661) (lf 1144052852273938544))) (node (node (node (lf 4630618117) (lf 135805256138820) (lf 4630618117) (lf 4630618117)) (node (lf 97318457409704) (lf 9445777878926756741134) (lf 97318457409704) (lf 97318457409704)) (lf 66528037642341) (lf 7084261378811794538524)) (node (node (lf 99516339626131) (lf 8560027915313891016712) (lf 99516339626131) (lf 99516339626131)) (node (lf 139100906021045) (lf 130849266434116) (lf 139100906021045) (lf 139100906021045)) (lf 1859795) (lf 1035914783230836766)) (node (node (lf 6375596059) (lf 81368424022028) (lf 6375596059) (lf 6375596059)) (lf 15638012103) (lf 70926889590881) (lf 1026926275673751616)) (node (node (lf 97318121808009) (lf 130849266565132) (lf 97318121808009) (lf 97318121808009)) (lf 12839366271999406669852) (lf 3277149) (lf 999897532694511624))) (node (node (node (lf 10134610055) (lf 666607512983797768) (lf 10134610055) (lf 10134610055)) (node (lf 134702859460773) (lf 792718201376342042) (lf 134702859460773) (lf 134702859460773)) (lf 1049465172316979368) (lf 8412499009715336232988)) (node (node (lf 10671546503) (lf 8191201120230085984264) (lf 10671546503) (lf 10671546503)) (lf 12953575599) (lf 991351) (lf 1026913081534218280)) (node (node (lf 4362330141) (lf 90164517175308) (lf 4362330141) (lf 4362330141)) (lf 6375989263) (lf 3326217) (lf 9150620998433449492552)) (node (node (lf 12550791341) (lf 6936714440123032567822) (lf 12550791341) (lf 12550791341)) (lf 1843297) (lf 3162479) (lf 135802974158860))) (node (node (node (lf 900812294652502148) (lf 6493893499862860808200) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 2023591) (lf 846773493143404592) (lf 2023591) (lf 2023591)) (lf 1957999) (lf 8412616103305648078876)) (node (node (lf 85232590957989897477251082) (lf 9445624753240890982408) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 141300197728441) (lf 2072701) (lf 9298059827641410191404)) (node (node (lf 1368227) (lf 103358656905228) (lf 1368227) (lf 1368227)) (lf 14967038151) (lf 3277083) (lf 1035951067114553440)) (node (node (lf 59927477723149) (lf 8781442890692871716878) (lf 59927477723149) (lf 59927477723149)) (lf 59930162274341) (lf 900805692213133323) (lf 98415820701710)))) (node (node (node (node (lf 1204357) (lf 98418102599728) (lf 1204357) (lf 1204357)) (node (lf 12819226767) (lf 9445624756539425865742) (lf 12819226767) (lf 12819226767)) (lf 9076870067985174806694) (lf 9150359763266782461976)) (node (node (lf 401421) (lf 693629115579973640) (lf 401421) (lf 401421)) (node (lf 12819325083) (lf 9445777897618454413360) (lf 12819325083) (lf 12819325083)) (lf 2023669) (lf 1134992876326748188)) (node (node (lf 6241361933) (lf 846754799297871884) (lf 6241361933) (lf 6241361933)) (lf 98531217821735768159698950) (lf 2105473) (lf 9298167921729048674362)) (node (node (lf 57727649128485) (lf 122052099670028) (lf 57727649128485) (lf 57727649128485)) (lf 1117015867118911640) (lf 3293511) (lf 74774776741896))) (node (node (node (lf 11074084997) (lf 999907980940656710) (lf 11074084997) (lf 11074084997)) (node (lf 434227) (lf 6493992585651732906004) (lf 434227) (lf 434227)) (lf 66527500738601) (lf 7379454319987958022172)) (node (node (lf 7822122132367603810436) (lf 6936768480020026228744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139101174472877) (lf 140746079174724) (lf 139101174472877) (lf 139101174472877)) (lf 8121131093) (lf 7379472340983537303592)) (node (node (lf 105014032031887) (lf 1044916484389896204) (lf 105014032031887) (lf 105014032031887)) (lf 128106595147913) (lf 70926621089889) (lf 1144019866925006912)) (node (node (lf 128104447385737) (lf 6493920524759159963662) (lf 128104447385737) (lf 128104447385737)) (lf 1826911) (lf 3211615) (lf 135798813720584))) (node (node (node (lf 13356032135) (lf 846751500762972168) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123072213014) (lf 792723698934480932) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 7449976939) (lf 810733702350274588)) (node (node (lf 1253401) (lf 9445579717244617195528) (lf 1253401) (lf 1253401)) (lf 12819325087) (lf 2023655) (lf 9150620980841263448104)) (node (node (lf 6509813785) (lf 90167201529868) (lf 6509813785) (lf 6509813785)) (lf 5839167571) (lf 3260685) (lf 9298276015816687157320)) (node (node (lf 12483657890) (lf 8191093037137563779086) (lf 12483657890) (lf 12483657890)) (lf 8657838173) (lf 3285391) (lf 135805256138764))) (node (node (node (lf 9887652997285959254020) (lf 639585920051429384) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8120639529) (lf 891809487940780080) (lf 8120639529) (lf 8120639529)) (lf 110620845065368920025317422) (lf 9298059818845317169180)) (node (node (lf 102815008776339) (lf 1071931485487595528) (lf 102815008776339) (lf 102815008776339)) (lf 9445602264933595545776) (lf 68726792364093) (lf 9371954890327439704108)) (node (node (lf 55528894341157) (lf 1044938474622779404) (lf 55528894341157) (lf 55528894341157)) (lf 15101255893) (lf 3457321) (lf 9298276029010826690656)) (node (node (lf 103915728511141) (lf 8191201123528620867598) (lf 103915728511141) (lf 103915728511141)) (lf 1099005867797004452) (lf 1135017065582231563) (lf 135799216242702)))) (node (node (node (node (lf 1335443) (lf 1071955129416925232) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 1071934784022478862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 57731273498697) (lf 8412580072309605793816)) (node (node (lf 10403094675) (lf 8781343808202534502408) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 1153024867290349628) (lf 35738222026805) (lf 35738222026805)) (lf 2007219) (lf 810734801861902366)) (node (node (lf 51131384569877) (lf 999877188910170124) (lf 51131384569877) (lf 51131384569877)) (lf 1035945575462789254) (lf 70927023841345) (lf 954868681635692608)) (node (node (lf 89464347826477860678582308) (lf 140746079043596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 53332555817045) (lf 3260747) (lf 806234502379896840))) (node (node (node (lf 4764803079) (lf 130853897093212) (lf 4764803079) (lf 4764803079)) (node (lf 1466515) (lf 8191147083631627206676) (lf 1466515) (lf 1466515)) (lf 62129453998121) (lf 9150341751067296202780)) (node (node (lf 7822230220957885309060) (lf 8191147077034557440008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139100905906333) (lf 1071984262045827164) (lf 139100905906333) (lf 139100905906333)) (lf 16712114405) (lf 900812291967615016)) (node (node (lf 122608365592719) (lf 792718200033984524) (lf 122608365592719) (lf 122608365592719)) (lf 15638012041) (lf 116061638510497148122693696) (lf 954873079682203720)) (node (node (lf 128105521160329) (lf 8191020979543525720078) (lf 128105521160329) (lf 128105521160329)) (lf 105784551419033653416149022) (lf 3318163) (lf 98415820259340))) (node (node (node (lf 4899282953) (lf 999873890375270408) (lf 4899282953) (lf 4899282953)) (node (lf 1515671) (lf 792723701618835492) (lf 1515671) (lf 1515671)) (lf 68727060930661) (lf 9297996768450533867548)) (node (node (lf 10268893333) (lf 1044909887320522760) (lf 10268893333) (lf 10268893333)) (lf 17114325151) (lf 16712114409) (lf 8265006130714777223212)) (node (node (lf 532509) (lf 96761587040268) (lf 532509) (lf 532509)) (lf 12544308434414017740820) (lf 3293455) (lf 9298185950421209350228)) (node (node (lf 26941055082509) (lf 9445471634152094990350) (lf 26941055082509) (lf 26941055082509)) (lf 2105569) (lf 3408249) (lf 135805658841100))) (node (node (node (lf 10604372102) (lf 8781289765007005958152) (lf 10604372102) (lf 10604372102)) (node (lf 16711622837) (lf 96764271558704) (lf 16711622837) (lf 16711622837)) (lf 16040902830) (lf 9371900838335818137628)) (node (node (lf 102265185853586) (lf 8781650052977196253192) (lf 102265185853586) (lf 102265185853586)) (lf 1153027620096901296) (lf 140754468896956) (lf 9298276000423524368428)) (node (node (lf 8412526040113757855906) (lf 108856349327372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15101255833) (lf 3277117) (lf 9150621013826612281444)) (node (node (lf 11142112670088899641358) (lf 891790796243107854) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 134155989721252) (lf 5829873772398985314328) (lf 135799216373774)))) (node (node (node (node (lf 2483101701) (lf 108863664209988) (lf 2483101701) (lf 2483101701)) (node (lf 4362477609) (lf 8781650056275731136526) (lf 4362477609) (lf 4362477609)) (lf 62129454243881) (lf 1134990677303492632)) (node (node (lf 83418980732527781374738436) (lf 738665110243147784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 95509714830349899919622172) (lf 1153030364848504900) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2023603) (lf 9150485867354883948574)) (node (node (lf 12617752730) (lf 1152999578522468364) (lf 12617752730) (lf 12617752730)) (lf 40136939708425) (lf 70927023743073) (lf 1008911877164236864)) (node (node (lf 97318121824393) (lf 1153043558988234764) (lf 97318121824393) (lf 97318121824393)) (lf 53332555767837) (lf 3359063) (lf 98415418048520))) (node (node (node (lf 9597689991) (lf 127555362193512) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447573) (lf 81370035027988) (lf 103916265447573) (lf 103916265447573)) (lf 136904835916005) (lf 774704905331245084)) (node (node (lf 10268893319) (lf 9445525674049088651272) (lf 10268893319) (lf 10268893319)) (lf 9298010295745849426076) (lf 16443547861) (lf 8486511172588747358248)) (node (node (lf 999903581552459918) (lf 999883785980035084) (lf 999903581552459918) (lf 999903581552459918)) (lf 6375989319) (lf 1157564759124213952) (lf 1026930673720262728)) (node (node (lf 8560118005452542083208) (lf 9445399576558056931342) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140202699579551) (lf 3244397) (lf 135801497583628))) (node (node (node (lf 900803497552822404) (lf 1152996279987568648) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466519) (lf 90166128050212) (lf 1466519) (lf 1466519)) (lf 13429734148749317144620) (lf 8265006121918684200988)) (node (node (lf 12416393365) (lf 891787499184635912) (lf 12416393365) (lf 12416393365)) (lf 106115691421873) (lf 9445854497302812360888) (lf 9371810775139363586092)) (node (node (lf 1335331) (lf 1044931877552914444) (lf 1335331) (lf 1335331)) (lf 1761367) (lf 3375385) (lf 9372081013107238862932)) (node (node (lf 59926672416781) (lf 792711605917188110) (lf 59926672416781) (lf 59926672416781)) (lf 1876069) (lf 3219847) (lf 806234502782550030))) (node (node (node (lf 1006739465) (lf 666607517815701512) (lf 1006739465) (lf 1006739465)) (node (lf 12416524441) (lf 1044931877553274928) (lf 12416524441) (lf 12416524441)) (lf 70926084202605) (lf 1026906484464451612)) (node (node (lf 4093878299) (lf 9445777875628221857800) (lf 4093878299) (lf 4093878299)) (lf 11953940565910847266882) (lf 141304358985919) (lf 1008901981559586862)) (node (node (lf 8412526040113757855876) (lf 7248314380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15101239449) (lf 3195205) (lf 1117019159479058534)) (node (node (lf 16040468655) (lf 78072573886478) (lf 16040468655) (lf 16040468655)) (lf 128108608643271) (lf 8264843990133075312664) (lf 999897533499818004))))) (node (node (node (node (node (lf 155655) (lf 1112492473865175088) (lf 155655) (lf 155655)) (node (lf 131403519221903) (lf 8560181040999756775438) (lf 131403519221903) (lf 131403519221903)) (lf 9076870068535266394278) (lf 6346436649659320827928)) (node (node (lf 401423) (lf 6493947543058389352456) (lf 401423) (lf 401423)) (node (lf 12685107355) (lf 8781650074967428808752) (lf 12685107355) (lf 12685107355)) (lf 70926084186217) (lf 9150620974244193681436)) (node (node (lf 4093878293) (lf 693632409685573644) (lf 4093878293) (lf 4093878293)) (lf 56630687899719) (lf 9445881521099733975230) (lf 1135006070466281524)) (node (node (lf 15503581351) (lf 108858899480588) (lf 15503581351) (lf 15503581351)) (lf 1117015867253227672) (lf 3162439) (lf 9372081032898448162936))) (node (node (node (lf 4630683653) (lf 12013371460) (lf 4630683653) (lf 4630683653)) (node (lf 105564995961004) (lf 1071934784022609934) (lf 105564995961004) (lf 105564995961004)) (lf 62129454227529) (lf 8264852999531353325596)) (node (node (lf 117110136283283) (lf 738665112927502344) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399599773) (lf 140746079043652) (lf 103916399599773) (lf 103916399599773)) (lf 1859763) (lf 1116979577060458526)) (node (node (lf 6375596047) (lf 891794094777597964) (lf 6375596047) (lf 6375596047)) (lf 13490512009) (lf 70926889590849) (lf 1035933474928508992)) (node (node (lf 128104984289445) (lf 140746079174668) (lf 128104984289445) (lf 128104984289445)) (lf 12839492374438441861148) (lf 3293533) (lf 1044933528968298504))) (node (node (node (lf 11208351879) (lf 693629111150673928) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 9445525683944693301274) (lf 134702322458773) (lf 134702322458773)) (lf 9150634525732254580904) (lf 6862999529118679597084)) (node (node (lf 14429708439) (lf 8560136001704948105224) (lf 14429708439) (lf 14429708439)) (lf 12953575583) (lf 974935) (lf 9150611973642008690728)) (node (node (lf 6509813789) (lf 90166127788044) (lf 6509813789) (lf 6509813789)) (lf 7449731087) (lf 3178765) (lf 1117002666804641864)) (node (node (lf 102266259734690) (lf 738668408778031118) (lf 102266259734690) (lf 102266259734690)) (lf 70925010329693) (lf 3211631) (lf 12013240332))) (node (node (node (lf 106507) (lf 6936615357632695353352) (lf 106507) (lf 106507)) (node (lf 9076653869361316282518) (lf 8191201142220318539824) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69826572574823) (lf 8486403079600620503068)) (node (node (lf 85232590957988797898440714) (lf 999873890375925768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 141300197728433) (lf 70926889492573) (lf 9371846803936382615596)) (node (node (lf 1859747) (lf 891816085010481164) (lf 1859747) (lf 1859747)) (lf 14967038103) (lf 3326235) (lf 1117015860944175200)) (node (node (lf 11879686309) (lf 9445525677347623534606) (lf 11879686309) (lf 11879686309)) (lf 128108474425509) (lf 85769423388683) (lf 135799216046094)))) (node (node (node (node (lf 1335429) (lf 135801497944112) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 999877188910809102) (lf 16040583343) (lf 16040583343)) (lf 1908841) (lf 9371720692151699734552)) (node (node (lf 401417) (lf 8191047997842755108872) (lf 401417) (lf 401417)) (node (lf 16845856923) (lf 1071953475720282160) (lf 16845856923) (lf 16845856923)) (lf 2056437) (lf 783713204097630238)) (node (node (lf 6241624093) (lf 78069889089548) (lf 6241624093) (lf 6241624093)) (lf 126458200129735) (lf 70927023841401) (lf 8265042170506912530496)) (node (node (lf 57728185999397) (lf 127550328897548) (lf 57728185999397) (lf 57728185999397)) (lf 6376104027) (lf 3162443) (lf 135798812934152))) (node (node (node (lf 11074183301) (lf 1112516664597741638) (lf 11074183301) (lf 11074183301)) (node (lf 1482931) (lf 738671707312914452) (lf 1482931) (lf 1482931)) (lf 57731139051561) (lf 8412471988117571960860)) (node (node (lf 7822230220957885309074) (lf 792708305771692040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 139101174472861) (lf 1153052355081388100) (lf 139101174472861) (lf 139101174472861)) (lf 8121131061) (lf 774711502401011752)) (node (node (lf 122606218076303) (lf 81371108376588) (lf 122606218076303) (lf 122606218076303)) (lf 1908937) (lf 70926621089857) (lf 9298276011418640646208)) (node (node (lf 101716705222793) (lf 6936642382528994508814) (lf 101716705222793) (lf 101716705222793)) (lf 69825498701911) (lf 3244383) (lf 1071955126732570632))) (node (node (node (lf 1122313) (lf 74771354189832) (lf 1122313) (lf 1122313)) (node (lf 1515699) (lf 792723700545093668) (lf 1515699) (lf 1515699)) (lf 68727060930667) (lf 9297969746852769595420)) (node (node (lf 1677893641) (lf 891787497708224520) (lf 1677893641) (lf 1677893641)) (lf 17114325179) (lf 2023639) (lf 1116985074618597416)) (node (node (lf 794655) (lf 1071946878649925644) (lf 794655) (lf 794655)) (lf 14430134419) (lf 3293453) (lf 9372081006510169096264)) (node (node (lf 12483674274) (lf 8560027918612425900046) (lf 12483674274) (lf 12483674274)) (lf 1843423) (lf 3309935) (lf 12013371404))) (node (node (node (lf 1171471) (lf 8190993954647226564616) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 96763197816880) (lf 12953526453) (lf 12953526453)) (lf 110621361578709332567638062) (lf 9371846795140289593372)) (node (node (lf 86871888846994) (lf 1152996279988224008) (lf 86871888846994) (lf 86871888846994)) (lf 1153027620231151800) (lf 140754468946164) (lf 1026915280557473836)) (node (node (lf 88255274378863047984037892) (lf 103361341259788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16711868629) (lf 3440943) (lf 9372063005305799114848)) (node (node (lf 103365905588388) (lf 8560136005003482988558) (lf 103365905588388) (lf 103365905588388)) (lf 127558718603428) (lf 1144024264971190283) (lf 999897533097164814)))) (node (node (node (node (lf 89070240841860) (lf 1153019922709741616) (lf 89070240841860) (lf 89070240841860)) (node (lf 1450033) (lf 1152999578523107342) (lf 1450033) (lf 1450033)) (lf 57731273498665) (lf 9298059816646293913624)) (node (node (lf 7748434236364146507923) (lf 9445426594857286320136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 1044938474623041596) (lf 68723839311931) (lf 68723839311931)) (lf 2056439) (lf 8265006123018195828766)) (node (node (lf 51131384569869) (lf 1044913185854963724) (lf 51131384569869) (lf 51131384569869)) (lf 126458200121478) (lf 70927023808625) (lf 9298113881832055013440)) (node (node (lf 97318121824421) (lf 1044957166320730124) (lf 97318121824421) (lf 97318121824421)) (lf 68725987057755) (lf 3293515) (lf 1112479277041090568))) (node (node (node (lf 4764852231) (lf 140754065293404) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 8781442893991406600212) (lf 1482805) (lf 1482805)) (lf 66527500509225) (lf 9297915703657241051164)) (node (node (lf 5838675991) (lf 8560081958509419560968) (lf 5838675991) (lf 5838675991)) (node (lf 9298023808194401697964) (lf 1153049056546455644) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16712114357) (lf 9150485872852442087464)) (node (node (lf 855771350710796430) (lf 846761396367736844) (lf 855771350710796430) (lf 855771350710796430)) (lf 876635) (lf 141304359002337) (lf 8412724213885960978504)) (node (node (lf 6789194545579406164104) (lf 8559955861018387841038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105785658228184424664121374) (lf 3309929) (lf 135799215603724))) (node (node (node (lf 79791760605869319544422404) (lf 1044909887320064008) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2023609) (lf 8781442902787499622436) (lf 2023609) (lf 2023609)) (lf 62129722662957) (lf 7379562406379015110684)) (node (node (lf 10268893321) (lf 74774039003144) (lf 10268893321) (lf 10268893321)) (lf 4362575921) (lf 17249018089) (lf 864785693971841068)) (node (node (lf 794649) (lf 891809487940616204) (lf 794649) (lf 794649)) (lf 14295916693) (lf 3227925) (lf 1117009263874408532)) (node (node (lf 59926672416805) (lf 6936768483318561112078) (lf 59926672416805) (lf 59926672416805)) (lf 15504023779) (lf 3449251) (lf 140749501890572))) (node (node (node (lf 11678113926) (lf 9445372551661757775880) (lf 11678113926) (lf 11678113926)) (node (lf 12953526441) (lf 1071953475719954480) (lf 12953526441) (lf 12953526441)) (lf 17047609518) (lf 963856089681149980)) (node (node (lf 1286173) (lf 9445732839631948070920) (lf 1286173) (lf 1286173)) (lf 565315) (lf 2089087) (lf 9372062976718496792620)) (node (node (lf 8412490009117514285188) (lf 6174572556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16711868617) (lf 3309885) (lf 1117018059967430756)) (node (node (lf 11879702695) (lf 78071500144654) (lf 11879702695) (lf 11879702695)) (lf 1892455) (lf 6198808653873847435288) (lf 1071955127135223822)))) (node (node (node (node (lf 4630585349) (lf 12013240388) (lf 4630585349) (lf 4630585349)) (node (lf 7583834161) (lf 9445732842930482954254) (lf 7583834161) (lf 7583834161)) (lf 66527500755017) (lf 1143997876692451352)) (node (node (lf 83418980840616371656237074) (lf 7305649318299359805448) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106115557187765) (lf 122052099670084) (lf 106115557187765) (lf 106115557187765)) (lf 2056419) (lf 8412724190796216795166)) (node (node (lf 12617752724) (lf 693635708220506124) (lf 12617752724) (lf 12617752724)) (lf 57729259986953) (lf 70927023743041) (lf 9150593972437638709312)) (node (node (lf 128104984289447) (lf 127550597431308) (lf 128104984289447) (lf 128104984289447)) (lf 68725987057693) (lf 3178845) (lf 135798813392904))) (node (node (node (lf 10134560903) (lf 1153049059969204328) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 1044916484390486036) (lf 101716973625493) (lf 101716973625493)) (lf 128108608659625) (lf 9297933718055750565916)) (node (node (lf 14429659287) (lf 846751501300236296) (lf 14429659287) (lf 14429659287)) (lf 9298023808193998979228) (lf 16443547829) (lf 1008898683024703528)) (node (node (lf 999903581552427150) (lf 1044919782924828684) (lf 999903581552427150) (lf 999903581552427150)) (lf 7449731143) (lf 1157564758855778496) (lf 9150611991234194735176)) (node (node (lf 8560118009301034123400) (lf 6051225688587089690638) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 139653010940118) (lf 3260781) (lf 103366105989132))) (node (node (node (lf 900812293645844612) (lf 5460875831733246869512) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564839) (lf 90167201988644) (lf 1564839) (lf 1564839)) (lf 13429788193594314407980) (lf 8486367050803601473564)) (node (node (lf 12416393353) (lf 8191246156226359771144) (lf 12416393353) (lf 12416393353)) (lf 141300197744829) (lf 17114833147) (lf 7822320301741961707564)) (node (node (lf 11208532131) (lf 96764271394828) (lf 11208532131) (lf 11208532131)) (lf 12618104419007622332438) (lf 3408153) (lf 1144031961552912470)) (node (node (lf 33538124849165) (lf 8191147080333092323342) (lf 33538124849165) (lf 33538124849165)) (lf 59930430971973) (lf 3416479) (lf 1112479277443743758))) (node (node (node (lf 122893) (lf 8191020976244990836744) (lf 122893) (lf 122893)) (node (lf 16711622825) (lf 96764271755312) (lf 16711622825) (lf 16711622825)) (lf 62129856946225) (lf 9150611967044938924060)) (node (node (lf 6241361947) (lf 1071931485487726600) (lf 6241361947) (lf 6241361947)) (lf 11953868501719538221060) (lf 141304358887647) (lf 8264979113515059462196)) (node (node (lf 3154452519) (lf 130849266237452) (lf 3154452519) (lf 3154452519)) (lf 16711950537) (lf 3227973) (lf 1144040757645934694)) (node (node (lf 97318524477583) (lf 1071934784022282254) (lf 97318524477583) (lf 97318524477583)) (lf 131407277777095) (lf 8412417942723020161048) (lf 1071955127537877012))))))
set_option maxRecDepth 524288 in
private def p18739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112a5e1c25102752f06092839301c52cae06e8b2a977f0114023826695f70cfc57d4b5d825a2d725dec0d916d52eee009817881ab037406a826695c3036c5704bb9809a099a589c1611625059e0b383da976f0f1c1d1431588060c525c9c02d1725130605584c101592ed6270829097671754180417186a20bec0b880ae976308440e74baf8b2216b25cbc33f172d2db62a28056816b2db412440af816a00340574bad86a602725d5c31b17530f8c1804ba786a60bfa5d2c5410a7e2e8e26f850a97430b3c271850a973f0f5c20345658aca0cea5cec38f07492e5e1f1831b172d2e6e2c3857a97330f8c1908300972f0c041fc857b0b0e0c2a165c2cb16952e1e5c38b8c972b010c5c9c1ad00b52e46021805c971f13fc1df4b8d812204040714b8b84ce030406280169713139c245846288a30d4c013845308a20ea42d28b4e970f15845a74b85802201725c1c4a507e52e061ff830e96ff0d941874b7d8b3e0e925bdcb6b00b50fee0b183fa96f307f423b4b7383f601e22ccc38f0b312d9e089802100d92d3e1a983029627079c0bb4b018b9e11b2073c3910122039a57dc3f906152b9e01681a500b50fee1f383fb07b52b8604a80ac957b073c58981ca88df11340f9846e8bbb0ffc18945db833a06bc13345d7809201d22e9c1a7045517160218b728b6f0bdc2db45b5807a2b822d5c497169d12be0338b00827b12bc09e44d386422b9a263c4cb15f50bfe17b82fe86070bdc18142fd85ee0bf2180c2f70601131626284d286bf131c1af430d85f20c32073c06b01cd039603580e486170be4185457988262af2071c06b01c501ce034807286130be4184406d80ce01b2126c5d70499159e2bc85668ab715e42ad45918bba16422bbc5b50aed162e2e9858a8ae7176c2b945978bb617122cac5db0b550cee2ca833a8b27164c19d45918b220cea2c7c597067515ce2c7833a849b15cc1264af785ee0c841ef801f16cd12d62658af6887b10f425a4af9899a2be2571c4cd15c52b761908adc8a07132c281450b8996142a282c4cb0a09137626484dc8a13132c2844097846a025a124c22f049110262668408881b13342064abb899a2aea203c4cd080d102e266840a86d7133c1b54b1b893a2c6a5bbc0490b9b07ec03b45cb88de0edc2d8c5cb0b9a16c25bac1e715e92dce0168161002d07fe0ff82668b9f16d42e74b7189f211ba5b7c20708e92db6017817696d700fc020826696d311342374b6786022d96572845c8a8b15e42a240658366018e031800b00c92d8e0fe81c896c313b41d3417d8356099a0bac17d001e05d25afc047042601da5aec12904cd2d6e0da826696b3135c1c645638bba158a5abc21108ed2cfe225844907ae1032524c12f167d24de524893701fe25a2524c0fb021a29222a4c5dd0a912a5654984e715292b0e1188ac28b4b16942e68580967f2cfc0774b5589da117a5a9c32f06952d461068266852308c4166829081fb042c07e810f12752d3e24f840908f12d361e683a6969708c41484b49842207225a3c3cd0e412d160b081cc9687004c0bb4b4181ea2cfe0088074967b084403b4b3b825e2bb259cc26105d5155e2e985568ac315842ed857a8b3705e411f82668abf157c2cd4b3786620d2a59ac491093e13ca599c4ff08ed2cc60b08172965f0f1c1d34171846e05c2596c03d00ed2cae11f80b08aeb17342ba45518af215422d0c5dd0b412ca626b853e964f2b5c1d34b2584222bd2591c10f074d2c8601e8074963f133c26583be963b08240b281c89637096c253840696330ffc23a45b78b6e0c0258bc20700ed2c5611b81788acb17342b24b1382c207ba588c161039d2c3e26c838a961b07ac0b081769617117c584c5c10b4d2c1e11a8233002d2c16562845e960713642a04b01804201b4562845c8b8316d42e045e189960b3c2f045078996141a57fc27f037d16662cc833a8b7717742dd45d984aa094409b457d8bba15f22eac5510af216122e8c263026d15c603f89e68967036c02e426b899209fc259413d898a09ac09e456d85a611d211cc56d0ba2176209ec4d3047215c42ea41398272098409e4afd87d6177e24f84ee896b132425a8af904a613722cec4c9096e09d426e455f8bbe157a2aec59d0ab92bee12982510a0a127c2034af987ae10222b8c5df0ae117862718506896712cc26e424b845e092a2cec5e10b392bde26f850495eb05840e44559813a13d62c084f18b9a15621fac4f5091e13c21f7c4cd030a0f6420342f587de12441fa42f185ea09441784af38e461dac297876e95e3094412f81bc95df1ca43c085150f052bb604a80ee95d712f41f542e185d20b841334ae986ca0c42573cadd07be16de2c184390a87150c2db4ae58b7a15fe2e9857e83830f7c2438776837706ec12981c095c7061c1eb840695c301d403b805f00ba031c168827d03052b7e0fe847495bb0bdc1ef801f06012b6e1ef845c95b3153456bc5cd0b492b5617b83e500520c022b5c5830b6a15aa569c013001e2b460d9805e959f09e417945878bb6161a566c47f08b92b2e0d2805e959306b402f45538bb6154a563c5db0ac12b162e085b50a9d15a62e98568830713340c1826695870b3c27182909583132c238818708192afe55f877d08521b3255fc411082e1b3a55ec411082a1d1a55dc183080d067e0d8819f04cd) (ReplayFast.packedGroup 6 0x3b616680ed0275335601e802d160d334e1018079058e089a515c10501f604345154cd1834608fc0ba43a7823e32cc08e4103804a040c1d38ccf95b201b2099c04502650e9e1c88103074d07fe02381fe999b080c03c4ccb899a133c0248316999301b42ea82fe998f0e441c7888e998b2e9c2b08b8c99872e9c2ea8b669983133418b4309867e0c2265fc035195108ee0d1823a997b0e4c09280e4997708bc11882bc997308d411880f2996f11dc27b83b6996b025408c802f048602ca165c1cd05960722628c02f0486314211dc23b02e932ce04a80f49963133c0638266995f0adc07582be995b0894113827703792dc61a18b7098cf0c6c180448187f2120427c877e97d706cc5f54c39848605d20b7c02902dd2e1e0138b86981f0cac6074b9780522e5a5e6c0ff1799114619b845088df11fc2374ad186662b4261ac0ff18cd2eae0ee8c388d6f30d435b45dd805617725ccc02917552d3e00e8b98845b009c5a7413d845a04f2655c33315a5057e016815e98b307ac62c40e78202039a5b2cb65060102d605a817499530c6c57d4ca780860c9c5654ca5817604fa651c26f05e53286199834a993f06b40314c9b871e0ed2632c595076d30761e38c1c80cb036c0324be58a0e11da11ec0dd04792aee0fe8c5e8adb15b4239443f87ae10fc55d4bd3805e3192535c1d717a527ce0848be492e707a414281f9038d23364b989f312e6326c4668b2d011a07ec53549f380fe27ca565c02d15952b260168ac880c32f3c0304c9d87f216da051c0a3002d326e0448972993301dc03c8225044e0114163819e992f0e3c1d34bc181f22f0264ac2f9071e0cf42b94c93863e2ff20b7c16f06012f2e1c78bca99230c7c57d4c8f889a11ec22e4b4b8b562d2a646c03d1642308c5964c8b86ce0f0249bc1fd16e903f607e893699130b4c2844c8785a63022642c2c705dd092613a824899070c8c1a54c2385a2308a259c02b0965320627b835d077d31fe016823b035205ca63ec365077d31ee1338b51050a071a29bc1190a6d31e6024801698ef00340794c75851a071a639c207182131c60ef806c98df036c0314b4380162d0a1f7c01307de0c4a636c33f18ad2c4e0168b1298d70c9c634c0430625319e1c8812301c93196121817298c707ac57a4c6182322cea0afc19902be05ca2e5c07500ee04840f885ca98bf0a1c0e540e3872203fc0714c5d821e0f241c78b6098b7009417f4c5982c20a1c0e64c57806a0c2a1d1c2ff0b4a0e8a62ac5830b82116a629c3d506951246248835a989f0b8c0d1822a862b013418a4bb980962ee2329c2d9189d192e329865d052a192a262c015001e02c211cc239098931460b0817a989f0b6c5344c4d80920c42625c27905dd131e26383be9777002c5dd4c49805e02c400a8178817302e404b4c47897613ba1ddc3bb186f0b5428449cf986e271c4e783df13a130de61b83e307ca288261bc9fd07c227ea35bcc370d6e10643594c4594b6257a621cac308ed02f605e80b9002d31065b580168417082c1078266987f06343624c3d87ca0f844bd4387899e13241c34c3b8186005a618cc3112a530e60f281e31495296e52d8a6903be295252dc1d903aa296a0e9c1d31299252e4a583e5133d30b616882cd039d30a601b834100e518fe6168c288c7718f431d84550c7d250e0ee81d703b6250a342c4210d0930de219841d0e8930d620d8431086a1b32619c4cd099611ca618c1e1128130be01780aa90070f7c1f0880297eb00bc05780ad045e2fd2616cc2d185e10d421386c6985f30b4367842f0eed30b6218843708561b12615cb6b00c130a66148c2b0e7a10b43a34c2b885210cc39f4c298d6a1adc21286b0984f04bc5904c2580922ba2610c57d174d031606280bb00b9294e6108a53011a252a5f4c03d165a2fa41988c2380ba017c0c08bce87572b5c1d54c219296022403f88a5139e307e01e85cc983b13e41db4c1b84fa06f2582cb0500d92e361c88b8c983316941d445678ace16a260bc54700d93056198806298270bfc2d283a48bbb036411ec23d01550c2601a83088a6f025414380f2865b0cb402185dc89bf137c29b84ee9823012403b4c0f80860c441ba805c981b03ac1484c0b98161adc35984130d61302e605842d08421cea605c745082e1cfa604c4df0a0d2cbe1c78b2e97fb0be45fe44398872150c2c64c0785aa142a602c5730b72117a5ebcbd715d9300e02282e098030cec5ffcad707452ff657d844d0b252fee2dd845c97f30e442c84bf78022018258ac3dd16290d5e1ab84aa97eb024c1334bf3975e0ed22b5c1d7089a2fc45e9416f8ad605ba099c13300e92fc62e0858e97df00a41f283028b27162c2c94bed86d20c425f5c33500c52fa659082d1165916d619585b497c72f8c17f45b5808616d25f3c04306562ba25f2c353174e2f8e2d28b9c97c3139c1e683aa97bf037c5a84bdd8b2a167a5b9c12f16e52f6e19485dc978302445e04bd989c60b3c2824bd7859a03ca5d3c027174d2f5656b833a8aab173c2aa4bd387ca2b325e8c55100d92b362268acc96b706845ad4bcf81be035c1334bcd87222f041e48ac716f92f2e1a185728b6b0c442da831283ff01d40ff807684e709cc1244bc9976601b22adc55b0b512d461048b5083ff0b440ff4bc7805a00f45654b9d87922e725e2c26709b6)) (q (ReplayFast.packedGroup 6 0x294c01581e303a206cc568822b05ba0b8c03f87df0fba2daa21dc1a519f50b361028266816b009404480b507be0c042c28551059a10ec3cb806c88770b3401280b507be0c042bd85870aee02240f28937119610ec5bb81fb118221ac03b443b83ca0b3404485d2859b15dc21d80b507be0b340448870859b0b342bb843b83da07ec57a42cd8aee07b401280b507be0c042c185430b8202243c9893700fe217c436887513e6355443784e7087621da05ac577011202d40fd81e702c201e403b81c7008e011416688630346069c3d3486b80662bea431c1fb1ad51e4e0f280890ba615dc67d818900fe02d42bb80890f261e4449b8d1710ea327443540b5811202d4431487985aa0efa438c0250602161403f855110da043403647978216043446145d380fe219a05ac5d30aee00943cb806d0a9615fc180832f01691e5e2bb81a70112042c3cb45d38112174c431c07f10e1174e2bb816103ca074404481a700fe219c2e9886d17a621dc273885f079a0eaa3cbc10d020a21f467d88c28aef022401288630aee0f7c18085850aa21e5c0f18b6500da042c08681fb00ee004c4768d5d11851e5e012857707be0c042c285510af6161c43180890f2e21e4036479783a207ec5bb8077113e004c0198afb16c622a22bbc8630112009464c857715aa16142a8806d0216043447481fb00ee004c02287a30f4235e446145778112218c64c88a501121e543cb8863004a07ec03b8013008a21e4036854f0aee35e444d8d7711560b642748c2e9af307a44b98885833e089243cc10b01f6041444d88850a6e21e264cc1d103c622943cb879503f63262431cd79011200946bd806d0a9615fc56a88629af70224086807f10d935e604481e310c701fc4314d1782c225cc67d81971a2d10ee17383d30456062421d4d1782c200bc67d81a304ce2ee468b4d05847a2d722cdc02f1a0a004c022859a978b067c5e24d77865e314a6bac32f054b0f3c1a540b587ba069c0f3817502c2112c37184b704ea115405a86e5054a07326b9c38f1a8135c60fe81ce9adf04344e54d6d87a22e3a059c02f048630e45e9801502c62bac059429f853e0a8c0554d6b83ce08926b4cd6916c5174e0e881e50ba60b9c4334d69840e073c5ab81e909c60a425b2c44d07be11ec5b245fb8c5a01442fd4d67893e141a6b2c323062508ee0f6823a9a330f9468c4d6383f62dd22eacb670baa08b26b0c3450ae52c4e1a18b1288bf139c22f4d5f87fe2f6c22484db1abd088e0f682229abf15b45dc4d5d83d22d8a6adc58109e20282683cd070a9d111e1f984469803004c6004d59926e294a600c00f00b90cee19d8bcb95ae0ea2589c4e7089a019c17b83c7071e2f2c60085b909430bec6ab43fd894213ba0b3c3e707fa059a3d4c1a516251e9e3d487a704cd355e226847d08b53556226847b08b51b8619886e094830f941ef8a52938b078c0f289c48223044408b8a40985f30bc0e74d5388fa11346a94d0987ca342456a4d5389d20444582423f847e2ee222fc47d08bd35466a889af198627aa6a8c111022e26ca67bc3e508fa33da61cc1ed1871353e26484cb0a7d35364db8cc3142113465dc8ae88877113423d843b08b6134427285409a970d941e04d499a8e12e42254d47889611241eb83f29a8b135c2244d4387fe2b7a6a0c10d169b139c5a64d3f89ae112a5acc3d516b1338e0158c8c8987090c671424789aa091c1ac84c29a7b004c59e4bb380da0f745d94c978792325a56dc44d08f62b6a64ec3df1939319e01283df18cd3276012847b063632725c9c0db172534ee0898d3989ce2c1269bc3dd08852cae0178b2a9a6b00f45644d3382c6005a698c22f016134be216867c9a5b061c2054d2b964a22620b7c3e302dd34a626d838a970f0e445c34d2786b2091c05845679a46159c5c64d259612118a68ecad507ca078468e4d2387220d4c08083a49a4308fc0574d1f83b613b42314d1d89da34225dacbb5039d0bb616282ec9a3713241c54d1986022b942304d178126005a68ac44d1795344e226833f0ae53446226833f0b2113d65d384f5175930160ed84ed1809343e16485089a1b011409d43ab974e0d4c08483ab0b01342e0928393076d14d616d84f90a6930be141829c88bf113422f447989961334108847884330cfc10c43b580d60ed2580c0d9185d0ed61c98baf076908661fc821885630ac40bc421987be11fc226830116ca16dc2c18219160134262c18d078b82118a682c22f046605e230ac15b02ae1852681c4ff1a052ea60148ba89a070f4429f41a9845e08cc24a84a707d605e20ccc1a90332099a680c11901e533fe05d8266985f08fc6174cfb82c233ea67ec58715f503b606980930195030606080ec99f707ac5e94cf983d62c9267bc44d16c933a601681a919d131460f58c5099eb13fc5ab4cf3825e01e25d6c0ff003e033c0488bac96ab076c5aa4cf1825e2d02677c39119dd3016226847f180933be07f83a499db13fc1e883c28ad70bdc2b54ceb992a2df62cf8c5c880306842008448833732541c783c902120d4c5be417d833605f2674c23f02e5339e2e08460876b04941c983b4961731742768b0a99c304246704ce589f21cb2671c095023230ba670c35317392fce1c783c917e5337e166813a99bb0f940eb845c99b708446084cd9858e0baa66bcc2d0275) (q (ReplayFast.packedGroup 6 0x31ba620cc7515de30e46204c758a2e147c288872e98e30b4410a4c6f8a521e1a61cc52f0a3630e2620c5170a1e1caa61cc5270f092d5628785190e41252e28b851f0db108ae012822a87730ee44a5422b845601b251fc1d5010227422d8c3e112890ee61ef83e312990e9e1dc85b108d503c61d380f08a67113423f8b5487b304bc1e14185830a0f64204452d8a5a14cc38f851f0edd14ce28e85330e6114b6297852d0a2e1c8a0bdc02f048605ea1a7c07705a201d2061c0c3131e041451f40c3821204344964097869e030c04b41c7846608c40f381c698672ef43fb4c2f80920c4a60ac32907fe11223f0c8150cba1f825e8c191031a1e6211ac233046a31e232ec23304622ec2309c50b0a71051e1198231039905060a3814d028219720a3c613028e17e25e3c2e709e52ef611982311ae12ece17382b68ca3198c14c86508dcb00ac06d86e497532b744c7428b812a0a2c6804b9b86a232d25bdc10912ed090612083e902e913f629f84fd095516365b28adb000233f42dc42a3854616322b2c3930aca32f2174c2e90a8108ae115854a96c711f469c4afb825e0f0257ac03519212bb60fd81e9050e071a223c12517820e4c2234ae79aee2652559c0951a0128a601a833f1925289e5e885c293e32b745cd8cbe93ab139c6ab49c583d2317a21cc3f908f60c7c0c883e1087231b24dfc287023d065613681949357167c64b46e180421b8244dc33109651ea60118c708e6f0cc444d45d387320bf22e4c5c70b9215f42c583010ac7000457d44bf87c62aca223c5630b5a0eda115c57f060503be115811f01dd0a9e1988ce28547173c23540bb817604ea115c0f501de0a8c153822a85bb1324266848d0932111a165c1e9039109ce08680fb111902e635b87470e86108435a405980fe0b7400a805913e202e42a1840f004a042c036854b0afe0c041ee87a9139d02d6191887d15d204c45dc405980fe02d40f680b90a86103c00a802505ba069402c89b9020a01b42a5857f06020f745a18796816b01fc2a180b9002a00944e88ba90b0a154405a806c817301fc05c41a387ee2b7a05cc2dd0172174c0e88543002a00944f881df13a2058449b87a9005a069451383dd02e60c0425f857b04e6161c573803300862bec50440b980fe00540d185d303a2150c20789b901720bd44e78a1313e6286c16582e714520f3419883cf0e6d0b2e19883cf0e6e056c38841a380fe0b2a0cbc1a3032e099a3fac1f918e9174e03f8015011221cc42f8015011221cc3fa87f313a2077c2e989f08fbf010c19383108a87150c00a87de91830e0c225489b979e018a2a1c89b05ba01fc00a89b90a86330c5094543802a0ccc0d980630fea1fcc0e8822504560b142a148ab804a229608b8ccf09d62cba44fc20108e9226e03f82dd002a0194510487d879e352a438c165039d21ae03f89f08fbb30cc3ee47df80fe288216ec07f002a0b2e044887281c7048c07140d381a62dea05ac10d1425005600a8c1f016900561658015004a0b741ef83010b0a1544036807f021a042c4f542dd80fe0b2c16e8d4d016a1f7c42fc1a508751f7e16582dd002a00943ef810b00da152c2bf8a41060108860f38220859702d460f81d1016a00542bb82cb034a00b43d4816102e612fc1398c14859702d400a82dd0aee0744110c1a5005a08843d4816102e633a425f83eb0932127c16581c9012a07e462047df80fe27ba3c9c02b00be2ef403142dd802a02d401281b305ba00b43c9833306962b440318bc7048a010401f87df03a20e0c22583dd0602161403f85511aa201b23efc221044a08ac16282e118951f76133820104521b8e164847685bb02d460f86e3002a00943c982dd15aa01fc2c2855100da041408589ae85bb1b8c3c9807f05b91e4e03280b4859b0ccc637420184020b32372c2351a611b8e05a8c1f002a15de03f89c4802b02d460f801481670d2c1c1806280b307b401280b3187203dc5d940158aee00540f6805901691b86082806c8aef00540f6879301690a7e08c8aec802b01fc0f4829f05ea005405a89cf0dc111561e9834a85bb26ac66189ca853f02d419981b300c60d2c2bb80b5066606cc12280631956005401281e912e61b9411286e303ee115418085850aa201b407b8cbb179d01961998064848b13342648448844308bc1198172802b02d460f80b503a2091400a80b9881e01660d28cfb0171005603f80b503c609141ef840f05ea00540e889ab020a0cc4332822100b2274a110cabb0235016620782f507be11ec39e401580fe091420782f5004a0f7c180858115ae078c6b780150cca04644df89cb07222d3462989d4802b078c3ee87df016a00ac012824507be0c042bd858703a20c9c4e4885f0442062402c8c9d13a62d8c0fe82270396005414f42218056088416e805a90bf004c0198b6315f6274a16ec0d901a6099c0b281f7039108860fc82dd0441174e21d81af066212cc009897316d510ee1988c6e848b074405a843b0ba61e4c05cc1a5005a1ea40b0897318fe05cc117824507d612642528b7b16d6005c62c80b88f2f0cc45654793834a00b41998cab15a208ac627834b00c605cc020803f05ba08bc1338383099a11222e9c1e314a602d40f181d1066606cc112822b00c601fc3ee87df05ba150a2bbc3831a91150e0fb8bce887702d421d80b503c6) (ReplayFast.packedGroup 6 0x2cc59f47bb888e1194253849507e61e6439d8823163611ec635877307f220723ccc495036e0ccc0d980b31a8d1e4619882a4835306dc0d2802d0351111e0db84470e872ef43e94447836e307c03f8c32888b20cc09387ea87a30f4463e43ed80fe02243c8436f89f2111a0e3c1fb038d06de3f88799036e200466a836e836f0dbc0db803d1012051c0e888130f760f94583880d005617543fd436f86de096c12c821511590dbe23287e100fe1eea0dbc799036e11943a1423996aa31d439941b787da2044222880d1026205422688030f32007412d8169049e06dc0a381d1094e128c24a880907e6351c3dd83e517fa0dbc1b982a709de08e45b1444590060fb4408825b02d2093c0db84a7092a096445683f3042a1114626840c915b08cc11881ce90070fb4197881087db05a42538495081e0fb440183e31011205e62984dc900f102420948039026096c0b4824f036e2f44362847b0f321d0e3a187e08fe302243dd4175894e125411783eb02e91e5604487ce8efb0c8402c47778fe201fc3e547758f4e022c3e54763804a2d923aac3c919351d4604587a08e8b0c8c617474380fa1eea39fc73f0f2202043c5473f811602143da473b9482200c411418d8316096c12c824f04ba1e9c0c687948e6f07c40e746838d0619144ac46cd9166212c089887a8d97021c4ad46c78592141a35ac027045a0d4c6ad46878d0e2dec49240f994561ad449d80f912511b0e4b184e712bd1ade4c8897707ca251a35ac10901fe247a343c10d020a28f2342c31d00291a0e3228089116519d603f808d13b919be0d284208b630ee431685b112f919ae33388530106244a333c07f011221b2322c08f011a214a31bc94100fe270a256cc791322075c4a341838896060c221442b8e6e0bca213c08d00fe2782210c02d1686017a132c7c901121e8a0ffc26503fd106e425895d032225021d0c08d010e244a1cfc6750cde0bec341439d884210aa136c427083508e611c839d073e1d5211cc75107421d8a0cac17f032a09b425682388c6318dc02a866c8c5b0ee44bd46298bb61e4a038c62900e219122bcc4c9099614e221bc437152a21aa21bc4eb09d22a8a20fc08911ed107604489a2817315e405c86b7083e10dc3654419883a18b431884190c6518b62198684883b18d4345841d0d0d1086210841f086e18c2210c62d0842199a2bcc0b90d6e1df421186ce885f03cc09b442b8cd618d42118686884f15e42138745084a1d0a20acc0b0d6a1054217842b0d991ad635a841f08461b1a35ac6c3086e1dd220dc6b508361dcc21887748837107c20d87768d6b1cfc39d84190e79109e213842b0ef9104e2098abf0eee205c3ba46b3808e01da358c10f03c213b440c4435886a1b2c20a86b4886b105c2178742815302a4358841d086a1cea358c0a90d62106c36140a9882210a421386b2814702a40514335866a2b6a402ca65100a2a0c4eb480592a62c9c4568953021a201c4028c8d19c6298c0168a3114960d4c115886a915b29ec19888ac964f02244564adb96b63102548cb5b18552a362738b2e95130f342738738950701fc4a94a7b8112254a53cc1fd039529660d682cc84570f94115489b8086226a523c025144e2b6a51cc3210029279e1f283e115411c861988c528e0b1c1414a8720917b2f2c2df481995aa20642c08337164d20660148d18891f123c24f83f2902f10743634413902e206436284130d95206621684210ee5205e2198419084a1b0a39bc25f04a206da153c2a712c515c61c78a6716f90a9e2b88a39102e2064044807f117a0a9c4f345718ae229e2115c1e3045515c64b18027020a2a0c1a98737151215c45f147379506258c2b8807f0112279c45e8b21184e04846628a468ae32a0c39b8963189e2a245f38a7b06362a345488a59148e309c2b84a5980fe279c590896f024229641f28b868e6f258c39b8a7b150604140338ce1033616a42a88b6708a22a4239bc31912c6205c40c8a8319c201fc2cf85a313ce2b1c2bf8049185e02245e0822d00ee175c1a788bd148e061c6118b5d0e6e00b40da8a5907c62a32627c08911793106031805f00822f3a61cc5e1039d2bae25e835b094a2baa109c21316b93096117827104cd300e163813e97470b4c5d1428f851e073a577cb5515de30e4396418b8316064c5294a3b821a041451d4b5589ee31022dac51b16a908d611a85b48b1b0c6c2c64b59865e2d62123c3e9048d2ff61978d3e97af00bc6934acd83da313a237c34708dd29a604a8bd6848306ac120496f866634d2076c03f01d9172e1a185ca82e300a40b848c9867e2ff2435c86b12de232460f8acd14d125be044896e97e30eec644807890d721ac4b74b8586360162566c08d12dd2aee192834a94cf0be468949ed864630924b5c131051a32ca442cb17008a081c6698884918b2c5c5af8c028ebb11345f88acc8eb70b6c46647198e3225aa3acc31918a51c6603f89ed011202345338c1f11891c5e0f48aba8ba70f7c22682f70b7615f42c885d31aa914a60068b848a231d6428887190a521d72288c5110a3e1c5a3acc7590e2a14543ad4c9983d62d123d4c1170f510ac623d83f9089a0cfc2364177856205da649cc3d1289324615f81c50571177e25c85df07e52eae006801100bd296e5d58a5a98f307540ee8a5e98eb30e45778c6f9872)))) (q (q (ReplayFast.packedGroup 6 0x2e340a6809c8e0b00b45ca470187be247a37fcc431579184e4c7893f198a24b2164c2c90c2501860cc80608de329a465284c28d7711344b1468b94d21d0a327c0411021109608484248a73084458c42c98a820b2429c46478bfa2c2468f45b5891216d231acc59023d18ce59a85408b6b0f8461f45ab899a1324221455b81fe05442ad8bac8b37044c5b38ad902a114b63b58d0f0e39077e01181df114910a6378851b0dad0ca62968429065214c42908782865310a4296872d0a321ca214bc32908660a5a293c7130e8e146c3a540b9881e02e20a2c479028901ee32e807a83ff096c0ff435f86522052195c3cf0e4501ee23c807a84c709a41af41ff84c607fa030c04308660cac18980608a47007c013802510890a5e5dc8bed04cd044608888cc852b0a54323864f052e192228ac0251991133e29385b50eda145438f4433899e330214dc29b0e0a1c3214dc43305360a6438444338dfe0a5c38042d185aa0b4423b44298a5a2bcc3b3851b0e39057e0af8429086634ba214c68b085219fa088c111126604544ca423996aa08e457788310a461cc22a1c28301cd10961f1818a86e304240c54317809230bc1b8831688470b54604441b97b6012c5dc819f09b63052202c40500e902a6054826684bf00ac05340c580560314076418b845a16940a8417983b222aa0b8c3530d7502b60568171031217420b1c1df07c6247a069c8430a8621a2054c02b01a5029e04a8016814b02a421140a382c600bc2cd8d3302f2028c05280a71461057e319862f084a18d2065c18b0835032612f8af90ad902f60f281dd1009024e121802f02c207ac64c855f18c6057c142820b088e2dac04980bd0192032a280c5010b5528f604a8b2a93a730842c449d181fe0e445a649cb93a2229a260c8a9183e274a1abc4c106ae02b2450c9cb183e22824e8cc1f13a128ee5088c1f11d128c66908bf493cf13b44664437886e2a9a110c1a519f608823adca6904cd1c3e1438cf0861b0c34640846a8d8f0bc438782d989c60a9c16c88048d1b2f3c60045fd89da2c8a2e8c00d17ed138e16b875a858701ac5fc428987ea1a32102c205058608a20e5c28903950e960158ae0849b135c1fb8d37060105461a983a482970b442e88214828b081c03c8b17002630b40e78045033e2de46b4822909c604bc46286c68283045c5b040a1828205440a581450bf9027e0508005013d02e631f8af90171063e0c7824c919300d418f838f1191275e1918c4c85d70ab417549c384aa2ce24a9c24f04b2254a4b1cbef15ca33724a9c1a9042e0bca492c3e307ca2a2a491c3970ae5247e0128bc883a721ac52d81d3188923de03f8960915b060463846b384121aca418c51f18dd2036010880c902f0094180456580d6159240ac2451abd204e0108d3a8b37011c2cd4811848a2cfa406c1e51aa5202617c8d108dc703cc07c42c5858a1b8a401c4bb06b512d616a84b480fb01f445744dd849e125426e480181121f0232ac08d054d194604382a6885709dc21542958ca20a5414d86548ee307f43b847fb810e25723f8c03719510e8e4c9848113050d361c783c70745041e1a6810b021e041c49447738fc22be423946bb983208b21d7c6d3075e1aea362c08b00fa277221ac08b0351108e21a873d0d8a108c3b9407b842201ea3e5c20f039e072414281ee8e470d2c1bb83be84fb09f4391455f82c207ac63f44e189c213ca1aac921021225621a6ca3b0f9625a2163c2c7058a01e205bc34d016e157c1aa47eb975e0eda3f4c08b146501ee5df807a8bb3176466c47e188e6061c23b47cb8212043c49147bb9546279c52e47b9811a01fc4ec46f983a2072236cc6d90df11ece2678d1a8ee3073c1658ac316951dbe025856d02f91c8e0c083f08deb13e43c242a389f20d0c1fc82a315e91b6e26784cd061d149e3b787710a4e1c8a1c5c27d04fe0e2a36cc6f50db6143c36c46f58a36145437a46f98df21b7429386f685870b0c16281ce84df09bc13b81788753160456b85830b82045427683a9066e116a3d3c38f09ce2eda24ec38f09391e662738d25151915865fd85c681cf039c2b0822c812733ec04981988f2b0a2464c4743818a04fa202c34f02750c4e026840506251d061c78b8909ce0f1c5ff85be8e7708dc35a455d8636005225bc035172d089603b8045044a334c0cb449d80d23582223c2d117150fc61688cfe849312dc12440d1896e09d412540c9819230ea05bc0b701a10d7e05b834d01360d7c2ae80d087db0c742a141a987da06a43ca43ed835202cc3d541a9828e06dc25384950352079c1f941a9835207440db83ed003e02243e5832116ca1d0a1f6c0b304b606a412783ed037a06dc12c825d0f161e9c00a83190f3218fa1f6c1e7036d06a60db81e703a202cc0d483f107da1ed4041878a87e32ddc0db41a983521ee43e183e501661e2c197831d1aee1f1c251849509de1f5c2738740835302cc0db801501120c6401287a1021a01b46298d750a9a1ecc3d28ad71ae502ce0d4844708ca06dc60f84a7092a02cc24e83f1163631ac3dd87eb0e7611ec3f0877307f21fa23f5c7cf170a20c23f0c47b0ee60fe403f87c28f77307c3bb4799892a093c40b449d8f3202ce0db844708ca096c24e80b28353111c23281b704b612743dd80b3994e06940d4833301651eee3dd88268167) (ReplayFast.packedGroup 6 0x21c1e483450086036c19881a90f7a24d404989410b4a154c56380e3186a001c1418c010e6e01ca2d2c3e50af6167c5f789d106a20a9c5ac83d505ea1a7a291c8f70d96010c29b84bb010e113e1c783c9024e0d144028c5d0b3e154c2ca8755076e0d7427b87df12ae30a40f88476830b0bdc021806900de061442c885510a60d1409383c9071e148c2cf8c5d109a14dc09c884701fe274464b885d09ca0f5417386a10a7a113c27b87ea8a470d14278c595076e13dc5bc4185842e06a402183310056036c1028c5302b2061208ac49d0229114e445831b1121025e04b82fe825704ac645409d83ba114a021c0830086027403f884e822b16e42fa409d8086027403f8858813b01fc04e804303ed02760218523108a214c1a98937109204545f7884d0af6160438b8ac709e22b5c04e884682e313fc23b87e104020b8426c8d02808705c4021807f0075100617883f50cc5010e021840082e301fc0218401041e100447b84010b4a1e440b845a5866210046ba834b18a60f1425d85a50b6f04241a9822d06e216041c78ad717c226722d2c331069601bc1ee83e5010e18dc45e81ad118114a608f810705e2198225dc08712b11006198879118a60d2c200818583fa2b7c5bc8185187110ce1ef818a8803085c059829d83662fac06f80d7070610043ee414d85ae13b414e409d813a348a030c8af113a235c17a88d5037616d2021c07f00c2010c4278061008621640308043109221141f28853045a160456b8353021233845f08855029a2172021c04312fa2f9c4bc8345024e2f9c4bc87df06ba0c9c62989770d0e26043aa8bdd1519010e19683b9008624bc5f38999064e0d2c4c883c50519083e043892080870cb40218be702e3021c2d2895880e3021c4a04043865a2904021843305ea1f7c193821701660d2c5f3836918a60dd40318529035e176c10082d108ee178407a811b01f201c2040c12717e501f66ae87670d19018649b820f00c201f42db808102e1114e24584ba82e305c41d4c3cf190505c643d81b706461b6c45a88b30d9a05c43b788b682e30e3c17b83df02e217541168453093a15ea030c20f126e02043ef8369008610cc01681b700c1083e49b820f0d2e0ea404388ae87530c8c36d878b108a21641d488570edf2f6c1ff876f06bd0ea61a983df075208b234bc9370d2e083e107803b0fea23de043895e8feb0cb45f380870b4b25744ad892106aa0f7c1c783c90315083e02184330fbe00b41b487c700c1025e2d28be080c30184107809716211c4e0eb87128f53121c3cc4773926e22722a1c7a902832b640a0449389262e0a1d4c93710960f7c24483a9109a316464c8543108d17d6273848708b5054e04388f6814302842fa81530c4903263b980c918111a5e04389728d17021c3fa4159864e2e420a9c0cd02b2054a310c217017a076c4264605993208c4049429f823200ac345829e8bb318e42ec862082a7181434b81530c4d279e0fe82cb030a2b7a4b9c08311651e4e5848be0840b00fc10242dd81062162160c083109d036603f82c0807f06941998ac9193e010401f80d90fb9081619981b315a60b74102879284bf0c9c021825e92c704341aa47f580fe256a11fc1a90f39072e0f481ca84432b14647410b821607942748b048153069411080a906660912053c02f03ce058459880a70fea08fa25acca7034a00b425a494387ca2752054c1a5015112d61998ad1096a327a0b6c109089a11f42738be10b4e168c2e0855708be116c0b6809e80fb020403e48bd8666327a080c53309da22f204ec1010139171608c85c48b9300a467b4219863608622adc3910ab514d61e5853484a70c6c2e441458cba051200dc01f003507fe12981fe814712640514535890a14d22b0c56116e124f60eb87408a832c244ea453f8a7e2e8c2a048e991d22374473848111dd16de04088b88adf079403642c18106214a158c1a90f81048e093812283f307e4485808f108507e604181f7810e212a091c1231279063e42b847b10b105fe04389568077021c4aa403987c600a41fc833f089a11ec2e4803b05622e5c2db846b0ade0b040bf8039031d02a60b081e719d22dd40fc81f701511aee23f86ba896b0d2c02083831021086e1e084b5077d07d62e4858d04360ac201dc5c905620cfc23d83f9089a11ac1608b97006e00ec0fa45c987be1722466c9b31782270212fc3ef04bd22961ee8371126120c626d881081db0d9c09580ec8bbb177454844eb900a13ac153428d871e0dc208ac1e106a60454146455f805a0584104855f088d20564b989ea81230d4c048478387ca1c223b8c90b03b624323b6c94318611d9e0f4828514f110fe0bd843f17a51d2e61687708aab15545b4474796ee261a3a1c02f014d09060b0879503d6090463d401b803a006c517472986da3132391c4e713cd1c7e0fd89c48e3b3134255c04906d20d942024241848212aa378c937138d15661ba8c4c829b0d946b640918122009c1c880ff031608b45c3814d0ab11716378829e851b13b41f28bef051a160c19b8ce6851b30645f740978b8a0a3404b44eb89d213ac53f449b83a22d0a0ecc1d903ba21aa1c3c48d09360d6c1c3471387c22e22386c3f50ed11c2662a822c8977044c2738b671026153419b8bca85170fd414584ee82e30f7c0b843fd900612ec1fe409d8122)) (q (ReplayFast.packedGroup 6 0x31403f80a10186113417c834100e20fe423d8037022a27544bc85b9079e161c2cb830c818b030c1a080a100e201a42e940c3810a001c03f80c30f22266a061c00702a6021403f800712fe01c418d89f3126200ac06d8127075a02841ef87d50fa6103c198806f0e42217c4d4843b18020bd44a78487033a06bc34d8d1d088e04e44e28970814301fc4be807f010a02844cc8be7130e00dc00389a500e216645cb892f129a217c47b40a180fe001c4d28347010a01c40938721134e17d42d685af0b42162c0508987113625f4670892e814301fc00389a5006e32a44be4071810a1c840388085000e01fc03480a1018625fc4be898112f20d1c1e684f9071e049c1db85ad0b6620242e7897508de10844aa40c380e201fc4bd40a180e201fc6ba897a80e3001c0618153072e030c14b807f00e235dc36580850662001c03783cf0142074c062825d04b2128c09b8505078503160428331079e036c3d981f302960d9c06241f3853602141e7806f0142001c166828503e50a6e042833101b630020f9c1cf05a622b41e1414b829602120e9c0db0f6600ac04a80ed12d6074c08c85dc81430f3c04280db00fe0fd417880a101da07cc11782310fae1efc1e6829a83e70f3c4b5833101b61ecc0a5c02b0669028617882d9000e01fc03780fd023a100405086c3029607cc321420f835a193c5c9407181860a5c34580c300fe23dc061807f041e0e5c0618071045a160c2e089d51aee1942038c0c300fe0f94038839707ba35dc1e78087010a0e5c0d6802d018601fc3618b0d05890e5e061807f0ff5030e14b8085000e01fc1cb80c313410e5e39085a500ca0f746508791078a26642db892a81870d1c03f821705620214390829705ee0cc4034899f0f9a268c4cb844d08fa139c1e786a3127e04ac16e892d01860d4c3848be10772168c0168acb034a155c2bf80130baa018a16ec96b0c510a5e17b8085000e01fc0348345071e0f2409382970e421a7c16e899f134611345d785f485bb1c841e4838f075a169403283dd096a0dc42ef848f125e24cc281847d09ce1bd214bc00702a601fc47b8127071e0d1417b807f00d21134043859112ba16b42fa85d8810b020c04241f78d2e2b9456e40b58a1a11f41e6870c810b01fc05a80851aea2152042c07f010a02d442782f705ba001c42d844d068e01a41c7849d0792049c2c8859f0b5a31742fa83b7109a217427b82e707aa2ca205ac07f109e1e3c003885b010a085c15882dd10ae0f7c14b83cf0b1e0e44423839703ee16e42c387f110a20c8c1b28b7f098e02d21cbc58f00fe215c14b83cf05ba213c1ef800710b6063c2268085042e0ac41cb86970e1216e442285870fe221441e884fb09a10e5e1c88847109e215c1ef84ed07320e6c1cb884d0ea619ec3b0811915d5163e03f885705ba213c1ef800710b60bdc226834700d2164c2c788510b820c8c62981f6852f0b7403f884f07be0bdc003885b089a21541c781150b2621740e5885084c30954130804b052d100e02684031ac907de42d89d510b90216042807f0106212a042c08500fe07da16ec07f05b91b366bb88568d470e445ea89d08d431214672469f9342169403288a48b270be41a380690b261fc234bc3df1aa9175606685d48d1b0f941164687863a0c0211ec095023208f43ad45d386361fc42aac5d30b1101ce1a3855500e5198e1918b7e8cc306a440f40a7834e029a268c32315d2013436d8365079e21f41df82d50a0a134406a8b0e862b0cbc1e7836510fa21e418a4627835220a218ac365062a134406a8d288c4b2f742fa45fd98d61c141f7843e8beb0e3c60e45d99aee0a9a2eac353045a2c5404f45d1879a133a1b7c3cb06dd108655d87df06ea2faa144c11f05110926589805883db0cc43cb81a508422eec20a81ed0491045622681148b4b0cc40d98beb11823282151c44d08f60a8a2cccca90636274a0b9c3dd0e7605ca2b4c0230441154e08b81408443078c1f0822100d9148e2998b090bf905060a0856e89e307740f1889882cb07a453c407d9aba059403e417182e235b2227c1dd03c602f462c8a4e85830c8c36d83ff0ada106a152cb4d066e17d214fc31d063623e2102c319054905c61b3817083a7046465c400780fe001a021c76d03a5001e02180070075010e00380430f220b02021c00712f2010c4be8965024e0d144bb83c9071e3174278859e8087001c021844f12f2049c037829f02720b043e0897d066208146298c9305ea25ec4c084870d450a7e003804300de0b04198829e889f001c021885f05810b161fa82f1054e0b645a340078106001a065c04f0195001e00382c50f2207da162c0830589091e1ac8cb507ea091a162c007058a0f3c3c8885910ae0f7c27183cf171e0d9c22744e390ae214c42c885d079a121c27387610ed212e625c8afc889f0f3c58f8217035205c2162cd75000d072e1ea8c82830b2de40fe87670396141a003c083000d048e17b859881c72ea44c840ad92be2b744ae4007830a001c0fb409383ae0f9401584e709162e243a087991a1216f41a880f70ad202b2003c8f70d96148c091806f0272010c06d8331000e03f408e80930792189c22783d509c60bc43124093823a03f403787c90f8e25644b482d703b618942ec89c303de1bfc162820b0332174458040078a46048c03781390976) (q (ReplayFast.packedGroup 6 0x72c27d81e102de323c004815d0876015c6ae8157046f1ac425d41e1811e0f2c1f18b4f0b0617040e881e109761c5c29b8287087617644ea81f7019e042435a83d109ca08dc5d941cb93a2072c1e840d38b1e0e9c0a483d703620e5c19383d101a6139c1f281270786350c21d844d13aa11f42df878315ae17644e8831509f60dbc29b8c5d09750c9e1928c5282930e9c0d8889b029210642ec8be706de163c0fcc38f079210920a4c32718d20ffc21d85d908420f2c1d383970d760d4c2c7400586de049c002833d095a0cb416081f881a7023c1e5400587aa0f441e2838f000a13ec4f985d901a60d641bd837d072e0a2c27387a70e9a1d2430b859f0a2e052463240d387aa0f442078735072e139c245834d0796007c03280d2800b03fc5e680051825194632883530cf702342a04651811a2e7416242e989b20ba222fc79308bd193e0fd81ff16ee17340a2807900261d2a003c0071199191600387708c87001c37840d3800e034a31ac0071395130600384c08c53001c51d461d800e273a30dc0070fe5177600387e68bb3001c48245d5800e1fba2e9c00710e5173e00388748b87001c50945b3800e28222d7c00713f9166600389e28b2f001c4324593800e1f8a2c7c0071225162e00387e48ae7001c4de4561800e26e22afc0071365155600389b48a83001c4d6452d800e26ba294c0070fb514160038a0a89f7001c48344d1800e2182263c00713c112ee003890c895b001c488449d800e280a237c00710d911760038866888f001c4e3443b800e246a20cc007122d0f5e003884287a3001c48e43cb800e242a1e1c0070f6d0ec60038a10874f001c48743a5800e26c21d0c007136d0e6e00389ba872f001c48c436f800e24521b3c00714390d1e00389e4868b001c50a4341800e27ba19ac00713d10cce0038a00861b001c4ff4305800e21a216ec00713b10b360038a04858b001c4ef42ab800e286214dc00710dd0a5e00389f8850b001c507423b800e286a11ac007143d08b600389da83eb001c50341f3800e28320f6c0071445074e0038a248367001c4fd41b1800e24220cec007139105fe0038a2082a7001c43b414b800e27da09bc0071399049e00387b4822b001c3fc410b800e1fda077c11b01f21062076c6350235036619f875c81af0f241b8407b88f219745ae807a8157004400580aa810f1874287861a810b119416d84f9079614b2041c007089a299c2b982f713e901fe05e8a4680e700dc0378073000e27744078a6f01660cc45f48ce3005a28cc4ac8a4f020a29fc22681e307ca15a42578a7d08fa1762039c00700de307c509800700de307c3908a1706621fb401b80b3089a11f4039885f1596069401689131366004c620880d102901ce0038c1f1142244c00389f7000e008c0f183e508ba16f42e1857f0aa20c0c03686e106a203dc07d89b3074a2702037c007006e22cc03988eb00de23745a98a3b11a215744294073800e01bc01b88b310da07fc23283cf07aa2fc4039840b11d101ce003846510da00dc45983cf07aa2fc447388ef09f223ac23e844d00de237419f82f903fe1e843d188d110a6019c00a80250216230c039830708d61dfc2e3840d0b220f5c1c983b10ef6223435483e516ba08ec4504073800e21b419783c511ba0be40ff87a10f460ed43af888d06ea0dcc30f8811029206c45ae86a880df001c436803716ee22ca01bc645006e02344c8403b863607d201bc08d00762b9c003803b011a00dc3908a16806f00dc4ca806f064e314a01dc08d08ca11fc22682170a1a0b6c01d83c50f22263419884f9074200f4590803700e612cc2e58c3700de14a41c9872d0de608d4155893b054231da039c47f089a2cb44b7803703e21adc2b0406f9306263c2c689768077001c1a58333064e244c4c18977131e163401bc4ad19aa2cb459089910f92076c2af8968800f01bc01d807f000e1e444c640078106021c01b8345010a001c01d807f12b2264c429897700ca1c844c78995113611ec27c80c5130500de01b80728187009c10c4073807601fc25d4037806e01be01d80d8806f0214003803b00fe264c22683450e42265409383cb08fa13e401b898318d61f7c1fb835d074d00de03f803b010a001c4c980c30e4226541a2836f127613e423e8127075a01bc01b807303e2035c4c780c512ed035e19881b317d62eac11480ef01ae300a062c44d07f2094c23540c3807601fc494408580fe0212050c3230db5021601d899081031d6444140718a822f82034c4eb0589010618d8555195100ee03880a100fe001c042803b00820f7c0408721018611ec2268347042e0ac417b833100d203143e2898b09ce04543518709130a24e449380ed05b9031603f8007010a028401d804100e20f7c39080c305ee2f9c44d80c51256045449940c580e2028403f8007010a00ec02083df0e42030c23d844d068e0bdc034822d0e1216dc491857a818726244d48be711360f342db89308103001c0a980a1089a0d1c02082f7010a01fc03480c317ce1f7c1ae80870102256a061c03b00fe05fa020c03b014201c42078085000e01fc4ba897f17ce1f7c1a3897906ba0f240938087193625542d68721194e16ec4c08c9313a900ee03f80c50076031418280a100e2103c0428331000e01fc390898101860f74649885f159607b4020840a8187) (ReplayFast.packedGroup 6 0x36c00486970099015e02583d70012217c1d380db003a12b41cb80050876130c322858d009b22f420c404b803a12b417c80050876163c1cb800900ae0dbc1d3831d003e27cc02685d909f6012c68a85710af612ec5cd82fe8097012c2c7805706de0e9c02684fb003a12b418e83c9072e00242f483d518b20f441fa84e70bd9015e1d383cf0096007425680050876163c1cb8009024e0f0c4f8831d003e106402684fb0256027c2c4857d174e0c0402b85d907ba20244b585e902fa0f345fe83d0813f013427d83cf02560074256800508760e5c4f88419063a012c2c78009024e0f0c636830907ee0d741df83c105aa05f46a283d104362a2202bc3cf0256163c004812707862e9c17f83010bb20d441cc839507ba25ac65a873902fa2ff41fa404d803a12b4002843b072e27c420c801f063a012c19f82f9089a163c035839105861a8c533858907a215ec1268c6c80970074256800508760e5c19783a713e2106200ec3a7009600741b7404b8646001421d83970096106423d844d0012198c5f38ae907ee0f5c02684d315ee2e7c0c4849a803b0c8c025841905ee0074002843b0b1e0e5c1e4805707ae07dc56e84e70af60f4468a83d50bd1015e00e858f13e617641e4800508760d0c02582f7072e11343ef825f06ba0ed427d404b800a10ec025836506de0d0c1ae82f7003a0e5c226858f0012049c1e18057079227cc1da85d9014e13ea025c01d064a1f7c1eb830f07ee35dc0ae83970b1e0f442738005087611f400f82f7089a00241c7834309f20d3423583530b8e1764161859109f617b4123828a803b00741eb804b074e0c84049cd770831012e18c809f061e0fdc1cb8005087611342c783d108fa139c1d3804b06de0d0c27c846b0126171a025c01d07ae0e9c1908419072e163c1e884e7000a10ec23e8319013e0c440258013001600442268009024e0f0c1e7831510fa0efc2ec8bd905aa1c24217817d07ba05dc08f409f86ca0d8c1b4835d003a0f5c1d383210832100c1eb832108320dbc18c800508760e5c2c78009024e0f0c1e48057034e027c1e883d51a7e135c1708ba507d20f9c27e409f86860e3c27384f9076616b4049c5a10b7612843d340578b1e0f24002843b06860e3c1cb83cb1aee0f4427384f90a6a0ecc017c5950bc500761cb8005087611342c78009194e1f7c5f383cb06ba0dbc1c7834307920e9c29182f709760ed462c84fa800b034c1ea8009072e034c1e783c5074e163c002841907be16dc2ec802f07a2121c04984e7003a00fc1908c0f07ad00fe3a484b90e7900761cb83d1000a106424383a707be034c1e780930b1e139c256831b0e92032439e400581a6024c1d38009000a00741b98383170212b418e88bd07ad0076002858f01a60f3c1b7838f01260e9c1e28009007e17641b883dd0896110c0d683ff003900fe02b809f081e0e5c2c783d109ce00240b4803f07960b6c245872b05e20a4c121813d0e0d00fe00283a70012049c01f82c1003b00741eb4057813e0e5c2c783d109ce002402b8780813f00241fd80d3079e0dbc04983d1072e163c09383f5013e02bc2e284fb027203fc09286a70c56122c15783cb0d32069c16082230a3e112456086aa815f0fd42c780d3079e0dbc1c783a7078a0e5c2ec83fd06a60dc408487570ce6115c15a86ea813f0fd4149840f0b1e034c1e7836f071e024c1d383c5001205a409e80af0bb20d4c1b8810919c20f742d1844b0aae06b404f80cf07ad02be1fa80d3079e0dbc1e8858f0012171412184fb027203fc09286230d2a0abc2978690800b103c06983cf06de024c1d383970b1e0f4427383c5001205a41d585d9015e00141fa82930b8a090c27d8139024a1a7409e8692800b02bc20780d3079e024c1d383970b1e0f44273800902d21d343a4848b0a2e0f2c3a781a708921ae40028471032a1bea057c0d3078a0e9c1cb858f07a2139c1d585d90126002426a837b06e60e0c5c080af0e92015e2458056815f0fd426f824308e602bc262843d056a05ea049c0090662024c1eb40d381a60024049c08f00af24dc1e54029894a124200ec31d095900261d3858f003a0024256816f0bb200a41eb83310e4201941e884190c3a0bd41cb848706361cf2014c01d012610ec00484ad03620c74014836f067a0e5c56a857b0b0e068c62b4029801212b418e8035003a024c21d81b1005235d420c839703222e642c2854500ae055c4f3823682df024c21d801d036200a400484ad024e0f0c0b783d7063a072c4f983d102e20dba0b7c3310e421e441a58397078a0f942db4093803a06c40148009095a163c04983d70e420f441e6816f0bb2072c18d84190b4a35d41ee828d06dd072e0848353012e0e5a0b7c01d01260f5c1988009095a06c403284b3083200cc5cb40938b1e002425681b1063a024c1ea83d1072e2b5457289428127002425681b1096e2d4c20c401d872e007420c809302bb35d41b74093803a10642c781b107ca0cbc1e58029001212b41e4838f06e217640ae858317de1a1c1a883d701b62d6404983d082bb10642c783cb03ae17045c481499aee0f4200ec3cb003a163a069cb3707ad007600484ad03622e6404783d70b0617041988c53072e1c4c1e84009836205241eb83a70b1e034c20c8397169e16142a2858115ae160c2e083e303220c8400e808f0796))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c2fa412b800a042442280f701fe2cec4234019804a00640114125933a049420f412784222d5c2f08b10824b08d460f82a7011a267207dc0890009039604688ba818b023400240b3811a2162030c84700c2008c268808d110e224c00a80b3112222346298d75112e223c589864f112902ce268840f0e3a114a030c061110e023442340618632008c4498015108d008e46b884f0046031446c81dd03c604aa011c8d1109e049c46983c90166222407d8125072604c406288d9060a2d5c67c84f7113a008c0368547158e165407283b705060cf40b288cf0a720182059c131018a236438b80b2826322fc42788d711a2049c469838f018a23641e48543011a04ae3b988ae824f0c1406288d90166042e1088cf30c9d031606280b3816622ba062c465060a1e7c3ce81ff018a04cc08588d7024e0b846ba89ed11aa102c46783f908f61c9c0ad8764824f0c1406289ed119e0cfc17c830508ca03140858115111201ac46d88d7089a1a8c039411599e22f641ec410b879e031618280c516ee233a062c0c500e6234c1e4884f021a0e3c03388d706860c1423288090ae2299c2d688bf0b3e350464b88db09ca0b9c29e84f71742342c1db888902422d02062c073109e234c1c7806711ae042c4678a670b3e3504062410b96ee0c12078c135199903161ea88da81670234427408b9656099a042c085022a021439f825b049e02cc0428217037e042c0788495094e015c1f583cf04b209744f684090eea122420980a506ee0c645c783bf09ee03140458750818b1f4c3e087c3067e0312045c1dd021a022a085c085104e1f3c21a87aa81e31254253805701660fac042825b049e137408a821701e206fc30d810b1079045611f8089056103c624a84a309de129c02b80b307d602141e7825b049e085c0df811501e21d443e341158166137424a84a700ae0fac12d8115107e042e4f6880681e3096c1278217037e1374117848b09ce1b443b487070ef21e040c6816b0a6210b409e8bbb0e561ddc14982ed00ed02ce6ba8056810b1e4402bc085011a015a045c08b0e021e7202bc057046608c45d88004810b015c25384a304b609640db81a90b16081c6088085081235dc5f24085836e015c0d48b6f0b15015e02b80850c4e06a405988210f3a0ac46418b53104e019c40e882311921982042c05716a6015c59b813904b6093c10b8057010a2cdc0df84a904ba2c6c3a2836b04b2128c2858127021604ac1d7818d02ea074409880f103260c643c5879d0ec61eaa098c25b04b2093c12e87748257096c12c824f04ba120c3ba410b842e096c1278057166e06fc085847f090620f2085cb1b00ae1d94117870304621c2c12c84a30a16042c2538495031a05d41f581eb0ec213cc20b87690532206a085c6bf0d7a119c36040f1894e12541f580a4810b085c02b82590946142c12d825d0baa042c10a813f010a1ddc58d80f109060f24222868f0d4a11a43544085810a045410b825900ae128c285824f09ae2ca416482eb028d03c610b825904b6085408587771636120c3b2876b08d21bf2042c10b0baa015c28684850109015e12c84a30a160f5407885d50216045427c80570b1503c612c84a30a1603c409583d510561f5c04681a8825704ac0d480b310021e72095c3d504b2093c10b82db05e61a844148835025604c41a987ff0dca04e604787ae8263128c24a84ef0a2104ae251837b188e08e2078c3d504b2128c28584a704b6208441c883b0352254c24282db01e21c541b6837b06f2313438d8527081a20b4183872681e30f544108953107606a441c848505b603c41a886e5024f023c3d240f1904220cc24a84a906b61ff41a9871480af06a44a982db00ad034e0be835e8193019c51440c3800a02be04682c4814f2a145388a870b92294204fc96d109a21ac4b8896713e2259204bcc070a160b4c03c4087812e0144043861e812f1b4c367850f0da1024e03988ec80af1214396404d86861592025c01302e62d0a00ec47f1615002623d847d03a5001600e84ad000a002402583d700ae013425a80ae809b163c02685d90212012c1eb8331001200b4002843b003a12b419f82f9072e113409383c30796025c04984bb023e191467584ed0a66301416b840106de16fc1c883d50aea13ec0a6812b050603c407981310022066402f4093813e024c02b801d014e12b204fc3cb00ae007425683d1013e02be20c80a786360e9a04fc3970b1e139c002843b08fe01342ec800900960f5c016844d035a0e9c38483dd1619025e004806b09f63164002843b072e0f2c23f858f009a1764084811f0bcd013602b804b07ae0074256800508760e5c2c7800910be036c1d383cb0636106404f83d109ce0f34026806b067213ec29184c30975015e02583d70662001421d83970012015c04b885f079611fc2f5409780ae012c1eb83310b1e00242ec810901da179202bc3970b1e015c2ec8109014e0e9c1a98027012e0522053c05700960f5c198800508760074256833f0b1e0e5c0048419014e0f2c565803300820e9a053c01d095a001421d84190bb20e5c06183a680af012c1eb800508760074256833f05f20e5c226858f0012217c1d383cb00ae13ec16186a30b120f4404f84190ac6086204fc33109ae083a026c397000a10ec2c7801d095a015c27d839114ce16e41d3804b07ae) (ReplayFast.packedGroup 6 0x1bc01d80330116216442a884b109a1134310801c811700e4037846500ce022c012810b0202048c036410185ee00ec019854f0a8e170468a88b50a661c6201cc0330072008c0808103007600cc1088abd16ae35dc2f041038066084423c865d0076336c59e8b5f00f2002c0098045185a2d2413381ef08ea049c2048af9166a09bc62983491605040601d8033012623d4465885b1176076c0bc84ed022e0064481806d0a9e17046bb88fb07be1224231408b8066076405e88b88007008c00181030116023442d408b811604f442c408b825611341a881030d76000c049803b027a2154424838f0202213401d885506860bdc1e4808b027104f604681028257000c049810306a21aec0958849021e03fc426813998b2211a095c00302470434049410380060d4401d8033116a212c45c88bb0126008c0868041871e0d0c226806705ee00940918d15067615442bd806d08b20c0a001c35100060104011812b18a60c64081412b8066074409585d311722c940ea88a68257074401981dd03c634ac2cb40418006010409e410380661454086808d1165010601d8033008234f4081410b8066023445c410384221f2c5a48bb103de0a1c59e8d0d00f1010601d81268007008c019884b10b2000c24584890d9a2172001c03b10a621640028351000601041f288491aee049a020c32f00820d2a001c03b10aa214c42c800506a2215c1ef8041000621341e4876119f20bd2001c00310ba2164019884b1a3e16f42bf875905f9000e019884b0076215442c874100061882020c03b10aa0e3c019884b10b20f141ea885d0c8e2134001c033109600ec42a8859000a24f467c884880030cfc10c800100060102045c06b07222f54677403b8206214c0118103000a27b4428808b025600ec6ba821116be2cf442b8b3300f2140418d885d025e042c00984e7079a212437c88188217058467c8291176100ee081800513da214417c8023079e00cc425808b10b6113419f803b10ae35dc42e8115028e211a081c08b0066019c08181d103ba02f40f1859711322c9445d844d021621ec08289ed1162008c17c833f0e1e018445983530722024422c833a8217022c08181dd0066078c44c80bd19f605842cb813303a206dc3cd86b318f606ac45b8189164a22ec4f688b1193a008a081c103065e042a081c455006604e404580330046006404682a71166043427383cd00da040c2a7854d00c2170456b8d4117c20cdc1a9846110f60bec1e78c610d8d042e011810b011600cc09e89ed011a22dc45883df0636247c07b8b3b04e504f60198139811a165a085c08d011600cc45b859710f627b437088b10a9615fc633802281670b7c172826716a22c741508870811700cc01cc0b3117100ce01c803311f2022c6ba88f2811700e42e981fb007223ac42c85d3006623e4086808b11fe35dc4808343003201dc03c8013024217d42d685490df201b2045c03911d60e3c42c85d3006623e400c87ad0f56081c639888500f223840e8810d0792048419e806d0a8e165465b4033807223ac01c85d3011623cc01989ed11c100ce01c85d303fe022c47981330f5a1eac078826710b2043420780330b1215242be802300320a7c5cc806d102e2e9c31a81d107ba334444040338072022c47985d30046042c47f8ca900661732085c0390216174a045c40f0072174c09c88ff18e62c5c4708033067a008c14f808b0b120c2c1fb8b6e811700e442c85d3027223fc63988e10046103c14f8b17008a0044103807903fe1eb43d5857d17322e9c62d863511020d44168808a827300e409c88e10ba6008c2e68033172e358c31a413980722ddc2e94039827a2ddc09f803910a618a40a488dc807300e409f813911f635640a6813f0272215c01c88fb07920e3c2a189e7118d04e601c813902a605244714153827200e40ae8165027e04f40ff8207195a07440a98022827300e40ae8165029a04fc09e81ff10b6212410383e1195a07443d4885d027a07fc09f82070f1e1e2c4628229037a09c460d8af100f22c5c0228849027204ec0b5884503f2008a0b5c013015603ac5d84165827a07fc07b810d0f1e1e2c42d8207162e01e4008800b021e042407f884d108a3414423415d807204f40fd893703ce071c3d8822482a7053400a855d07be0c643d48c5311c9053609f8139029900e609f81390072053642a88df11e205262ae8022807301cc09f802300720054589831918a623942ae88fc8073085c11f80230686113409f813d0f1a1e3c3c4885710a2063c1fc831b04a61634236803903a207c41128848827f35dc09e802305ee085c11f81ff027204fc3c7885510ba214c1c784e7078e052442d844d068613e423e85cb00160124022885116a62fc42f987850d46066c1fa8847047a21120a4c145027904fe09f813d027205140fd85cd16ea024c48188f50026130416581df119504fe09e80230032019c17b8139089a01cc08681fb0b9a004c0e482cb03a21c8c0368b050a8e11f468a8124827b04f400280230eb2016209ec139053600140a9846f071e0f1c011801900b22c4c2a985cf030a117209cc13d02721e3c3c5813f10ba0f4c09981ff05c203c413381fb0b9a01e4113801305d204bc0f48bb4828f01ac351413f8a1a008c1e78d7509c60f7c42b413d800a04e60118205002904d617782388263)) (q (ReplayFast.packedGroup 6 0x308a011c207045100860028019983e000a004c00519e226fc524400794b6010a002c0070046002400280210032019401284e700dd00960118005021a00940138d750011009e0038009003201940614025800a00cc012800700120064032802100462cbc2d4855114b201b402080268067001c004801900ca01c2013ca3f0b3100860028009000e0064032805880130014010817f000e00840d980250096074c01184e7004e00640f6844d001204340468b05098e078c42f8a52804f000c0258021000e036c198808d098e1e44600803a8043001c0108019004e0014019885f113600fc1868b850a0900fe01f80570ad2111a01fc023004a2e140ce810d044100ce0258021004e0314002802300320cc400380db05ba0a9c1a3802507be139c243844d021a00fc582807f0636074402085fd0459009e0028019011a001c2cc889b006500860108027018a1662013c067009a001401280210046139c1ef8487011a01f44028027022e341c2b7407d811a164c24383df0046139c012810d0112000403e8a2708c501f600386050081019e002802100b3012c32a404d80e20086025804d0b5e0ccc243805700420f843214057800a04340114021800a00840b486428043008c02580210b5e0bd422387790cfa078c1fa82b50ddd013600380050096008c3be8b8500021e4442f889b059a18740ce85b303e6078c08687a8809700143908002808307740f18636806716bc5c285b2804f001c04281e5017a15dc1a08335015200ca011c023004e0ec4003800500ca199a013c0fb000a001c00080db0056052c0118b8502b21272011c6750009001e07d80070001008602585ae800f1e440118007004e0a5c02b8005071e0e942ee8021022616bc0018331079202340a082dd00fa0cd2013c027000e008c02b8005004a01041c780fb0002013408989f300b201bc2d983c90636062c0bf83dd0b490166002800700ae008c0138025008203ec000804d02260d4c1988c53071e019c02c86550ca20f1c04e859f0b3608b42288c9480b3044c198838f00ce0d2c1e281510316166c2cf83dd07be11442d28c9503e90136198838f0a5215841e4810d02820234296807d0a81010600280070aaa044c1a98023047608ac0578937026d009e0028041004e0c8c003804d18a6195405787b902260e3c03783c70865013633d804180ae008c01380410031012e273833280830c8c002840f0db61f7c653836905ea18746418c0f06e6003431f81af0bb608041688477059e03d408d8a2b0cca19f4218867e804f001c0138005008206cc15583a1071e02240008ca70c3a035a020c32300460c4c36d805707fe098420d8251113d009e011832306261b6c02b802707fe2e041308c53190611cc2b6837301a6141c2478442804f109c00240078046001c01383b1065a19aa013c0070296008c00286750efa00043908c83181e003c01d400782960a1424e80410636157c01385c307be0c042bd8ac7000e00142e1831b020a2e142278700808312740a5802300ae0ec4197804106960ec40008005065e0a7433a4041800a0fb43624023808203ec0114041809a0104040804b000a00643908333061a0d0c1c780670b5e11346a0847d1026167c0f18083194e111a025c005022600641c780590632022c01681a51596018c066804b03a20f242cd408b80320e3c1e4837107ba169430e4081808201341d2800500321c842b9839b04921582020c04d008203142a04041808201c606282dc808300141a9811300de0104046834680df02342cc404d850a155400280af06ce0014089801906620a5c1a98721046a08ec115807108be04dc1ee81d10cdd00ee0fe8c3916f100ce51c8000804701cc1a2401d809e000a00cc0fb0001000e0448001800200cc062859680030064429801d0002000c422853701fe211a001c001003204244294001804600cc00c884b10b2013442d847f089a214c01d88550f161e3c00e800305ee01bc3ca8001065e020442e850309ce2a3427c85a70b3e170468a845b0be20bec2f74081865e0f545ac84d7070a02fc63180b30a7d000600e81eb02c2006442d88530066212c42c885700020f7c42880491aca10fc0e6884505060a1c073884680df00ec42a83430066212c42c847f071e212435d856b06a601ac42288470232179a026c01910a600cc425803b10aa216400e8cf91092075c01183e5009a35dc42e848b0f31013642c88490066212c42b81bb05ea16d200cc01d007600cc00c803901250066086810b009a022c01182f70032019c00e803b006601b42a3806f1146345401c88a880df03640858019009a022c036854b0afe153c2e0802307ca29ac3468ad5171201bc04040d982160064026808b00da152c2bf854700460bdc033803b006622d444c8d150d1a01bc43d408b806613c2037c01d007600cc04688bb00c3084459e80790026011429b8cd6809b008c085801d000600ec0198cf902c207ac049812300de32d421f8c51198e1d141ee806101ca0bdc033803b0066013445a88df03ba0362026c44d05ee01341418c9880df007467c8123012607ac01182f70032042c033803b006601bc045835310f621fc0ee8d15182d022e001803b0066010445a81dd08fe1ba2037c01d19f200cc072403999f2084459e8079002601145d887cb050e04ea00ec0230072) (q (ReplayFast.packedGroup 6 0x9e00280210066013402b800b00da0fd404281ff183e0004032806f05ea14245cf8317004e012c2748071012a2f5c1f5849904ce065c595837b0172021c23e8ab48097001460f8001152625a451c8a96804f001460f80010706099406a8197023e041c318839d00950086019804d00ae002c03683f5004e019403780210a12312c1c18238809713a454b4027800a02140ff85ab17890086002800b183e00040258005006601340428057001601b4010806503fe307c03e8027000a028c203841506f61674624407d800a015c005803300da0fd403780650a1207fc03e863f06e6275c20580a480fb001460f81bd04fe09dc11c406f800a307c0008aa7156e28e44ca402784ca065a010c00507ea307c000811f020e01c400884370042009c1ef806f032d008633280530bfd002e0028b77007e002a008c5fb00a601542fb400b800a01f4010827500220e0c1bd837f0076015c60f80010e460fd40388095001602c2038c11f020e19b402986028017002c2e64021800a01fc0ff8033007601b4032840b0a1201f402b804d01020084041809109ce022c0388005183e0004171827907ea186402886c88117001460f800101160b8c13c83f5010e115c23e8aa913422ae44558a988123001460f800115622aac34289a28117001460f800104720fd456680890c59020e002805700da00ec03e807f0066019428481ff08160134040802104ee307c000841d00e301b4019803b00ca142411c83f5007f1c7c002402180e2104c2438277004200fc1ef81c10e4a146c3bd4081800a095c04282f5032e218a03fc00500fa095c042804d006607fc197814500f501f60028085009a00cc0ff8267099a123424c84c900fe0cbc122807d088501fe002804d006607fc0428267091a132424c84cd0022015c1f5806f069209b2038c005183e0004092838f00e228e44c589f1135101c64c08a9d01922aba037c005183e00046658825105e1a143e64011800a00ec0338b5300ae07fc1a58c8306320044246849907d601bc41280150f9901be00284c904ae102c60f84131ac606f2008c00516a600ec03381ff1906102c1a5831900ae0214026803304ce07ec2e689c516ea01e4008800b00261c8c03782f5051e0f6c0e78c0d00e203741ab407187ea041c340828908221a22037c72300de005455580b5155101be39189a3016a2682033c00518e601ba01dc00500da0214026803303fe35dc1ea80710076019a038c48d092e353c5e3857880db2dcc0024057800a307c000806d00e235dc02b4071800a2ddc002806d009a00cc03883cf00fe0514032407f800a02140ff8c1f0002015c197807b04ae123424c84c9048a060c03ec1a707e501ee133819f106101c6002806d183e00045a9805680df00145a9803303fe081c23b8adf00f210240978d6680db00140368c1f000202244c8403b800a17340098aed03f601e40978b77006607fc56f807b0076102459a82e880db00142078085009a00cc0ff81fb0b9a2ddc03c8013025e2bb4036847915be01ec01d82e1081213641ea863280db00140fd85cd00260a3c5768079025e0134019809700da0f540378021134d01be0028b77081e07fc2058085183e0004037826700e209dc13d841310c60bd2038c00507aa0fd40fd823904fe08a2037c0890fa101b60028033009a07ec03c812f0b9a004c576806d051e025c5bb840f03fe102c042834b06322dd40e782f501d601bc133807104ee09ec2094071800a21ac2078c1f0452306c612827f01560ca408889a7155a058c530406f87ea095c2648841190a1742036c0050b9a004c0fd808503fe019c246857909c2073a033c26705c213645d24065800a07fc639820708ea102424f8be480b300141e7811480af02244cf404d800a01140948074807f00fc4bc4043868618945974035930a00d4021404b8112263a01fc03f1301010e4cb898512f2266c5cb894880830e8c4c7403f92ea25fc240897a80670014101812d00f1009e3dd8a41097e297a00dc005001200cc0128027183e000400d83cf16a627b40448983128e25dc071898f12520c6c01a85850322033c5b64033800a009c0788133079e307c020808503fe099c0128b5305ea00040448033183609dc08d80f90b6200fa019c11b01f200140138c1f0002022401283cf16a600cc17a815f125a25ec3168091127d00ce0028027183e03c409983cf008202140ff826704f6008c019834a807f185433c402380460012019c00506ee009c0788133079e307c020808503fe099c13d84d9004a03444f683bf04362f6415c803e804f00140258027149200941e78085026603e4021804d16422cb41988b1f006609f40c081b904e209dc1c5827f06c20ef41c68803192214ec27582d9080100ce0028331165a0214019404d85ea00040dd8089019625044af8c3d0c5d010e00280271492012c6bb82a7008600043418089079a2554490855b1269010e00283cf065e2c7c0428133007a2cb41a7804280970f3c0478b370001010e5ad803397be018a012c027000a00cc0128001011e02244f68a49126a1a0c4aa892112ae0c7427a404184ae03841c3403f800a03e45a98001011208a4103809f052a192c1fa814f09b200141038d2d069603bc18c861312f500ce6b18004804f002408d4025800a0f3c042803d16422cb40168331163e) (ReplayFast.packedGroup 6 0x8400581c3007e01040c380850092042c050813506d2099c1918011004e013c0018d7705ca2b8c29b80310052005c0748015148204cc04a400b800a010401f82870646008c6bb80050646010401f8287004614dc1d48011001600ec02a804501ca02440f180d2808b044c0088005004e04840018045018a024c07080cf06a605b202ac08900f9011608980430112048a01dc01f0031008e1f781cc8017001401383a9186e0104050814d007e021429b8021030e0124085813506d2099c191801109b60114011803b0226013c001811d00aa002c37386df09f20d4c0614055809e0154029860f0c0e1834094851b0c1501166418004807f001409a802719060f541b9811307760fd40578238802300440028049021600845ed80b3010a009c19281011962031c0b380a1075235dc1b184db022630dc09f83f5008a02bc01f4045800a00446bb8085004201240598027064a0404063816701420d8c09f83f5021632c426d80230076011451e8040802300140a280108053000c19080ee8023001409a813d000a0084059814d080e0c8c0b080490e8631640768029020e2cd4008804500760d2a022c00506460e3403883d5028100460028021004e0284027808500c2015c0084005800a0204044800300de01b403580ad007201a2002c0810112034c001806f00da01fc18e806b1aee044c0738083151a001402240838006168c2bf8ad5024e025a040c08901a6000c037806d00fe0e3c19e831d05ee01f40408d77065e044c091809901ce0f1c27c844d0bde1fac64a814313550206044809f00dd01b6044806f1aea027c6ba808900de01ac001806d016a14dc03480ac80db02246ba806d0206000c06980d900de01ac04280ff01ce02b41ef85830b0201a42e08ad7054a044c59984ff04160cac1728d0280d7020c044807a80d3039c08b80d30af616042c38ad718ba01fc1e7808100d202d4035839114ce052c03e4081879e000c18e80d30a6e0204087806919da0d74184807c813f000c036807d13e2039a041c0830112034a04ccc37191201e2041c00301060c74044806e8107026400d8083011201fa041c9f30007032400180830752027a041c0030106029c04080bd00d60e440a880bf14ce038a053c0790162000c1e780f100020be40418587017e2bd419f80a91aee038c08980a7089a051c05e40038196037400180f10242020c2ca833118a6044c0988115017d020e07180dd02a6044c6bb80a902a202fc06b8085011204340008569025a00b4041415382a2167c28680e313a202f402c80cb071e350406e4151822a000404480dc822b00f407e40ef811201b2030c04b01dd00160308004814f0454002400b8016029a01cc005001600e20a7c70f000905363a28004829733d40024127824e0012056c00b015901a600580688293002c4b1414599b600120a0c00b09d504fe1208004827b12ac002413b9762001209cc405000904de5a48004826b275c002413380162492097c00b159d04b65f4800482570b1c0024129801610aa091c00b0d8504760058682822f002c402411380160a9a088c2130009043e57d800482170d3c002410382660012080cc4d000903f659e800481f72d7400240f58016194a078cb21000903be0058afe81d7002c5474047808e0012073c00b12bd03960058a7e81c7002c53a40e180162a1206ec00b12a9036600587bc81af002c40540d580162a02069c00b12b103360058a328197002c53840c9801629ba062c00b1469030e0058a36817f002c53b40bd8016291205cc00b148502d600589348167082400240b184220012057c00b05e102ae00582f28153002c53940a5801607ba051c20d0009027e0058a6c813b002c0dc403d807a001204bc00b128102560058a548127002c52840918016293a045c00b1459021e0058a568107002c526407980f2001203ac075000901de03b8004810304bc002407f8016256a03ec00b12c101ee005892080df002c4ab406d80162572024c0490009019e30480550c2101960e88caf000f002c003405785020fc2025c005008e060403b4045801625640878804807f133c01f85250a3214c4399403f807e14842958786807f1cbc2898730806b002c15d8ca30579007e0058105021a1fa200cc3550017001400c80050016193c00280350e8e00d44d2803f006a267c0028035183e000418f8af50b1215f44be801f0602358c1dc4035800a358c002800b0082193c01a4041800a12ac4eb4035800a021402081ff0016307c000804b008a07a401f82f5077200d408e80fd01e20f3c33c8b1f0036055c06a85fe807f35d401f4045800a173402281fb00f207fc0058c1f19a632b46ba813a809725e44bf8975128a35d421c897a80830eb401fc005001607ec2e680790026011466f81ce807700141c08558806709545e140278bae0012011c00506f21ca2010cc110009005638881550cc9002e01d803f00420d24010832f06460c6400580570066019c02c8509000a07fc2058c1f000201bc01380150045009e020898c80472a6c5508a9f05462a92010c34b000a0fd40058085009a00cc0ff80270096067c0108c4b06ea008c4eb807a8097095c26484cb026a20da010c005004e0084019804d00da02140ff8267033e136c0258d47092612f41c48b7706d5012e013800500660214026819f10c5)))) (q (q (ReplayFast.packedGroup 5 0x9c03a81210002006c0048109125614d401781308013009c03a8121001a010c4a481d7133100162728003000a01f4069802700020f3403a800b00f60484021856700fe002405a4031806e264a016c07301a9003600680238042000601d8000801b0214286803f001a006c010803b007200f4025850d005a00fc010803b007a006c01c802700ea01140068085008e071401884c901a2008c15c8057023609fc07d403d809e004413c8040806314340188011047100c6013810b00761434020812f0471003600d850d07fa0144018803f005a0acc15482b5055a02140108027008a00ec02480750216177c00c8047001a00f40798139006602ec063804107120274220805d00be195c32f85f90c92196c32c830704c5017e10f851f073e000a02ec6010cd2193433e86710cee09a4258809b05f602da01fc50d07ea00fa02dc021007500fe02d850d003602642f0803e80b71434057802d010a0084052804b8092132411c40398072026200ac021002900c6643842300f100b62868021005a013c008827900ad00b602980750a1a042c01884cb004201dc042803b0092000400c801b001a178404c8c870a0e123c01e802d023618e431d82bb01e900b600c800d000203cc088811f005a0adc1388040807b03dc3714031809600c432081550db9007e04283cf00762c7c00f4031804200ec01e8001806200ac000403d8a1a00840298075023e046c026805d007a0146246849709dd00f6010850d0096016c376803b0dba014c0858085007a1bdc29786f2807b0e0c028803d04d5017604286d9195e132402480d080b7056c36e404b8096143402782790022008402bc03b0081014e01080268097012c02b80530d5e1b5c10e80050075014e02980570a3a147c1bf86d480af012c029834b07060142025c05309920214025827f0042009c03a80fb0076007c08d80f90c7a147c31c4053929610a2028c041000a014c028821d00cd014e30380530d59015609b801301f900fe07e8013027500f601e803f04cd013e09580aa802304ac0084047808e02cc03b4049804e011401d8029003201d2022c02700ed007e013802b00ea01dc00cc01904fa000600f8000803300640004015802a0002020c063000100fe0da8000807b0684000403b86620002018c0db000100b606f8000805700ac0004029805a0002013c03d0001008e26480568043023c002401f807a017200cc03d00bd005601e805a802309dc055400b8032052408280cc800b00140a28005008200fc1438ab300220054089805500160744001802101ca024406980cd089a11f41f2801f095d008600283a90292011200ac005029a) (ReplayFast.packedGroup 3 0xd408c81cd001a000c000850d0026003c03a8009000a013c13c8014800b0034000800300ca03440024009809a00440328271184a1234125400584720006000800382c200340e88053004201d40148017168a030400f80248003001400e8005001a074402a84e5004e000403a812100060234016800b01f200341e68009005e078c0458567017100be00d80e0801700340e88055000a0004286802700ea0484046802d09ca016400580090126078c0704009801a010c04381e301d5000e0468002800b00340e88055000a00c400681d100aa0014004894f03ae2692004c00d03a20154002808f001a074402a800509ca)) (q (ReplayFast.packedGroup 2 0x40014005800226543ec8933004e01d40228085024a33844f985a3063215fc00c802912a21a344d34003811a044a000c023001a000c00380050236006c000800980a601d2000c50d001a074402a80990002000c019804f057e034411c4005808e00340e880550002000c286800718be0a1c0a780a30132) (q (ReplayFast.packedGroup 1 0x4015800300360012000c00f00120084000800d011a001a005c0030015003e0108044801b021400c40018002044a005c0011301001e00087d88007) (ReplayFast.packedGroup 0 0x84000803b18a50006010800b00b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18739 : (runProg 6 (evenMask 217) (s18739,get4 s18739 0) p18739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6354,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,(R Z7136 u98 98),Z1181,Z1181⟩,Z2627,(R Z4917 u120 120)⟩,⟨⟨(R u8 Z356 8),(R Z6761 u118 118),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1430 91),(R Z7676 u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2864,Z5181⟩,⟨⟨Z678,(R Z6882 u118 118),Z678,Z678⟩,(R Z1735 u38 38),Z3251,Z5601⟩,⟨⟨(R u91 Z967 91),(R (R Z7000 u70 70) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2267 108),Z3637,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6550 u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1248 u72 72),(R Z7167 u118 118),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2656,Z5058⟩,⟨⟨Z485,(R Z6800 u110 110),Z485,Z485⟩,⟨Z1528,(R (R Z7755 u98 98) u110 110),Z1528,Z1528⟩,(R u121 Z2940 121),(R Z5294 u120 120)⟩,⟨⟨Z724,(R Z6905 u70 70),Z724,Z724⟩,Z1834,Z3274,Z5736⟩,⟨⟨Z1025,(R Z7032 u70 70),Z1025,Z1025⟩,Z2348,Z3743,(R Z6006 u110 110)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6708 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,(R Z7282 u110 110),Z1348,Z1348⟩,Z2682,Z5101⟩,⟨⟨(R u91 Z550 91),Z6830,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1571 27),(R u121 Z2982 121),Z5402⟩,⟨⟨(R u16 Z778 16),(R Z6947 u70 70),(R u16 Z778 16),(R u16 Z778 16)⟩,(R u37 Z1971 37),(R Z3316 u120 120),Z5777⟩,⟨⟨Z1041,(R Z7062 u110 110),Z1041,Z1041⟩,(R (R Z2430 u103 103) u109 109),Z3816,(R (R Z6062 u70 70) u98 98)⟩⟩,⟨⟨⟨Z191,Z6732,Z191,Z191⟩,⟨(R u91 Z1388 91),(R Z7565 u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2778 u38 38),(R Z5144 u120 120)⟩,⟨⟨(R Z612 u80 80),(R Z6853 u118 118),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1641,(R u121 Z3138 121),Z5467⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6980 u70 70),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u108 Z2197 108),Z3441,(R Z5839 u120 120)⟩,⟨⟨Z1113,Z7114,Z1113,Z1113⟩,Z2554,Z3881,Z6122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6454 u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1186 85),(R Z7142 u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2644,Z4941⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z6769 u98 98),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u85 Z1482 85),Z7681,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2872,Z5185⟩,⟨⟨(R u16 Z684 16),(R Z6887 u70 70),(R u16 Z684 16),(R u16 Z684 16)⟩,Z1787,Z3262,Z5656⟩,⟨⟨Z989,(R Z7007 u70 70),Z989,Z989⟩,(R u108 Z2273 108),Z3644,(R Z5953 u70 70)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6562 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z7171 u118 118),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2660,Z5067⟩,⟨⟨Z499,Z6804,Z499,Z499⟩,⟨Z1535,(R Z7764 u98 98),Z1535,Z1535⟩,(R u121 Z2944 121),(R Z5309 u120 120)⟩,⟨⟨Z761,(R (R Z6911 u70 70) u110 110),Z761,Z761⟩,(R u108 Z1852 108),Z3279,(R Z5747 u120 120)⟩,⟨⟨Z1029,(R Z7036 u70 70),Z1029,Z1029⟩,(R Z2354 u38 38),Z3749,Z6016⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6717 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,(R Z7347 u110 110),Z1356,Z1356⟩,(R Z2698 u120 120),Z5116⟩,⟨⟨(R u91 Z558 91),(R Z6836 u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1586 91),(R u121 (R u91 Z3029 91) 121),Z5406⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z6954 u70 70),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R u104 (R u102 Z2048 102) 104),Z3373,(R Z5784 u120 120)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z7086,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u16 Z2439 16),Z3821,(R (R Z6080 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6738 u98 98),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1397 27),(R Z7640 u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2824,(R Z5153 u120 120)⟩,⟨⟨Z645,(R Z6870 u110 110),Z645,Z645⟩,Z1650,Z3173,(R Z5477 u120 120)⟩,⟨⟨Z883,(R (R Z6986 u70 70) u110 110),Z883,Z883⟩,(R u108 Z2205 108),Z3491,(R Z5848 u120 120)⟩,⟨⟨(R u85 Z1123 85),(R Z7118 u98 98),(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2582,Z4561,Z6134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6478,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1190 85),(R Z7159 u110 110),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2648,Z5002⟩,⟨⟨(R u1 Z411 1),Z6775,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1496,(R Z7686 u118 118),Z1496,Z1496⟩,(R u121 Z2932 121),Z5236⟩,⟨⟨Z688,(R Z6892 u70 70),Z688,Z688⟩,(R (R Z1813 u97 97) u103 103),Z3266,Z5711⟩,⟨⟨Z1005,(R (R (R Z7024 u70 70) u110 110) u118 118),Z1005,Z1005⟩,(R u37 Z2285 37),Z3663,Z5958⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z6590 u118 118),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7227,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2664,Z5083⟩,⟨⟨Z509,Z6820,Z509,Z509⟩,⟨Z1543,Z7793,Z1543,Z1543⟩,(R u57 Z2955 57),Z5376⟩,⟨⟨Z766,(R Z6915 u70 70),Z766,Z766⟩,(R u108 (R u104 Z1862 104) 108),Z3283,Z5751⟩,⟨⟨Z1033,(R Z7043 u98 98),Z1033,Z1033⟩,Z2395,Z3754,Z6024⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z6722 u70 70),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z1379 91),Z7507,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2760,Z5127⟩,⟨⟨(R Z589 u44 44),(R (R Z6842 u98 98) u110 110),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u91 Z1596 91),Z3052,(R Z5413 u120 120)⟩,⟨⟨(R u16 Z787 16),(R Z6958 u70 70),(R u16 Z787 16),(R u16 Z787 16)⟩,Z2117,Z3380,Z5796⟩,⟨⟨Z1095,(R Z7092 u118 118),Z1095,Z1095⟩,(R u108 Z2467 108),Z3830,(R (R Z6092 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z6744,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1422 91),(R Z7647 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2850,(R Z5161 u120 120)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6874,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R Z1656 u80 80),(R (R Z3208 u110 110) u118 118),(R Z5503 u120 120)⟩,⟨⟨Z909,(R Z6990 u70 70),Z909,Z909⟩,(R u108 Z2254 108),Z3564,Z5852⟩,⟨⟨Z1148,(R Z7125 u118 118),Z1148,Z1148⟩,(R Z2591 u98 98),Z4617,Z6154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6492,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1202,Z7163,Z1202,Z1202⟩,Z2652,Z5045⟩,⟨⟨Z459,Z6794,Z459,Z459⟩,⟨Z1507,Z7728,Z1507,Z1507⟩,(R u121 Z2936 121),Z5265⟩,⟨⟨Z703,(R (R Z6898 u70 70) u118 118),Z703,Z703⟩,Z1818,Z3270,Z5724⟩,⟨⟨Z1018,(R (R Z7028 u70 70) u118 118),Z1018,Z1018⟩,Z2335,Z3670,Z5982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6682,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z7237,Z1329,Z1329⟩,Z2670,Z5091⟩,⟨⟨(R u91 Z541 91),(R Z6826 u118 118),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1549,Z7844,Z1549,Z1549⟩,(R u121 Z2977 121),Z5380⟩,⟨⟨(R Z772 u80 80),(R Z6923 u70 70),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u37 Z1886 37),(R Z3311 u120 120),Z5772⟩,⟨⟨Z1037,(R Z7050 u118 118),Z1037,Z1037⟩,Z2407,Z3810,(R Z6046 u70 70)⟩⟩,⟨⟨⟨Z187,(R (R Z6728 u70 70) u118 118),Z187,Z187⟩,⟨(R u91 Z1383 91),Z7511,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2771,Z5139⟩,⟨⟨Z605,(R Z6846 u98 98),Z605,Z605⟩,(R u16 Z1622 16),(R u108 Z3097 108),Z5461⟩,⟨⟨(R u16 Z796 16),(R (R Z6976 u70 70) u110 110),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u108 Z2159 108),Z3417,(R Z5812 u120 120)⟩,⟨⟨Z1109,(R Z7108 u98 98),Z1109,Z1109⟩,(R u121 Z2529 121),Z3862,(R Z6100 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z6750,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1426 91),(R Z7651 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2858 u103 103) u117 117),Z5172⟩,⟨⟨(R u16 Z672 16),(R Z6878 u118 118),(R u16 Z672 16),(R u16 Z672 16)⟩,(R u37 (R u1 Z1672 1) 37),Z3219,Z5508⟩,⟨⟨Z933,(R (R Z6996 u70 70) u98 98),Z933,Z933⟩,(R u108 Z2260 108),Z3613,(R Z5858 u120 120)⟩,⟨⟨(R u85 Z1176 85),(R Z7132 u98 98),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2600,Z4910,Z6166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6362 u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1182,(R Z7139 u110 110),Z1182,Z1182⟩,Z2630,Z4919⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z6763,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1447,(R Z7677 u110 110),Z1447,Z1447⟩,Z2866,Z5182⟩,⟨⟨Z680,Z6883,Z680,Z680⟩,(R Z1737 u38 38),Z3258,(R Z5634 u120 120)⟩,⟨⟨(R u91 Z971 91),(R (R Z7003 u70 70) u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2268 108),Z3639,(R Z5870 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6554 u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1249 u120 120),Z7168,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2657,Z5060⟩,⟨⟨Z488,Z6801,Z488,Z488⟩,⟨Z1529,(R (R (R Z7756 u98 98) u110 110) u118 118),Z1529,Z1529⟩,(R u121 Z2941 121),(R Z5299 u120 120)⟩,⟨⟨(R u16 Z726 16),(R Z6906 u70 70),(R u16 Z726 16),(R u16 Z726 16)⟩,(R u108 (R u104 Z1849 104) 108),Z3275,Z5737⟩,⟨⟨Z1026,(R Z7033 u70 70),Z1026,Z1026⟩,(R Z2350 u38 38),Z3745,(R Z6008 u110 110)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6713 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1350,Z7308,Z1350,Z1350⟩,(R Z2694 u120 120),Z5104⟩,⟨⟨(R u91 Z554 91),(R Z6833 u110 110),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1580 91),Z2998,Z5403⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z6948 u70 70),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,(R u37 Z1972 37),Z3326,(R Z5779 u120 120)⟩,⟨⟨(R u85 Z1069 85),Z7083,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R Z2432 u103 103) u109 109),Z3817,(R Z6066 u70 70)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6734,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1390 91),(R Z7633 u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2779 u38 38),Z5146⟩,⟨⟨Z640,Z6854,Z640,Z640⟩,Z1643,(R u121 Z3144 121),(R Z5469 u120 120)⟩,⟨⟨(R u65 Z866 65),(R Z6981 u70 70),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u108 Z2198 108),Z3443,Z5841⟩,⟨⟨Z1114,(R Z7115 u118 118),Z1114,Z1114⟩,Z2557,Z3887,Z6124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6456 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1187 85),Z7143,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2645,Z4955⟩,⟨⟨(R u8 Z365 8),Z6770,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1483,(R Z7682 u118 118),Z1483,Z1483⟩,Z2874,(R Z5187 u120 120)⟩,⟨⟨(R u16 Z685 16),(R Z6889 u70 70),(R u16 Z685 16),(R u16 Z685 16)⟩,Z1788,Z3263,(R Z5689 u120 120)⟩,⟨⟨Z1001,(R Z7008 u70 70),Z1001,Z1001⟩,(R u108 Z2274 108),Z3645,(R Z5954 u70 70)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6566 u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7182 u110 110),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2661,Z5070⟩,⟨⟨Z506,Z6805,Z506,Z506⟩,⟨Z1540,(R Z7765 u98 98),Z1540,Z1540⟩,(R u121 Z2945 121),Z5311⟩,⟨⟨Z763,(R Z6912 u70 70),Z763,Z763⟩,(R u108 Z1853 108),Z3280,(R Z5748 u120 120)⟩,⟨⟨Z1030,Z7039,Z1030,Z1030⟩,(R Z2355 u38 38),Z3750,(R Z6018 u118 118)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6719 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,Z7501,Z1357,Z1357⟩,(R Z2699 u120 120),Z5120⟩,⟨⟨Z560,Z6837,Z560,Z560⟩,(R u91 Z1590 91),(R u121 (R u91 Z3038 91) 121),(R Z5408 u120 120)⟩,⟨⟨(R u16 Z783 16),(R Z6955 u70 70),(R u16 Z783 16),(R u16 Z783 16)⟩,(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),Z3375,(R Z5785 u120 120)⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z7089 u110 110),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u16 Z2445 16),Z3822,(R Z6086 u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6739,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1398 27),Z7642,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2827,Z5154⟩,⟨⟨Z647,(R (R Z6871 u110 110) u118 118),Z647,Z647⟩,(R Z1653 u80 80),Z3174,Z5478⟩,⟨⟨Z898,(R Z6987 u70 70),Z898,Z898⟩,Z2222,Z3495,(R Z5849 u120 120)⟩,⟨⟨(R u85 Z1126 85),(R Z7122 u110 110),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R (R Z2588 u98 98) u118 118),(R Z4573 u120 120),(R Z6146 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6482 u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R (R Z7160 u110 110) u118 118),Z1193,Z1193⟩,Z2649,Z5005⟩,⟨⟨(R u65 Z434 65),(R Z6776 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,(R (R Z7691 u98 98) u110 110),Z1500,Z1500⟩,(R u121 Z2933 121),Z5237⟩,⟨⟨Z689,(R (R Z6895 u70 70) u110 110),Z689,Z689⟩,(R (R Z1814 u97 97) u103 103),Z3267,(R Z5713 u120 120)⟩,⟨⟨Z1008,(R (R Z7025 u70 70) u110 110),Z1008,Z1008⟩,(R u37 Z2291 37),Z3665,Z5960⟩⟩,⟨⟨⟨Z88,(R Z6654 u110 110),Z88,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7232 u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2665,(R Z5084 u120 120)⟩,⟨⟨Z510,(R Z6823 u110 110),Z510,Z510⟩,⟨Z1544,(R (R Z7837 u110 110) u118 118),Z1544,Z1544⟩,(R u121 Z2973 121),Z5377⟩,⟨⟨Z768,(R Z6916 u70 70),Z768,Z768⟩,(R u104 Z1863 104),Z3284,Z5752⟩,⟨⟨Z1034,(R Z7047 u110 110),Z1034,Z1034⟩,Z2403,Z3755,Z6026⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z6725 u70 70) u110 110),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u91 Z1380 91),Z7508,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2762,Z5131⟩,⟨⟨Z593,(R Z6843 u98 98),Z593,Z593⟩,(R u91 Z1597 91),(R Z3076 u44 44),(R Z5414 u120 120)⟩,⟨⟨(R u16 Z789 16),(R Z6971 u70 70),(R u16 Z789 16),(R u16 Z789 16)⟩,Z2135,Z3382,(R Z5798 u120 120)⟩,⟨⟨Z1106,Z7093,Z1106,Z1106⟩,(R u104 Z2469 104),Z3854,(R Z6094 u70 70)⟩⟩,⟨⟨⟨Z326,(R Z6745 u118 118),Z326,Z326⟩,⟨(R u91 Z1423 91),(R Z7648 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z5162⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6875 u118 118),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R Z1657 u80 80),(R (R Z3209 u110 110) u118 118),(R Z5505 u120 120)⟩,⟨⟨Z930,(R Z6991 u70 70),Z930,Z930⟩,(R u108 Z2255 108),Z3575,(R Z5853 u120 120)⟩,⟨⟨Z1158,Z7127,Z1158,Z1158⟩,(R (R Z2592 u98 98) u118 118),(R Z4717 u120 120),(R Z6158 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6518,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1204 8),(R Z7164 u118 118),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2653,(R Z5051 u120 120)⟩,⟨⟨Z475,Z6795,Z475,Z475⟩,⟨Z1513,(R (R Z7735 u98 98) u110 110),Z1513,Z1513⟩,(R u121 Z2937 121),Z5271⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z6899 u70 70),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,Z1821,Z3271,(R Z5728 u120 120)⟩,⟨⟨Z1019,(R Z7029 u70 70),Z1019,Z1019⟩,Z2339,Z3708,Z5984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,(R Z7242 u110 110),Z1344,Z1344⟩,Z2673,Z5096⟩,⟨⟨(R u91 Z544 91),Z6827,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1550,(R u121 Z2978 121),(R Z5393 u120 120)⟩,⟨⟨(R Z773 u80 80),(R (R Z6926 u70 70) u110 110),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R u37 Z1888 37) u38 38),Z3313,Z5774⟩,⟨⟨Z1038,Z7051,Z1038,Z1038⟩,Z2418,Z3811,(R Z6054 u70 70)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6729 u70 70),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1384 91),(R Z7519 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2774 u38 38),Z5140⟩,⟨⟨(R u108 Z606 108),(R Z6847 u98 98),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u16 Z1626 16),(R u108 Z3098 108),Z5462⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z6977 u70 70),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,(R (R Z2168 u98 98) u110 110),Z3420,(R Z5813 u120 120)⟩,⟨⟨Z1110,Z7109,Z1110,Z1110⟩,(R (R Z2537 u97 97) u117 117),Z3866,Z6104⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z6752,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1427 91),Z7659,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2860,(R Z5174 u120 120)⟩,⟨⟨(R u16 Z673 16),Z6879,(R u16 Z673 16),(R u16 Z673 16)⟩,Z1726,Z3240,Z5549⟩,⟨⟨Z934,(R (R Z6997 u70 70) u98 98),Z934,Z934⟩,(R u108 Z2261 108),Z3632,(R Z5859 u120 120)⟩,⟨⟨(R u85 Z1177 85),(R Z7133 u98 98),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2621,Z4911,Z6186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6450,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1183,Z7140,Z1183,Z1183⟩,Z2639,Z4930⟩,⟨⟨(R u8 Z359 8),Z6765,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u85 Z1475 85),(R Z7679 u118 118),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2868,(R Z5183 u120 120)⟩,⟨⟨(R u16 Z682 16),(R Z6884 u70 70),(R u16 Z682 16),(R u16 Z682 16)⟩,Z1765,Z3259,Z5636⟩,⟨⟨(R u91 Z977 91),(R Z7004 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2270 108),Z3641,(R Z5871 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6556 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7169,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2658,Z5062⟩,⟨⟨Z491,Z6802,Z491,Z491⟩,⟨Z1533,(R (R Z7757 u98 98) u110 110),Z1533,Z1533⟩,(R u121 Z2942 121),(R Z5303 u120 120)⟩,⟨⟨(R u16 Z728 16),(R (R Z6907 u70 70) u98 98),(R u16 Z728 16),(R u16 Z728 16)⟩,(R u104 Z1850 104),Z3276,(R Z5739 u120 120)⟩,⟨⟨Z1027,(R (R Z7034 u70 70) u118 118),Z1027,Z1027⟩,(R Z2351 u38 38),Z3746,Z6010⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6714 u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1351,(R Z7333 u98 98),Z1351,Z1351⟩,(R Z2696 u120 120),Z5109⟩,⟨⟨(R u91 Z555 91),Z6834,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1584 91),(R u57 (R u27 Z3003 27) 57),(R Z5404 u120 120)⟩,⟨⟨(R u16 Z780 16),(R (R Z6949 u70 70) u98 98),(R u16 Z780 16),(R u16 Z780 16)⟩,(R u37 Z1973 37),Z3359,Z5780⟩,⟨⟨(R u85 Z1070 85),Z7084,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2435,Z3818,(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6736,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1391 91),(R Z7637 u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2806,Z5151⟩,⟨⟨Z642,Z6855,Z642,Z642⟩,Z1645,Z3158,Z5471⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6982 u70 70) u98 98),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u108 Z2201 108),Z3446,(R Z5843 u120 120)⟩,⟨⟨Z1115,Z7116,Z1115,Z1115⟩,Z2560,Z4149,(R Z6130 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6470 u110 110),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1188 85),Z7144,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2646,Z4963⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z6773 u110 110),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u85 Z1487 85),Z7684,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u121 Z2930 121),(R Z5188 u120 120)⟩,⟨⟨(R u16 Z686 16),(R Z6890 u70 70),(R u16 Z686 16),(R u16 Z686 16)⟩,Z1791,Z3264,Z5691⟩,⟨⟨Z1002,(R (R Z7022 u70 70) u110 110),Z1002,Z1002⟩,(R u108 Z2275 108),Z3649,(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7203,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2662,Z5078⟩,⟨⟨Z507,Z6818,Z507,Z507⟩,⟨Z1541,(R (R Z7767 u98 98) u118 118),Z1541,Z1541⟩,(R u57 Z2949 57),Z5317⟩,⟨⟨Z764,(R Z6913 u70 70),Z764,Z764⟩,Z1854,Z3281,(R Z5749 u120 120)⟩,⟨⟨Z1031,Z7041,Z1031,Z1031⟩,Z2382,Z3752,(R Z6020 u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6720 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1377 27),(R Z7502 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2703 37),(R Z5123 u120 120)⟩,⟨⟨Z565,Z6838,Z565,Z565⟩,(R u91 Z1591 91),(R u121 (R u91 Z3040 91) 121),Z5409⟩,⟨⟨(R u16 Z784 16),(R (R Z6956 u70 70) u118 118),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u57 Z2067 57),Z3376,Z5786⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z7090,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u16 Z2451 16),Z3823,(R Z6088 u70 70)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6742 u110 110),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1403 27),(R Z7643 u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2829,Z5155⟩,⟨⟨Z656,(R Z6872 u110 110),Z656,Z656⟩,Z1654,Z3178,Z5493⟩,⟨⟨Z901,(R Z6988 u70 70),Z901,Z901⟩,(R u108 Z2250 108),Z3512,Z5850⟩,⟨⟨Z1132,Z7123,Z1132,Z1132⟩,(R Z2589 u118 118),Z4581,(R Z6148 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1199,(R Z7161 u110 110),Z1199,Z1199⟩,Z2650,Z5006⟩,⟨⟨(R u65 Z437 65),Z6777,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,(R Z7696 u98 98),Z1501,Z1501⟩,(R u121 Z2934 121),(R Z5243 u120 120)⟩,⟨⟨Z690,(R Z6896 u70 70),Z690,Z690⟩,(R Z1815 u97 97),Z3268,(R Z5721 u120 120)⟩,⟨⟨Z1011,(R (R Z7026 u70 70) u110 110),Z1011,Z1011⟩,Z2330,Z3666,Z5974⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6666 u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7233,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2666,Z5085⟩,⟨⟨Z511,Z6824,Z511,Z511⟩,⟨Z1546,(R Z7838 u110 110),Z1546,Z1546⟩,(R u121 Z2974 121),(R Z5378 u120 120)⟩,⟨⟨Z770,(R Z6920 u70 70),Z770,Z770⟩,(R u108 Z1864 108),Z3288,(R Z5757 u120 120)⟩,⟨⟨Z1035,Z7048,Z1035,Z1035⟩,Z2404,Z3756,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z6726 u70 70),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u91 Z1381 91),(R Z7509 u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2764,Z5136⟩,⟨⟨(R u108 Z595 108),(R Z6844 u98 98),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u91 Z1598 91),(R u108 Z3092 108),Z5457⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z6972 u70 70) u98 98),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,(R Z2141 u44 44),Z3388,Z5805⟩,⟨⟨Z1107,Z7094,Z1107,Z1107⟩,(R u108 (R u104 Z2478 104) 108),Z3859,(R Z6096 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z6746,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1424 91),(R (R Z7649 u98 98) u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z5164⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6876,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R Z1658 u80 80),(R (R Z3210 u110 110) u118 118),Z5506⟩,⟨⟨Z931,(R (R Z6992 u70 70) u98 98),Z931,Z931⟩,(R u108 Z2256 108),Z3602,Z5854⟩,⟨⟨(R Z1169 u21 21),(R Z7128 u98 98),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R (R Z2593 u98 98) u118 118),Z4904,(R Z6160 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6534 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1218 8),Z7165,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2654,(R Z5052 u120 120)⟩,⟨⟨Z481,(R Z6796 u98 98),Z481,Z481⟩,⟨Z1524,(R Z7740 u98 98),Z1524,Z1524⟩,(R u121 Z2938 121),Z5274⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z6900 u70 70),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,Z1822,Z3272,(R Z5734 u120 120)⟩,⟨⟨Z1021,(R Z7030 u70 70),Z1021,Z1021⟩,Z2342,Z3716,(R Z5990 u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6690 u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1345,(R (R Z7251 u98 98) u110 110),Z1345,Z1345⟩,Z2675,(R Z5098 u120 120)⟩,⟨⟨(R u91 Z546 91),Z6828,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1551,(R u121 Z2980 121),Z5398⟩,⟨⟨(R Z774 u80 80),(R Z6927 u70 70),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u37 Z1969 37),(R Z3314 u120 120),(R Z5775 u120 120)⟩,⟨⟨Z1039,Z7052,Z1039,Z1039⟩,Z2427,Z3813,(R Z6056 u70 70)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6730 u70 70),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1385 91),(R (R Z7525 u98 98) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2776 u38 38),Z5141⟩,⟨⟨(R u108 Z607 108),(R Z6850 u110 110),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1634,Z3100,Z5463⟩,⟨⟨Z830,(R Z6978 u70 70),Z830,Z830⟩,Z2170,Z3432,Z5816⟩,⟨⟨Z1111,(R Z7112 u110 110),Z1111,Z1111⟩,Z2541,Z3868,Z6114⟩⟩,⟨⟨⟨(R u8 Z354 8),(R Z6758 u110 110),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1428 91),(R Z7674 u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2861,(R Z5179 u120 120)⟩,⟨⟨(R u16 Z674 16),Z6880,(R u16 Z674 16),(R u16 Z674 16)⟩,(R Z1733 u38 38),Z3241,(R Z5568 u120 120)⟩,⟨⟨Z935,(R (R (R Z6998 u70 70) u98 98) u118 118),Z935,Z935⟩,(R u108 Z2262 108),Z3633,(R Z5863 u120 120)⟩,⟨⟨(R u85 Z1178 85),(R (R Z7134 u98 98) u118 118),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2623,Z4914,Z6214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6452,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1184,Z7141,Z1184,Z1184⟩,Z2642,Z4937⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z6767,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u85 Z1481 85),Z7680,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2870,Z5184⟩,⟨⟨(R u16 Z683 16),(R Z6885 u70 70),(R u16 Z683 16),(R u16 Z683 16)⟩,Z1773,Z3260,(R Z5648 u120 120)⟩,⟨⟨(R u91 Z980 91),(R (R Z7006 u70 70) u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2272 108),Z3642,Z5872⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6558 u98 98) u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7170 u118 118),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2659,Z5066⟩,⟨⟨Z495,(R Z6803 u118 118),Z495,Z495⟩,⟨Z1534,(R (R Z7758 u98 98) u110 110),Z1534,Z1534⟩,(R u121 Z2943 121),(R Z5307 u120 120)⟩,⟨⟨(R u16 Z733 16),(R Z6908 u70 70),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u104 Z1851 104),Z3277,(R Z5743 u120 120)⟩,⟨⟨Z1028,(R (R Z7035 u70 70) u118 118),Z1028,Z1028⟩,(R Z2353 u38 38),Z3747,Z6014⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6715 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,Z7342,Z1353,Z1353⟩,Z2697,Z5115⟩,⟨⟨(R u91 Z557 91),Z6835,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1585 91),(R u57 (R u27 Z3015 27) 57),Z5405⟩,⟨⟨(R u16 Z781 16),(R (R Z6953 u70 70) u110 110),(R u16 Z781 16),(R u16 Z781 16)⟩,(R u37 Z1974 37),Z3372,(R Z5783 u120 120)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7085 u98 98),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2438,Z3820,(R (R Z6078 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6737,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1393 91),Z7638,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2811,Z5152⟩,⟨⟨Z643,(R Z6869 u110 110),Z643,Z643⟩,Z1647,Z3172,Z5472⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6983 u70 70),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u108 Z2203 108),Z3449,(R Z5847 u120 120)⟩,⟨⟨(R u85 Z1122 85),Z7117,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2571,(R Z4173 u120 120),(R Z6132 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6472 u110 110),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1189 85),(R Z7158 u110 110),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2647,Z4965⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z6774,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u85 Z1493 85),(R Z7685 u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z2931 121),(R Z5231 u120 120)⟩,⟨⟨(R u16 Z687 16),(R (R Z6891 u70 70) u98 98),(R u16 Z687 16),(R u16 Z687 16)⟩,(R (R Z1812 u97 97) u103 103),Z3265,Z5710⟩,⟨⟨Z1004,(R (R Z7023 u70 70) u110 110),Z1004,Z1004⟩,(R u37 Z2278 37),Z3661,(R Z5956 u70 70)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6588,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7205 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2663,Z5082⟩,⟨⟨Z508,(R Z6819 u98 98),Z508,Z508⟩,⟨Z1542,(R Z7768 u98 98),Z1542,Z1542⟩,(R u57 Z2950 57),(R Z5323 u120 120)⟩,⟨⟨Z765,(R (R Z6914 u70 70) u118 118),Z765,Z765⟩,(R u108 (R u104 Z1861 104) 108),Z3282,Z5750⟩,⟨⟨Z1032,Z7042,Z1032,Z1032⟩,Z2388,Z3753,Z6022⟩⟩,⟨⟨⟨Z141,(R (R Z6721 u70 70) u98 98),Z141,Z141⟩,⟨(R u91 Z1378 91),(R Z7506 u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2755,Z5125⟩,⟨⟨(R u16 Z576 16),(R Z6839 u98 98),(R u16 Z576 16),(R u16 Z576 16)⟩,(R u91 Z1592 91),(R u121 (R u91 Z3041 91) 121),(R Z5412 u120 120)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z6957 u70 70),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,(R u121 Z2106 121),Z3378,Z5788⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z7091,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u108 (R u104 Z2466 104) 108),Z3824,(R (R Z6090 u70 70) u118 118)⟩⟩,⟨⟨⟨Z300,Z6743,Z300,Z300⟩,⟨(R u91 Z1421 91),(R (R Z7646 u98 98) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2830,Z5156⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6873 u110 110),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R Z1655 u80 80),(R (R Z3205 u110 110) u118 118),(R Z5495 u120 120)⟩,⟨⟨Z906,(R (R Z6989 u70 70) u118 118),Z906,Z906⟩,(R u108 Z2252 108),Z3539,Z5851⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z7124,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R (R Z2590 u98 98) u118 118),Z4585,Z6150⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6490,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1201,(R Z7162 u110 110),Z1201,Z1201⟩,Z2651,Z5019⟩,⟨⟨Z455,Z6778,Z455,Z455⟩,⟨Z1504,(R Z7719 u110 110),Z1504,Z1504⟩,(R u121 Z2935 121),Z5261⟩,⟨⟨Z691,(R Z6897 u70 70),Z691,Z691⟩,(R (R Z1817 u97 97) u103 103),Z3269,Z5723⟩,⟨⟨Z1016,(R Z7027 u70 70),Z1016,Z1016⟩,Z2332,Z3668,Z5976⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6672 u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,Z7236,Z1307,Z1307⟩,Z2667,Z5086⟩,⟨⟨(R u27 Z522 27),Z6825,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1548,(R Z7839 u110 110),Z1548,Z1548⟩,(R u121 Z2976 121),Z5379⟩,⟨⟨(R Z771 u80 80),(R Z6921 u70 70),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u37 Z1885 37),Z3293,Z5768⟩,⟨⟨Z1036,Z7049,Z1036,Z1036⟩,Z2406,Z3799,(R Z6032 u70 70)⟩⟩,⟨⟨⟨Z165,(R Z6727 u70 70),Z165,Z165⟩,⟨(R u91 Z1382 91),Z7510,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2766,Z5138⟩,⟨⟨(R u108 Z600 108),(R (R Z6845 u98 98) u118 118),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u16 Z1620 16),(R u108 Z3095 108),(R Z5460 u120 120)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z6973 u70 70),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,(R u108 Z2147 108),Z3415,(R Z5811 u120 120)⟩,⟨⟨Z1108,Z7107,Z1108,Z1108⟩,(R u121 Z2516 121),Z3861,(R Z6098 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z6747,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1425 91),(R Z7650 u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z5168 u120 120)⟩,⟨⟨Z671,Z6877,Z671,Z671⟩,(R u37 (R u1 Z1666 1) 37),Z3211,Z5507⟩,⟨⟨Z932,(R (R (R Z6995 u70 70) u98 98) u110 110),Z932,Z932⟩,(R u108 Z2257 108),Z3603,(R Z5857 u120 120)⟩,⟨⟨(R u85 Z1175 85),(R (R Z7131 u98 98) u110 110),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2594,Z4905,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6546 u98 98) u110 110),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1221 8),Z7166,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2655,(R Z5053 u120 120)⟩,⟨⟨Z482,Z6797,Z482,Z482⟩,⟨Z1527,(R (R Z7754 u98 98) u110 110),Z1527,Z1527⟩,(R u121 Z2939 121),Z5292⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z6901 u70 70),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,Z1828,Z3273,Z5735⟩,⟨⟨Z1022,(R (R Z7031 u70 70) u118 118),Z1022,Z1022⟩,Z2345,Z3742,(R Z5992 u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6698,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,(R Z7279 u110 110),Z1347,Z1347⟩,Z2677,Z5100⟩,⟨⟨(R u91 Z548 91),(R Z6829 u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1552,(R u121 Z2981 121),(R Z5399 u120 120)⟩,⟨⟨(R Z775 u80 80),(R Z6928 u70 70),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u37 Z1970 37),(R Z3315 u120 120),Z5776⟩,⟨⟨Z1040,Z7054,Z1040,Z1040⟩,(R (R Z2429 u103 103) u109 109),Z3814,(R Z6058 u70 70)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6731,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1387 91),(R (R Z7554 u110 110) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2777 u38 38),Z5143⟩,⟨⟨(R u108 Z611 108),Z6851,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1636,(R u121 Z3132 121),Z5464⟩,⟨⟨(R u65 Z859 65),(R (R Z6979 u70 70) u118 118),(R u65 Z859 65),(R u65 Z859 65)⟩,(R Z2194 u44 44),Z3433,(R Z5834 u120 120)⟩,⟨⟨Z1112,Z7113,Z1112,Z1112⟩,Z2553,Z3875,Z6116⟩⟩,⟨⟨⟨(R u16 (R u8 Z355 8) 16),Z6759,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u91 Z1429 91),(R (R Z7675 u110 110) u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2863,Z5180⟩,⟨⟨(R u16 Z675 16),(R Z6881 u118 118),(R u16 Z675 16),(R u16 Z675 16)⟩,(R Z1734 u38 38),Z3245,Z5591⟩,⟨⟨(R u27 Z941 27),(R (R Z6999 u70 70) u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2266 108),Z3635,(R Z5865 u120 120)⟩,⟨⟨Z1180,(R Z7135 u98 98),Z1180,Z1180⟩,Z2626,Z4915,Z6226⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18739 ok18739)

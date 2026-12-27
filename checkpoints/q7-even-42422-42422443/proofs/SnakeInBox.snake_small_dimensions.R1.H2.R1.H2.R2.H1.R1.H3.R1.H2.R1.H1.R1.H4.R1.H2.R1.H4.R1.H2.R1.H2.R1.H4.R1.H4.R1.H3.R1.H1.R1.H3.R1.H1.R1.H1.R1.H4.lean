import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24999 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8855337980866691924032) (lf 155655) (lf 155655)) (node (lf 105016045559963) (lf 1071953475719790604) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490653) (lf 8117414153830718210074) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889394241) (lf 999920069864292432) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 119857371906203) (lf 135799215603724) (lf 119857371906203) (lf 119857371906203)) (node (lf 106115288670369) (lf 693632410356760590) (lf 106115288670369) (lf 106115288670369)) (node (lf 9150666052579047833768) (lf 990879885126467616) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227975)) (node (node (lf 123705863938201) (lf 1466436) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436465223) (lf 891790797451083790) (lf 5436465223) (lf 5436465223)) (node (lf 70926084202545) (lf 11811815472) (lf 70926084202545) (lf 70926084202545)) (lf 9150539907251877609496)) (node (node (lf 1450033) (lf 5905743884) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 96762392346644) (lf 6376087579) (lf 6376087579)) (node (lf 141303956185273) (lf 96762929479728) (lf 141303956185273) (lf 141303956185273)) (lf 8855220876281263800364))) (node (node (node (lf 9887797121271134789642) (lf 7896161336625625464904) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 35738221912093) (lf 108857020432396) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162274341) (lf 9445804907121590779930) (lf 59930162274341) (lf 59930162274341)) (node (lf 3318163) (lf 1062971565098647640) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521685) (lf 130853897093132) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217821735768226848834) (lf 8707583856803861233678) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930661) (lf 12616957988) (lf 68727060930661) (lf 68727060930661)) (lf 3227993)) (node (node (lf 1368103) (lf 135801497845808) (lf 1368103) (lf 1368103)) (node (lf 7583965261) (lf 8781641049076476379150) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363505) (lf 13288128580) (lf 141303419363505) (lf 141303419363505)) (lf 9297933718055750565916)) (node (node (lf 132503030833321) (lf 999883785980035084) (lf 132503030833321) (lf 132503030833321)) (node (lf 105181121517887267174711324) (lf 108857020432404) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2072701) (lf 9445732861622180626480) (lf 2072701) (lf 2072701)) (lf 9298059827641410191404))) (node (node (node (lf 5436088333) (lf 9150620998433449492552) (lf 5436088333) (lf 5436088333)) (node (lf 9298023808194401697948) (lf 122052099637260) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266394310) (lf 120957017227296) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490073)) (node (node (lf 120958896832669) (lf 12013207572) (lf 120958896832669) (lf 120958896832669)) (node (lf 57730333745221) (lf 9530015758) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298240007368016167084) (lf 999895880608120868) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178861)) (node (node (lf 15637881001) (lf 120958292295768) (lf 15637881001) (lf 15637881001)) (node (lf 14765695186) (lf 1062934181702746132) (lf 14765695186) (lf 14765695186)) (node (lf 2023651) (lf 15972810832) (lf 2023651) (lf 2023651)) (lf 8855337961075482624028)) (node (node (lf 134152768102578) (lf 96760244764684) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332690001951) (lf 1062971565098647572) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104127525053) (lf 120952453726276) (lf 139104127525053) (lf 139104127525053)) (lf 9150593962542034059310))) (node (node (node (lf 117658348617879) (lf 9150666047623862812768) (lf 117658348617879) (lf 117658348617879)) (node (lf 17114325167) (lf 1153049056546455564) (lf 17114325167) (lf 17114325167)) (node (lf 57731139051561) (lf 8707709967489032486944) (lf 57731139051561) (lf 57731139051561)) (lf 3309885)) (node (node (lf 122606218043535) (lf 1044933530578911264) (lf 122606218043535) (lf 122606218043535)) (node (lf 1925327) (lf 8560081961807954444302) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 130849266335780) (lf 132507192058031) (lf 132507192058031)) (lf 3187075)) (node (node (lf 15839232173) (lf 78071231266828) (lf 15839232173) (lf 15839232173)) (node (lf 53332287348761) (lf 5369004052) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114357) (lf 140753461313646) (lf 16712114357) (lf 16712114357)) (lf 8264916056523206393896)) (node (node (lf 2023575) (lf 655372) (lf 2023575) (lf 2023575)) (node (lf 53332690051105) (lf 96767358402586) (lf 53332690051105) (lf 53332690051105)) (node (lf 9408965512754617893054) (lf 1153030364848586822) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 8855446060660679245876)))) (node (node (node (node (lf 2617368583) (lf 8855392024062220468288) (lf 2617368583) (lf 2617368583)) (node (lf 9224227824150620029082) (lf 1044938474622779404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 891797394520850458) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926084087873) (lf 1153042459476590672) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1286173) (lf 2023436) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 693632412504244238) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315742819) (lf 1071944679627096096) (lf 7315742819) (lf 7315742819)) (lf 3195211)) (node (node (lf 8265006124671624773784) (lf 2023504) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6375989319) (lf 999877188910710798) (lf 6375989319) (lf 6375989319)) (node (lf 62129722695729) (lf 127555160834096) (lf 62129722695729) (lf 62129722695729)) (lf 6346391615862070296604)) (node (node (lf 7583703087) (lf 129749619998732) (lf 7583703087) (lf 7583703087)) (node (lf 14832853147) (lf 1044931877552914452) (lf 14832853147) (lf 14832853147)) (node (lf 1121531563521933496) (lf 1062946276331094064) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 9297969755648862617644))) (node (node (node (lf 11678236815) (lf 9371900862525073948744) (lf 11678236815) (lf 11678236815)) (node (lf 68723570810909) (lf 1044943972181000204) (lf 68723570810909) (lf 68723570810909)) (node (lf 134155989721314) (lf 87966299226144) (lf 134155989721314) (lf 134155989721314)) (node (lf 3195149) (lf 1071986461069115480) (lf 3195149) (lf 3195149))) (node (node (lf 33537050976269) (lf 806241099852414990) (lf 33537050976269) (lf 33537050976269)) (node (lf 126457663258823) (lf 78069889269774) (lf 126457663258823) (lf 126457663258823)) (node (lf 110016824881924623630630956) (lf 720932) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244381)) (node (node (lf 126455515512999) (lf 16576544836) (lf 126455515512999) (lf 126455515512999)) (node (lf 7584096337) (lf 8707908115977032499214) (lf 7584096337) (lf 7584096337)) (node (lf 141303419314353) (lf 15570108484) (lf 141303419314353) (lf 141303419314353)) (lf 7822203199355556839452)) (node (node (lf 1080961229026328744) (lf 87963346403340) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103053766813) (lf 1062958370958917652) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 999902477678051388) (lf 68726792364093) (lf 68726792364093)) (lf 9371909854331165917228))) (node (node (node (lf 1812111379) (lf 9150548947436481200212) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 140746079010828) (lf 4362592315) (lf 4362592315)) (node (lf 1908841) (lf 130852622024736) (lf 1908841) (lf 1908841)) (lf 3277083)) (node (node (lf 88521357615255) (lf 135800021090330) (lf 88521357615255) (lf 88521357615255)) (node (lf 647245) (lf 120955809267726) (lf 647245) (lf 647245)) (node (lf 9298240007367613317292) (lf 5906137124) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342701)) (node (node (lf 59926672416805) (lf 129754385449048) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232775721031) (lf 10737680404) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 15838576728) (lf 2056403) (lf 2056403)) (lf 8855392004271011168284)) (node (node (lf 93696104730989123072213014) (lf 5369004044) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 1071986461069115412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872510601273245884) (lf 130849266335812) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 8855274923874838855732))) (node (node (node (lf 10330573028833030774806) (lf 9372063005305799114848) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 96718788228421268288241712) (lf 693632409685622798) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500509225) (lf 891800692518862880) (lf 66527500509225) (lf 66527500509225)) (lf 3408193)) (node (node (lf 1318945) (lf 135801497583652) (lf 1318945) (lf 1318945)) (node (lf 6241787981) (lf 846754801177296910) (lf 6241787981) (lf 6241787981)) (node (lf 8855513644349823500462) (lf 127550328864804) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473789)) (node (node (lf 11142328850567662002214) (lf 1062927584632881164) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 53332287332377) (lf 130849265975316) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547829) (lf 96762392510512) (lf 16443547829) (lf 16443547829)) (lf 8486403086197690269736)) (node (node (lf 4362543129) (lf 15570108428) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 10335485978) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841377) (lf 1062958370959065158) (lf 70927023841377) (lf 70927023841377)) (lf 9298239976024551850036)))) (node (node (node (node (lf 1646745) (lf 9371954901322555981888) (lf 1646745) (lf 1646745)) (node (lf 35738222026805) (lf 5369266188) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 1044919782925271066) (lf 15504023779) (lf 15504023779)) (node (lf 141303956119745) (lf 1062977062656868432) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 51129505521691) (lf 16576446476) (lf 51129505521691) (lf 51129505521691)) (node (lf 680003) (lf 8191048001141289992206) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 8560289137286418513952) (lf 15906726115) (lf 15906726115)) (lf 3178833)) (node (node (lf 55528894275619) (lf 15570722920) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989263) (lf 1152999578523009038) (lf 6375989263) (lf 6375989263)) (node (lf 70926084153393) (lf 12617023548) (lf 70926084153393) (lf 70926084153393)) (lf 8855193845887406506012)) (node (node (lf 7583703081) (lf 84664811470860) (lf 7583703081) (lf 7583703081)) (node (lf 1810525) (lf 1044938474622779412) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 1044931877553242160) (lf 16980599019) (lf 16980599019)) (lf 7379562415175108132908))) (node (node (node (lf 113261375897743) (lf 9150548940839411433544) (lf 113261375897743) (lf 113261375897743)) (node (lf 103916399665325) (lf 5906235404) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616135) (lf 1071944679626670112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326221) (lf 9445795937305731367006) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736230924) (lf 78073312182286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453701) (lf 990869989521391630) (lf 44535120453701) (lf 44535120453701)) (node (lf 110016824881924623227781164) (lf 15838576676) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3211615)) (node (node (lf 57728185999397) (lf 1062958375723958342) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698586323) (lf 84664811470868) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011597586608) (lf 13288210502) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 9371756723147742019612)) (node (node (lf 1482931) (lf 87966299193356) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 127550328799252) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067180253) (lf 8781541995173441486908) (lf 139105067180253) (lf 139105067180253)) (lf 9371954890327439704108))) (node (node (node (lf 10182836931263069331474) (lf 9371954912317672259668) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12953575611) (lf 1071977664975962124) (lf 12953575611) (lf 12953575611)) (node (lf 66528037642343) (lf 8191147090228696973344) (lf 66528037642343) (lf 66528037642343)) (lf 3178789)) (node (node (lf 88521357582479) (lf 98417028399136) (lf 88521357582479) (lf 88521357582479)) (node (lf 745551) (lf 130851414065166) (lf 745551) (lf 745551)) (node (lf 69826572574823) (lf 108857020432420) (lf 69826572574823) (lf 69826572574823)) (lf 3285391)) (node (node (lf 33538124849165) (lf 720654007852449804) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951382) (lf 87966836064276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 127558113624156) (lf 1728691) (lf 1728691)) (lf 9372026939125384740892)) (node (node (lf 1515671) (lf 127550328438796) (lf 1515671) (lf 1515671)) (node (lf 122610245099679) (lf 87971265249306) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 1071978764487606340) (lf 141304358887647) (lf 141304358887647)) (lf 8265042163909842763828))) (node (node (node (lf 50029859676187) (lf 9150666049822886068324) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691323553) (lf 792711602964168718) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659657) (lf 8707755003485306273824) (lf 128108608659657) (lf 128108608659657)) (lf 3178821)) (node (node (lf 4362346521) (lf 7986610212) (lf 4362346521) (lf 4362346521)) (node (lf 7315497029) (lf 78071231709198) (lf 7315497029) (lf 7315497029)) (node (lf 62129856946281) (lf 1071977664975962148) (lf 62129856946281) (lf 62129856946281)) (lf 1026937269984591883)) (node (node (lf 131404458762415) (lf 87963077869580) (lf 131404458762415) (lf 131404458762415)) (node (lf 103972048137830297584173128) (lf 655380) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2089207) (lf 1044931877553078320) (lf 2089207) (lf 2089207)) (lf 8855392010868080934952)) (node (node (lf 12416622761) (lf 96761587040268) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313305) (lf 792718201376342042) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023808577) (lf 8707908146763358076998) (lf 70927023808577) (lf 70927023808577)) (lf 8265096210403906191418)))) (node (node (node (node (lf 106507) (lf 9372026958916594040896) (lf 106507) (lf 106507)) (node (lf 68723570860085) (lf 127550328700940) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971973) (lf 8781641055673546145818) (lf 59930430971973) (lf 59930430971973)) (node (lf 9482770506746634698944) (lf 999920069864292440) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 33537051025421) (lf 16576610316) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940561512800755778) (lf 720654011073822734) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68727060930667) (lf 8781713116566119088160) (lf 68727060930667) (lf 68727060930667)) (lf 3293521)) (node (node (lf 10773348923201055662114) (lf 16577839214) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893165199) (lf 1062927584633487374) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363565) (lf 122058407919676) (lf 141303419363565) (lf 141303419363565)) (lf 7822194192156302082076)) (node (node (lf 132503030849709) (lf 84666958954508) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725987057693) (lf 5906137108) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 8560280138883256778800) (lf 17114816731) (lf 17114816731)) (lf 8412616112101741101100))) (node (node (node (lf 3288604687) (lf 8855464086054305038408) (lf 3288604687) (lf 3288604687)) (node (lf 139101174472885) (lf 129749620490252) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407277777063) (lf 10737975328) (lf 131407277777063) (lf 131407277777063)) (lf 3227925)) (node (node (lf 121508719763613) (lf 1466388) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729796874311) (lf 1071934784022020110) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823917) (lf 891809487940616228) (lf 132507057823917) (lf 132507057823917)) (lf 3490145)) (node (node (lf 15637749927) (lf 135804450734160) (lf 15637749927) (lf 15637749927)) (node (lf 51133264076869) (lf 84666958954516) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007267) (lf 14764703824) (lf 2007267) (lf 2007267)) (lf 7822320292945868685340)) (node (node (lf 134702859493557) (lf 1044923081459761164) (lf 134702859493557) (lf 134702859493557)) (node (lf 9298154428528259072156) (lf 120952453791764) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653533) (lf 8781695117560772362300) (lf 141304224653533) (lf 141304224653533)) (lf 9298023799943902789678))) (node (node (node (lf 2080579607) (lf 9371954913417183887446) (lf 2080579607) (lf 2080579607)) (node (lf 12819325103) (lf 1071978764487606284) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227529) (lf 846764696781946912) (lf 62129454227529) (lf 62129454227529)) (lf 3424553)) (node (node (lf 122608365609119) (lf 1112485875721568288) (lf 122608365609119) (lf 122608365609119)) (node (lf 1695949) (lf 792711605111881742) (lf 1695949) (lf 1695949)) (node (lf 110621361578709332567834702) (lf 120952453726244) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3252619)) (node (node (lf 130304812916909) (lf 846754799297871884) (lf 130304812916909) (lf 130304812916909)) (node (lf 53332287348821) (lf 294932) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566517) (lf 130856782774366) (lf 8389566517) (lf 8389566517)) (lf 8855446048566051340318)) (node (node (lf 1466519) (lf 11811553292) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 10335059994) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 990900775847329862) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 8265096207105371308084))) (node (node (node (lf 102815008792731) (lf 9372063014101892137072) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557171361) (lf 78071231315982) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835670185) (lf 990879885126402080) (lf 136904835670185) (lf 136904835670185)) (lf 3293509)) (node (node (lf 123705863954589) (lf 135804584968228) (lf 123705863954589) (lf 123705863954589)) (node (lf 7315496973) (lf 1062927584633323534) (lf 7315496973) (lf 7315496973)) (node (lf 70926084202601) (lf 1153049056546455588) (lf 70926084202601) (lf 70926084202601)) (lf 7379472332187444281368)) (node (node (lf 1071961176731410598) (lf 103358119706636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 15972810772) (lf 6376104027) (lf 6376104027)) (node (lf 70926621024345) (lf 891809489148756016) (lf 70926621024345) (lf 70926621024345)) (lf 8855473075661373751336)) (node (node (lf 16711688377) (lf 990888681219162124) (lf 16711688377) (lf 16711688377)) (node (lf 70925010280529) (lf 8191147086930162090010) (lf 70925010280529) (lf 70925010280529)) (node (lf 70926889590897) (lf 127550328864848) (lf 70926889590897) (lf 70926889590897)) (lf 9372026955618059157562))))) (node (node (node (node (node (lf 286727) (lf 7896161332227578953792) (lf 286727) (lf 286727)) (node (lf 138001528610971) (lf 103358656905228) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025212065) (lf 8781496940485470027802) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926621089889) (lf 1044956066809086032) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 981886983952629915) (lf 16576053260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197695665) (lf 84671925010446) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150666052578913616040) (lf 999887084515426336) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743)) (node (node (lf 123708011454621) (lf 2023492) (lf 123708011454621) (lf 123708011454621)) (node (lf 6376005711) (lf 8781541969884674048014) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 11811881008) (lf 62129856716849) (lf 62129856716849)) (lf 8265105198911463276568)) (node (node (lf 35737416622121) (lf 120952453234700) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 96762929217556) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284712) (lf 990888681219424304) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 6862999537914772619308))) (node (node (node (lf 1171471) (lf 8412670170690432434248) (lf 1171471) (lf 1171471)) (node (lf 68723839311917) (lf 108857557303308) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132963) (lf 10737713184) (lf 130307766132963) (lf 130307766132963)) (node (lf 3514795) (lf 1071978764487606360) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477261) (lf 135805658841100) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 9529753614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722662957) (lf 557092) (lf 62129722662957) (lf 62129722662957)) (lf 3277145)) (node (node (lf 3154452519) (lf 990895284127760444) (lf 3154452519) (lf 3154452519)) (node (lf 62128917192777) (lf 9445723835731228196878) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 655428) (lf 141303419347177) (lf 141303419347177)) (lf 9371720694350722990108)) (node (node (lf 132504104607917) (lf 1044919782924828684) (lf 132504104607917) (lf 132504104607917)) (node (lf 105181121531399715324264476) (lf 108857557303316) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 70926889492573) (lf 8781695110963702595632) (lf 70926889492573) (lf 70926889492573)) (lf 7896161321232462676012))) (node (node (node (lf 5436219405) (lf 9150666034429723279432) (lf 5436219405) (lf 5436219405)) (node (lf 9298023808194401632412) (lf 127550328864780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266394278) (lf 122056528871456) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395)) (node (node (lf 1302559) (lf 16576610324) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 108861181181966) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855504637150434525356) (lf 103358656905252) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195245)) (node (node (lf 1417261) (lf 135804450734168) (lf 1417261) (lf 1417261)) (node (lf 16376307922) (lf 1071941381091704852) (lf 16376307922) (lf 16376307922)) (node (lf 2023635) (lf 17180917840) (lf 2023635) (lf 2023635)) (lf 9150485866255372320796)) (node (node (lf 134153036538034) (lf 103358119837708) (lf 134153036538034) (lf 134153036538034)) (node (lf 69825498701855) (lf 1062977062656868372) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131228) (lf 122052099571780) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 9298239972726016966702))) (node (node (node (lf 1253401) (lf 9298240000213807661152) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 1071986461069115404) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 87966299488288) (lf 66528037642313) (lf 66528037642313)) (lf 3326269)) (node (node (lf 122608365592719) (lf 1112516662047604768) (lf 122608365592719) (lf 122608365592719)) (node (lf 1925339) (lf 8707655914397899292686) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 140746078945316) (lf 140203907735727) (lf 140203907735727)) (lf 3219847)) (node (node (lf 129754989985965) (lf 990869989521211404) (lf 129754989985965) (lf 129754989985965)) (node (lf 66526426882073) (lf 5905874964) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549861) (lf 846773491532791856) (lf 16980549861) (lf 16980549861)) (lf 8265006128515753967656)) (node (node (lf 9076653869361316282518) (lf 720908) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690018385) (lf 103364428267546) (lf 53332690018385) (lf 53332690018385)) (node (lf 2105473) (lf 990900775847395398) (lf 2105473) (lf 2105473)) (lf 9298167918430513791028)))) (node (node (node (node (lf 4764852231) (lf 8855446067257749012544) (lf 4764852231) (lf 4764852231)) (node (lf 1126003273486450842) (lf 1062952873400696844) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709958095008) (lf 84668301574170) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358969537) (lf 1044957166320730192) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 18143888236565) (lf 98418102239244) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 693632413309550606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255283307) (lf 1153009474127724576) (lf 8255283307) (lf 8255283307)) (lf 3244363)) (node (node (lf 1008911880453079196) (lf 1466456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7449731143) (lf 1044913185855504398) (lf 7449731143) (lf 7449731143)) (node (lf 70926084186193) (lf 129754184122416) (lf 70926084186193) (lf 70926084186193)) (lf 6346436651858344083484)) (node (node (lf 4362477613) (lf 130849265844236) (lf 4362477613) (lf 4362477613)) (node (lf 14967070875) (lf 1071953475719790612) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315186360) (lf 1071953475720052784) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 7084387488397454164012))) (node (node (node (lf 13825720463) (lf 8412679177889687191624) (lf 13825720463) (lf 13825720463)) (node (lf 95509714830349899516968988) (lf 1062958370958917644) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134156258156770) (lf 87966836097056) (lf 134156258156770) (lf 134156258156770)) (node (lf 3244301) (lf 1153051255569743960) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 1112485874513608718) (lf 51129237020685) (lf 51129237020685)) (node (lf 126458200129735) (lf 891790796242845710) (lf 126458200129735) (lf 126458200129735)) (node (lf 110016382146554406048989228) (lf 14764703780) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277149)) (node (node (lf 1384489) (lf 108863664291910) (lf 1384489) (lf 1384489)) (node (lf 101553901350691461298487368) (lf 8781695092272004923406) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1153054011731837160) (lf 15838576708) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 7379508363183486566428)) (node (node (lf 1080969475564880044) (lf 10737680396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103322218653) (lf 5906235412) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 1044938474622844988) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8412724198492798189612))) (node (node (node (lf 29139004497941) (lf 8412724220483030745172) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592303) (lf 999920069864292364) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243941) (lf 140748226822176) (lf 62129454243941) (lf 62129454243941)) (lf 3293467)) (node (node (lf 88521357615247) (lf 16577151002) (lf 88521357615247) (lf 88521357615247)) (node (lf 745549) (lf 122055320911886) (lf 745549) (lf 745549)) (node (lf 1957999) (lf 120952453627940) (lf 1957999) (lf 1957999)) (lf 3162479)) (node (node (lf 33538393350157) (lf 1062971569863491678) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609976631495) (lf 846764694902669332) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 15972810840) (lf 2056371) (lf 2056371)) (lf 8855446047466539712540)) (node (node (lf 1515699) (lf 5905874956) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 1153051255569743892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 140746078945348) (lf 2089087) (lf 2089087)) (lf 8265006135112823734324))) (node (node (node (lf 10805780631) (lf 9372081019704308629600) (lf 10805780631) (lf 10805780631)) (node (lf 96718788228421268288241696) (lf 720654007852498958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820872) (lf 891800693055733792) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440961)) (node (node (lf 53328528793625) (lf 108863664209956) (lf 53328528793625) (lf 53328528793625)) (node (lf 7315529805) (lf 8117414147233648443406) (lf 7315529805) (lf 7315529805)) (node (lf 9372026984762365821102) (lf 129749620555812) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3383707)) (node (node (lf 97318524477583) (lf 1071934784021839884) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972287513) (lf 11811553300) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443416757) (lf 96762929381424) (lf 16443416757) (lf 16443416757)) (lf 8855337967672552390696)) (node (node (lf 8120705081) (lf 15838576652) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 122056126218266) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841345) (lf 1071965570348023878) (lf 70927023841345) (lf 70927023841345)) (lf 9372026952319524274228)))) (node (node (node (node (lf 1646761) (lf 9298185939426093072448) (lf 1646761) (lf 1646761)) (node (lf 35738222026781) (lf 5906137100) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772475619) (lf 1071941381092147226) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171700960) (lf 1071984262045827152) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15944730714125) (lf 12013142028) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 87970459942926) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846266603) (lf 8707863089876363362336) (lf 16846266603) (lf 16846266603)) (lf 3211601)) (node (node (lf 29140078370853) (lf 16577790056) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731087) (lf 990869989521817614) (lf 7449731087) (lf 7449731087)) (node (lf 62129454063665) (lf 108864268189756) (lf 62129454063665) (lf 62129454063665)) (lf 6641602571436743295004)) (node (node (lf 7583834161) (lf 10334978060) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057755) (lf 1071960072789655572) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 1062946276331159600) (lf 16980599003) (lf 16980599003)) (lf 8265006130714777223212))) (node (node (node (lf 2214715405) (lf 8412724213885960978504) (lf 2214715405) (lf 2214715405)) (node (lf 103916399599773) (lf 120952453726220) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407277777123) (lf 1153009474127298592) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162383) (lf 9445804944504986124382) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638235) (lf 135799216144398) (lf 103914654638235) (lf 103914654638235)) (node (lf 48933166964805) (lf 999877188910350350) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091627) (lf 15972810788) (lf 139104396091627) (lf 139104396091627)) (lf 3277151)) (node (node (lf 10920940896786848227366) (lf 12013207632) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14698602707) (lf 10334978068) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 13288276038) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 7379562406379015110684)) (node (node (lf 1532083) (lf 87966836064268) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 129749620490260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719085) (lf 990895278289256508) (lf 141304224719085) (lf 141304224719085)) (lf 8855464070661142249516))) (node (node (node (lf 10182981046451145187346) (lf 8855464092651374805076) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953575599) (lf 1153042459476590604) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243881) (lf 8560081971703559094304) (lf 62129454243881) (lf 62129454243881)) (lf 3195173)) (node (node (lf 122606352326807) (lf 135800423743520) (lf 122606352326807) (lf 122606352326807)) (node (lf 876623) (lf 140747018862606) (lf 876623) (lf 876623)) (node (lf 69826572574767) (lf 990900775847247908) (lf 69826572574767) (lf 69826572574767)) (lf 3309935)) (node (node (lf 59927477723173) (lf 78067741605900) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108003719927611542) (lf 990879885126008852) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 129757136912476) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7822194193255813709854)) (node (node (lf 2023609) (lf 129749620129804) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 6936696432321592819738) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887615) (lf 1153043558988234820) (lf 141304358887615) (lf 141304358887615)) (lf 8412616116499787612212))) (node (node (node (lf 50031738740763) (lf 9372026978707803340900) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744817) (lf 846754799297921038) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915977) (lf 8781541979780278698016) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)) (node (node (lf 6510092321) (lf 16576544804) (lf 6510092321) (lf 6510092321)) (node (lf 5167947789) (lf 990869989521653774) (lf 5167947789) (lf 5167947789)) (node (lf 70926084202605) (lf 1062971565098647588) (lf 70926084202605) (lf 70926084202605)) (lf 1080980466318344203)) (node (node (lf 131403519221903) (lf 2416082956) (lf 131403519221903) (lf 131403519221903)) (node (lf 103971162662587912732344344) (lf 720916) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023655) (lf 1062946276330995760) (lf 2023655) (lf 2023655)) (lf 8486529186987256873000)) (node (node (lf 12416622745) (lf 891809487940616204) (lf 12416622745) (lf 12416622745)) (node (lf 53332555800609) (lf 7305703371390492999706) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023743073) (lf 8781713137456840015942) (lf 70927023743073) (lf 70927023743073)) (lf 8855392020763685584954)))) (node (node (node (node (lf 122891) (lf 9298276011418640646208) (lf 122891) (lf 122891)) (node (lf 35738221977645) (lf 129749620391948) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930430971941) (lf 8707908122574102265882) (lf 59930430971941) (lf 59930430971941)) (node (lf 9482770504547611443392) (lf 1044956066809086040) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 51129237069837) (lf 135805256138764) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953940565910847266882) (lf 720654011610693646) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 68726792478821) (lf 9445795903220870905888) (lf 68726792478821) (lf 68726792478821)) (lf 3342673)) (node (node (lf 10773348927599102173218) (lf 98418102403120) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16040845519) (lf 1071934784022446094) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 129754989428796) (lf 132507192107185) (lf 132507192107185)) (lf 7895981168451274506268)) (node (node (lf 106114751783081) (lf 84667764260876) (lf 106114751783081) (lf 106114751783081)) (node (lf 105181121531399715726983244) (lf 120952453627924) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816699) (lf 8781641067768174051376) (lf 17114816699) (lf 17114816699)) (lf 8486403088396713525292))) (node (node (node (lf 5436088335) (lf 9150611991234194735176) (lf 5436088335) (lf 5436088335)) (node (lf 139100905906333) (lf 130849266335756) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608413863) (lf 108862389141536) (lf 128108608413863) (lf 128108608413863)) (lf 3277077)) (node (node (lf 103364831715482) (lf 2023444) (lf 103364831715482) (lf 103364831715482)) (node (lf 57730333745223) (lf 1152999578522648590) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 96762392346660) (lf 139104127590573) (lf 139104127590573)) (lf 3514795)) (node (node (lf 12416589993) (lf 122057803939920) (lf 12416589993) (lf 12416589993)) (node (lf 51133264076821) (lf 84667764260884) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 14898937936) (lf 2007251) (lf 2007251)) (lf 7896107269240841109532)) (node (node (lf 103366442524850) (lf 1062937480237678604) (lf 103366442524850) (lf 103366442524850)) (node (lf 9298167940976408625308) (lf 129749620555796) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224653501) (lf 108857020432452) (lf 141304224653501) (lf 141304224653501)) (lf 9371810776238875213870))) (node (node (node (lf 10671562903) (lf 9372026971011221946454) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 1153043558988234764) (lf 12819325087) (lf 12819325087)) (node (lf 62129454227497) (lf 8117414157129253093408) (lf 62129454227497) (lf 62129454227497)) (lf 3457321)) (node (node (lf 87421577519247) (lf 98417028759584) (lf 87421577519247) (lf 87421577519247)) (node (lf 1794253) (lf 792711605648752654) (lf 1794253) (lf 1794253)) (node (lf 110620845065368920025317422) (lf 122052099571748) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424633)) (node (node (lf 12617908397) (lf 78069889089548) (lf 12617908397) (lf 12617908397)) (node (lf 66526426882133) (lf 96760244764692) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 129757942218856) (lf 16980582645) (lf 16980582645)) (lf 8855473070163815612446)) (node (node (lf 1564839) (lf 12616957964) (lf 1564839) (lf 1564839)) (node (lf 53332690051161) (lf 792718200034066458) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445881521099734106302) (lf 999907975236288582) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 8855392017465150701620))) (node (node (node (lf 120407194837147) (lf 9372081028500401651824) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557105825) (lf 990869989521260558) (lf 106115557105825) (lf 106115557105825)) (node (lf 9150666052579048063144) (lf 999887084515360800) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 106113677910169) (lf 135805256138788) (lf 106113677910169) (lf 106113677910169)) (node (lf 15906611405) (lf 1071934784022282254) (lf 15906611405) (lf 15906611405)) (node (lf 62129856913489) (lf 103365904662576) (lf 62129856913489) (lf 62129856913489)) (lf 8855337958876459368472)) (node (node (lf 1071953480082833550) (lf 4563566604) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241869851) (lf 17180917780) (lf 6241869851) (lf 6241869851)) (node (lf 113643749955258445950812216) (lf 8117459201921619902512) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9150620980841263448104)) (node (node (lf 16711622825) (lf 999895880608120844) (lf 16711622825) (lf 16711622825)) (node (lf 53332287299617) (lf 8560081968405024210970) (lf 53332287299617) (lf 53332287299617)) (node (lf 70926889590849) (lf 129749620555856) (lf 70926889590849) (lf 70926889590849)) (lf 8265042170506912530496))))) (node (node (node (node (node (lf 286739) (lf 8265096213702441074752) (lf 286739) (lf 286739)) (node (lf 855787295844221082) (lf 891816085010481164) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490593) (lf 84667764604954) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926621089857) (lf 1062970465587003472) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 119859250954395) (lf 135800423710732) (lf 119859250954395) (lf 119859250954395)) (node (lf 141300197695649) (lf 6493947546356924235790) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 1044923081460219936) (lf 1925227) (lf 1925227)) (lf 3293511)) (node (node (lf 864779649745649816) (lf 13289021510) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7449747535) (lf 78071231807502) (lf 7449747535) (lf 7449747535)) (node (lf 70926084186217) (lf 120958090969136) (lf 70926084186217) (lf 70926084186217)) (lf 9150548914451132366872)) (node (node (lf 3288719401) (lf 122052099080204) (lf 3288719401) (lf 3288719401)) (node (lf 14832853203) (lf 990888681219162132) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812360888) (lf 999895880608383024) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 7084360466799689891884))) (node (node (node (lf 81605370723245044522893318) (lf 8486457146985404858440) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 68723839311901) (lf 990900775847247884) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081112293) (lf 792721498568949792) (lf 134706081112293) (lf 134706081112293)) (node (lf 3383707) (lf 1153043558988234840) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521677) (lf 12013649934) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217785703672605851654) (lf 792711602964299790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792429613) (lf 13288128548) (lf 68726792429613) (lf 68726792429613)) (lf 3178845)) (node (node (lf 15503532199) (lf 1112510066856788028) (lf 15503532199) (lf 15503532199)) (node (lf 6510223433) (lf 8560289127390813863950) (lf 6510223433) (lf 6510223433)) (node (lf 132507057856689) (lf 720964) (lf 132507057856689) (lf 132507057856689)) (lf 6641611578635998052380)) (node (node (lf 132504104607913) (lf 1071941381091704844) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218715) (lf 990900775847247892) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492541) (lf 891816085010546748) (lf 70926889492541) (lf 70926889492541)) (lf 8265096202707324796972))) (node (node (node (lf 5436219425) (lf 9372026963314640552008) (lf 5436219425) (lf 5436219425)) (node (lf 9298010295745849426076) (lf 129749620555788) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266164902) (lf 127554087092256) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195163)) (node (node (lf 52229017165851) (lf 120958292295700) (lf 52229017165851) (lf 52229017165851)) (node (lf 15638012103) (lf 9530114062) (lf 15638012103) (lf 15638012103)) (node (lf 9298240007368015970476) (lf 990895278289027108) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244397)) (node (node (lf 33538393350181) (lf 127555362160728) (lf 33538393350181) (lf 33538393350181)) (node (lf 16376365269) (lf 1153006175592333332) (lf 16376365269) (lf 16376365269)) (node (lf 2023603) (lf 14764703832) (lf 2023603) (lf 2023603)) (lf 7896161312436369653788)) (node (node (lf 466967) (lf 4563697676) (lf 466967) (lf 466967)) (node (lf 69825364451415) (lf 1071984262045827092) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345131196) (lf 127550328799300) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 9372026949020989390894))) (node (node (node (lf 48930482233365) (lf 9372026976508780085344) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581121) (lf 1153051255569743884) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 1044923081460056096) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 1466404) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128657491869900) (lf 8781442890692871716878) (lf 128657491869900) (lf 128657491869900)) (node (lf 9372026984762366017742) (lf 120952453791780) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375485)) (node (node (lf 1433647) (lf 999877188910170124) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 120952453365780) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549813) (lf 8191201142220318539824) (lf 16980549813) (lf 16980549813)) (lf 7822320299542938452008)) (node (node (lf 3825639465) (lf 14764703756) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329689) (lf 10335322138) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023841401) (lf 999907975236354118) (lf 70927023841401) (lf 70927023841401)) (lf 9371954894725486215220)))) (node (node (node (node (lf 4765048839) (lf 9150593972437638709312) (lf 4765048839) (lf 4765048839)) (node (lf 1126004372998078618) (lf 1071960072789655564) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668512) (lf 990876586591518746) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224751809) (lf 1071978764487606352) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 18143888236557) (lf 135801497583628) (lf 18143888236557) (lf 18143888236557)) (node (lf 565315) (lf 693632413846421518) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 8191345248612301635616) (lf 8255299691) (lf 8255299691)) (lf 3260747)) (node (node (lf 1008911880453079192) (lf 2023512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302181903) (lf 1062927584633421838) (lf 5302181903) (lf 5302181903)) (node (lf 62129722499121) (lf 130853695766576) (lf 62129722499121) (lf 62129722499121)) (lf 7084306414808068325404)) (node (node (lf 7583703085) (lf 140746078453772) (lf 7583703085) (lf 7583703085)) (node (lf 14698569883) (lf 103358656905236) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 990888681219489840) (lf 8389615707) (lf 8389615707)) (lf 7379535393577343860780))) (node (node (node (lf 13825851535) (lf 8486466154184659615816) (lf 13825851535) (lf 13825851535)) (node (lf 106115557187741) (lf 1071965570347876364) (lf 106115557187741) (lf 106115557187741)) (node (lf 134156258181349) (lf 999887084515000352) (lf 134156258181349) (lf 134156258181349)) (node (lf 3260685) (lf 9445732885811436437596) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569877) (lf 78070694699022) (lf 51131384569877) (lf 51131384569877)) (node (lf 126458200178887) (lf 78070694576142) (lf 126458200178887) (lf 126458200178887)) (node (lf 110016824881924623630434348) (lf 14898937892) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3342685)) (node (node (lf 57727112241189) (lf 135802974240838) (lf 57727112241189) (lf 57727112241189)) (node (lf 102157552558725185994768402) (lf 9445777878926756741134) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1085498367919587504) (lf 15972810820) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8264952078723155656732)) (node (node (lf 1080969475564880040) (lf 792721498568917004) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103053717661) (lf 120952453726228) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768237) (lf 891816086218522684) (lf 141304224768237) (lf 141304224768237)) (lf 8855446056262632734764))) (node (node (node (lf 46732801155093) (lf 8855446078252865290324) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592287) (lf 1044956066809085964) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755045) (lf 792721499911225376) (lf 66527500755045) (lf 66527500755045)) (lf 3326235)) (node (node (lf 105014166282395) (lf 98416626106394) (lf 105014166282395) (lf 105014166282395)) (node (lf 876621) (lf 127552879132686) (lf 876621) (lf 876621)) (node (lf 62129856929895) (lf 122052099473444) (lf 62129856929895) (lf 62129856929895)) (lf 3211631)) (node (node (lf 59927477755949) (lf 78066667864076) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609976533143) (lf 87965493886996) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 17180917848) (lf 1859795) (lf 1859795)) (lf 9298167905236374257692)) (node (node (lf 1564857) (lf 120952453365772) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 1153052355081388052) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023726687) (lf 129749620555844) (lf 70927023726687) (lf 70927023726687)) (lf 8412580087702768582708))) (node (node (node (lf 12416458905) (lf 8855473108646722584676) (lf 12416458905) (lf 12416458905)) (node (lf 96718788228421268019740704) (lf 78067741655054) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108807456308923179341512744) (lf 8117459193125526880288) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729)) (node (node (lf 4362346527) (lf 135802974158884) (lf 4362346527) (lf 4362346527)) (node (lf 5436448781) (lf 8781496933888400261134) (lf 5436448781) (lf 5436448781)) (node (lf 9372026984762097385646) (lf 130849266401316) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1026930672914726923)) (node (node (lf 131403519221927) (lf 1152999578522468364) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526426865689) (lf 12616957972) (lf 66526426865689) (lf 66526426865689)) (node (lf 991351) (lf 990888681219326000) (lf 991351) (lf 991351)) (lf 9150485872852442087464)) (node (node (lf 8120639529) (lf 15972810764) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329633) (lf 129752707727386) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808625) (lf 1153030364848652358) (lf 70927023808625) (lf 70927023808625)) (lf 8265006138411358617658)))) (node (node (node (node (lf 13490266265) (lf 9150666030031676768320) (lf 13490266265) (lf 13490266265)) (node (lf 68723839311931) (lf 120952453627916) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1153006175592775706) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700928) (lf 1153049056546455632) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 33537051025429) (lf 16576544780) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681115943860034904130) (lf 6493974567954688507918) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1126030764565946594) (lf 9445732852826087604256) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244369)) (node (node (lf 55528357437477) (lf 16577822828) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972615) (lf 999877188910776334) (lf 14966972615) (lf 14966972615)) (node (lf 70926083956785) (lf 12617121852) (lf 70926083956785) (lf 70926083956785)) (lf 6862963500321660567580)) (node (node (lf 97318524526761) (lf 792718200033984524) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718605853) (lf 108856349327380) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 1071953475720118320) (lf 16980598971) (lf 16980598971)) (lf 9298023798844391161900))) (node (node (node (lf 3288457229) (lf 8855446071655795523656) (lf 3288457229) (lf 3288457229)) (node (lf 139100906021037) (lf 122052099571724) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608643271) (lf 96767761055776) (lf 128108608643271) (lf 128108608643271)) (lf 3457297)) (node (node (lf 121506840682651) (lf 98417028366356) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729259987013) (lf 1044913185855143950) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900350637) (lf 17180917796) (lf 130307900350637) (lf 130307900350637)) (lf 3318163)) (node (node (lf 11879653543) (lf 16576610384) (lf 11879653543) (lf 11879653543)) (node (lf 119861130461395) (lf 792718200033984532) (lf 119861130461395) (lf 119861130461395)) (node (lf 2023669) (lf 129755660517446) (lf 2023669) (lf 2023669)) (lf 8265006121918684200988)) (node (node (lf 31339638464533) (lf 990879885126008844) (lf 31339638464533) (lf 31339638464533)) (node (lf 9298167940976811344028) (lf 130849266335764) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 8781641074365243818044) (lf 141304224719069) (lf 141304224719069)) (lf 9372026947921477763116))) (node (node (node (lf 10182981059645553156114) (lf 8855446079352376918102) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12953575583) (lf 1044957166320730124) (lf 12953575583) (lf 12953575583)) (node (lf 66527500754985) (lf 8707655924293503942688) (lf 66527500754985) (lf 66527500754985)) (lf 3227941)) (node (node (lf 105014166282383) (lf 12013797408) (lf 105014166282383) (lf 105014166282383)) (node (lf 876635) (lf 792711604306575374) (lf 876635) (lf 876635)) (node (lf 69826438324327) (lf 1062958370958917668) (lf 69826438324327) (lf 69826438324327)) (lf 3482023)) (node (node (lf 59926403915789) (lf 9529573388) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553853078) (lf 1044923081459761172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131109) (lf 130856648556636) (lf 8121131109) (lf 8121131109)) (lf 8486403080700132130846)) (node (node (lf 1564851) (lf 130849265975308) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194702) (lf 8117288053041151606810) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358756543) (lf 1071984262045827140) (lf 141304358756543) (lf 141304358756543)) (lf 8855337974269622157364))) (node (node (node (lf 85232590831888008332066826) (lf 9150666050922397696102) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744801) (lf 78069889138702) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899593) (lf 9445624766435030515744) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 88521357631641) (lf 16576610340) (lf 88521357631641) (lf 88521357631641)) (node (lf 7315628109) (lf 999877188910612494) (lf 7315628109) (lf 7315628109)) (node (lf 62129856946257) (lf 1071978764487606308) (lf 62129856946257) (lf 62129856946257)) (lf 8264843990133075312664)) (node (node (lf 131403384938639) (lf 163852) (lf 131403384938639) (lf 131403384938639)) (node (lf 103972048137830297449857048) (lf 15570108436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023639) (lf 1071953475719954480) (lf 2023639) (lf 2023639)) (lf 8855464068462118993960)) (node (node (lf 16711622837) (lf 96762392346636) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 792718202181648410) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023743041) (lf 120952453791824) (lf 70927023743041) (lf 70927023743041)) (lf 9298167921729048674362)))) (node (node (node (node (lf 221195) (lf 9372062987713613070400) (lf 221195) (lf 221195)) (node (lf 35738221977629) (lf 130849266237452) (lf 35738221977629) (lf 35738221977629)) (node (lf 57731139018789) (lf 8781713113267584204826) (lf 57731139018789) (lf 57731139018789)) (node (lf 9482761497348356702400) (lf 1062970465587003480) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51131384569883) (lf 129754385448972) (lf 51131384569883) (lf 51131384569883)) (node (lf 11953940565911115702338) (lf 8117288046444081840142) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 59930565189677) (lf 9445804910420125663264) (lf 59930565189677) (lf 59930565189677)) (lf 3277139)) (node (node (lf 10773348927599370608674) (lf 135801497747504) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14966972559) (lf 1152999578523074574) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363561) (lf 130854501072956) (lf 141303419363561) (lf 141303419363561)) (lf 8264916049926136627228)) (node (node (lf 132503030849705) (lf 84668301131788) (lf 132503030849705) (lf 132503030849705)) (node (lf 105180088500219139439820828) (lf 122052099473428) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846250171) (lf 8560289146082511536176) (lf 16846250171) (lf 16846250171)) (lf 8855337969871575646252))) (node (node (node (lf 5436219407) (lf 9371972920119112007752) (lf 5436219407) (lf 5436219407)) (node (lf 7084401006900703232156) (lf 140746078945292) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526599) (lf 10738073632) (lf 131407143526599) (lf 131407143526599)) (lf 3293461)) (node (node (lf 120957017759898) (lf 12013142036) (lf 120957017759898) (lf 120957017759898)) (node (lf 48933703852101) (lf 96766553096206) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307497500845) (lf 96762929217572) (lf 130307497500845) (lf 130307497500845)) (lf 3211625)) (node (node (lf 128105521225897) (lf 127555362160720) (lf 128105521225897) (lf 128105521225897)) (node (lf 48933972254741) (lf 84668301131796) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 15570108496) (lf 2007219) (lf 2007219)) (lf 8265042150715703230492)) (node (node (lf 1098981675520925874) (lf 1071944679626637324) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1826911) (lf 1044956066809085972) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 108857557303364) (lf 141304224522429) (lf 141304224522429)) (lf 8412616113201252728878))) (node (node (node (lf 14429659287) (lf 9150612004428334268512) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 1062977062656868364) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738633) (lf 8191201133424225517600) (lf 66527500738633) (lf 66527500738633)) (lf 3359023)) (node (node (lf 105014032031887) (lf 135800424103968) (lf 105014032031887) (lf 105014032031887)) (node (lf 1925325) (lf 8117360104038119899150) (lf 1925325) (lf 1925325)) (node (lf 110621361578709332567638062) (lf 127550328799268) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3449251)) (node (node (lf 15839133869) (lf 891790796242665484) (lf 15839133869) (lf 15839133869)) (node (lf 48934106603545) (lf 103358119837716) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712114405) (lf 130857453863016) (lf 16712114405) (lf 16712114405)) (lf 7084324435803647606824)) (node (node (lf 1564823) (lf 557068) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 84667764342810) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099733975230) (lf 1062958370958999622) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9371909858729212428340))) (node (node (node (lf 120409073901723) (lf 9372081032898448162936) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197728433) (lf 999877188910219278) (lf 141300197728433) (lf 141300197728433)) (node (lf 8855486620552901755048) (lf 1044923081460154400) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)) (node (node (lf 123705863954585) (lf 135805658841124) (lf 123705863954585) (lf 123705863954585)) (node (lf 15839494349) (lf 1152999578522910734) (lf 15839494349) (lf 15839494349)) (node (lf 62129856913457) (lf 11811717168) (lf 62129856913457) (lf 62129856913457)) (lf 7896161310237346398232)) (node (node (lf 1071961176731410574) (lf 108856348934156) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376087635) (lf 96761587040276) (lf 6376087635) (lf 6376087635)) (node (lf 113643491687329514818043960) (lf 8191246178216592326704) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 9150666016837537234984)) (node (node (lf 16711622809) (lf 1044931877552914444) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 846761396904886298) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889525345) (lf 130849266401360) (lf 70926889525345) (lf 70926889525345)) (lf 8412616123096857378880))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 8412670166292385923136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1126004373065261234) (lf 990895278289027084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474209) (lf 891797393983979546) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926620958785) (lf 1071977664975962192) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 119859250970779) (lf 1466380) (lf 119859250970779) (lf 119859250970779)) (node (lf 141300197630113) (lf 6936669404126758780942) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 1062937480238137376) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 1008894837821505688) (lf 1466448) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436465167) (lf 990869989521752078) (lf 5436465167) (lf 5436465167)) (node (lf 62129722695761) (lf 122057602613296) (lf 62129722695761) (lf 62129722695761)) (lf 9150593950447406153752)) (node (node (lf 4362477615) (lf 127550328307724) (lf 4362477615) (lf 4362477615)) (node (lf 16846135515) (lf 999895880608120852) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 1044931877553176624) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 7379508371979579588652))) (node (node (node (lf 113811198828687) (lf 8855392028460266979400) (lf 113811198828687) (lf 113811198828687)) (node (lf 68723570810925) (lf 999907975236206604) (lf 68723570810925) (lf 68723570810925)) (node (lf 129757943210210) (lf 891800691847495712) (lf 129757943210210) (lf 129757943210210)) (node (lf 3178765) (lf 1062977062656868440) (lf 3178765) (lf 3178765))) (node (node (lf 51131384602653) (lf 16577052686) (lf 51131384602653) (lf 51131384602653)) (node (lf 117661570236615) (lf 846754799298052110) (lf 117661570236615) (lf 117661570236615)) (node (lf 110016824881924623630630988) (lf 655396) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195229)) (node (node (lf 15503581351) (lf 12013142084) (lf 15503581351) (lf 15503581351)) (node (lf 7583965257) (lf 8781650056275731136526) (lf 7583965257) (lf 7583965257)) (node (lf 141303419347121) (lf 14898937924) (lf 141303419347121) (lf 141303419347121)) (lf 7379481341585722294300)) (node (node (lf 864788446912544936) (lf 1153006175592333324) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053766869) (lf 1044943972181000212) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889361469) (lf 990895278289092668) (lf 70926889361469) (lf 70926889361469)) (lf 8265105209906579554348))) (node (node (node (lf 1225005489071439884) (lf 8265105231896812109908) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 9298023808193998979228) (lf 130849266401292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870067985174806694) (lf 129753110380576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244315)) (node (node (lf 52228882915343) (lf 129754385448980) (lf 52228882915343) (lf 52228882915343)) (node (lf 15570903238) (lf 9530179598) (lf 15570903238) (lf 15570903238)) (node (lf 9298226494919463764140) (lf 5369266212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309933)) (node (node (lf 26941055082509) (lf 135805256138840) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 87963346403348) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 14898937944) (lf 2056419) (lf 2056419)) (lf 8265096193911231774748)) (node (node (lf 516119) (lf 108856349065228) (lf 516119) (lf 516119)) (node (lf 105785658228184424664186958) (lf 1153049056546455572) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513899808129212) (lf 129749620490308) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 8264979113515059462196))) (node (node (node (lf 10330428900450345598996) (lf 9298276029010826690656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 70922862567473) (lf 1153052355081388044) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129453998121) (lf 1062937480237973536) (lf 62129453998121) (lf 62129453998121)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 2023460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436448837) (lf 846754799835119630) (lf 5436448837) (lf 5436448837)) (node (lf 9372026984762366017710) (lf 122052099637284) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3416479)) (node (node (lf 61026184060943) (lf 1044913185854963724) (lf 61026184060943) (lf 61026184060943)) (node (lf 66526963769429) (lf 122052099211284) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443547861) (lf 891809487940780080) (lf 16443547861) (lf 16443547861)) (lf 8412616109902717845544)) (node (node (lf 4362543145) (lf 14898937868) (lf 4362543145) (lf 4362543145)) (node (lf 53332690018337) (lf 10335420442) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023841393) (lf 1044943972181147718) (lf 70927023841393) (lf 70927023841393)) (lf 9298185932829023305780)))) (node (node (node (node (lf 1384601) (lf 9298167925027583557696) (lf 1384601) (lf 1384601)) (node (lf 1548349) (lf 108856349327372) (lf 1548349) (lf 1548349)) (node (lf 140752589652128) (lf 999883785980477466) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224555201) (lf 1153043558988234832) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 33537319477275) (lf 12013043724) (lf 33537319477275) (lf 33537319477275)) (node (lf 581699) (lf 8117261024846317568014) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 9445723845626832846880) (lf 16040960235) (lf 16040960235)) (lf 3293515)) (node (node (lf 1008911880453062808) (lf 16577708126) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7449862223) (lf 1071934784022380558) (lf 7449862223) (lf 7449862223)) (node (lf 70926084153425) (lf 140749300564016) (lf 70926084153425) (lf 70926084153425)) (lf 7379454319987958022172)) (node (node (lf 4362477609) (lf 720660604922314764) (lf 4362477609) (lf 4362477609)) (node (lf 16846119067) (lf 990895278289027092) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 999895880608448560) (lf 17114833147) (lf 17114833147)) (lf 9297996777246626889772))) (node (node (node (lf 113261375897743) (lf 8855401035659521736776) (lf 113261375897743) (lf 113261375897743)) (node (lf 139101174472891) (lf 1153030364848504844) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 1062937480237711392) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8781713150650979549278) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 98415820800014) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 78071231447054) (lf 1646665) (lf 1646665)) (node (lf 110016824868412175078228012) (lf 15570108452) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3162463)) (node (node (lf 57727649128485) (lf 108863664357446) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430150867) (lf 720660604922314772) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731804336) (lf 17180917828) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 8855247889082935050268)) (node (node (lf 1080969475564863656) (lf 87965493886988) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103053652125) (lf 122052099571732) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224768221) (lf 8560181066288524214332) (lf 141304224768221) (lf 141304224768221)) (lf 9150593961442522431532))) (node (node (node (lf 46732801187861) (lf 9150593983432754987092) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 1062970465587003404) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 792721500716531744) (lf 57731273498665) (lf 57731273498665)) (lf 3391773)) (node (node (lf 122606352326811) (lf 135800021516314) (lf 122606352326811) (lf 122606352326811)) (node (lf 647235) (lf 129751902421006) (lf 647235) (lf 647235)) (node (lf 69826572574827) (lf 140746078847012) (lf 69826572574827) (lf 69826572574827)) (lf 3260783)) (node (node (lf 59926672416781) (lf 693632409685573644) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951430) (lf 87966299193364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 122060555403356) (lf 1859763) (lf 1859763)) (lf 9371954881531346681884)) (node (node (lf 1515687) (lf 122052099211276) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 720660605190799386) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985951) (lf 140746079010884) (lf 141304358985951) (lf 141304358985951)) (lf 8855301945472603127860))) (node (node (node (lf 101165808427158) (lf 9150621013826612281444) (lf 101165808427158) (lf 101165808427158)) (node (lf 106115691421873) (lf 9529622542) (lf 106115691421873) (lf 106115691421873)) (node (lf 108807751488355205353373736) (lf 8191246169420499304480) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506497)) (node (node (lf 6509830173) (lf 5369126948) (lf 6509830173) (lf 6509830173)) (node (lf 6241755205) (lf 78070694838286) (lf 6241755205) (lf 6241755205)) (node (lf 1974385) (lf 1062970465587003428) (lf 1974385) (lf 1974385)) (lf 1008922871206674443)) (node (node (lf 105015240155279) (lf 84664140333068) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769369) (lf 557076) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 999895880608284720) (lf 2040055) (lf 2040055)) (lf 8265096200508301541416)) (node (node (lf 12953526453) (lf 17180917772) (lf 12953526453) (lf 12953526453)) (node (lf 53332555800657) (lf 130852219371546) (lf 53332555800657) (lf 53332555800657)) (node (lf 70927023808609) (lf 8781650087062056714310) (lf 70927023808609) (lf 70927023808609)) (lf 8855301948771138011194)))) (node (node (node (node (lf 13423149208) (lf 9298239982621621616704) (lf 13423149208) (lf 13423149208)) (node (lf 33539064504349) (lf 122052099473420) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520133) (lf 1062934181703254042) (lf 59930162520133) (lf 59930162520133)) (node (lf 9482770506747171569856) (lf 1153052355081388112) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 51129237069845) (lf 12013207564) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953868503918762827842) (lf 720654010268516366) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1941613) (lf 8707908125872637149216) (lf 1941613) (lf 1941613)) (lf 3260753)) (node (node (lf 55528894308389) (lf 15973376110) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714439) (lf 1044913185855569934) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 12617187388) (lf 132507192107241) (lf 132507192107241)) (lf 7084324429206577840156)) (node (node (lf 106114751783085) (lf 846761396367736844) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332555767837) (lf 5369266196) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 8191345257408394657840) (lf 17114816747) (lf 17114816747)) (lf 8265042159511796252716))) (node (node (node (lf 5435940877) (lf 8486529204579442917448) (lf 5435940877) (lf 5435940877)) (node (lf 106115557138589) (lf 127550328799244) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407277777095) (lf 103364830920736) (lf 131407277777095) (lf 131407277777095)) (lf 3178773)) (node (node (lf 121508719730843) (lf 16576184340) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933703852103) (lf 1062927584633061390) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127639725) (lf 96761587040292) (lf 139104127639725) (lf 139104127639725)) (lf 3342687)) (node (node (lf 128104984289447) (lf 120958292295760) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 846761396367736852) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 720976) (lf 2056437) (lf 2056437)) (lf 8855301932278463594524)) (node (node (lf 33538661720085) (lf 999887084514967564) (lf 33538661720085) (lf 33538661720085)) (node (lf 9298167940976811278492) (lf 140746078945300) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719037) (lf 8781650081564498575420) (lf 141304224719037) (lf 141304224719037)) (lf 8265006131814288850990))) (node (node (node (lf 10182981059645553180693) (lf 9150593984532266614870) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 17114341567) (lf 1062971565098647564) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642341) (lf 8781442900588476366880) (lf 66528037642341) (lf 66528037642341)) (lf 3309861)) (node (node (lf 122606352326799) (lf 16577200160) (lf 122606352326799) (lf 122606352326799)) (node (lf 99740291233317385855844362) (lf 7305703364793423233038) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 69826438291503) (lf 5906235428) (lf 69826438291503) (lf 69826438291503)) (lf 3359091)) (node (node (lf 59927477723149) (lf 792711602964119564) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 1062937480237678612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 140752253354076) (lf 8121131093) (lf 8121131093)) (lf 8855337962174994251806)) (node (node (lf 1466535) (lf 140746078584844) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161129118) (lf 8560009910810986151962) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140203773386943) (lf 108857557385286) (lf 140203773386943) (lf 140203773386943)) (lf 9371846808334429126708))) (node (node (node (lf 85232590957988797898440714) (lf 9298276037806919712880) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557171377) (lf 78070694445070) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835899561) (lf 87966836457504) (lf 136904835899561) (lf 136904835899561)) (lf 3260741)) (node (node (lf 106113677910173) (lf 122057803939876) (lf 106113677910173) (lf 106113677910173)) (node (lf 6241755149) (lf 1044913185855406094) (lf 6241755149) (lf 6241755149)) (node (lf 62129856946225) (lf 1071984262045827108) (lf 62129856946225) (lf 62129856946225)) (lf 8855139800492854706200)) (node (node (lf 131404458745999) (lf 96760244633612) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 15838576660) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 891809488611885104) (lf 2039929) (lf 2039929)) (lf 9150611973642008690728)) (node (node (lf 12953526425) (lf 96762929217548) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 8117360110635189665818) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 122052099637328) (lf 70927023611969) (lf 70927023611969)) (lf 9298239979323086733370)))) (node (node (node (node (lf 3020136461) (lf 9372081002112122585152) (lf 3020136461) (lf 3020136461)) (node (lf 68723839311925) (lf 140746078846988) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918533) (lf 9445795899922336022554) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162371) (lf 1153042459476590680) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 135805524606988) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 8191075022739054264334) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 11811553316) (lf 68726792478765) (lf 68726792478765)) (lf 3211609)) (node (node (lf 10773348927599370633253) (lf 98418102501424) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 16040714383) (lf 8191345238716696985614) (lf 16040714383) (lf 16040714383)) (node (lf 132507192074417) (lf 140750105870396) (lf 132507192074417) (lf 132507192074417)) (lf 8855211860285916020764)) (node (node (lf 132504104607919) (lf 990876586591076364) (lf 132504104607919) (lf 132504104607919)) (node (lf 105181121531399715726917660) (lf 140746078846996) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846119099) (lf 8781650074967428808752) (lf 16846119099) (lf 16846119099)) (lf 9150485875051465343020))) (node (node (node (lf 3288604685) (lf 8855473093253559795784) (lf 3288604685) (lf 3288604685)) (node (lf 9298023808194401697964) (lf 120952453791756) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 10738139168) (lf 131407143297191) (lf 131407143297191)) (lf 3408153)) (node (node (lf 120958896808090) (lf 16576544788) (lf 120958896808090) (lf 120958896808090)) (node (lf 57729796874309) (lf 103363622961166) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167116) (lf 990888681219162148) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309929)) (node (node (lf 15637815465) (lf 129754385449040) (lf 15637815465) (lf 15637815465)) (node (lf 51132995510293) (lf 990876586591076372) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 15838576720) (lf 2056439) (lf 2056439)) (lf 8412616103305648078876)) (node (node (lf 1098981675520925874) (lf 294924) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701911) (lf 1071977664975962132) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 5906235460) (lf 139104664527069) (lf 139104664527069)) (lf 8855392014166615818286))) (node (node (node (lf 14429708439) (lf 8855473106447699329120) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 1071984262045827084) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738601) (lf 8560136014899087638560) (lf 66527500738601) (lf 66527500738601)) (lf 3506487)) (node (node (lf 122606218076303) (lf 98417028825120) (lf 122606218076303) (lf 122606218076303)) (node (lf 1794255) (lf 8191147080333092323342) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332299202606) (lf 129749620490276) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3473785)) (node (node (lf 129754989985965) (lf 78070694395916) (lf 129754989985965) (lf 129754989985965)) (node (lf 66526963769431) (lf 108856349065236) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114389) (lf 140753058660456) (lf 16712114389) (lf 16712114389)) (lf 7379472340983537303592)) (node (node (lf 1368215) (lf 13288128524) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 990876586591158298) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881518900173848766) (lf 1071965570347958342) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 8412724202890844700724))) (node (node (node (lf 102265185861787) (lf 98415820259340) (lf 102265185861787) (lf 102265185861787)) (node (lf 141300197728417) (lf 1152999578522517518) (lf 141300197728417) (lf 141300197728417)) (node (lf 9150634525732254580904) (lf 1062937480238071840) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591)) (node (node (lf 123708011454623) (lf 12013928496) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695823) (lf 891790796914212878) (lf 1695823) (lf 1695823)) (node (lf 70926084202577) (lf 108863462883376) (lf 70926084202577) (lf 70926084202577)) (lf 8265096191712208519192)) (node (node (lf 1071961176664227982) (lf 5368872972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255168603) (lf 891809487940616212) (lf 8255168603) (lf 8255168603)) (node (lf 141303956283625) (lf 8560181059691454447664) (lf 141303956283625) (lf 141303956283625)) (lf 9372026945722454507560)) (node (node (lf 9150449853405299277976) (lf 1062946276330831884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 106390194929471084095537184) (lf 846761398247063578) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889525313) (lf 140746079010896) (lf 70926889525313) (lf 70926889525313)) (lf 8486403099391829803072))))))
set_option maxRecDepth 524288 in
private def p24999 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82311c38b0c4537be19f829c924b174430c46eb8da6136a03bc37b009201da373c43105491b8e36986848dc305cc01646d9870239a2088c317054d001e08880068dab10e40944437886e0aa2368c1350276078a365c31900551afe1798e528d6b0a3435f46af803239f20a6c14d1249188e18d8e848baf0c6c2eb457b803a39b21b7c0930c450d9e1b78366852f0a3414b429b851a0a6a14ec28d05390a56146829485330a3414c456d8ada15ea03bc01d00ed0a8614782a0854b0a3c1524075803a01d2012c01b00490a8e14782a28043006401046a383663a52350ce9b060237ba332c31b1d19198e33286628c9b199432646878dc61a1a329c6e30ca518d636a86348c9f1b9c327465d8dd61972330c6b50cc10cb6368832c8d3b1b44351468f8db21a82340c6d90d01187e370861e800f1b84003468d8dc21b2a345c6e10d5d0cb634e832c85af1a3416b46898d160b5a343c68905ad197e34782d68c3f1a1c16b41c98cbe0722003c61f000d39561788ebe8dbb15bc73841fb83f61b721e9c57107a5160e2b785828e0f15bc38347018ade1c0271ac5731ca904962b981248bb315c42ec420d83660832105c1b3041517862b885e08bb715c42ed45898ade16222c2c56f0b09177e2b885de90eb15cc43a44478ae6111a220c5730881110e2b98442888b15cc22246ff8aea38d21a7c575069d0d5e2ba835686a315d41a843558aea0d520bac31f02e915162a28e8888ef11dc37f46cf89ba0f2c36786b38da21aca734c0190126012473480209d9f15e42374ecd862e0b9275bc3871d6d3b2e1a482d705461a24371867e9d930b6416f83b29d8f05ac0f146d38d6a1b4a762c5cd09b93b0e138817103593b0624384dc9d7f0a6475ece5709553aee09f801682eb05d40164eb981b6078a75bc3850aa53a6e74d83090616383275ac14103c5191637186449d67120c2408411088d3ac62bf861c9d5f0e2c06f80809c6f38dc04680a5180138de62d809b17a524960a789da8c531b8c3144923924624940f1498f931e02740568a68931f29ec04a8a8e8d5706cc71b42cf85a20b3c164833f07420a5c104c6ab0da219da053c1b304b60822047c98f0146023c053899e931f3abc057809d131d3abe4da809917a91c0e2b78702840f06cc10343538aea0d4a756c10b020e07dc1444eab8b021852754c03f13c13a9e4af8ea5807e2a62751c3f307393a861ce86a78d4e1a4a361c6c30dc61a4a74fc0550c731b6431c46438c861b843384e77870639da74ec27503c6160430e4e9b9bde377c1878dda9bdf0c141818dee9d3301240284e97944200d457f4e85880a3a122ebc5d707ad13ae2e884ea9d2b16541034e9387be0e7a318c6650c611a9e37186a69d23392c1cf4e8f87060f5a746c3830ba210041eb4e8b8aea15c41ea4e8983ae153c22146bf8d7e0a62743c0b9021d192636886489d0b17441eb4e8392c20fbc4b1427584ea0a140f146558caa12b2740ca4b07de2902271c61d09c6185a716ce811d060f8c1f78e2c9d073a0470483db1c1d3a061f283f907e2380273fc0d101aa078a73ec2f90042195425546c78d6a1b1a73dcdf7162a00dc52045dd8ae209742ee4e798a9214dc1a14e7788060eda73ac6730d251a6e31886650d35161e2b785868b1715bc2c54e738dc61b0a720c56f1c8139c60fe8e409cdf255c0208ad89cdb0e0406380748ce71b8c3394e6b8cfa1b02734c0750d76189a733c6310cca19ea538ca71170200dc4bb4d7f806e318a5c8c09b16712e3e6c38d7f056235c25a6cb4d12f6023459c46df8ade07ec73346dd8ade11dc2c246db815e2e422bec0ad133d08e62b8858f0bb106fe0d8823903de15940df41ed83da15b42be465b8daa196a335c66b0dba1b6a0e1c1b1038515f6099857d0cb61b5436f4b37811a2cda597cb2f01322d2a36bc097131d189659b809b171d14ce31286d70a6517762cd85dc8cb319ac36e86589ccf156c2c24e65814a2cba2a5c54b03c5398e2b481c08c8305b40f14623813602345a941db8c4619020dec1b1037907060d881c082fb055c67d417b82f6076c0be4e618cee18ee368863a9cbf0cbc1a14e5d871202022e4c1b3040e14fc0f141bb836206ea2e3c5c90a6e171a72dc57500ba0cbc1a846ff8ade1574380420583660812216c56f0dfd109e2138539085921de40888650c0a21a23d8c81510ee17ac43c47938f2617c43d84e59850609cc0f146bf8cf211b4310c6210d7d395e36286758db219d2383c1f90b151a7e33986e30d3d1c162b781fb0b150d1620c850510e10d061a0853b0689049609284448e0307ec2c446fd8dfa1c0438283590e0d1c0e0fe858a8dff07f42c446fd86ce1c0c1ad86fe86cf0d7c1b386fc9cab049c20884428b0715742c143d380be0f4c13183510a921772729c28d0c4e19c414b8337004202241dc4e5185e210642554e4f873e39363168e4b8da21aaa724c28d05e2108414c4e47891e0b92722c28d05320474721c6790caf1ad432b4e418ab6161a33ec6e10cf938fe27b84aa8c671b843194e3d80d6078a35dc6e10c85195636386b50c5d09ae31586d90ca9071e20d84aa838b07140e3826a8d731aec35c4e3b863613b271cc573024a078a71bc25d0b36082243ac127088d1dee71b887508b61dea71bc44b089e1df271ac05d06a104de09e813703c5) (q (ReplayFast.packedGroup 6 0x3e3e02f83509f1b035c3654f8b8d523e1e33a82949f0716ec16e4f6d96e20c145bc4e2181be021a6f8ce11056237c2594c3e907f2388257cc319054d2ade0fb828a8f0b0c347b646eb8dd62aa455a8419156d1bae375841d08422ca2375caf908362bda1a9c3530dd60d4210ec35106c1085e10e82170e26084438b4217843a084c10b87848f1f055c3c7478b85e20b9c51c478385e60bb4493471586a20ab210ec7150f0608743c54de9836606c47c347a38f461eb419387968f470c94194879c8ea71d4c3d183c10f4937366f48dcd056237ea758cf8313e532c62da8eb08f2b02e4121478982aa3282258c4b10f1227ac3c7c15119611e26258815302ae26fa258c4b10f2a1e24108878e896312c43c582190f0912c610a821f0f0512a625482cd096122ce4598881007a2252459c035008622ca7c4c0b90b7a0ed27c3c0b904fe16f41204f85825e1dd2445c87f1115390e210841b143136f619e8bc29b130b0c15f8af08c93192434b4ba7825e06dc08f4b0d85e2106415f829895c714647b5491f9cce0082454c64300e9222e48f88a9006e222a43fc87f006a010c457487f912600f443f49ff942200f44ad49699c86047a42bc4231d6d213e4a780491299212621e82ac908f15ac0e0477d929a00f44bf476d8eda27fc4b4803d14711db63b68d89006e2b8a3b6c043006a2c3237ecbb105622e9a272c9d108422972234c03d13f9119e0218ae088c7118c51b82e71431118e17982ed1b89060e2da85670769048e1258183024603aa230c00b061a009222ec03515dd116e161845c88b30c0c1f1832a86db116422d43678ae615c4272436385720aec15a8dbe86c31bf41b1836706c20d74427436790920da442b436386da0d9c1b1884688bb0afc15c8dbc88b31174230846708b21dda230c45d0efa1184438445d88c611a422e877488b71db422d883908be210a22dc45b08ca20ea3b6c76b0eda115c3b34f8393f60d244fb4f81890e0c1430f4f7f829e13dc2564f7d857a33a27bdc6930ce63bc21ddc37906061a1a152c00b05490ed61da82db07753de672583a29eef17341e54f758d1619c232ac2f90caa00827b9c27b03553dc605a8e5c9edf0d247b6c00b05453b5e03b805504320e82769c37b1dad210619d8ebe8ed30c7c01546ad8c9a1ab232cc6270041164e14b820907391646014816b1c791326769808089370b9c14b41e789360a72075c1e701d513062ef85d9039a14dc2c3447988f21c0216ec4c105ba1322270c4e1024e110a2b6c38b010503ae099865904d901a602c80eb00d105de2c8859305c900be0bb80d5005d10de16284368aaf186c30c855b0e01150e29a8543068509a62ab836d0be209a42b6444f889e1db43b4844d0ecd113e227845f08aa20da227c841089e20ea7b5c48f09893a4e1bc8e929ed30e0c18d82e49ecf0f74195446d886211b271dc5d11c7511b623686210d093d9613185e09ec70fd427f832a9ec30cac1c9c393094d19ae17184c284d319ac1344f5f88020f527aec207010d0f5618d83d485af0b5c725839a9eb715bc23d4f5982aa346a7aac0b51ea90d66151835906c2014a7a3c31d1e8d3d5e2dc8407076e0b8c25f4f55819e042a7a9c287035d3d4635180869e9f0cac7a6c6810d291bae18a82a88cbf1bac32f41199c8604627a5cec701c303840154f4988420a7279cc2ef067e3bc41048f3a9cab106472a45db85e20a5a2cdc0491e7109762cd825d0bb53d1e06f802a9e8b392c16b4eff8c8a3bfa1acc36506b20a8a7a1c6810c8d3a8e19c8ea29e8318c40104eb580be0d5271fc4871c7d1a7e14b869f06e504e609c8eb49e7f0e04799c30f0c3d3b1e0158ec70059398619e8f331cc20a5a79ecf190041038e07080e303c53b1e12f8ec69e770f84770459d85ca02142ce82069e73031479bc38100e91b9e18586e69d73037475c4f33867a3cca79ac04900a53cce0328052886f0c5c21b4ecd891e3b32798c63b0c593cbe21d82aa9e5b16e47204007800e0152784c5611e113cae0638e689e530d2478d4f2781ae0c740154f2586923afc78a8f1a9e470c7c0ba8f219cfe00aa78fc407076d3c761a3842f05591b8618f86e09e370c2c21882a09e33399c14c4f178092024c2bd4f158d021aa2789c62108dd3c461a482a29e1f3adc2a9849305c93c3620a82989e17110c2a683509db70c2c76d4f0983ea161a1c6c38d0aa504de06a80d11cfe04dc14081ac9e0f0bec25f8f058b7e3adc1724f0384b21a8a780c0c31dab024c76a4ef185de3bc277fc6b107913bf618c802c9df70cf414b4ef9856a3bca74dc0c31d353bde17d8ef58b7212fa779c41d05313bc619f82968b1f187430d858f0bc13bbe12e859b0bc13bb616c82e109853bae19783509dd3123c28d84c29dcf19dc31d80549dcb10542614ee38a4a0b1a770c379073938f60368e3c9dbf0d340304ebf86f23afa76dc41d056a3b6a76ec67d0ce13b6e14c84310ce219f41524ed987921acc3414ed19da23b5a1eac5d107a93b5e024809700e9029e2cf80a69dab012403a4ed3819a021410386a30a9214dc24fc3430771126e24d83a0893b0cfc17a849f093a0e841048dee9da3190c6f74ebf87b60e7274dc16500513a562558e571bdd3a3617184e49d1305840d74e858bc2185273ec287020939c6143810c9cdb04fc0d64e538156) (ReplayFast.packedGroup 6 0x64c0c88a6514c629747918141050a05743ae418993a6416c1738a450312282c0b1814508f23c9c52b83e3113a227c22c85150a06144c0c88a6514c62974203802f1e461d840e8813883133c9c52b82e7031211e634986731ff626220c4c3e308b214542818189032606445328a6304fe3e2420385bd0f6e1fec3b1847909c53a660db8e98a12b0bc414c8e57095d198e11586630cf5424e1538471055942465d0833d1bad423e243830b0c3d3cd619e8f3484af095c2ef44e782ca139a841c349210542361a390829ef33de433b4c81867e0cf4640506b990216a462c4bd9995a32cc5ec830320d5422e24384aca1130f3c2065017803a405a843c4871a81421669b8b7121022f9a841c06520dd416e82d89e0a10301240458e609f5b07747d6507987c641e283fc6790d8e12a208cc421023140161f49004a0fb3f8c724507b886230ea83cc34920dd41de2e884010c3541d62109064a0e70c041818d7ca0e318e4028506f867a1a7a836c4fb20b941ae2439014a0d310c441f50679cea3922832c4871ff1418e7fd8e4912e5418622c8e751ff53a8e1bd80911d45417e73a8458a0b7416c4ec505d86060fac195505b808a26aa82cc319207137ee15989349bbb37741598dfaa0af001402a5055836e08aa79dc0a1067e3cea829c3890105405600e9014a0a310840a484aa82f31b2c0bc8efca09f34f4826c2b51a61412e51b82c1146141268248a37056a2882824c2bf056228a2823c04513f941165b0833d19ad410e69b833d16e139965da833d1bf92f566538d3d1df234c2051c0a301522d3a1b7c36f1cca027c0558bd49ccb0dbc7328b3e9e7f30f469d8b711e7234e271bcc4318923cfc5e84b378146027c59b408f811e38da820c151194d40fe7268020a07b09ec12342db85b60b8c262503b8d96034476350398ae615d415650378196020a60cd037013202bc60c50379806026c6da4f9385f60b747c984c698b7316c05780ab1695316e62d80a916a540d618284ff07f20caa819c0a920630cf4817c0211cce0a5a599c09901522cca68ecd1d196540b60b78f8d81aa00a26abce39002d190e77886431da51bfe77e816f02d63e3418c8e39058a0aa415380170ae61bfc2a88e3c9a9f355c1f48d4ea05709ec1438d1e9a3b054468e413d850204f40d748c5918a0cfc19c88c0918b231419e8940a0530564813c5c105b9409661884ff1865408e77890219cce394a80fc305060231ca64ac3dd07ea325271ccefd02de1b2c18c86e1027e04ec00982a9054e151402f8e38a03b05647dc4f0f85f63c3a80dc2fb097e0b8c1d84ff785b23fda80cc30509f60caa80bc303202b0e0430f501386f60de46074f4b863a3d2a808c02b01b63b1a807c415097d0e3e05a80cb1cb90e361c7838ca01b08fc059820ca01714dc2a38428a0131b2c80182aca00f124422150058b9a21da801c57500be078a7adc23f00f2091a392c5731eb5134e398872f09a61c92800c2fb0b8202e473b4ec5861e3b127ffc277035d3ff618c82c69ff70cf424d4fd784f6069a134c05b00dd07ae0f582689d2b0bd474a4f7f85f23dfa795c3811e553e061758f809eaf0bec7ab449d85aa12727b7c2f11fad1b9617786e487af10141eb4789861a3dba0bec14f02f90cb60ab878885230a441964f0384aa3c0a152c30d0549212618b88488f170bcc3c54f89880e3e227a4c2f11e9100be18f802e9ca70bdc7294623819e188a03bc09700ed3fe61788ebd0531211e0f9884683f715740fd4ff785c213127dcc2fb1f711ba613d81ae8cb7196c3744ff59cea0a627f9c389016a0eda7f8c0fd1ee13f9e2e08fe69fdf03240824fed86f20f227f5c33905663e527f4c0cd04e2042a74fce9f0c553f9e1c480b707713f96173830509f63be47f1ce7506553ce60508f389fc302cc10080cd00fd3f7e067838b1fbb02cc0404fdb81ea1cea7ecced5067a191c33a8f949faf0cf47a4417984be05e27eac0d502713f4e21886b49d470bbc7514ebf8562392232fc30f0cbd1b9619c8ebe8a6714cc37285aa8b37022c2cd4f3581163cd2053c28f06f20c2430f407d80fa029a08cc11905313f46197834e9e670de47994e55851a39527e7c2b90dcd3c0e07d8ab689db08d478144e789da0b842734f1186123c427e6c05d00dd3f2e02f80e69eb300dc6a144798abe11e2306c60d03f23902650cca11eb2276a7e4c37b1cd13f1e69f81db82aa329a0e4c2610bbd01a60e481db00d109ae135811c967b02640548b3c9f8b16f41db4fc383be05fa0f8c1f11cc53f06681814b1a2d3ef62b08fbc9f7f09541454fbd83ea16220dec1f50ac206f27ddc3f514913ee62e084c49f6f00d46c04fb5806e2b1a7d9c6750d113ec62af842c87af175406c83d69f5f1c0c38280169f5b077c0bc4fab885a043a7d4c0c3068e0f227d3c1f3037500c634c80310da60b5426c43bb85d20eea7d2c00b0dcd0dce19d83729f4705b471e4fa182a200827cfc41108813e7603183d902193e6e09d81351cfe00a2743c27b1d0d3e6606480808d9f07c40dd43cb805600b406181650d9d00c618c86990d221b4c34583cb078e030c1a38031055a059421784de9f2f03e43654dd1860a0c0c6e8466b85b619aa7b1c30505ce3bc473a8f629f2b0bcc14b4f9385f60b8c25983b885930b4c164815509553e4614b82090735))) (q (ReplayFast.packedGroup 6 0x408c04d8bab16760ce4067884b07b62eba2dac2f321460a6433d86310042022424b865b0b7a16d468a842d0152186c45e88bf04c61b44744401585e60a6433d8631004202240878937127237d45d6834101260cf44118853181a00542788fe9035a3e8c84843998b560bcc24b80090dd60a6433d8631050e00841cc86c9080e2c1c6fdd02314ed1b26044810f14ee408c0548b071a2a16f432d439985e6125c00486eb053219ec3188021011219d434a86790d8e0a1c56685071caa12a416985a106560f641cc810f0cb62b22257c5a10b7a12bc68a86c901523d026b2cd65021d196e32d83b48c833b0c3204d6580b6042a580c48715a1196e7d8861c86471d2419187468b5705545514393890e40641c98f8080130a1c1798019051a14a409f8e6d035e05940a18b011c7e329c2108dfb00120abc2c68407196216ac33c86710cf61b1c31986310042350404484870626042c30f84af01860ddc2d08461076e0ed416c8e5f054e34c22d5c4971e920cdc7c481608b1b10840a182f3051a04cc2438313213607967a481e506720cfc5d541e59bea3dbc5d641339c0e35945da90211e9100266fd8ca708420a1c294813f035e050c73681650892178c0c082f300320a3472486790ce219ec32b86330c620084044909f0722101c08580c31a82121c18990950c3e00942c680030012046408e81e50ab208a4099865b0b55427e1438529027e06bc0a182f3051a4244243831321370e5469c50919c0e408c5da4dfb994e0a1c294813f035e050c7368165092e0bcc21b8e891d8605b484d8e491e920abc19b80171f1201ac03688c5212237ec0f1509b8ce219ec3198631004234c448489070112118471e80c31cf941c62038e869c7f2b14580c037050e14a409f81af02860bcc5518421160238fc15e8b1b090e13d453c84ab16a61abc05486c516262ba433a90711f1138fe5808aa308420a1c294813f035e050c71f4b0195460a1c294813f035e050c73682f3086e3b0c0b68b011c9219c433d868b0c62008445388a5158e2b0c0448e3d060239f408780c307b210142038acb15920d247f6506386020af417983ef1fc63faa1cac0190cf219c433d86c70c3e18c42578395004112b624384f509593dfe24384f509550e361c680869e332c0458282b315fd2c0615e82b116013a561798feb015e247a71fc8ef15a1368620885630905359670383391bf910462418481082210aa5a9c0ab067e3a5472981e785aa18b4725862b0cea0bc40f34b5187620edc19b8089205d23c65a8833916a519661c480b7076d05067798e75203100760a0801d1a15050600e8d03003a050432c909f11e20af41798d65063e00ac0658b6b1ff619ec318802101262f826b2c8f11e4e0af41798da11ff619ec33a86310d2a00840448093015234341828d649b432d6c5328b8a9acb13d481a8459065636845fc8d6507b209fc065810a984b010461248f1808230d2477c4f520c9196600e8d0086ff008420a8f18803b007484d8d3e803b426c00e8d3686fb024c82d8658803b05040a790a51e4e426c179801d06fa0c7c01580c301960dfc15982c1082e10dc20fcbb118221b64705441785e62e8460386d91bb50dfe8528141213600741be831f0056032c0a782f3053219ec318802116e2024c5f3437d829e0bcc1be82af0566425c6688ddf174238fc72b8f6e86fb053c17982990cf21b1c71f8d40803b4294793909b02820bcc146841908420df415782b319a242bc66d83191dfa1b2c1548ce102ca032c217848709ee00745ee437d884205040a790a51e4e426c1798cdb06fa0c7c01580c301962f7436c8b6086fb3c9c2108cdb11e223bc20b841f029e0bcc00c828d19c2121c27b830f208a2d847ca90230cf219c433d86c70da6418c30f837f0c623dfc065837d004200a405481651d8a14ca857ccdd086e3342856cc7f084230a2852d09b214a30f2855c4031d1d389e713841d19d5373615e8dcc8def121c2788e50837f043c37b81bf009a1cba829c41905e613c415a8fd2a02b02d482940d781ae336c0658309202a2f7281bc0b5071240da854c0ab0b461952853c3092029418e670906317b9429601f8140a147108420c8cdc891b027c0468baf01be2cea1bfc48d06fe187a850c12708893d9e1828f66983702e41da4bc39786024c60d509f82aa327a84ec6751de539562838e54a137010c0a05099818639a2768cd81056635da603cc0b0566301a32fc37b1da1007600e83810cbd425e18c82a920eb3bf40938178a0e30cdc7a4420984121b92831c48720b70c3c80a45d788060e0c2eb41418282278244bc049012a06dc03a88970c8e018c83846ad94161ab47694f67890e136a532c4f520e9298e77882091415293e06186ca94170dec19f80970739227e8338458913b36646bd84311b35225e04a8049020e043c061826500ea192c32386610c7208ac02a85a10ff70cdc1da4141a0b6050415782bd057e0ac444c88971486288c06ac31905521b2c21d80d501a21ede09c8e3d002d05060a089d88ec70ce417384590ec31a4c339849a8ebb0c0c7b344e38d2a116223ccfe31de105060a0850d20b63c9c17389e320c619d434a845913cd0a161f189e2831315242f0415d8d8612a20a0d05b1e4e0b9c44f889d14ae06245278a450672126c33a869508b214542818513031a) (q (ReplayFast.packedGroup 6 0x1a5433b869d0ce21a2c21082f3156a3fe425182d51bbe37f4732834907ca0dc42f283c689e73834711850b07f2198a252cce119da33d45b4850b094a128a06bc0091e4e1a84179828d090e0db427984211256176c2518cd719a233a45b08e3f19b20f941a4867120de345406b806304f602e408245db8b9a0db421084f3090e00241798019051a1a4c34c86910c5239cc33986870da6416c010865b0bb60ddc26e80890b420cdc0b2802d00520b6406583b917bd24ae66d8ce716ce21ae81a84a59cea3bea251c3e906550eb600483ad028605cc28f8f5903550eb60aa800905e60a341d682990ce219d434a8f270dfe32a43508cad1966121c27985cd206a21ac66880d700510eb60ab81550286178c00482f30946129479386ff027e40b435085df195a32a465985cd075a21ac7eb8cc4875b055c0aa814300120bcc2e683ad10d6069c07f802890d705947608b590d9a19cc77d43ad87ca21ac00f874f01720eb45ae833d10a11906210841919f116ae1798e531cce37ba282c421083233da257c34f00c10b5e67a8b6709e642a211ec30f05ad00267b7823d0012190485184af0a0a38541608dfe8a0b16ac2828d3c8b5716ac179893d047a337409d8f41209e0c5c15782a9087e15cc2d580891a7a0b045d58b53012637d460583891f3224aa66ecf41047a413c18b82af055210fc2b985ab05e6005c035806d125624f6010862b0cea24b68218f48925724ac16089331756078c04980a918163f8468a492b927a2ec46dc81e301263f8460844af895e3372320cf6f1e8208f4157851f086e3aec09f8ec300d601b481982b3125624b432050338a3e04fc7618935126619060f186410da9408605c82409f6b0acc6ef4f419ede35047b78f41090e16ac00482f31f6a12ac2798d429f6b0bcc3628f7d8cea410c14e4f419e823dbe11e82bd1f693c7601b8aae977b19dc31d805690bb13c42798e148d931084657447f885611fa2d5c1550d9208f216bc5a3090e0bcc00c828d07be0de479982d70d820a4c2d546c9994e0af465445ab890e13cc253446b890e13c4253423d847a002417985ab006e1b2456982990cf219ec36386310042379c235827b1a2a02a45db850509531694254446b806e1b245698de7177a0bcc14c867b0c62008404486770d3a19c433e86790c421b1c24b84271a86141425485a316e2024c69c8be710ba0f642018d3b1a6e410c3c485791a6211ac1b883171e392176087810b019e34dc3818d3b0af20f9442e4bbd85e60a6433c86c70dee350236dc6db177936e668a80a917612f1e68f80a9178d2f165e280a91b713d6613d832c95a71084555c419195d16ae2d58ac48dd72a2c0498a768b57002411e8aab05e6125c37582990cea1a5433c86c70b56198c56983f9158d2cb61ec810e9557141c2858b2c8cc712ac169832a847b198c3648aaa836306c40d9823c9d7b408c6aa46638cc62aac0048f588cc7198c75e8aaa9e8310846534ebd806e329c2108e5186da350271fc5a505e633a433d8631004202a45b08bb509e62ad2331caab0a3e04fc7618437006e198c68a827b035a05940b68ce90ce218cc33e8b711a6211840618e3f204634e271fc0b9020a042c035806d080634ec3c489351266078a674c5db1c924112331c51f006e125c10785a51d1209946748cd71756392405481b70cc533a65b88b0185e640ca32ac4f3090e195255ac42120fe392232ac5a501521952555c00905e604fc555814302aa055c5568abb155e2a9c55a86e90cea147c34a903515712aae563800905e62ad433a8695155610dc5698ad1206a0db42108aac955700241798ab50cea1a545698ac505e60fe4285832b05a60c047fc842115552ad67248efb14d91fee1fc850b06551a6e010869b0655196e279908a8b1b156c539902315d5156e05480af14f50db6279906483cf02a401040158d360082004c009002a079c0aa836d057e12be1608cd686db33a415e8cdc83cf00540048ab50ab60b0415f841906da148427782f31bfa121c7288bab19ae1b145a986af03ce19d46fa8089053a12bc3fd455b86da148427782f31e8200dc66e8e131bf22ec42438ebd1edd0db66f382c1057e106414382af209e335c499893503ce38fc035806d06da155c36885d304c637f4085848709e22c021b6c41919ae079c49a8933092e109c14381af035a0db4320842d1bfa16342ad848709e22c0432d41e797560bcc1468405080e37dc6fa81e50622394c055833f03cd38fe00b813b026a0a1c179810f1ce2155c0448e3f004237f4317848709e21b1c7284de7806e34f21cad04f057a0ac46f341e783ce0e527a0c4211efa428a71fc263062e1744153805f06a215448014b0181121aba55ac009002a2ad415f82c116092ad65858853857a2c5a1c9c56f0ae2186a00ac009002a13bc29083930d92214a45fce87017224e47c44853806e428c4294393802a14842778009092e0bcc00c828d0dd60a6433c86710cea1b1c34a88bf028605540ab8ab9155a2ad45538487072640642538ab107b2168474380b9076a24e6423903c917f125c00486eb002a14842778b011ff1214e8438ff8873338f4087401580120e6400a86c982aa00dc6534015806e34f400a84070b6b34e48118b70802b0bcc85182990cf618c40108089092e109c1438d65021e042c2da8341002a) (ReplayFast.packedGroup 6 0x5445514c5d839e31726f6c0b71d91339e6f6868719cd38563438d3e9bdb1a1c5674b2d82b22cb2366c6cd1a2937ae01b80331879379629282dd09863ba40d781a90922183443a847a98bb07340bf43fd9a3e0ff41f48c5c9bbf2b140208a929b5b04fc29281590dd135661798d57815e40fc2d38e9290b3173442c4cf98b72101c30c4cf782b23e0a67ac4bf05c60ee2676c251035933a62d383a299cf00dc69f4cdd9882026c5e84cc59c961b92616c2c5054d308662083f518952f662e082fb098d2f362928eec86270c4c1c080c71eed2d9e2929026965b17047c9458d8b1a0082361c0210c5619d482182968cb7196c361903481af035c5a744e7885e139a46bc8d71e96310a2d7c5af0c3123be5808cd690bb14a46708d150cb6338a051c0a31a291b260b686c88e131c5c07687088d0f23bc343885d05e62cb414c867b0c620084598c09f16e12cb621088ef0d0e21741798b2c84d309dc1344b2d96c2027c010862b0cea33a2477c0410d0f002461e86870dc221740048b2d084223bc6244b2d8d0e1b8442e8009186213d44a2cb47123f30ac47ec2f31ff619ec33a86310d2a008422c8089012630b47578bce86ff02241bf48fb87f23f8a240c5730ade120247cc27d035d23b6179801f008234c48218d3716e20a5c8408e610ce22f9c000867d1e223d1c69d485d82aa00246118041194d190642e86408d0f1a1c42ec03300822b12364c17103c51a1e0048641952600dc61e450598b6247a279c41305c912b672085870abe0ee216bc1731891055e5d18dad0caa37b2099c6751e19035e5808c768013002406b81571dfa0b5c00481570052032c06b82af0dc20bcc00c828d1d7613cc34388f901f60e44736813309de121c79986c10c4e12ac0108e530842026c59841578012055c06b84a5855e2aac16bc6c9209d055e004817301ae0bcc00c828d1e4e1bfc2ed84f30d0e0e4409984871e66189c7298b71057a0ac45d140d780120b5c01481570dc2129406b8287095a06b409a813b16ce3022256c4a500120b5c01480cb0186055c37082f309de2d9c28282991ff219c416a86bb17de3b545bc40d7894a002416b80290196030c0ab86e11e4e035c179864110ba0a647198c210ce20e0435d8ed51799129600482d70052034477e8157205a1b8424b814302aa239425684a5034e0a1c29544ad82561b4447e88ed20a623ea16bc00902ae1b8459682d716ce251448c84ac928b0b5c0ab80090dc22d9c6a044ad80122cb416b80d70dc2055c256828702d640b41798b670a0a0a6433c867b0cea1b1c31886951aba008428380890cc6245c1ec839885af055c00486e102aa129416b812b1c722512596c0d700121b840ab84ad050e05ac81682f309de2f645b3850505323fe433d867505a618c434a89171a822464010832b1c7a02245964bd99e4e0bcc00c828d02aa0b5c1968caf194e121c58683050ce2187c5ec837701963f72256cd61198a21720abc4ad02ae32b614385291cd9055e06b80090dc204fc2568cdd0286055c81581a68d3702cc082458f81121a6a256c009092e04fc67380d70dc205ac6768cdd050e06bc0b0902d095a2dc44838909204638f48388d38895b035c0048f270dc204fc0b2816b19ce33b466e8287205a12b42b785810b1e009c656891716f238f48118e71080e3552656c2f309ea23bc2108cad195241845ac458f80563c846048a6511c912b6256858f16f2101c75e4ced827e1292673c0090dc2035c2948cc519bb32d46b08a651a8533160aa8cb49813246448b8e7e97bf416c3484b69890e10642788ff896cf121c56988ef1ff213c469e485d890e1904477885d1ff11b366988d371d2a34e2256c2f309ea0c14477841508f610bc7b386cd0da639cc34c84ad065616841ec861c86db07f475941db87023f6206bc0d700120db40ed82af16a7413c555d02d0dc20c6482c8efd1aae0aa40b585451c79076e0ed836d01ae002437090a31ca1076e1b681da928f1a542514945994a414c657436d81ae0024364836d128a00243708f270a16035c179850505323fe433a82d30d2a128c6ac49458012035c364850b0bc6125c370852b15551b2615782bf057a0e544a389450632355c036903a8cb7169432d436d81ae142c2f18497099614ac2438aab06da39543644aab892e109c0048155094a38e41638aab10710b5e0aa8cb281af0b5c06b8391001223e411e813380121bfc370892b09e604cc67048f98dfe3c9c2ed48f791ee23e479044a582863d640d742d780121b8479380d70b46129481182d716d22ed42858ab485af168c1798019051a121c1b6865b08421b0479982d6894b178c00486e11e4e40b42ef80d707220d0437f86a108120bcc0aa8ca9094a32b41f8833910a31734428493d8842425206bc0090dc2035c279868780123c9c37f85db0d0e24ac7da8dfc92570af41588dea8d0f0bcc14684870d0e24f41598df512562eaa49ec68705e60a345d08dd912570df41c78c068d0f0bcc14682bd0562378c5d1838f06fa30222edc5db1bb60acc6fb45db857a0ac46f244f38012055437f8ca9057a0acc66843ad9cda03ec01440d780121b841d6800905e63c9c37f86a101ae12942108e490cf219c433d86750d8e19f43188695004213cc2ed850b1bbe37f45da83491e220f948378003009639122edce490cea)))) (q (q (ReplayFast.packedGroup 6 0x2ecc0208b5680bb017416082bf1a6d01e60aa848709e21aba02ec3ad00ba34f415e8041190901761d682af0dc204fc00b805d00f2056429284810d9a06bc0b5827704fa01bc02d802b0d961b7203cc05d055e04fc00b83ad05e61b8403c816f011a0c6436582a700b601bc13b81fd03e6031420884831b4206bc29d8537082a050c1a880df041a090404480210c5e18ac3638675053a410c15e804119123dfc64340c5855e04fc00b83ad011a1b2c02d806f00ba09dc18c82a700f205bc2948199018a0af40208c3e818b1b2c02d806305e63f1c06280e5077a30f424680210c5618e45b88d371e6a2f9a062cfc700b601bc0f980df1eb60d4429d85490b8603cc61e408d80f205ac157813f014a017400b83ad0dc2023475981fd00de076402d8f4b00560b7c0f281771f8e031406e41e5810e02041168233035d03162ed8c07018a105c1598d36811b373417985290332067c0bb8fc701ba023403d80210c5619d40f28cd10566335a0bbc2b1057a34ca046c06305e63f1c06e80f3180e0234010862b0c722dc479a8d3681e702dc757840d16621c5c079871c81bb31dc1598c6880f30174157813f002e0eb417986e1005a3bf401486cd05b20b7c18e8dcd00b614a42ed840d00de073413b80e5034e050c03c8089016e0084315862d0cea392c19682f303ca30f466c8f3b16c102962b785730a6a150423f408f9a6a055465240798286037404285df046a196403c82b106ca023c04f80a51749023e6388c7518de31cc11e8c6c80f301e403d90ad16a501ee04f80a5175901e61798021187a18b4725807900f60fdc1f68e0080f71cd43a685eb0e9d01e67078bb71e76382202ec2af027e005c1d686e10646017418c86cb1dfa0a9c0b081e104be016c03781f703fa07cc0d78529211201e406082fd0b8e12c406f83d1011e0ebc1924079875a017436582af06320a9c370813f002e0c8c77e81e102c2016c03781f7035e14a484483d303e607f412f8495017601e403d817701be0ff224ad08900b601bc0f981f7092a037c10282171a2a0af40208c58892b0d4472d853b0a9217141da43bf8a7e152a1d7c3bf040a085a192c71d064a34520bbc3af02ee0b942e2853909290efe38980850e2e1a8c10f8720865b18bc36382f306590d9617980210c5e1b1c196c2b1008231c4158832d0842309a196c2b118e23dfc63941e1865a1e3a02ec323055e04fc00b83ad00ba00a436685291e06055e0b081a680bb0c8c6e682af075a0bcc370816b02de0cb40b0805d03c214a40ab80a3004218bc31586c70cea24b442e4157856224ac15e815683c304fc00b86e109023acc0d781fd0c1a2adc03786110afe016c01582d905be0ec41db8343017615247ae405d855e0c8c0b08dcd065a05bc09f8017075a1b84060834105fa0efc294819f0b8e103c02e81d103fa07cc0f0802709623d1c047871d0e321c8438b836501e641aa258c16101ca177c2ce807d07fb12c468f8d1507fa1e4c3d741e1868203040b08dcd065a00ac16f831d0102176c1aa808f040a12f43a9405d875a0efc294840f0646171c0cf82af068203040b08dcd065a05bc09f8017037601bc0ec81e100b601747a5802b0bb60b7c3a98081011e081425ec709096232045a543bf855e0eb4060832302c23734196816f02d604fc00b86e109023acc0d781fd156e01bc308860b03b2016c02e8f4b0056176c16f8081011e1c6c38e83bf0e450c8e157813f002e0eb419183190d960a9c205c05b0a4a01bc0fb81fd035e120c25a84bd05ca0ccc1e8835086470c8c09f82af0a4a120400b83ad0dc21b340b5840b1d66050c0fe806f1e5a016c5d1cff70055102e19182fb027e0abc2928481002e0eb417986e102d63acc0fe806f1e5a016c01582e1097e105420580a300423df4315440b85620af40208c6a864704fc15785250902005c1d686e10182102c0a18e3f1c6606bc0d4809f04a62adc0b58eb30c220c8c6ef4b53969e16ac63c440b8a4a0abc09f8017075a102c366c029035a016c0fb806e88170abc1d680c1027e149424080170dc205ac75981fd00de076402d8f4b0056102c16f8081011e1b34191c34105620af41918de3067e2e8a1d6c2af16a600241578ddd1bce3aec29283ad055e00246ee8de7027e14942408ebb0dfe40b40b58e3d120e24be15882bd125d1b7675986dd1fed379e1578de6872b0e5415f904c96a7112415f8b529bcf2aac1ca4ddd9bce1bfc6e6cdcd1bb9379e1578aab1be133ce2a6842899df2ddc8118d528f1f1e3c68d4ceb867e0cf470e4cd580163b6a104ccef19aa33ac67982091fd52b3677886771c9618ec19f86430092282c0618f9d00a5156e2ad8de70ab62b32395c299052e105419b8f92848f02e413d81590b82091c81481f10dd1156e3958deb0ab5035e06b8d149c83054465a4e3f986e05446114db3806e00cc5a74ce59b660544672472b99ce36b42ad82f30e5638fc01b8d1501521b0a71fcdad006e377e8208d148e57156c01b8b708ab7339c71f855a8b1b06dc395455b9bbe0bcc6d6855b1c8219ec3188e230b1939067788efb1625156e1798a7b14e629e419c855b052e19ec3188e23004138fe6738e4105e638fc20a82990cf618c45378e23004239460548abe9c8336b46ef4e3f8a4a29bc8148e23157e2c045634e3396da05445ac4e23957e) (q (ReplayFast.packedGroup 6 0xa406180cb064a0b5c7cd832d919622ec48681db121d0b5e48b890709f62394116c2f3083a3f4c48241ed82862aac81686e1002e08b40cac02901f6069a078c07f01de2aac02e86e103da0494078819d032a1e743cd82d708a2112c3cf84770f310b5e078819b032a067409d805d0d0e0bcc00782d70056041404480210c5619d414c8297082a3bb46de8e2685af034416b41a5871e032c015810d05be102419180870a6e165477787010c2903c655586e1024a04d409d902d1e4e017401480d1077e178419280f11f3614f42a78429034903c629a8541085203c447343259222244c7cd41ed80fe03bc555902d00ba1b8400b81ed045b05ac222822d205a05ac17ec91105f90c8e04380810166081a16bc0271222244c76341ed81de3c9c03f8aab002e01ac1aa806d205a0174370802d00520b6416f80cb01f603f407a81a7035a13bc0f68323025208b616b8e3d0a7a153c216822c86473e7c220854d0a7210b40e08343076616d41918325083a2d8c5af906316c90c9641588330e7e20ec411839706be2ee2191d023009e1074655404f8fa61cfc027882283db01ac1aa891103da0bf64898e3c83db1a1c1798181024204a47cf84410a9a14e4216834303da0ecc5e181590a4e36e436d8bc5178e408c4358e1a834b2394078c41d0f7a20dc41e84d7181103be03f805d0dc20694077812b1c7204940ce80f100821b8402e807f034a05bc077812b1c7204940ce80f105fa066c09d89071a6e0c8c67088f319a23d2c368843119b61ffc1a480ed105a017c3aa432380ba0bcc3708ef31a82242469886711e9619f47948d3a81e330f4622832d1862309c27d906881df03bc0d2816b00fe0174370801701e2010417e806305e6410469b8b711a2a420404f833d1df639843388677000219f431d8057064633845ee86e719a20c6436582a70552016c06f8f0a8647044c5f3870f0eca02dc1a042fd808234f216bc5350a8215bc11640f1802e018c03f80ef0286069402e868705e61b846238c3d188a38fc0788c3118562d1c4358c3303e7149c47c40f185e63bcc61f82d7169219dc27d833d10d618ec00f80571896044c293876a81df069403f805d0dc203bc078819d032a1e740208c4909f63112078c0ef034a01fc02e868703e6010402e86e1188a03c46188c2b168e13ec47e40f185e61074779867b0c6200845a480a9186e05643af87991c6a1e6c22984550f3a1e7c2938fae81df069402e80ef032a066c61e879101e2003c37c40ef8dc20bcc02e868700fe069469f80171a7a018c61e82fd02b21d7c0778b6119ae027c81840ef85e6107477987990cee19ec71a869d0c621e6c821802108aa027c077837517550bf61798d1501462dc4134c021160218ac84e8cd6845b10a422741a580fe017434386e1005a3bf401482e105fa050c11681a504d204ac09d813500820d92134c029002e06a40d382690a4e3c0a0d2c6e100ba1a1c03f802d05fa08b40a1831d05c200a48208d15034a09a6014801704d2069a116c31d1dfa08b41b642fd85fa010417e8029018600b418e8efd00fe017417986e1075a04ac09d813518920c8c17983d309f60c944a243d3992232140ed8b54875b0eb40148efd00fe0174370801700b61b3403781cf03ee07f422281a702b212e42278c8516aa2c0462f42fd9dfa01fc17e43af8ce219f478d43ad805a0c7477e807f00ba1a1c370836d014a02321b6cc9718fe30bc64c8c9318e2321c1f18fe4834b050c8208d151e7e2f6480e85c1201607c40d2823f1eb6096e12d820c86cb050c06182f3188a38fc61e832d184e234c4688c31168e10c475c84fb179e1ad4321841517b23102196c2f3083a312461d84fb1fa50c8e19184fb064a234c4688eb9179d0c9620e907b0d690c8e47188e11d722f5a17ecc3d16e20bcc04f80210c5619d45ea423d8b821962091c2f31de619d46258947188503762dc8b50814b0bcc04f80210c5619d40208cdf1de6384203fc05d0d0e0bcc370813f002e0374793902d0dfe01b403586a1024605ac1df85e1014a36b4292820709023acc71e85510a7a153c1a1858710ea0a1c23e81af082a12ec14c86190cea0f6420380fd02021a5448388c500fe1ce41958829104a134460c40a580d60d540528e3d0aa214f44a488c71262252c1a1833d06922082091c0dd1e4e1bfc09f801700d60d5481680e90892017434386e1005232b406580fb01fa03d42ef8e6d0a4a048c5d98bc917762ea45e08bcb06920f8c42c412385e634fc11980930e1e1cf43998b2902461c9a119cc17183a21ac60f41ed8e1e1cec3a1873d0e7e15541af81ec81bb04fc00b805d0d0e1b8406e816b03e61494240823506323acc11e814304660bf40208b7085fb0bcc04f80210c5619d414b8041208508f60d7860d1fed08ce1198b48846b04fc2928481002e1b84015805b081601bc153836c8467408c292848102d60bcc16c82df05c20c640138eb303fa08cc0108089012602a40408bd3203a0dba119c62b0cea310414c8f2d201d07ce62381f3045b01047e341f383e601045d941f385e6079604f8177804218ac33a80f39df6352206ec13f002e017434382f30dc200b401486cd063a016c2928529081a01bc0e681f701ca069c0a1808d02c2031404f80210c5619d414b83371bda33aa062cc7f1932321c4358c9a811b) (ReplayFast.packedGroup 6 0xef446a88d6818b016c71f81430a4a06bc3708c3d00fa017420680c518420d0406b884d0ede409400f81130e8e08dc3ec40c59c7e0bcc00c828d05f64074814823d090a105414c8e370ce1016e007805b014b38e4052406f858e1034091405b80ba016c03780c501770c7401580df011a05bc0b5800f00ba0bcc37082fb070617045a883cf01760b1c156900705c902ee2e082fb02b2017417982c50a4a37940d7901d082a109413b84930532083433d8631004202240e0824480df016c18e802b01be02340b5800f00ba0bcc370806f024a02ec07782fb07060a5c19b83b3079e0b1c15684f3088501be02e8125001e0b1402d831d0056037c02e806e81bb0e0c17d82f308020372037c38305f60bcc05d80ef05320a5c20a83371bca0ee425b82e480b702340b7816b001e0174370806f00b6056403e82c7081a0314091c6cb06320bcc17d85c1047a2d4407282e303a207645ec8e35201101f60ac81f280b70174007808d02de01bc7fe802b018604941798c3d058e311402d8123033e149c206818906ee01f41c480e5017607440dd8217169639a45e9418985f60bcc17284b316a1048e370805d188a00ac09282fb02de05ac0d78123071219ac0728e3500be0ab2091d0590056017417986e105ca124422182ad00be0d4407285510b3a396404480210c5619d47798b47204a247a02dc00f058e00ac17d86e100ba023461e816f02d606640cb812305c60e241c380e50bc207440ec805f201238d425f83a50b723cb41d381df00b60d82091c2fb05e60b940998491096e0f6422182ad00be3bac1dc8089004218ac31486750d263bcc80c8c30810f0b7c013808680df149402e806f02b206bc13e840d0182031206bcc8111e1031662090231691030617982fb0b820b6c5a8406f8a4a003c162808d02de05ac02e82f3051a1b8409280c105f600ac0378de5035e10542118425053219c433d86310042022417d80c51f7e07440e981cb01ca3adc2ce40c585f60a0c2dc82db098a1214062406f818200ac370805d011a0494292816f032e035c02d80e500de0e240e981cb03fa048c206813282470bec17985b90c2a17842a485370a8e124c1a18f0706fe0ee206bc08d032e030401586e100ba049400780d70a4a0b140b781230bbe103409982e307120e1407280bb069e07440c483a71e5a0d840efcc8b19124014641418985f612fc1da8425068504ce17d82f305ca12dc5a84123832e00ac370805d024a0bec29282c50b72048c1718387097e3d9423a861482471b8402e81250b7200ac17d852502de05ac1798019051a0b9435f8485092212d443a872508f6160406280210c5619d414b8337077202ec80888df1df622d2062c0190112031471b40c18dc20174046816f001e009c09180c1024b0bcc62d80210c5619d46208ef11691048e16f852505e62f347fb84150d460a6404380ee81830b7c16c852505e6065c060840d16a213b404380bb1d920cdc077829681830b8416f82d9018216e425f83b9084a11d41a181890c29023604680db80ba1a1c06d8c46811b3bf400780a5011a050c77e800f1dc606a2078cc3d188a048c61140db808234fa046cefd001e0234052c13f058d023677e800f011a0b1a051c32b192a32342518c8e811b1b8402e800f1dfa00b418e808d05c20b7c16c802905e6149436681a9035a056413280a501b603c40e8828303f20d54206804101463454010862f0c56198433a8299052e105419b9045097e0d842d09055175503c612a831d05c20b7c16c82f30516030406280e5166e017c010862b0cea0a6414b8415066e12fc306860f06c2010469b40db801e00a401682d905be0b8418e8525035a06a40ac86cd014a095417f8efd00ba0bcc37080d701b6074414181f901ca103407884bf08f61a8c22380850a9a14e40448343043a00846448c83191618a427f8693094503c616f82d905e6105425d829916a2141206dc255063a0b8416f82d905e60a2c06080c501ca017c06d84bf082a0a64077c67b0c620084597809301522f4a06dc60d0b72183c1a08361187d031606d85c90109030617082d905e6022406080210b7218ac09984be814b09540ef81cf025203941458471097e1a8c2dc80c101090236343808d018a029462340c58d0e0bcc0f2868705e603146438529160206b413e8c6080ff4274315400f80ba1a1c370807f01de3c9c8168aab01e2050c0f6812b027604d409282d7033a066c17e800f045a06940f5832d0056041408682091fee0eac20485bb017d082604481e101720822196c0c3004e39fc47b88f5116e076c46441eb8dc201fc0778f27205a0b5c02e80f103da04ec09a819d03360bf40078aab0256049411681a505e606040a8841d1de619d434a824d021a0f640f580610da2242480c891883d704941a7853b0a92153419787010bc210a40f5883708a220ea126c0c3065a39fa116c917120e13ec116883f086223aa0f5c757104e1bec4218801108a09340f54365996a2d646538cb31ec632aa1afc2f31de619dc33a8e4b0d2a0d7c19590190a1e35821afc2f316e234e469d833f1dc10bf602e807f01de03c40f682d7033a04d409d8143155640b4793868712260bf448886d11cfe3c84030834f0a7615342148eed1ab50c966ae8b751abe3d8c6a842d780ba01fc07780f103da04ac5558f270dc2))) (q (ReplayFast.packedGroup 6 0x5ac0518d3f1c7a031403f80c11c522f240ed8e2e81830c1406040a5803e023405c827b00223c9c007805d0d0e0bcc37082c501ae02947148bc91be638bc77d833d07c60d2433d869f0c62018c01080c500b6024c03f40d78022017470a40a5814a0e3c00f40a58dc2007c793800f058a1a8404680b904f6004402e868705e6030403580d700fe029434980f9177640d45e540f985e6024c0bb40d7a05a32b47c48de90a5216f4203816b0a863a72060c68705e6043c062810507b201fc06180a50d260cac27f8e2b1796076c71840a58c5200840498b76811b00440f0801100ba1a1c68d8b771602352203fc233168101be28784a280b7032c34d404d85b202347764011803e40b4793800f00ba0bcc370804d058e416418c86cb1c7203440658011014640ec140805b028606bc293806f1a6e2dc46ef8d3b1df6030433b8e87021e392c69c8089108101be00f800f009a0b1c82c83190dc23c9c36580d1014640ec1408e3900b6050c0d78527205a0044065805d00de3db471980c11d0e043c0448b7316b22dd4716835e80df007c007804d058e416418c86e11e4e1b2c06880a320760a0471c805b028606bc293902d0022032c061805d00de0304743810f011201fc5f786431aa901fe1828365064a0d7c7168d4f1ec63532037c2f31a3a01bc4358d1702a232a2037ce411a3d016e0378b7100de1b8400f8f27009a003c16383190d9603440518e39205a0044065805d00b6345403e80c11d0e16d2037c01f001e0134163905906321b8479386cb01a2028c81d8281205a004406580c31c720174179806f02b21ba403e84ef00fe3db406080a516e503060ac9059063240ec1408f97081217043ca903d041a06e42a485471e1d0296743810f1c5a163a03fc2f300fe351c36c8be8814715442a2871480ff0bcc77d867b0cea18c434a802108b2024c5f5406f8d96032c02e82f300de2db45998b5916ea01fc010406f80ba408c3658efd02d6032c71c831905e61b8403780a51a8a008417d862b0c5219d43498299052e105419b80a30502352c18280c109de066419583d9021e062417183a9098d030618282f3018206ba051c31920b2242c81d404d803e3c9c007805d05e61b8409f82c51b5a1494350804d028638cc68e8ddf035e028c4358f6309fe339417d8de5082a0a6433a86950946351a051c2871c8240aa026c01f1b5a0174051800f0022013203dc02901f606b2026c01f001e14946d6804d00f6021c06b8b72810f05ac09f85251b5a0b148168f27019600ac16c82df05c2021c19186a30a9214dc26284bf069e070c0cb847500c207fc1df40d782d604fc8168f2700ba0bcc3708b6d01de0a1c07880db01ad03be5bc8b33004218a434980ee81e339f47388407017d03be81a8b7a81b716040ff81c30a6e159474240d791720932062c287080e043a05dc625013202bc59f407b809a05ac370801f1e4e003c16286a10a4a36b4816805d00de01ec140813d018a00ac082810d05be02ec05a8323010e10242d68eef1d5503166d6816b00de0174811852505e61b840658027014a008431586290cea1a4c14c8297082a0cdc6a28d4b0183030407c81330752406a060c10f1eae0f6419584ff1a9901ee0b585251b5a40b4793805d00f600ac16f80bb0646152425783be81770b8416c852505e60294010862b0cea0a6420a8bcd011b12fc0cb8105021a0eac05f407b827e017417980d10196009c05280210c5619d414c84150e4a242c763406f80ba0bcc5808efb0cf618c40108089012601bc140810501962f8a037c2f300ba3bec33d86310042024c0448b0120461b840378d1f10d630246da8e5d180501be81682871cfa043c06884071245013609f86e1003e3c9c00782c50d4214946d6902d00ba0bcc0168029195a06b416c82e101860344065828101fe03dc1aa81bb00de01ec0f18129085e11c423984bf009a2dcc1798361066e0a5c33d86750c621a54010808d206a2e4c04c8b42811b40ac04c8b44809b0bcc04680a5004218ac33a8297037e0ca437a804d0e59029659e809317fd02361798b011df6347c338886b0cfa36c46db8349054101ee2a8853d0686161c1b08ec91182408c4a0406f8ade150c39283611d9210544a188c30cbe233a00fc0db00de0c7401580df003e01741798041210901be02e806f1e7e010400f406f80f601bc0a1801f011a003c02e80a5058a23b2052c16f02d61b841638e39024601f4206407b80de007c0208dde80df01bc060801f001e01741638e39017501be05281590182007c046816f02d6003c02e86e1058e38e403e806f00f5030600f805d027e030405dc0a5017601ee020807a8183149409f801f00ba02940ac807d00821034060807b85e601ec36140a580ba007c02080a396e2345402dcb011a6d007e00780a500b630f471f8143011a05bc0b5800f00ba1b8403e80c5003e0c7401580df0146308466e80bd081e0d0406b874681470c7401580df0dc217041c182fb058e0b9424884930886083415683cf06960ec41a1853d0ad6400c13b823e803f30f462280ef1c7e050c17980f1081a048c6208c2101ae0a5c33b8675003e392c34a839d05a2028a091c6cb06320bec11e80e503a207648048e350886104c5ec40f1987a3114077901f01e103be27d850f1939031602d8e3f028614940d78277018a) (q (ReplayFast.packedGroup 6 0x349c5f2837d051e348203fcb971b8636ec03f8c0480f709ec81680cb0b22016a00ac05d205a013424b813f00f6005471e816b02c2065200ac00f010e0be437f8f271d760abc00a8b99171a196c5cf401589ea0be424380150caa42a46d48da51b4e0a3c1c7837d17f9005668f8dcf1ba602a400a8458810f2e5c68a86551b9501ee09f82870a523a22030c15519450136007805d1a56003c4ee813f0a4a018475d82af001e01346914061a05a38f40b5807a809b0bb46d6800f028214943708f270dfe1a84816813f026e05ac71e8087009a036c07782ed0282344405480210c521a4c69290351a5d0136816816b1c7a0bb400781410dc23c8473f81e305c201340788061082a0d1c09e80ef973203bc5c641378a4a04fc0d68281026d05066888151194504f668880a90042189c33e8d210546000c0138ca2826f36b40dd8525205a3c9c09f800f0dc200a40d481ad195a030c065814301ee177c5b782ed026e02a401084d30c5206dc3498cc9206a333a09bcda90db22ff2092c00f13b9017602e80f3801e348a060c1591ffd01fe147837c80bb003c4ee800f008230e2013c0a9036e09ac010400f8dc2017400780271965003e0078196804f01fc02e800f12e62724793800f139e009c4e982f109ea41844e5407f801e2784013878b0182017400789a912e603cc4e78f4700fd03ce27a813d20b9038618e80e081bf0fec0a0405d8dc2003c4f680270f16037c02e80f3024a3c9c00789e1037e3922092c0f300ba3c9c013800f1472295c52e8ef309f619d434a8459148903ce02e800f018204fc0cf82870a5206bc0a18a6513c10306013800f13d5017600780df01823d1c02e40c181be003c06089e1001e049206fc00f13c2003c06240c1801e037c4d88a3512fe28c407983e70181037e013800f0dc2029409b80df130a262427a889e826f26cc5208a4507d613d483e40df801e009c4f18ffb0cea1a544f383e308b2037c27a8319058a0a9c84689ba81bf3fec33a869507c6116427a89bb210628aa062c2bd13c5030618c82c5211a0a9a013c027001e26fa047c98b134a190c5284027801e1b844f6808f004e04fc71c8f27001e030482482e708c6037c4bf40c1804e04fc71c800f011e3c9c82481d2804f023c013802b0196030c016816b205a3c9c00786e1026e076c060898b1476228c4508a5914be2694024864305ce029471e83811de6294433886750d761a5403a806f0112031453340c1826e076c0478f27001e03040e941db894a023a0e9c9e1024b04940dfc6750d2a278c4f389e909f6116209bc00f0dc227b400780c1011e009c016816b005640b400781bf055e3aec0368136837f1b840478f270a4a36b4013802b005a05ac816800f026e01b40cf80db850e036a09bc0d10371009e18c808f1e4e003c370802720920b1c00b8063026e262c51d8a59145a291c1739078826f0c640478027058e005c0079049037e05ac014807b032a030c06580fd01ea149c0a18159026e067a0dfc00f0632009c04782c7002e01ac036902d0373222444381e2804f023c793800f0dc236b4292802702d600a46568e6d00f606a406180cb01fe03dc75d8143055e04dc0cf898b14b2269450686430702225c528413785960b9c07c897f1a2a225c4cd40278a4a0c64047902d001e009c1578ebb090238f44978892804f023c6d682df001e1b844448137004e262c51d89a5148e28340d8c049012a3fec19e81b71dcd009e04782df001e04dc0608026826f40b4065808700da01ac1df8322810f032c01480871d75009e00788870a4a023c8168e3d0362009c09b41b1811e36b400780f1033f27844ba89e310d627ba0cbc9c9057a272a0c4c41d1fa5037e51080df146904ce33a829c811f023c157800f026600b40b58235209605de15f82bd148504ce047800f063204ca0b7c9c90562271a099c9e102470ac44ef40f985ce0bbc519408f801e030404740df883a28c419e8349075e0a6a047c08f001e1b8407c89a913aa25cc4e481230056037c4e783eb0266274480c813d8d2619cc77d89ca826700b40b5800f135208d44e582c52106271a091c00f12e626a418c831d138e273c1f59083139503e6047800f0dc2048c01580df01f2049433a869513d226ac4f689e120da279a092c2971de6261c19e8a4281f300b40b5800f046a0b1407c40f381e626c2091c31d0632003c07cc9ab13c225d44f389df07d6420c4f140f392fe288451a8a3101af0f9c841408f801e023c060c2e713c10296182830314b1028e2878a66811f003c02e408d9f4e005a03fc9a9132225cc84089ca80bb278c4c989ab210225d200fcef3083a25a2008c0931801003e008801f001e0174343807f011a0b1c36580c301962fb46a9864316ed0236051814300fe007c046827b0022003c02e86870dc204fc16281af1f8e13bc2948d53011e02948318e28814b354c5bb808f1ec6418c71540a380ba1a1c03f801119dd01fe00f808d04f6004400786e1017201fc0a181b101460b1c82c83191c7240ec0d7806d018a14aa051c08d003e09ec05c807f028606c4008902d1e4e003c02e86870dc204fc16281af034e1a84277816b1f8e0bcc48a8b771c7a043c1ec832b0d2619cc079407f803e023405c827b002240b4793800f00ba1a1c17986e1014a0b1c82c83190d963bf41c780c301a2) (ReplayFast.packedGroup 6 0x2cd2232c98f14e6025c54341f39a2a02b404e8b3a83db07cc0f643d3801e259c0ffc23715ed02ee4b5803b137900461e981ff017602ac00841ff87a607fa22fc281143111762b785710c25115e0198d7e88ab19044f08451935600ec4aa43d387a611444b7809d1305114604a857c87a702a405d425984b21dec43883d310dd113e1288206889b27e401e8962888f111c225c9ff00861172223c9f11ad200dc56a4445888a35d427a8d68888b143427b8dc888870acc3728f151e2110d61bc83dd0869029e1bc83dd05de0cfc77886710cee19d40538e4b0d2a0e6c24c83ac88830af468a443581560bb4158833f0b25105e179829888270bbc1fd41259a2a0494501800f006e2b9a092cd15024a104c34389da88270ae415f8da4824b36ac6d78125141110462cb85d886e30d241f2837086631084198440b815e3cf2200c43715c90ff618f8e4687f7025c56643f38f123b7472443ed8fc6084440743eb85de0ce47c583a287cf0bc4724893d0cee0b5474843d58aae06b21e9c4530eed096612c83d30eea11343bc43d388be1154436425988ca114422b8772840b081412c8cec879f032c01540878692021a1e6cf151081021e76980871fd90f2e15987888663055407940858662021208cc2f1023107ce1de8e2d03e50b2e16b87b1059620621e2c2ef0d590b5e2e582d681e70bcc079424d85f6093210ec1470439017617b805c845b0af411643bf82b22d9a1dac28f214d0ece1778a0a875f0bbc53143ad85d21d721d5c2ef0cbd065617681948753149c67b43a781b2175a1d2c2bd1ff50e661778dee833b067446d4397834a24fa018c30f00610dfe1f9833905de0dce1bd859284d70c24135436d818e0e041f1823486cb10bc1a385d107aa0c6c746435f87b60dca1a6c0ab1c9e394a1a5c16d02e20e62196c14b1d290c9615d8f24863b051c81143119c862712185c33907e21e9217fc2fd142a0cec4bd42fd867a0ce44c142e585961ec4170c2cb05c10b5e17287b105960b5a172c5ed0bea179c40d42e18bfe21f2165c6050be20b2a16bc5ed0bca205a165c5fb10f50a2e6b58d8d067e2e0a113c1d90aa20d4210dc2271026086c3f342278446089c3e6428185021392079c0f300410a0e0aa814f196d0a0620c841d13a509f61778f3a84ef0bbc15983db14c509ae1a483db1fd63dd47f6425f9e9a1e22126c5b91e3d091680584be847f033c7b8423d880a249211bc00f0ab508d618883491db21e12119c2330296051c66142339ac6054465b4217813202a453442098412085c40685f510d108b61739060843b054467d42178be6182440e42098c0a180c2f6881083ff281c4bc8097132d07ce0f98e1f07ba37fa0fecd8113ee00dc56d41f387be0fa46fa41ed9c5a38946fb83f51c3107ae016825f0055079617d85b915c506960d28037114a003c0d2804311fd078618c82a883bf0c6c27541db8b82306a0ebc48f05f63da20e9c3c309b9072e007801c834f05fc0d341bf91fe051c47241a583ae07540e581d9037106760ce804511a9067e10f82150f9106760ce88a5007623520cec00f11fd066e15e8ce6832f0bec766417382e60c7c247851b09d1065617b82f31b810506294834d069610d421d814082d7187430c85810baa078a0a0ce59080232c42a985cf0b5d04f61f7832a826f3e8472683a28267109442b412585621a1a07cc2f301f103ee17483bb0d261d7207ac67d0c6d03ce099862a81df1b9c73584aa81b715940e1401588920b1a007c015001e240a03fc3811dfe3b5202ec0ab1ca639344204015802a1b840078d2c802b003c4808014809f0c2c2e683e506920f3200ac015001e2dba00ac01501b6017407984fb009e0b2c16682eb05da0ba41828f27001e285c5078a131436285418c83e320760f2c14085cb0b9a287c2938cf8809f036c00a80f3024a003c0278efd1a41013e27d805d001e013c3658d20809f40b40b58e3d1e4e003c06180d101961b4400b82af1a4a349c5f284590702192476a4015802a036c218830b00ba3c9c02784fb00fe0b2c16682ed139603d44e7407f809e005406d805d1e4e003c66680791991013e03f801581b601747938015001e013c16582cd01f60bb40778b9681f710c41858a171422284c27d80f587c60d2403d86850d061b4c35984db1d360f22077c29f058e03bc1b18f27001e0bb407d8dc3180a36fc0148f9b01260d2475a8fdb002d013e00a805d053e0b1c06d8363001e3c9c027813d01f600a407a8b97173201e45ce40fb88620a7c816800f0dc205ac71e8445002e067441f84fb1a4503d602e902d001e034436880171c7a03ec07a816b1a56069c0ac8fa7026d04f650b8a1100f2284a09bcd1101521632027c43106160a3c14f8f27001e1b8424b848709e2018420d8427095620e43cc88370dda1b040d08199088a110433e868d211e005c01481cf0a9a14e478d84d901ea0d0c0e083c5009e2e72077d02d1e4e1b84065802902d638f4077801681e30a84266845881b7005406d40ef833606740d240db801e34a2043c64d0d6d01fe0078cc680f30ae427d807900f70aec79440798d02138a030c15513b9013620d8078802b003c4ee804d001e018402682f90dc2017479386ff0d42121c007801500f601fc27a808717322e745ca8b3907c60a3c15b8bdf0655021e37f8f27001e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fba384c00f16251c060078b1a8dff003c57645578aae3d4a37dc5191f051be60078b208deb3eec51f46ed8092025402a46e787ea25b2343c68714891b762858a668db7003c55846d782b23dca366c1b70152015a23bc4770c391b0e0a88abe8d83101c0f2810f0172056a35fcfd1069e0e141d846b7834a05ca359c0c3005513261c484c88d5f14a47a946ad801e29b2354c5b908ba091a271c37909c51a962908e3a8d0f142c5244173863e0bec247851702e60ff41b3868302661a1a351c00f155d1a6e2478ef48ae314342b846979552003c65b468d9a56072c5674661836e015a115c661028a06dc2d3822a8d130afc77946878b8212fa137ce4b0b2106a60b881a9035a09bc0b0437393560dcc342c00f08a90236367808c8d07145c17d83fd0266056c335468182a23cf209ec3390ec204f2334c465135a00f44a8466386e626b232fc3731355071e1758507038d139e27382a48cb70ac41d7459f867e0e72105c59f04150e7e1bc83dd073d04f6174813c8aab0ce41f7837e88670de41ee837e82e7123c292831f02e60d9c21985548cb30e0c7af4555891e0c7c17d85551e0d136e31c905685c70b8c26d453b812e14ea145c28b0cb235b419e8b848cb30ce419d8b7c8cab00f44b0464d857a0caa324cc0b17562c146fb8f17146117760218037193e003c551425d84ba075c2ee41f98c9207e4021803518c6007454c41f98c92313c0fc8c4c8c9300cc020803f15b2072c6b44641936226bc4d6803d0396254231fc093004118be14783791d9508d606383e5046918960198ad88c2b00dc56b461384fe18722cac3f907e23362220c4411a2d09467a48e570bf508be2ca8251045e081a308cd1d13d9183e45988ab111a00dc490460d890635ca305c01d13e115c627a8a008adf15bc2b88614888b00742228d72807300e401a89b08c1327d40198c4e8c072b140b38d0084930af46bc40eb849203aa2facdc1006e2bca06bc2b301ad14f605c853c894f0ba425344bb8a4212ea170c5f505c10f4615e860286670ccc1e8416b872605aa2c9c2eb0cc5009e0a8802686ff0bbc2c942e189de0b821a6c2f706990246048837e8c070b9c43545fb85e241422f9c2bd0ec5179e0a28ba68a8b15140498a03012a26622a2cb8d167202644bd44b1896234aa246c48d143512562a284948baf359c15b8d6a846708cc50189f1028a27122e5c03715f517262b581c28b8f00d458845c58c920eb22e1c09505de14ea2dacf171e861e222d7c2f316a111ce51989b508e6011400789f884bf097c22c45ad995e05540a98a088b3b02a47d045978712065a2c8c3f519d1163e177837907be3e42251c303094501be181806e8b1b143c68745458a8a2e445cd458785de3e422bfc33d175907fe0ff8ae084ab151412a89f88afb36440078b168acb364c0078b1884db3e1c3444187830e092c136408b969a024c4d7808b1331049e2b9812703c515868058f648aab04cc1fe455185820a7626a829c8a9f218443185fb1015152e20385290c3914f62038fc4848f0934291854a813f157c7d5409381262f9c2a2809f01262f44054854d001e00dc543800f151a2a2429e9001048e2a44277822c847b09fc11e454d8126010c5f0454b82663d5a2a3c0d11fa915160558093181a010c5fb800f006e2a3a29fc2b31df5062609781888a7b066c544449f8a9214dc2cf849e894f0b0c1f79018874319dc72586790d8e02b42d483a105aa129a29dc04906f60cfc77886710cee1aec31d8e4b1dad0f461e88f8e8a73083412044d9890e1362282c2bf1ca90e6619f828d073a1a94354861f0cea1214772839889e739bc54a44f1807a2a82275c043187913a61608efa89cb0ba4750832a89c70c041a483e30791136e20a8ef689b30c1427a8f611f01135e247851b203903be24384f1057603ba26acf130cf10dce0218c3483f3007423241e981360dca0c7c1e90322063c39b41e98e22064c38641c583f21612033c1e90c7e19a40e2806683eb15840fa81c089a7157c72f44cf865e0d4a266c41104721312263c2d5059a0f6c19c839a81e30d2416a82cd05a60adc1f180f10d660f1c26784d508b23d3415040f1856e0d2416682d30d061a5c07844bd860e0c144b544bb850e08f225bc4291dd912ce0d28926814f0ac4053447d9dba0f2a0d9c1b306f224ea172c2d705ca207a1cbc00b1f9d0dde2f285e90f8108ee11d810e833b0e5c23e837711160694457889300660674004892686ef003c1bb447d90fe11f402184b2896b069448344b38396249a1bbc1cb123506ce0d9837706f63884466447d8396223a23ac47d08e912c667e84af829e2772255c03b12ad129625289711b6629aa252c4a5129a00ec4bf44a59b66010453b449793ca34140a38caa89270e6419f8bbc86df0dbc249899f1306022c4da44959332285404b897a88fb11f446c804311b9124e24986d712e1124e050809112dd095604b899484a709541298028892302ac198448d8086371a241c01d0ed911fe6298d87008227f223ec03f0082248223dd049143111d6442888d008a2252239c9b5146600ec4b1447193062eb40218b8488cb01040218037152907ce2268a32813b02740f98471131e119401e8bac88e32bac01e8d1488cb263c04a803d181907ce67d8b85012a2fda04ec1f308ca00f467d80ad013a) (q (ReplayFast.packedGroup 6 0x1b645a74173800e2b12072c4f302263a9a043c00d010e0c7c0b981d903aa00ac0eb80e4810f001c2798087022701141b940879d4a044a006c007001a06cc1198193088e0c7c01580c3010e010c67e408786022854389899912f6284c1ee8086832700340d98233034a145c14f848f05ce0ac411a831f1e4e05d401583671e42030c068827906aa064c145849b0cf618c412a830b13f626544bb827713ed0c2e5f082e707f607a45c383e31705095624b8b8513f2095401041938562010c18581931de2190c338899d13421a2c271419380860d041588301130a26041a482ff032604f2185c043068211c451f8a4b05fe0d2411681938326200a11ac007001a06cc119823500862a1456e806514e108d615882e703e625344a783fb0cb609fc3734233834a0c040038517091e0bec80085c101721adc25f860f088e1054099824705ce0ac41db83b907b20cdc14a86710cee19d4345869d0d2a0cac0da8a851a1e2b7c56d837107020d242f683c6836b010c21c41b3801a069428b848f036602fc00881b5088e08cc18f802b06ce056c2a383f6836b06cc00880bf001a06940038517053e123c15881b5063e3c9c015836702b603442a3835507ee0d0424b836d046a0cfc185874513420d244ce436d808638cc10e84350dc106d60da804303e625344a785c312b106d65428add14e2170c67d41b3801a001c35b844705ce0ac4050894d12a6253c427895912c206dc04a833d1dce3bea050c043154a29c467d8adb00b30544580400d80b2001c14f80a1001a2bbc5088d69172e331c6e08c05063e3c9c0158195028e404c84c400d853e001c02c80a10a2e123c07c800d063e3c9c1b381b3133628cc399897e836706cc3968d0083670c7c01580d1018605d40178f27036638f409c8017055e06d48118bab04d62eba0dacbad181a1b6470041b3926e06cc4668e691179003607c8ad912be22b45568a77160e051c31f90230b56189c315862d056618e4725800c8143145c24790011f72044c0a181b501422bba0dac31f0056030c0da40a185e60bec2e084bf082a3ee40a186eb1e323cf202ccd15000e0164008836d01422bba1b6c011017e345428b848f063e00bc015836702b603441b683f7208227821fbc3410e3e1c2c38c819105150db64838138814303e44af8aad151629dc5838fa1036e012419f8e9e80b3001c050805915dd028668a800702260ecc17d8517091e0bcc0ad8ddf098610540508f3c8227224c0b9895e8143001c14f82b31e3224cc49a8682800f0284003803b06e636b4003803713ba044c003803b006e0db21e6c0ad0b210db61b9833512ea0b9c15889e513b6278c056833f1de20f3433b89e71c96188c2c889ee866b0bec05a84c882270284003803b06e636b40038113006e2772089c007056200dc28b8113017e00441a08235132600dc4f2830b867e196c1948748846b260c4b78981022b0dec2aa4113800e00dc24782fb01ea3da4089899d134211f41d24113856200dc4f1836d13cd03d601b89748143001c01b809d807a2762032c2e705620fec32d827f07ea343a003c007046a00940ac848f0a2e4074011813f00fa03d404e89c9146626c451e83f71462103c1a082fd094a0c2c3b780a100ca044c08a8492813b112404e4235800e36b411a425d806a340211acd01045700d44f040f588ae2842003c023000e115204ec0230ab600cc1598c76800f348c00389e1096a008c28b84490ab60abc01cc13f1d763b0c240806b00da38f436486d4800f001c012c0390c11001e07a8023088e009407c8d150e72001c3118235146227d40f989c9147a14fc0568267045619e2003c73901f2008c68a800b051e027400381f313361cdc2e14007803600d412780211976360c5fa86270c560cfc2d580490c72001a11ac023006a093c6c18e9503f903d60118447004a3454005873901ea07cc51a80ad088628c207ac023006a093c6c18d8500ba07f2029c0351b0a3cac5fa40258046222c012803913ea014c627402583ae0092042c085006a1cea042c0231b0a2fd4687823503f90096011844705f6222c307800b061a145c14f848f01ea0e2405a824d1f321cdc1aa815b0986131420a8563084616c42a98335010a3dc419b825d01860a6c33886330cfa139c01240f58e72008c2238d150e6e03d40a181e5049e1cee39d8a34849f00d40a88cba81eb008c07a8e7b160228d207ac24f1392266c51881b70092025419e83cb01ea0152127c2f31602093a39dc99b147a28c411ac38104691ce64bf803517011cde14f8ed1056600d451847359c7a3aea312c2fb038615ac2df83b88acf159c67983428767024c04c8b3a849f302c7958baa836b05cc3c180779276233436c88bc80d32c14585857916210166259817280a705cc312400d867e1aec05582f700320a3c4588a8b06f6012473483b300ee001c02a805300b2093c00681b500d11cce51a827714610f361e687888e5b051c6534727828a329a391c00f07a60ac457b46a585620adc509466585f63f9a21cc51512d90e4e1d3828707261964332907701a61604364900308721a9234dc2fb0a321a6a38dc29f0e351c861fc8a528e3b0b9c1748a148e370ae423d471794820f444c24715845a25da389c95b1e4e285a388c4fb0a262802370ccc10dc22aca387c0cb0ed11c360b881e31c7a) (ReplayFast.packedGroup 6 0x336c39682f30db1019618f802b01863c9c3878d0113c2051c69182f3083e2dc404981b2803f001c0068235003e0c7c01580c31e4e1c3c01181d9037232bc032804312ea039428989cf045a272a032c9c10d2e2d6c5ed8cc105da1534032804907021b6403a8cbf0286191c2e080b90cea1caa0ecc2b105721c6c0218d708373001c0068175046a007c18f802b01a2030c793870f005e0764021897501ca0b9c12786890cea264c4f381b90d2a190c036827900de279436089ee849f069418f802b01863c9c3878175005e226c4d18a551e4238f43218279149a1b045308515045a290a072c007001a007c14f8175046a010c4ba81a5063e00ac06880c31e4e1c3c017802313321c4c50c88910092144c7908e3d04f2093c17d86c107fa287c1c28357058e284c7d780e4849f26641c08495142a171403a41d9800e003411a831f0056030c793870f13b22dac6848cfd17c2341c176854d0d1201241c088a8803f00343878235000e007c68089e11a2a1c9c1d98d3d03b2329a00fc235001a1c3c003824f008625d44df804313b6010c38d8145036e27a44ee812f05ce007a127ccfb13b2093c2a68c9f02a2342467e82b10325093e67d8b7d16b62cd45c48e33056208f604c8192846b003c0064233815e064a10bc27b02b20ea42dd900b201a40f20fbd049142106d6057809b150d04ae69c805d1a75014e0db859d004e136c315400d80a612d4003851b091e0034095901d02b209ec36b86e902762b1439182b9036a22044a6895b12c61c741fd811b129d06d6176851b02b21ba409d86d704f6123c80e8ac1036a229c08dc0b3023506d65648a6f07f62a0a095c00d000e014c095872312aa2a8c15c8ac114de1b0c72881928257257c68a8aef16162ab453b8ddf015206ca07ac12b01ea2a8a095c093042e29ca07ac6c303262b02006c053096a001c28d848f01ea40740ac827b0dae1ba409d800d0166046c29a8541096e0d9a08dc16d0e190036003811b006e25d44ee8993001a279208dcb711a7a046c4cd8a1114660ad407c83fa8237065469182b517ce0fec69c40f580a603d408d812b006e276c003811b025600dc38d808912ea02b44f481b5138a2734173838903ae09344e789d70a1e097c4e541b5800e00dc38d89dd13ca0b9c34486750d2a0e240eb824d13ce01bc4f7412b9a2a2dc405489e08237001c0da803713b6001c14f81b5006e1c6c28d897503ee046c4e2812b139a02d41c4824d13ae143c163874082570b9c19f8ef10cee392c2c889d70c4610cc4e7411b800e06d40fb803712ea1c6c186851b036e08d4119814313ba107477c86790ce219dc33a86570cfa18ec34a82a50256046c0028055067a278a095c12b08a63d4c19589ef07f2278a119c1b70466277211ac3210e3a02d41c486250e5d08ce20e82e7053239143388677000a19f431d878500a201541ae89e283ef001c0eac03713d106d614f8d15036a07540fb89c9198e377c15a88ee83ef07dc6ef89e083ef278414f81d503b30d8c0c98d2283ab28dc6e28395046d03d607a81d5006e276c4c9809512e9075668a83b313c103d60ea803713b600dc4c980f5000e00dc4f489bf0092001c01b871b13ba0b9c2e18ef913ca19c435d857b03ae279a0eac0071a2a06d469e89e11bbe278469182b505e609a20dacbb116c22e5c4bf8e3303670ad40c9c41d031f0bcc79e41739fa20d3c1c283b8827314642dd823c80a7014c09c809d813a255209cc037017b010c55e408589721f52029c44713c2001c029825d16162b645568b0714ee0ad418e4053800e014c27780bd200202e42238519053e0b1c1ca8faf010a0e247cc866506aa0cdc09c8a37147a28c451a80e58af2039209cc29f072a3e54338867d158a002c01a8d851e2207f205ec4471a2a0a7c05e89f512be272451b904912fe10742f3812f0ca2195c329867d0cf21af43c2829b08de0d6c51840858272257c51b8a310576021209cc13916162c14375806905761d0a09cc0350e722fd46c38d8503fa0aec2da405385f6001c24781391f7217040a184bf082a400422380530ace1992029c9e105e6014c79e80930e721baa029c2f3053e0ad437e8053161504e668a844713c202f6179813916162b645568a77025e0ad405e413985e600d412787391976361c054841d056a3cf2072c3491061035e09780bd828a06dc00f408785ba19ac7a8400d85d20ac41fd4007801a003c22a800d096a003c0038ac10a2e00e4157800f0892156c4aa400d801a021c3878f4701c202f432f8045008227c44fc897713f60ac479c40bd9a020034043870f017a003404380e101f23d1c38780e3136228d44bf80d71461038e01f84ea81c30bec1c483fc810f001c55e8087000e010c4aa4087888e021c14f800712be2ab456c8091960e051c78c8dfa810f001c07284471116183c00680b503ae091c0b98abd008606d44b08965045a2532006c00d000e021c072831f0056030c048865f008a01044ca89f113f225dc1588642812311d46808091017b318c01f8a10812303841b780bd012103865e8803f1335024607c831f0056030c0f581750a2e064c07080910366224c0718139031e07dc00b41b3807e1cb463c8fc9169d024615781b3007e11cc0488a30836731e43218b4e832703e40c98473136225fc51a83e10789064e01f872d18f6))) (q (ReplayFast.packedGroup 6 0x1b645bf41e5800e277a0dac00f141e010c6b341ab80263d1c0f281ab002603840da81f1008a10dc387800f08fd07c617386890cee392c022800f03e201044fc41f18082003c4fd827d12e906d60d581b5002507960d58013001e011402089f0836b001c0d9c045001e01044f941ab80261c3c007865e830728dc5188579147904ee19d80528027004c22a4139846a277a08acca504aa277a084c2bd0aa9039e15f82bd1b21031e01a8a7680bf2c1c2d58a768027004c134843700be045426b8109088e04ec07384d70b2e10dc09c82f3083a031c5828b1100d22b641608511025e135477940c7806a40046c08bf51b0a0b041c080c71fb22e0209dc437139228dc4fa8a31147a107409782c10af2144423786bd0ce60a6c19e897e81cf039c55641399b0e046e01a8b0a822b004c68a826900be165c21b81d71a46278417983b31bbe008431386bb0c9204440698b0a82230bcc010862b0cea13a40438b6081a7382c60880c7083d021e160819280bf004c1348437010e034c457895f160a2ab45858b0715de017c1608ad9028e37ea069c087002609a421b81150222034c12e80f9139228dc4fa8a31146628f420e812f0a220b0419c85790539034e1348013010e04540888437062e123c28d815904f61b5c37484b506ce06ac0b6813b0e0a1b4471e811b01a6102408683411f960d8469b4111886e04e40f889e1086e04447db82c1006a360c6c2833906f20f6c1bf80ab170104560098d22822300d46c340e7806a32ea043c269086e004c4f08d231a7a377c0ca8d15010e10745b08cd705822c02043c0871bea02f62d58baa810f0b042058b011759004e13484370026021c05e900109ae0424073846705da077c2238043057e2a9456d8adf01eb417c34440e792ce254c4ad896512da107417382bf1fea01ba05ec08704d2004c2cb8437017a039c2338447057e010c04e8cfb154a08f454240e7817a021c13480130b2e10dc073821715ed039e6c480f4817b021c0098269086e259c4b0895312b60afc20e82e71de619e431080bd01ce255c4b681df025e3b3a05ec269086e021c4b3895312b60b9c15f8ef30cea1a54009859703ae02f44f7806f12c9021e1348013086e021c01b84d7088e044423441098b8202e480085970d361464203827f0306186430e8429085a174c4248fcb021104460bb84d70b8202e4088869b0a32101c13f8183021e10b430e408784d2004c04380e7086e111c01b811482e32d6c0a58b5c822b05dc234811183be0b9c183803d03fa270468788fb0d11039e0ad81e4810f09a400981d7086e165c1838037010e27a4134843702ee004c2cb80bd01ce032606489ce81cf0b9c34486750d2a27bc287806f06560fe473d40bd8a361a6c20385b9050e02f430e81d10aba162205ec51b0d36101c2dc828702e21874073855d085a39c2043c0371426021c0eb8a16810f266418383e3018e26641c08a03138a25ec2a281b700923cdc32386450c721ac402a805106ba0f22009c1a50026021c08a80bd00bf09a418b848f0a36056436b86e906ce06ac0b68e3d0da2034c28d81590dd204ec13d8269086e07c4204858b1aca04341a0808900be04441b082af15e22c4c58e8e7b036629e208ac0370025021e0098269010e00dc11b826f0466027421b81b508ce0afc0c9811484df0bb421b821704de0afc5588a8f15d6107404c868084df06d421b8217057e04543618192822b2abc08a8a80846f004c050c0371581027610e8aa702962a92043c2690026027401b8437010e0282119c04315b9028623382bf0141021e21b8217057e021c5588b1315d6016453d421790a608da043c1a5057e085c0a180870d862a9c5578abb0d5a169c287813d015e0b3a10bd02314da08cc53941df8a26163204ec01304d2111c176809d006e2bcc5548ae715e229d457e80af0b3a0cec137862c813b06943118087028600dc5798af114ea017457a4013802602720a2c14513b1004e0d28269062e123c28d836703be056436b86e9035605b409d86d11c7a046c069851b02b206ac3748269086e07c400940d381a63b7a009c27b081204347e580130221077e4ee871d04d210dc0bb81df05a20c0c183896112ca25644b1833907de3e442d085a7040f12ec4b641df842e10dc18b848f0a360d9c0d2827303be05dc0088207140e345c08a899683bf0a1c05f89e7080a0d2c0ef4273886e05dc4f3862304ee28245038d1f04e6345a13bc623040f05dc38e89e313ca0ce409e82970cee392c1038987079a2982103c50f13dd032665789d712e6272c287822c810f146c0d58317091e0d9c21b8f530da20324043900b040e0c8c16d80130b660aa421e838c84e7143c09e421793b61c744f182bd05fa0a5c33b8e4b12ea279405686e483e3146c0ac81ab0dd21bec0f8821684d3001c698800713be001c01b8ac2823709ec08d425582a2344a11ac14719fd07660ec8e971aed07660ec895d007a27ca0ecc0430c29001e0ec8235000e30f4127cea91a0108d600383730082076402289d883b3003c0ec4025804a2b120ecc00708a906e60a8819282e305c42e9827307a906ae0b88271035506ce1ef8379003d039673a806e80eb00dc55e4065807a255200fc33f06fd00361bc80ad09c9001e0068235063e001c3878f270056030c00f8065197627245b08cc717ba) (q (ReplayFast.packedGroup 6 0x336c65785cd09f206ac66b42378142348a0e6c7e502021cc2050c11b039a1124050855b057a39ec224855b057a0abc003813707d208dc27f8f1d006e04fc046844114f206dc05487e102021cba11bc4490ab60af400380370e010736003811b039a08dc11e824504aa00dc592425585da0afc14f80370cea1a5481a8b14848b00dc593423d806e2aca11bc2ed03021774072855b057a00dc2be41cd839a00dc57a41cd8bc60bec0ef85cb09fe173401b81cc83bf10442ec82390489073657b85e315e206ae2bc88790e0e162c3828c5d035904de2f185c1203a02e40ac827b207a10447848076823706ac4f081ab01f2178c0e68dc31c02336c08d8dad1a2a07b46fb85a7015e0ce409b411b8356073466d8e011b86382c08d8d15015e05440438df68237001c2f1827b02361b5a0e6c1ab039a08dc68a8d39208235620e6c1ab01f237046638237047a34520d5c007035602940ef8a59142e292c27f81cc83bf06ac07c85e3000e0fa40ef84ff0b9a095412e89cd01ca2934204886505b7095c0e48e6c84bb08dc12a80070bc603e40d581df0b9a13fc1f480a5027a102468b88650b4e08e44314255835627720efca1d13aa29440728a5f1b5a283452385a7057a0ce42c741ab800e00dc0d58af5164e2c7c27f8305039b04f473d41ab806e03e40c08007035608dc0e681df156203942ad82bd0e11039615f80e5053d077e27f8303027a1a8c0ef8ae8839b00dc07c81cd0bea2b9c11ec1511aad08de2f1800704f61b5c6d6811b8392046a0d5cafb15721be40ef86ff1b5a2cac28782bf053e39d41d6411b823606aa0fdc13d12c1077e0a88d58839b1a5c01b89c48237056408d86df0dd106be0ef82db05de361a08dc007035e073411e82570812001c08d81fb02f608da11ec40904b907360d78707000e073408d823d0812095211bc23705ca180c3e183770f8908f608d817b046e0b9430187c30c0208f20d7c00702b209ec16e900b0bb201dc2ae81ae841300dc56e40e18412038417a86070bee21e217ac0e1041220642f788148237077c16d811a85df140470940838166020a172ce0707be38320d5c1ed081203820cacbbf01362d0a07cc19501f206ac50842e1947600d458742db89f214446c541df8a2a077c27f8da2839b177c2ec81cd0a6e16120b8c21d02e10b5e177859e84bf0adc12f42cf85ce193209ec2bd02790b2e179902e828b05440a2429f85ce1a2214ec2ef07310a6e22e8e9c84fb0bd41d04279850e152a13bc2eb0ff507a617b81e884eb01745d041018202005a0e2c37318d106be0e281ae84e735ac1f18d6e84df171c51e423d8f7217a43dd41fb90c208f443141af83f606ba040c0cb010109a61ee8a5a84bb07b411a425590ca218c2f5880a847b179443241b5836a34520cfc19f0fde1f3c10c8816846f0fd41f48a4b006e2c7a11ac54f046a219c302880e846b17fc2fe85f9101908ce07c8c151c1207a451e4217806e010c56e855515b50856687803d008625b2108c2111a29046e6c3811b146d084667d803d008625620f8c1f107da1fd20f8c1f1043e08643f641f18f8e08543e541e5804a075e3348465008a12aa0cfc19f0fd208443fb41bf81ce35c20dac1b5146602b44bf41b5815e02a45d641ab85da1c7209cc5d1080a186a070c20910ee21842f8880a80ef0b5c17282cb05c217e440e401f815a007a037c2e9073d00ae0a1872a80270d1c1e340078056001c01f806f032e004a015c06f13c1001e03781ab187a001c00981d701c201bc007831f005604e406188930f0606fc03b41ab80de004c00781ab185232ec4e48cd90e1e3c9c17b8bdd19b61cb4663809b004218b472586e519ad06ae003806f0026065c0d580f913c230f40a384370e1e3c9c0da8e031822382c04d80211bf2331431641b59a72051c20e85ab16e106ae0378d22832f003c680400780de001c698413981c2416421b800f032d01be0378013000e04e402189be827306940078cb9138210dc6578139196e0afc0d58c25001e10dc4748197863e00bc0158f23032e00b20d5c00f196e2f6c65f809b06f6155465e4139801e1c3c612406f80de0104037804303ca01bc00981390356003c3319059086e0694007831f005e00ac791802d032e003c0f882170465065e0cb8387066608340da4233801e341210bc37b0136042468141f1801e2f820f2c06f0026010c0d9c00f19f901be09c84370356004c007806f01d206cc0f281d708e605dc82382e71de619dc7258045132a3a8c4fb41e5836601bc0098139086e06ac007904705ce0afc77980450ce21aec007899513f6166c4bb41b380de004c02281b280df004c0378f27135501be09c84370356004c00789dd03e201bc4dc8217135901be82c8437034a003c18f802f00563c8c0ba802d01a201b4037821703ca293210bc2e7057e3bcc289867513ce1a5422c89e280df0b9c0d289fd13f627e415f8ef30cea1a540378d0f04ea1b020f8c437063e00ac06181f102ee085c4d18643130d085e1738ef30a2619d44f38695075907c600789fd132a10741d5897683cb065c1c38385041a0d440dac197070a0bec2478849055a3c3c78284e1097e3dac2b4815b04f240820d9c00f13e104e60038013001e04e40d9865e827306ac009800f000e04e40da82e703ca010c18f802b01863c9c0078d7d17e6) (ReplayFast.packedGroup 6 0x109c5698249161614243d9809f02c509265698427023600d404f8a3702c614243d94241808a13c20a7c241029e00f43464241829e34fa11cd067059d08de0bd87be846b0cf4128422585660fca109c00b00360c2415983cb0c5e3c54263414f829e084c110c04313b9084e0a7850d01da0074021803d0425053e4f08d23003a017e0a7805e842711342f9896080bf00d4556842100bd080638d82c31451057e04b8840829b05340af87ac80df0eb4353806e813f101c05c827f0366027c7c441df9dde09020a2c1451bfd044e51081131bb106ce20385bd0c2503366fc8e0300ba2ec2041c0cd0402020a0cbc41b1f0901ee236807a825704ac69b419584fe016a0a4cb0506922bfa029c0a900a5051602e8bb6825704ac5b8411b8292053c4e4411384ea375a076c0ed1a0d040e19f827d1de103b669d803d01da2b2a056c33907de0e940568f7881fb161c24c826c81db007469340bb942e00744b240a1857a20d204dc15b05b9025e03b8195131501de0498a51012e269201fc09b00ee004c0508c7b146a00fc6c240a1813601dc0508041008a27ea050c013013601dc4db804318a1026e03b80a1013628d4019800f1611026e03b80a101360104050c01300ee26dc63d8037001e2a7a04dc03b001e259203bc0770136093c04d8077001e2b1401989e08137004c61e807780ee004c0894077802601dc04d80bb0bc6001c50089ad0b9a028205dc00f013601dc00985e3000e02ec2e689ab014310341f485e3014103260a184c48143219408d85df04c603b43ac409b802601dc00384ff0136003c500409b89fe02ea03bc01300820dca016c3f9059d004e0098d3b002600b44f340318cb60f145278a26805b010c0508013001e341a009c01313c200b406480fd0a02004c2e68031000e178c17d8d15029608e40c0815a806302842f180070392004c01680c901fa0bec05c85c10a0206042e680a1000e34dc1f2886500ee0514698402d805a004c4f0402d819203f400980a1005a026c68a814b0061026e28085cd0bc6001c04d80cb1a720de41ef81031dde17642cc8082820734e408180ab16e1026e07f8d390a0217342f1800707be2f9c04d81c902071d44432810316e220640c5824481ff404c1c08c0c81fb028400981968063356469c402d9a46004e07f82e701fa032427f85cd0142001c00980430246128c34c86910da600b41878031076a13740b280290196264a018c0f113c500b60218a2307a225f2009c18109fe0fa41878319005a0594009832b055e425a009c31909fe0fa418785cd0d321a4401886d30d1610bc76282ad05aa004a07fc0a10bc6001c0e4823501fa060406484ff07d2173405085e3000e21940218a130366280c13380ff1032283c11b834903a20d5442d41b394260bec2e080b900ee283c0a2c1730692216a07ec0c90142178c0038253036608d40ef81c909fe0fa42e6800710ca03f467d815b028a1ed207fcf971dfa1b2c3a880ff1032088411282130f6a21ec27687f881fb0bec17385c1017201dc0bc84a30d2619cc14c80fd093505e6158824880ef178c365909702f203fc16281cf0b1601da129c0a1001e327a11cc4cd0f6906ce0d980a08393177c0e48f8c846b032427f83e90b9a178c0038409023621941328239098208d2122c0ab1ca6393416b40c98192001c6a0423784a60a22064c0c90a2a001c0218237143908f6528813d148d08de4c5822d148d032606480a083df001c68641df801e0282064c007001e3432050c0c9158a032411580a11a02032606481cd8086019208dc86504ae202a064c007014203240e689f1023627da0e6c0070142032401b8ad5035707f408dc3d114e103f619b841519e9038601b8a0081a700dc4e040c981922b94021896a819300dc01e8a00814302844f080a1000e046c06480d301c203f438b8a5881fb001c09b80fc83270f444a6413793c60f444ba40fd826e178c4b58a0d05b6291c15e898b036e0e9407e86710cfa1e2451682c5011a1f5a07eca47057a0fa411683a5067a17b433886770cfa1a743c48375145a018c1628eba81c3034c17380e114b2295415f829f0cea1a5481a8a4081c30b9c0728a5f14860f444c340d3826e178c50b8a1d09fe173406982db140625ec0db87eb038606ec0de85bf03de01da069ca17143a173417d85e31432077c509857910f206f438285830fd61dfc08b88728193001c05085e3138a254c4ea89cf05ce13fc2e680c905b6272c15e825f108a0b144e340c9938a178c06440a1800e046c09b82fb0bc6028468a823705e6034c224855b055e064c09f82db1d760234031806d035603841d98fa10c5618e407e8c0f1d322eba07ec3b30b9a08f45828a7707ca06dc0e640e18bc602d41c48f71095a3c0c07e80e0847b17341d98fa10c4e1aec345864907ca0c4c0e681b7167506ae1798dfd176a0cf42ce8f310d99064e1798d1519b62ab45b090411e560cd45ee40d3846e001c08d8137014234540d5815101a6382c11e819301522eba11ece0b058237da069c0a1158a178c08d80a1000e04dc68a8237035608f42e682fb03be0bcc0698007026e34540a88245032602a45b84245858234da069cd1502a2034c5d880b5071206dc05486250e6108f60a880071c2608f40c980a9176908f670982c11bf906ae00385e302360bec0ef80a119c2)))) (q (q (ReplayFast.packedGroup 6 0x14c68040818286030c5d140538002020405780531c1e370c0668df680a7000404080af000e03442598dcb1b9224a412384070b72022405c80b5180a2e5c02483811a2a052c187892909660bec663809b036e1054212813303860ec419b805300aa0b3431e86370cae1b4c35d811f1daa06440c281d30fc103460008d431a6e033620382fb0b723fcc22e80070232026c68a841502960ecc0798337067a0ec445e8132815f02bc07c80cd1c1e370c7008baf0682034418c86cb079e030c66d8c0f2026051c73440d19bee0ce42ed8ddb20460cb40c6818b1a2a09fc40440cd9a4602040578001000e03446ff8e1703da382418780cd06f200641e78bb7028a0b6405581430539034669b8111019b03fc08982af0566033482c83190d96078457c81eb01a210ec11387b68227044c5d68cd901260cf40a382ca82270ce41ed81e906fe024c59d41119a6e032c36580f9019a34e41a482b306720f6c196869f1a2a018c0ca40cd8226051c6684081815e00040408e0f1b86382c6fb82c102220e3c06641119b8637dc70582c11c022ebc811814719b5020600080af02c6001c04082fb022237146df8dcb09fa101c2dc809f1fe634545cb8c050702053c0a686cb0186331c04d8ed5082a192c32b85e6829b36fc6e2830f058e36ec2188349029a3ad4417414f9b8a0abc15d8dbb029e3bf2088c001000e0e3c05e8d43019b101c04f8d150766052c07640bd855e425c1ca4081800202bc0b180f9010237146df8dc109fa0f6c5cb834101560cec3a48325109a3e5c6dd4081800202bc0b18081017a03340a38caf19b22f741608174819b0334160811101262eb459d817586720f6c0f440bd9bea37e466b8147083a02f2040c0cb0d960d04163839502ea0f3c16f8081011202cc68a814b022203320bacdf51bf22eac27e833f104d058e0038e171c1a37f46e48e130582058c703840705f616e404f8ff31a2a304c0a5809901d9058e6e48dfd06f20ce41ed837f01562ed20a7c1e11c6a026a0a4c1491b3503265fd8b8920b618fc24280c8829b00a40b290a110be1d6c1e183c109be1b8c78d4149971610d46cf411d9316283452c8a51003f0f741bc801e81db16e417d85af05c6063a073c5a102863fda057cd01000700d456240018002000c68540a7803a33f2037c0e7037e0b0c6b5405d82f2175a017cb8f05720afc6b340038002000c017805d0c16075a02ec1f9005f03b4001802f0002343c053805d00de27c438a89f680df141c03740a781da0004687802f0006017413f82eb014e27e420380b91f12043c19b89f100c6048c4fb8eb1015d029e00180ed0002343c017805d13e6029c4f840d380c60d7a053c01d12ae006c0538a7080bb09fc17584b500ba16f420380b91f1206cc033856f0c320cdc2af8037013e3594087810b09a60d0c2c0806304c630b42a481e30bc205d40ec844715b60ac41a480af87c61a7a02ec2eb00ba02bc00e86cb01962df406182830db22fc2057c03700320bac181844715ba29c4146837907ba02ac19f8245073a12747a2405d815e00746b68d6b16fa12c402e40af806e111c0ec8add086a29c2001c001000607e44fa4003800227d40178d0f01da0be46b4801d15b202bc7c481b300ce027c2698b811b0230b40018d76815f35a46c18d81067232ec2488b8080cf0b6416f853c805f000468780ed005e034c05784071ad227c40be811d02c61e8c1628066823b111c4f8817d123a02bc2038d691ace35ac139834902c612d43d687a7088a0d540e88f2280cf35c42838d7113e205f40338cb6823715cc15540d383f227c2057cd6913e233ec0be8d6d06f216a41ee834d16f900be00e81e5005e000468780ed015e007408d811d01a607644ab89f7044a270208eccfb13fa141c20c89c102a6093a08dc17d080e047408d82c502c61e8a08ec03702fa007467d81d905622b6c5808a70823700dc0be801d15c2141c20c824e81a7101c21b82c50ae200944fb40af80023402017c00101da340400e802f09ea141c19380af016201be03789fc816300dc20081fe815f33ec05781d905e207cc4ab85a9042607f2057c03715ba0de4057821680df10dc2b8402f9a02007467d802f057a07f2017c06f006e00bc0a989c080df2b744ab85a9015e01ba017c03703e616a455a80d280030004017848c8143010c50d402f816202842868001029e03b42578045008606743208a1f080e046c05c809f023216f413f802f02ea359414d411b82c61eb41f18a12823302e420385bd04fe06cc30c81f503bd02c600084468143000469140678836093a000c483000200740eb800101da053c0508119003a085405c820f01d214341818391080e3e2413f81b3066e15dc021896107c60af4167822d0e96202c34a80b10d1e193c033837482330284000801d029e03b410a850d003a101c021896107c60532050c03d000100961f180a08003120c000801d0049000600e826f029e007407680010491000e23e853e800300044af89c9146208940ec8437147613dc24382350e71000608d8391006a2ab45828001086e2c3c27b8487046a29da000c035160a108445688b103b20c240a48f191c92063c33c86710cee1b1c32b867d0546000c0008119023a06442fd8ab514ee0b5424584890452156419e82910a65093e21381630f6509260a7801d0236) (q (ReplayFast.packedGroup 6 0x72c02f400180d2008401680070002004c79380772002100c68085e302b601fc0d784ff058a35d46ca8a011a3a0af41fc879680ff27640ad81fd006e0fe404e87ac80ef01a44ec8077005a00040098f2700d2001c03f84ff015d01fe000802d00263c9c2238069000200b400980771e4e001c03f8209027a0c14057407f80d2000401680131e4e07f203bcd0100d30004034802d00263c9c032804300d300b400080131e4e001c03f850100d240040bd86031a2a056c393878080d3000403f8501004200b40098f27000e01a4162822b15de2c14583895f155a0fc419c8147068229dc42680ab048a026c1bd8077151501a607c85010bc6033401a8aef16162c145838aad00d2031a066c0f9142228dc4e48a311466060c063c41d025e0ce42a8407f805a000400980071e4e0b82010c02d0002004c7938021000e01fc22381ab015f0384572407f9a020086016800100263c9c0e6802d00fe000400990011e4e178c68a844703b202bc1158a8b12be0264179814b004218ac33a80c70a7e2c12057c403016a033c80a810b1d5a080c227409185623d8a03fc07f007a010c0008515005a004c7938007088e12f4066896080ff00b400080131e4e111c1a0807f015e257c0488aac815f001c1708501015d03b602181f281cf080438d8a2281930fe41f48adb1e4e363a058c30706062592050c30712b900b6050860d014200b467e404f809e3a6c762402d8192000428580a1039600b44fb895713820af41fc8307047100b60e580c90002142c050802d089200dc5528adb02aa0af41fc8a6501aa02c40ec402d8a1601bc56984170cf219d43638695006e2a9456d82c900590356175830105623f8c75f40a181aa0324050848301ab039c4ee80c90002072c07380ed01aa10dc01e8961032625aa06ac0c90396039c0008515007a259c4b085790bc6109c06a895281db0004091803d03b2258418082770d2619cc75f895281cf010c064c0c91a0101fe03f857f1be9032611580c91a4503561a28705032d03260e58ac480a719f415283650f09000606489d900a6000479380c900e9034e15e82bf162d03260008f27039a014a040c6190c3a1aac7de819e80ff01fc19d833f1b7d01fe5d58339172d014e0298d0080ef02cc0bd86030e51014e02989e080b7033c059810a80a700047938002804b2e1c5c18b8b171201e45bf400d948e299c4c58a5f14a228b41f182c306920cec28982e906f20eb4272800d04be1a5403b8a0d12d61a3c13f80d300b500661f180c8800300644ec8081003200040038053034a01fc17d8025143e287450b8a13080e16e428183e3088e032c50783490d7e2152012c9e705ce0a340d289ed0a06278c15e822d08b2220c4c68691048e101c05a802512de0b1480b80f112f901fe00c8001000e014c05281a5010201fc50e8a171426285428183e306820bfc37984470196283c064c349056e03c4073407f803200040038053014a032414680f9003200040038053014a0694040834100fe032c09180d105fe0354281822d0de6260c4be80f101f503561f18a67131604745288a2d075e09fc1a489a50d3e018c02d40d1947e291c4c083dd1de2140c7f1407f800e01fc32a40cd827a1132057c167046d026e68a81b5036e1d243ed86cf0201020600c8001000e02044fa89f113fa27ec4fb87110e29020600c8001000e014c04080af143e285c5098a1907c60b0c22380cd05f6101c2dc809f106a3fcc2a282c70e961b2c07b809b0ac21862066ca1314320b0c50b83e3143a029407c8a1505fe01e41bc8a0f09ca0c641e784948103014c00c8001000e279c4f1817705ce0204281822d08b2261c34986731de625ca064ca4114b2292c281813c8103262c52f8513045901fe03f8503045a1df203fc03d12d5014e4f080198002001c00c8053034a0bb406880c901961a84066805d1a1e03541398d6b1ade35d46b380f1051e0d240738d6d05f6101c2dc8ff317e22df403f808106f9039e147837901f60eec33f86b1054213441e340d5834a032c02e80d5080e1aa404480b901da087464f40d5834a032c02e82ed01aa365c6c78d7d07de0ce47f581e90cee2fe472583cf170e02ac81180e7074503560d280cb01aa03cc6bd8379021202ac5bf40f381aa0f8c0d280cb00ba0bb41a4828b0292126c34f80f10ce219ec03180f3076a18c465f8b8517ee16740ca8cfa81e70a3400c83791f663faa06ac1a5019636346bc84351705032e162905901a90326068805305da000400380cb05f60334687806f080e16e47f980c904e635c46b58d6f1aea2df45f8901900f20e043498d670c8a3c0436540c9813e101c17d85b91fe6001c6818d0d1a0e33ec03782ed07c6032427d9019045a1a4c59a8629013205c401040c9851a0bb45c483a50ce219ec31880c8819703440298001000e010c037828b005209cc6b88d6d1ba235bc6ba8b7d09f60de405584e480530a2c037849b0cea1a540148d9f1b2e36742538d8e80530a2c037849b0cea1a5433b8e4b05da03cc1f184590052032c07f84fb1b322fec1d78b8881ff2e2c0af8d9a80530bb4037828b093619d434a80f3060619dc7258671051a0d0400c86cb00520b1c8508825113a0de437280ab0c3e2e2c0788b7e81e736446c68d9507ba4062068c05300ea03360218052815f140c2898dd480a7) (ReplayFast.packedGroup 6 0x3b60b080ec81ef148413d84bb027203dc2db842c81fb148404f40fb82ba09da07bc0ed01e709ec25d8405047503c637a83ef0e4103b629082870ba210142ab40e18a0e142c53040d7850e0202068c9890a0e261a066ccaf0a0e274a065c5b9080e0ec2064cb03006e28b2063c03b1579030e4ed83d907f20f8c4f789e70b72149c14380bd847e0202001c049012a000c02840bb93960fe44eb40b39942054c4df402f805e0f7474040af8b820efc2928ff72125029e17e8981067e28fa052c0b902b2170481e8e87108e076a051c00702b2069a04ec3ef06720b9c146842101fa04f204dc2e71df619c433b86750cfa18ec34a8359059d019e03389ee8133100c4ea839313ad01fe1a08822803f276c4f3801f12e901e64f2813d13c501de05a8403019e15b473b822f0215015602481b7012a15ec323863900aa0dac028406982a6071a032c5bd0975017652183e314a9013e2ba811a80970a1c20386190c3a3bbc0de81f0807b13bc01e84fb014500f601f8a60805f3a041f18a3e805713ec1cb82b91e9d00a62d085a3040d009671e810c80070da402a4001800633f404d800700ca3c9c0018001096a13bc02580250056032c01e802900d100ae012804b05ce026c00380651e4e008c001800109de41cc02e802f0a46343c064832b0d261a6434886290ce61b4c345804f09363bec19b828b13ee19942e080b9005618fa017c02500960b9c04d800700ca3c9c0018077005200ba03bc03d00c9009602580651e4e000c00084ef004a01a64fb871513f5009600080650136001c01284b5019601dc793806906320f3c0018cfb009613bc014809d01310096025809b000e000c00080250a46343c03f80030002026c2918d0f00ca3c9c8398cfb05ce001c01184ef00ba032419586930d321a4431486730da61a2c02781e71df63f02027cb8717062dfc5c580f1009d009602582e70136001c0328f2700060094017c9fd13f628044f9807913ed009604d800700960b9c0328f2700060094017800100ee33ec2778029013b0bec2dc840701523c9c05282e7045a027465e40a59b3a06e4660409d81523fcc0a881b90b5e2fec16f86b30db102665c48b5b166a02640dc409b8006029c032407f940227dc1e8897680f706dc1638075811a1f4a032c00313b2012c00180748097000c6804021874a39d413b400d85520aac2678ec88007000c4ee807b000700840068003014a000425a8f27003a3bf406583190d96001c17d8fad00ee41d420385b9055a0d44199832f0761000e0218021001a000425a872d0006007406583190d96001c17d807720ea101c2dc8069055a0ccc2d74021804227740218d230043008400084ef00960194793801d000e148c4f0805f00cf04dc4f64065809601944f0804b8042003404d8043003a001c79380010a46072417d872d00ce02e42e0817305e634c46a08d431a762dc469b90430b9a0acc1a483e5059641bc3d48093009640dc11887dc80cf1cb468a8d3116e201fc69b402d884212a2010c00d005a0084225803d800201dc2de827f1f1202e420384b51e4e043c2a1806d1f62211c79181df0c2d0086006802d000201dc277806701362784010803c80cf16f413f8f8900ce02e4203801d079e07ac087824d108e0e1c29c402d805a2774016807b8086348a016c00109de027482480a51e4e0074003807b05ce00b44df897505ce035c4f440a580ca278204ec00d02b6000403b84070136007417d85b91fe6010c3968d15058e0e5404687a10b5e1e1c10582190f19026e0218002812326044bc898507c607c2016ca09140a283401689c280f728d450889c9147628840fb8a37083a04bc03d8a3080ff0acc580405f94b626341168a48807b0b9c01e81d912a6259c016896a80633fc400b4021800213bc006800700ee101c02180b91f1209fc2de810f0efa3ec401e861712c2174411680ba801b00341108020801b01fc7938021000213bc00680431306292c1168a3e801b01fc00e80071e4e03e40108001096a13bc04d80a5001a032c18c83cf00d2017c4c28e810062268202fc13d01a1003603f8f27003a001c010809b014a03e400084ef001a148c0e4805f013a0244091840906820344116833910a22632048ca5b130a0244513409d945a29644c582b11ef60eb2006c07f1e4e007400380210136029407c800109de01dc82485e3001a027409e8a40813b0344116898700f225f2006c0a5001a296204dc043004101fe225802101da03e4010800109de010c01e877d00fe026c27784370a3a257410a830105620fd423c407f807a010c00084ef12ce0afc77886750d2a0eb44b2807f000e026e25e81fa80ff259c03b84ef0eda14b420c86230206253c108827f0825017e1fa82688043348c00080210bc601dc02f89e11e4e12d4065872d00fe38042ed9023175d01fe69c872d07be0de41228b7080ef14c4003852e8043348c07c8001096a01dc010801d1e4e032c29184091c1e07b46f08e09147a37fc1a4826b05660cb419c869f018608cc68a80630166041a010c9e1000201dc01085230b8d01de07c800109de017c00e8f27000e01a403b8a31146628dc51a8a3b07b60c3c1bc89c9025e1074779802d0d6a19c4510842f0d160c643658fa9055901de3968f27025501a600e80070179017e00189e0805b0ad40c440218eda))) (q (ReplayFast.packedGroup 6 0x1441498005004d00e60018039002a072c024819b006e1592024c00313d500e6001800118a900c61738478803b0c541548141054d00566958003800601040018015006207e400180150062072c00e819b153500c60048000802b00540218002802b000c020801d002a31340078a96802b007400a8000803b00dc0014015801e2b02001c00313ce27740e58955000600544ee81cb0162278c00e84f513da10dc4ef8225137d007615e83e3045a00744b9402184be272a006c2c51d7601ac09f80b5006200347f4843b0e690076175907c802b277414081cb000602c41758177003a008401780150cea1a541958507019a259c5218a4d00360de404e40159c920a5400a89cc804300744ee8281084e072c00180b1004213bc28380e1019a01744b38a43007626e4203809f1412034419e81b7109617243ef402182ee0bac1428ff5065500764f380038072011401c8003004200740634039800600a600083728043000467e8045135d005619c89ca80071a144ee80c5009200a401c8315058a3aec0318c2d068e003c21b84bd13ba000c053801505d6126c010867501e21a5434f8687065500a64ee8177000601241a080a7002a0a3400782eb0502109c24d86f10cf219c433b86750d8e392c34a84d900a603dc07880e106560b4418380290735014e25e8a5f148e141c09e4039802a012413d89dd096a003c00182eb00c2048c032813f014e016c28f86e900a606a40d6849b02da19d471e869501e603c401c832a80b7048c007806105d6029c01080f1093619d434a832b09ea1b72010c341014e04fc13d80e9001e06042028cad0d5e14a402d80210286019c03484f50652025c1f389d480d3213455a83ef1395019e2f18449051a12d417585a10c3205ac2e785d50242083403384f50652128424c808f134a1bbc3f8807304d9019e404877101d61fca032c123058e0a0421380a700fd018618080a080a714d42a0842b0e4901264ee801513b6278c2d482eb015a25d200ac9e50007000c00a8049003a0792024c9af03ae011430540158006003c22840038002100c25a8015062a40e400183a700923a1c035806d1c7a1b44364843f025101260018015086e00042018f27084e03b40248281016605844f187ab07f227ba024c0e1138a256c1888a031432287c5098153060e169416180fa8007000400a8315207212d42018003058a04fc154843b0e6a09c406c810b1d1e02e41308156800700042018003195e297c50c8987148605dc53283d10092050c5308e870172040a001c015096a141c0014049995e297c2d68a648073142c4f7402d8092025404d402183ba3f0a00ac001030203a41c880148007000418a903908061124213800304f63a1c05c805b00d601b408580d90da200842958703035a049c12c402181723e242de8e79108e14e2001c4030892109c0108f27097a0bac001852b00ca0afc77986790cea1b1c34a809902a600b437b8a6680073c9c25e800105d60a1c01c8003057e3bcc33c86770cea1b1c31d86950656276c0a981090dee06dc0338a4680070bac50e8a03142625ec4cc8487036e01a416186c50d8e18e434c8003203100e62018f548043000417589d512e627144e58487074a0cf420c83d10a0a19e44eb81430d8e0a1c23585a1117e16844e1821b0446070c2b58806802b12d41b98f27002a13bc27a850b064e27b40108a1512c628944e68a531c92101401c40218a1613bc000840300420e4c4f740218002038407e80ec802b0dcc25a8021002900e602986708043279418d80010706100c1d38e8b00c200844f4813f0a3e0e4c01c82af00e209ec7438fa3035901c6000851f080601942108e490cf219dc33a86c70c761a540388ff9156a164c169823f0132169403d898c8133345c13b8d1e80f706dc2d28a490006269a038c153194101964bd8a031426287c0db85a507f21f8406d8862804300042658f27195e25cc4e289530a3e05bc18389cb00420262030c403000211242138061083601c4032806108920004092807b20922ad42d085a5097627ba03dc00108920494030841b141e25ec15c807a80e3106c2248427080600040a9812500cb0194163845b13de278c1fc883280c3112479382eb138a254c4e39049161a0c1c33886750cfa1a543c2832b068e196405d401586e600540308001142a29445268a25139a03541588a65027e03c40a186ae80c3100c03880ff02023c9c03080ef141e03240918a6481df018435280ee8203000422f8427143211ec52f8987148620e4532833d0a56050c2d688230b7a3a1c05c893881ff01c41638061055e03be4ee8a6513d9019e00189a480c3000409f81430d5e019c03040719e4e12f400089d5195e25cc4e28953138e0a34091801b0016272c1e883a513ae19c4656823f0c663e040b2899108c20124038809a808f03bc4e6401586e63c9c00082eb002a011c077ca1514a2258c66a8a24808f332c67886db01fe334a00ac449084e0dcc7938001077a0bac20181011c86041c00a845b10721e64419852b0342068c0cc85e30ece1ff43de810d026204b412581870cce19b4337865d0c6a1ae402383ff001603bc0b4410d941e2da4064410992f62da44c541078892109c000814302a6049474380b9058e116c41c852b02073e242de8938820327144ea8953138e03fe5868edd072d) (q (ReplayFast.packedGroup 6 0x2c0278c38809b015c02780108093007c0058031008e01740a880a900c1011600f8045009200540ac85c105f609ec05c903d0486127c12d810500da211c7318b2c8093002c024805b18ca2d5464b833d01260cc2024c057009e0124049804d00a1011600f80450015016e027808b009a319a027c2c119cd011602e806508c60114027805b0b3a0cf40db862b0c721bb2032c05d02a22ccc030c0870021015e027800900ad017e15d8fa48007000c0da405d8006345202dc0031761015e0018e1080ab000c69f405380063812028c0031b8d013e0018dc48097000c631404980062e5a023c00316e101160018c108087000c5f3404180062f7201fc00318f900f60018d368077000c6804039800634e201bc0031a7500c60018d3c805f000c562402d80063502015c00319a100a60018cc6804f000c66d40218006338a00fc003194d00760018cd88037000c5b04019800623ca00ac0031879004e0018dc08023000c691400b93c2000e0098041003a004c02080150022004c00184490ab60af40058ac6802700640098045001e276200cc01d0027002c4aa40038026006400d800f0082000400180070086315a00dc0130016000c0038ad08033006400d8045003b003c014401b8032003c00981ef00050066009800b0006001c4b540158002002c54940138026060402280288027004c020801905ce0054037801313ee27f406f89c0803333f400ac0130082002c00789548027004c0008c3480270c14005800f0026034c1e984fb002a006454d813d15390066005800f158e002c00780d307a613ec001800f060a002c00c813d14f62ac41e8822d00b22c8c58f8aeb080a0a1c01c4019801625344b18e830061005600a800b001e2a4a00ac0030016003c06983d305ce005400c86a31de619ec33a86310d2a40641ec80a515d2167453c4019802a000c005800f01a60f4c27d82e7003229b477986750d2a406481a845907b229fc53e80a51c46037200cc00305f613ec173800f00163bec116867b0cea18c434a901907b202947118b010c7e01dc68c40158006002c00780d307a613ec173896112a63bcc33a8695203240d422c83d912da259405282870a4e16e405e89588027003c008c00b158100362938f52801700ec01b800b13560034008801313c6277400080031b5a0af400f89e48027000c003801313d90046277800d00220054001803f13dd005600182fb0002001c1438cad080e16e4658861904c217842a485990686032a008c003001a00042778007007a027c2dc801314b2291c50683e300950036001800713da2774006802309fe004c4f78001027e000c6d689bf000e0a1c2028cad18ba06ec00880cf021602244ed8341014e0c9c19488050fb21dbc0db821f022e26041f58982802300440538341017e0ca43a3401389f627a2006c003000e0bec80089dd00ee00344ea8a47141a269415e81b1131500364ee8001034a13fc00682af057a048c0bb8899003a2922006c9bf00060bec03b900113b6278c4c981b112e9002e00a8373001a002c0018001060e277400982c51b5a149475d80470682029c7d387db104e0af422081b71301004e183800d13ba00bc07c817706561a4c3398049137d003600580030002008c0d2800700320b142928ebb002601ac036800d00be16e41438cad080e186413085e102fe049c2a483531e5d003600c8003034a002c00082c5009e003429280131b5a271450b8a13140625ec50f899907c6101c02a88348033277417389bf13ce006c00c80e513d1006e00182fb0002001c2dc8527050e101c30c861d013e3fcc77781bd010202441168d16803305dc1738a6101ea2922005c003060e001c0058019005a287200cc00b060e01e4183801b141e285450b80191425002e4f180010006002c292801313ba0b9c0108123004e28bc12f8a5a804f00040018525027e36b417d85b9050e101c13c8ff3037a081401580908043271c01089ce801727741738003000e002c52c8a2d04be291a005c9dd137e0b9c4ef800b1db6075200ac307002a009c4d58315058a0aa421d903900060694000813f0a4a1cd413880d9035a0984855807913b9009e01389aa8073149c1d485bb08ee01f2013c039004e2772024cef3052e290c19c8a4c808f273409e89ca8073000c00382fb200201dc4ee8177007227545238a0d131606c44d240398006400417d807713ba100c01c897513c6000c0bb82fb00ee40040154039800600044e589c312e60f444eb85b90a4e035a00ac37313ba0054013402d8006001c11e4027860e01e200ac003000200544ee81231b5a0bec01389c7144625f403b802a804f000c17d89dd002a01dc4ba800b000600040918dad060e009c4f1802b867a126c33b863b13b6264c0db86ec804f272c4e1802d132100560018001060e001c16380e713ba0b9c013801520020d0405388270a4e03c416786930ce60a5a00ac003000e27741738027060e008c00a813d008e2932013c9cb1446290c66a8a46802b277407382c7004e00ac00a89de80570234001800713aa262c52f8a0d083a06dc03a80850f0d009e01380150229009e00180070c210056163808d0806277417380e7060e005401587d1195e28240db8986802b00040618003800600540e58027030200041204027807200540e5800300762b3a002c1b700ae) (ReplayFast.packedGroup 4 0x3005e003c000803b01c6002a001c03d0006001c002800100160124002c0050029000e001802c800b00cc0054003801600cc01180150002011c005800d002e007c002833b05ee01246d6805d000618ac31c803500c63aec15780590021001600b800d0016007c22480091b5a0174009855b000a018c1578eba801b000400b84b50016003401880470072006413d80ab00220b0477884130cee010c72586e51fbe00da00cc0ab05ee017409d841d0021000e0018fa100b90026029800900250036657801d00360bdc055803f00520b0477890230ce219dc0a1867d1c96017c420802b004e0c54006805d04f6104c7ef8040801b007477886771c962104013833b003214ec02280410042033c1c58287001a10141eb81350049011600e859519d100fe657804f005100d6001866100b9005e01a8047003e00fc224800b009a01440258045038a11242ad82af0a4a04fc00b8063000a01740ac80c11f9a02ba028c4491b5a01740288ebb00c60044002c0a905e6156c2ce8f310009014622482af0ab60042026c00b002a012602a800900210116159855a807f00fc01ac001001600d461a403f896a0114024803f0cca150c00a81590cca170405b838904f63e64041903d0da215ac05181cf038100fe005804d007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24999 : (runProg 6 (evenMask 217) (s24999,get4 s24999 0) p24999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h66 h68 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24999 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1476,(R Z6980 u70 70),Z1476,Z1476⟩,⟨Z2464,Z7347,Z2464,Z2464⟩,⟨Z3280,(R Z7803 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6032 u70 70),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1649,(R Z7054 u82 82),Z1649,Z1649⟩,⟨Z2698,(R Z7468 u108 108),Z2698,Z2698⟩,Z3645⟩,⟨⟨Z816,(R (R (R Z6410 u21 21) u85 85) u98 98),Z816,Z816⟩,⟨(R u37 Z1959 37),(R Z7138 u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2868,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2868,Z2868⟩,Z5026⟩,⟨⟨Z1201,(R (R (R Z6910 u70 70) u74 74) u108 108),Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R (R Z7230 u74 74) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3096,(R (R Z7660 u104 104) u108 108),Z3096,Z3096⟩,Z5427⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5753,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1514,(R (R Z7001 u70 70) u104 104),Z1514,Z1514⟩,⟨Z2560,Z7397,Z2560,Z2560⟩,⟨Z3326,(R Z7824 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z684,(R Z6094 u70 70),Z684,Z684⟩,⟨Z1786,Z7079,Z1786,Z1786⟩,⟨Z2764,(R (R (R Z7490 u21 21) u82 82) u85 85),Z2764,Z2764⟩,Z3727⟩,⟨⟨Z936,(R Z6464 u104 104),Z936,Z936⟩,⟨(R u8 Z2027 8),Z7161,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2894,(R (R (R Z7588 u21 21) u85 85) u98 98),Z2894,Z2894⟩,Z5100⟩,⟨⟨Z1240,(R Z6927 u70 70),Z1240,Z1240⟩,⟨Z2354,(R (R Z7257 u74 74) u104 104),Z2354,Z2354⟩,⟨Z3158,Z7681,Z3158,Z3158⟩,Z5471⟩⟩,⟨⟨⟨(R u8 Z368 8),Z5780,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1549,(R (R Z7017 u70 70) u108 108),Z1549,Z1549⟩,⟨Z2641,(R (R Z7417 u21 21) u85 85),Z2641,Z2641⟩,Z3437⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6206 u74 74) u108 108),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1832,(R (R (R Z7097 u21 21) u85 85) u98 98),Z1832,Z1832⟩,⟨Z2801,(R Z7507 u82 82),Z2801,Z2801⟩,Z3810⟩,⟨⟨(R u68 Z1035 68),(R Z6630 u108 108),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7185 u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2936 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z5153⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R (R Z6947 u70 70) u82 82),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2389,(R Z7284 u74 74),Z2389,Z2389⟩,⟨Z3204,(R (R Z7742 u98 98) u104 104),Z3204,Z3204⟩,Z5569⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5847,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u91 Z1597 91),(R Z7033 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2663,Z7441,Z2663,Z2663⟩,Z3603⟩,⟨⟨Z768,Z6334,Z768,Z768⟩,⟨(R u101 Z1896 101),Z7114,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,(R (R Z7544 u82 82) u104 104),Z2839,Z2839⟩,Z3866⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R Z6894 u70 70) u108 108),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z2230,(R (R (R Z7207 u74 74) u82 82) u104 104),Z2230,Z2230⟩,⟨(R u121 Z2976 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z5320⟩,⟨⟨(R u91 Z1392 91),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2439,(R (R Z7320 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3263,(R Z7775 u104 104),Z3263,Z3263⟩,Z5634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5721,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1496,(R Z6988 u70 70),Z1496,Z1496⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7363 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3284,(R Z7807 u104 104),Z3284,Z3284⟩⟩,⟨⟨Z671,(R (R (R Z6052 u21 21) u70 70) u85 85),Z671,Z671⟩,⟨Z1654,(R Z7058 u98 98),Z1654,Z1654⟩,⟨(R u37 Z2706 37),(R Z7472 u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3663⟩,⟨⟨Z826,(R (R (R Z6420 u21 21) u85 85) u104 104),Z826,Z826⟩,⟨(R u37 Z1969 37),(R Z7147 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2872,(R (R Z7574 u21 21) u85 85),Z2872,Z2872⟩,Z5058⟩,⟨⟨(R u8 Z1211 8),(R (R Z6914 u70 70) u74 74),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z2311 101),(R Z7234 u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3102 u108 108),(R Z7664 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩,Z5441⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z5760,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1519,(R Z7005 u70 70),Z1519,Z1519⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7403 u82 82) u104 104),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3373,(R Z7830 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z688,Z6122,Z688,Z688⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7085 u82 82) u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2775,(R (R (R (R Z7494 u21 21) u82 82) u85 85) u108 108),Z2775,Z2775⟩,Z3745⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6540 u98 98) u104 104),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u8 Z2031 8),Z7167,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2903,(R (R (R Z7593 u21 21) u85 85) u98 98),Z2903,Z2903⟩,Z5106⟩,⟨⟨(R Z1250 u72 72),(R (R Z6932 u70 70) u82 82),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2365,(R Z7262 u74 74),Z2365,Z2365⟩,⟨Z3178,(R Z7692 u98 98),Z3178,Z3178⟩,Z5487⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5793,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1554 27),(R (R Z7021 u70 70) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2647,(R (R Z7421 u21 21) u85 85),Z2647,Z2647⟩,Z3446⟩,⟨⟨Z751,(R Z6240 u82 82),Z751,Z751⟩,⟨(R u37 Z1873 37),(R (R Z7101 u21 21) u85 85),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2805,(R (R (R Z7524 u82 82) u98 98) u108 108),Z2805,Z2805⟩,Z3817⟩,⟨⟨Z1108,(R Z6642 u108 108),Z1108,Z1108⟩,⟨Z2175,(R (R (R Z7189 u21 21) u74 74) u85 85),Z2175,Z2175⟩,⟨(R u121 Z2940 121),(R (R (R Z7615 u21 21) u85 85) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z5161⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z6951 u70 70) u82 82) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,(R Z7290 u74 74),Z2404,Z2404⟩,⟨Z3210,(R (R Z7746 u98 98) u104 104),Z3210,Z3210⟩,Z5594⟩⟩,⟨⟨⟨(R Z590 u4 4),Z5851,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1628,(R Z7037 u74 74),Z1628,Z1628⟩,⟨Z2667,(R Z7453 u104 104),Z2667,Z2667⟩,Z3615⟩,⟨⟨Z777,(R Z6356 u82 82),Z777,Z777⟩,⟨(R u37 Z1907 37),(R Z7121 u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2855,(R (R Z7548 u82 82) u108 108),Z2855,Z2855⟩,Z3877⟩,⟨⟨(R Z1170 u21 21),(R Z6898 u70 70),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2236,(R (R Z7213 u74 74) u82 82),Z2236,Z2236⟩,⟨(R u121 Z2981 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z5377⟩,⟨⟨(R u27 Z1400 27),(R (R (R Z6967 u21 21) u70 70) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,(R (R (R Z7325 u21 21) u85 85) u108 108),Z2443,Z2443⟩,⟨Z3267,(R Z7779 u108 108),Z3267,Z3267⟩,Z5648⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),Z5737,(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨Z1501,(R (R (R Z6993 u70 70) u98 98) u104 104),Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R Z7373 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3309,(R Z7812 u104 104),Z3309,Z3309⟩⟩,⟨⟨Z675,(R (R Z6064 u70 70) u98 98),Z675,Z675⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7063,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),Z7479,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3689⟩,⟨⟨Z892,(R (R Z6434 u21 21) u85 85),Z892,Z892⟩,⟨(R u37 Z1973 37),(R Z7151 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2877,(R (R (R Z7578 u21 21) u85 85) u98 98),Z2877,Z2877⟩,Z5084⟩,⟨⟨(R u8 Z1220 8),(R (R Z6918 u70 70) u82 82),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2329,(R Z7244 u74 74),Z2329,Z2329⟩,⟨(R u121 Z3136 121),(R Z7669 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z5454⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5765,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1531,(R (R (R Z7009 u70 70) u104 104) u108 108),Z1531,Z1531⟩,⟨Z2600,(R Z7409 u82 82),Z2600,Z2600⟩,⟨Z3380,Z7847,Z3380,Z3380⟩⟩,⟨⟨Z697,(R Z6139 u104 104),Z697,Z697⟩,⟨Z1819,(R Z7089 u82 82),Z1819,Z1819⟩,⟨Z2779,(R (R (R Z7498 u21 21) u82 82) u85 85),Z2779,Z2779⟩,Z3752⟩,⟨⟨Z1004,Z6590,Z1004,Z1004⟩,⟨(R u121 Z2096 121),(R (R Z7174 u74 74) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2911 u104 104),(R (R (R Z7597 u21 21) u85 85) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z5126⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6938 u70 70) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,(R (R Z7268 u74 74) u104 104),Z2376,Z2376⟩,⟨Z3192,Z7703,Z3192,Z3192⟩,Z5493⟩⟩,⟨⟨⟨(R Z480 u2 2),Z5801,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1580 91),(R Z7025 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2652,Z7429,Z2652,Z2652⟩,Z3488⟩,⟨⟨Z755,(R Z6294 u82 82),Z755,Z755⟩,⟨(R u37 Z1879 37),(R (R Z7105 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2811,(R (R Z7531 u82 82) u104 104),Z2811,Z2811⟩,Z3823⟩,⟨⟨Z1112,(R Z6886 u70 70),Z1112,Z1112⟩,⟨(R Z2219 u108 108),(R (R Z7195 u74 74) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7619 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z5189⟩,⟨⟨(R u91 Z1381 91),(R (R Z6955 u70 70) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2421,(R (R Z7294 u21 21) u85 85),Z2421,Z2421⟩,⟨Z3245,(R Z7761 u98 98),Z3245,Z3245⟩,Z5610⟩⟩,⟨⟨⟨Z622,Z5857,Z622,Z622⟩,⟨Z1640,(R Z7041 u74 74),Z1640,Z1640⟩,⟨Z2676,Z7458,Z2676,Z2676⟩,Z3632⟩,⟨⟨(R u8 Z794 8),(R (R Z6371 u82 82) u104 104),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u37 Z1911 37),(R (R Z7130 u98 98) u108 108),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2860,(R Z7555 u82 82),Z2860,Z2860⟩,Z4597⟩,⟨⟨Z1183,(R (R Z6902 u70 70) u74 74),Z1183,Z1183⟩,⟨Z2244,(R (R (R (R Z7219 u21 21) u74 74) u85 85) u104 104),Z2244,Z2244⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7648 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z5386⟩,⟨⟨(R u91 Z1422 91),(R (R Z6972 u70 70) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2447,(R Z7333 u98 98),Z2447,Z2447⟩,⟨Z3271,Z7791,Z3271,Z3271⟩,Z5673⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5749,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1507,(R (R Z6997 u70 70) u98 98),Z1507,Z1507⟩,⟨Z2553,Z7386,Z2553,Z2553⟩,⟨Z3314,(R Z7818 u108 108),Z3314,Z3314⟩⟩,⟨⟨Z679,(R (R Z6076 u70 70) u108 108),Z679,Z679⟩,⟨(R Z1735 u2 2),(R Z7074 u104 104),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2755,Z7486,Z2755,Z2755⟩,Z3694⟩,⟨⟨(R Z906 u2 2),(R (R Z6444 u21 21) u85 85),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u101 Z1997 101),(R Z7155 u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2887,(R (R Z7583 u21 21) u85 85),Z2887,Z2887⟩,Z5093⟩,⟨⟨Z1231,(R (R Z6922 u70 70) u98 98),Z1231,Z1231⟩,⟨Z2345,(R (R (R Z7250 u74 74) u98 98) u108 108),Z2345,Z2345⟩,⟨(R u121 Z3143 121),Z7674,(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z5467⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5775,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1539,(R (R Z7013 u70 70) u104 104),Z1539,Z1539⟩,⟨Z2627,(R (R (R Z7413 u21 21) u85 85) u98 98),Z2627,Z2627⟩,Z3415⟩,⟨⟨Z713,(R (R (R Z6182 u21 21) u74 74) u85 85),Z713,Z713⟩,⟨Z1824,(R Z7093 u82 82),Z1824,Z1824⟩,⟨Z2792,(R Z7503 u82 82),Z2792,Z2792⟩,Z3762⟩,⟨⟨(R u68 Z1025 68),(R Z6608 u104 104),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2128,(R (R Z7178 u74 74) u98 98),Z2128,Z2128⟩,⟨(R u121 Z2932 121),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z5148⟩,⟨⟨Z1346,(R Z6942 u70 70),Z1346,Z1346⟩,⟨Z2380,(R (R Z7272 u74 74) u108 108),Z2380,Z2380⟩,⟨Z3198,Z7728,Z3198,Z3198⟩,Z5540⟩⟩,⟨⟨⟨(R u27 Z518 27),Z5822,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1590 91),(R Z7029 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2659,(R Z7437 u108 108),Z2659,Z2659⟩,Z3510⟩,⟨⟨Z760,Z6304,Z760,Z760⟩,⟨(R u101 Z1889 101),(R Z7110 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2827,(R (R Z7540 u82 82) u104 104),Z2827,Z2827⟩,Z3854⟩,⟨⟨Z1136,(R Z6890 u70 70),Z1136,Z1136⟩,⟨Z2224,(R (R (R (R Z7202 u21 21) u74 74) u82 82) u85 85),Z2224,Z2224⟩,⟨(R u57 Z2953 57),(R (R Z7625 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z5294⟩,⟨⟨(R u91 Z1385 91),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,(R (R (R Z7307 u21 21) u82 82) u85 85),Z2435,Z2435⟩,⟨Z3258,(R Z7770 u104 104),Z3258,Z3258⟩,Z5618⟩⟩,⟨⟨⟨Z647,Z5870,Z647,Z647⟩,⟨Z1644,(R (R Z7046 u74 74) u108 108),Z1644,Z1644⟩,⟨Z2693,(R Z7462 u104 104),Z2693,Z2693⟩,Z3639⟩,⟨⟨Z807,(R Z6384 u82 82),Z807,Z807⟩,⟨(R u37 Z1915 37),(R Z7134 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2864,(R Z7563 u82 82),Z2864,Z2864⟩,Z4956⟩,⟨⟨(R Z1196 u85 85),(R (R Z6906 u70 70) u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2278 37),(R (R (R Z7225 u21 21) u74 74) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3069,(R Z7653 u108 108),Z3069,Z3069⟩,Z5408⟩,⟨⟨(R u91 Z1427 91),(R Z6976 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2452,Z7338,Z2452,Z2452⟩,⟨Z3275,(R (R Z7799 u104 104) u108 108),Z3275,Z3275⟩,Z5704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5717,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1489,(R (R Z6982 u70 70) u98 98),Z1489,Z1489⟩,⟨Z2465,Z7351,Z2465,Z2465⟩,⟨Z3281,(R Z7804 u104 104),Z3281,Z3281⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z6036 u70 70) u74 74),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1650,(R (R Z7055 u21 21) u85 85),Z1650,Z1650⟩,⟨Z2699,(R Z7469 u108 108),Z2699,Z2699⟩,Z3647⟩,⟨⟨Z819,(R (R (R Z6412 u21 21) u85 85) u98 98),Z819,Z819⟩,⟨(R u37 Z1960 37),Z7143,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2869,(R (R (R Z7571 u21 21) u85 85) u108 108),Z2869,Z2869⟩,Z5029⟩,⟨⟨Z1206,(R (R Z6911 u70 70) u74 74),Z1206,Z1206⟩,⟨(R u101 Z2304 101),(R (R Z7231 u74 74) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3099 u108 108),(R Z7661 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z5431⟩⟩,⟨⟨⟨Z300,Z5755,Z300,Z300⟩,⟨Z1515,(R (R Z7002 u70 70) u108 108),Z1515,Z1515⟩,⟨Z2568,(R (R (R Z7398 u21 21) u82 82) u85 85),Z2568,Z2568⟩,⟨Z3337,(R Z7825 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z685,(R Z6096 u70 70),Z685,Z685⟩,⟨Z1787,(R (R (R Z7082 u21 21) u82 82) u85 85),Z1787,Z1787⟩,⟨Z2766,(R (R (R (R Z7491 u21 21) u82 82) u85 85) u98 98),Z2766,Z2766⟩,Z3729⟩,⟨⟨(R u27 Z941 27),Z6510,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2028,Z7162,Z2028,Z2028⟩,⟨Z2896,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),Z2896,Z2896⟩,Z5101⟩,⟨⟨Z1242,(R Z6928 u70 70),Z1242,Z1242⟩,⟨Z2355,(R (R Z7258 u74 74) u108 108),Z2355,Z2355⟩,⟨Z3172,Z7683,Z3172,Z3172⟩,Z5473⟩⟩,⟨⟨⟨(R u8 Z369 8),Z5783,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1550,(R (R Z7018 u70 70) u108 108),Z1550,Z1550⟩,⟨Z2642,(R (R Z7418 u21 21) u85 85),Z2642,Z2642⟩,Z3441⟩,⟨⟨Z724,(R (R Z6208 u74 74) u108 108),Z724,Z724⟩,⟨Z1835,(R (R Z7098 u21 21) u85 85),Z1835,Z1835⟩,⟨Z2802,(R (R Z7512 u82 82) u98 98),Z2802,Z2802⟩,Z3811⟩,⟨⟨Z1095,(R Z6632 u108 108),Z1095,Z1095⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z7186 u74 74),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2937 121),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z5154⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R (R Z6948 u70 70) u82 82),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2392,(R Z7287 u74 74),Z2392,Z2392⟩,⟨Z3205,(R (R Z7743 u98 98) u104 104),Z3205,Z3205⟩,Z5582⟩⟩,⟨⟨⟨Z565,Z5848,Z565,Z565⟩,⟨(R u91 Z1598 91),(R Z7034 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2664,(R (R Z7445 u98 98) u104 104),Z2664,Z2664⟩,Z3604⟩,⟨⟨Z770,Z6336,Z770,Z770⟩,⟨(R u101 Z1901 101),Z7115,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,(R (R Z7545 u82 82) u104 104),Z2841,Z2841⟩,Z3868⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z6895 u70 70),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2233,(R (R (R Z7208 u74 74) u82 82) u108 108),Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R Z7633 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z5366⟩,⟨⟨(R u91 Z1393 91),(R (R (R (R Z6964 u21 21) u70 70) u85 85) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2440,(R (R Z7321 u21 21) u85 85),Z2440,Z2440⟩,⟨Z3264,(R Z7776 u108 108),Z3264,Z3264⟩,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5734,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1498 u85 85),(R Z6989 u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7370 u104 104) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3297,(R Z7808 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z672,(R Z6054 u70 70),Z672,Z672⟩,⟨Z1655,(R Z7060 u104 104),Z1655,Z1655⟩,⟨(R u37 Z2708 37),(R Z7473 u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3665⟩,⟨⟨(R Z827 u72 72),(R (R (R Z6422 u21 21) u85 85) u108 108),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1970 37),(R Z7148 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2873,(R (R Z7575 u21 21) u85 85),Z2873,Z2873⟩,Z5073⟩,⟨⟨(R u8 Z1215 8),(R (R Z6915 u70 70) u74 74),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z2317 101),(R Z7236 u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3103 u108 108),(R Z7665 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩,Z5443⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z5762,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z1526,(R Z7006 u70 70),Z1526,Z1526⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7404 u82 82) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3375,(R Z7831 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z689,Z6124,Z689,Z689⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7086 u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2776,(R (R (R Z7495 u21 21) u82 82) u85 85),Z2776,Z2776⟩,Z3746⟩,⟨⟨Z989,(R Z6570 u104 104),Z989,Z989⟩,⟨Z2032,Z7168,Z2032,Z2032⟩,⟨(R Z2906 u104 104),(R (R (R Z7594 u21 21) u85 85) u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z5117⟩,⟨⟨(R Z1251 u72 72),(R (R (R Z6933 u21 21) u70 70) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2371,(R (R (R Z7265 u74 74) u104 104) u108 108),Z2371,Z2371⟩,⟨Z3181,(R Z7693 u98 98),Z3181,Z3181⟩,Z5488⟩⟩,⟨⟨⟨Z471,Z5796,Z471,Z471⟩,⟨(R u27 Z1558 27),(R Z7022 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2648,(R (R Z7422 u21 21) u85 85),Z2648,Z2648⟩,Z3447⟩,⟨⟨Z752,(R (R Z6244 u21 21) u85 85),Z752,Z752⟩,⟨(R u37 Z1875 37),(R (R Z7102 u21 21) u85 85),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2806,(R (R Z7525 u82 82) u98 98),Z2806,Z2806⟩,Z3818⟩,⟨⟨Z1109,Z6678,Z1109,Z1109⟩,⟨Z2207,(R Z7191 u74 74),Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R (R (R Z7616 u21 21) u85 85) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z5174⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z6952 u70 70) u82 82) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,(R Z7291 u74 74),Z2406,Z2406⟩,⟨Z3211,(R (R Z7747 u98 98) u104 104),Z3211,Z3211⟩,Z5601⟩⟩,⟨⟨⟨(R u68 Z596 68),Z5852,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1629,(R Z7038 u74 74),Z1629,Z1629⟩,⟨Z2668,(R Z7454 u108 108),Z2668,Z2668⟩,Z3616⟩,⟨⟨Z784,(R Z6366 u82 82),Z784,Z784⟩,⟨(R u37 Z1908 37),Z7122,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2856,(R (R Z7549 u82 82) u108 108),Z2856,Z2856⟩,Z3881⟩,⟨⟨Z1180,(R Z6899 u70 70),Z1180,Z1180⟩,⟨Z2238,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2238,Z2238⟩,⟨(R u121 Z2982 121),(R (R Z7645 u98 98) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z5378⟩,⟨⟨(R u27 Z1401 27),(R (R (R Z6968 u21 21) u70 70) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,(R (R Z7327 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3268,(R Z7780 u108 108),Z3268,Z3268⟩,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z5741,(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨Z1503,(R (R (R Z6994 u70 70) u98 98) u108 108),Z1503,Z1503⟩,⟨(R u121 Z2525 121),(R Z7375 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3311,(R Z7813 u104 104),Z3311,Z3311⟩⟩,⟨⟨Z676,(R (R Z6070 u70 70) u104 104),Z676,Z676⟩,⟨Z1726,(R (R Z7069 u21 21) u85 85),Z1726,Z1726⟩,⟨(R u101 Z2734 101),Z7480,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3690⟩,⟨⟨Z894,(R (R Z6436 u21 21) u85 85),Z894,Z894⟩,⟨(R u37 Z1974 37),(R Z7152 u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2878,(R (R Z7579 u21 21) u85 85),Z2878,Z2878⟩,Z5089⟩,⟨⟨(R u8 Z1221 8),(R (R (R Z6919 u21 21) u70 70) u85 85),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2332,(R Z7246 u74 74),Z2332,Z2332⟩,⟨(R u121 Z3137 121),(R Z7670 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z5457⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5768,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1534,(R (R Z7010 u70 70) u104 104),Z1534,Z1534⟩,⟨Z2621,(R Z7410 u82 82),Z2621,Z2621⟩,⟨Z3382,Z7848,Z3382,Z3382⟩⟩,⟨⟨Z700,(R Z6140 u104 104),Z700,Z700⟩,⟨Z1820,(R Z7090 u82 82),Z1820,Z1820⟩,⟨Z2781,(R (R (R Z7499 u21 21) u82 82) u85 85),Z2781,Z2781⟩,Z3754⟩,⟨⟨(R Z1014 u4 4),(R (R Z6602 u104 104) u108 108),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u121 Z2102 121),(R (R (R Z7175 u21 21) u74 74) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R (R (R Z7598 u21 21) u85 85) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z5138⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6939 u70 70) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2377,(R (R Z7269 u74 74) u104 104),Z2377,Z2377⟩,⟨Z3195,(R Z7712 u108 108),Z3195,Z3195⟩,Z5495⟩⟩,⟨⟨⟨(R Z481 u2 2),Z5803,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1584 91),(R Z7026 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2654,Z7430,Z2654,Z2654⟩,Z3489⟩,⟨⟨Z757,(R Z6296 u82 82),Z757,Z757⟩,⟨(R u37 Z1880 37),(R (R Z7106 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2815,(R Z7533 u82 82),Z2815,Z2815⟩,Z3824⟩,⟨⟨Z1113,(R (R Z6887 u70 70) u82 82),Z1113,Z1113⟩,⟨(R Z2220 u108 108),(R Z7196 u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z5213⟩,⟨⟨(R u91 Z1382 91),(R (R Z6956 u70 70) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z7296,Z2427,Z2427⟩,⟨Z3246,(R Z7762 u98 98),Z3246,Z3246⟩,Z5611⟩⟩,⟨⟨⟨Z634,Z5859,Z634,Z634⟩,⟨Z1641,(R Z7042 u74 74),Z1641,Z1641⟩,⟨Z2681,Z7459,Z2681,Z2681⟩,Z3633⟩,⟨⟨(R u8 Z797 8),(R (R Z6372 u82 82) u104 104),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1912 37),(R Z7131 u98 98),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2861,(R Z7558 u82 82),Z2861,Z2861⟩,Z4605⟩,⟨⟨Z1184,(R (R (R Z6903 u70 70) u74 74) u82 82),Z1184,Z1184⟩,⟨Z2245,(R (R (R (R Z7220 u21 21) u74 74) u85 85) u108 108),Z2245,Z2245⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7649 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z5403⟩,⟨⟨(R u91 Z1423 91),(R Z6973 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2448,Z7334,Z2448,Z2448⟩,⟨Z3272,Z7794,Z3272,Z3272⟩,Z5676⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5750,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1511,(R (R Z6998 u70 70) u98 98),Z1511,Z1511⟩,⟨Z2554,Z7392,Z2554,Z2554⟩,⟨Z3315,(R Z7819 u108 108),Z3315,Z3315⟩⟩,⟨⟨Z680,(R Z6088 u70 70),Z680,Z680⟩,⟨(R Z1736 u2 2),(R Z7075 u108 108),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2758,Z7487,Z2758,Z2758⟩,Z3696⟩,⟨⟨(R Z907 u2 2),(R Z6454 u98 98),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u101 Z1998 101),(R Z7156 u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2889,(R (R Z7585 u21 21) u85 85),Z2889,Z2889⟩,Z5094⟩,⟨⟨Z1232,(R (R Z6924 u70 70) u104 104),Z1232,Z1232⟩,⟨Z2350,(R (R Z7251 u74 74) u98 98),Z2350,Z2350⟩,⟨(R u121 Z3144 121),Z7676,(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z5468⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5776,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1546,(R (R Z7014 u70 70) u104 104),Z1546,Z1546⟩,⟨Z2630,(R (R Z7414 u21 21) u85 85),Z2630,Z2630⟩,Z3417⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R (R Z6184 u21 21) u74 74) u85 85),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1826,(R Z7094 u82 82),Z1826,Z1826⟩,⟨Z2797,(R (R Z7504 u82 82) u104 104),Z2797,Z2797⟩,Z3763⟩,⟨⟨(R u68 Z1032 68),(R Z6610 u104 104),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2130,(R (R Z7180 u74 74) u104 104),Z2130,Z2130⟩,⟨(R u121 Z2933 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z5149⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z6943 u70 70),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2381,(R (R Z7275 u74 74) u108 108),Z2381,Z2381⟩,⟨Z3199,(R (R Z7733 u98 98) u104 104),Z3199,Z3199⟩,Z5541⟩⟩,⟨⟨⟨(R u91 Z544 91),Z5834,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1591 91),(R Z7030 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2660,Z7438,Z2660,Z2660⟩,Z3512⟩,⟨⟨Z761,(R Z6318 u104 104),Z761,Z761⟩,⟨(R u101 Z1891 101),(R Z7111 u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2829,(R (R Z7541 u82 82) u104 104),Z2829,Z2829⟩,Z3860⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R Z6891 u70 70) u98 98),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2226,(R (R Z7203 u74 74) u82 82),Z2226,Z2226⟩,⟨(R u121 Z2973 121),(R (R Z7627 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z5303⟩,⟨⟨(R u91 Z1387 91),(R (R (R Z6960 u21 21) u70 70) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2436,(R Z7308 u82 82),Z2436,Z2436⟩,⟨Z3259,(R Z7771 u104 104),Z3259,Z3259⟩,Z5621⟩⟩,⟨⟨⟨Z648,Z5871,Z648,Z648⟩,⟨Z1646,(R Z7047 u74 74),Z1646,Z1646⟩,⟨Z2695,(R Z7463 u104 104),Z2695,Z2695⟩,Z3641⟩,⟨⟨Z809,(R Z6388 u82 82),Z809,Z809⟩,⟨(R u101 Z1939 101),(R Z7135 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2865,(R (R Z7567 u21 21) u85 85),Z2865,Z2865⟩,Z5017⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z6907 u70 70) u74 74) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2285 37),(R (R (R Z7226 u21 21) u74 74) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3075,Z7654,Z3075,Z3075⟩,Z5409⟩,⟨⟨(R u91 Z1429 91),(R Z6977 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2453,Z7339,Z2453,Z2453⟩,⟨Z3277,(R (R Z7800 u104 104) u108 108),Z3277,Z3277⟩,Z5710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1494 u85 85),(R Z6983 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2471,(R (R Z7354 u98 98) u104 104),Z2471,Z2471⟩,⟨Z3282,(R Z7805 u104 104),Z3282,Z3282⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6044 u70 70),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1651,Z7056,Z1651,Z1651⟩,⟨Z2700,(R Z7470 u108 108),Z2700,Z2700⟩,Z3649⟩,⟨⟨(R Z824 u72 72),(R (R Z6414 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1961 37),(R (R Z7145 u104 104) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2870,(R (R Z7572 u21 21) u85 85),Z2870,Z2870⟩,Z5033⟩,⟨⟨(R u8 Z1207 8),(R (R Z6912 u70 70) u74 74),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2307 101),(R Z7232 u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3100,(R Z7662 u104 104),Z3100,Z3100⟩,Z5432⟩⟩,⟨⟨⟨Z326,Z5756,Z326,Z326⟩,⟨Z1516,(R Z7003 u70 70),Z1516,Z1516⟩,⟨Z2578,(R Z7399 u82 82),Z2578,Z2578⟩,⟨Z3341,(R Z7826 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z686,(R (R Z6118 u21 21) u85 85),Z686,Z686⟩,⟨Z1788,(R Z7083 u82 82),Z1788,Z1788⟩,⟨Z2771,(R (R (R Z7492 u21 21) u82 82) u85 85),Z2771,Z2771⟩,Z3742⟩,⟨⟨(R u91 Z971 91),Z6512,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u8 Z2029 8),Z7163,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2898,(R (R (R (R Z7590 u21 21) u85 85) u98 98) u108 108),Z2898,Z2898⟩,Z5102⟩,⟨⟨Z1245,(R Z6930 u70 70),Z1245,Z1245⟩,⟨Z2358,(R Z7259 u74 74),Z2358,Z2358⟩,⟨Z3173,(R Z7688 u98 98),Z3173,Z3173⟩,Z5474⟩⟩,⟨⟨⟨(R u8 Z373 8),Z5785,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1551,(R (R Z7019 u70 70) u108 108),Z1551,Z1551⟩,⟨Z2645,(R (R Z7419 u21 21) u85 85),Z2645,Z2645⟩,Z3443⟩,⟨⟨Z728,(R Z6210 u74 74),Z728,Z728⟩,⟨(R u68 Z1854 68),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2803,(R Z7516 u82 82),Z2803,Z2803⟩,Z3813⟩,⟨⟨Z1106,(R Z6638 u108 108),Z1106,Z1106⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z7187 u74 74),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2938 121),(R (R (R Z7612 u21 21) u85 85) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z5157⟩,⟨⟨(R u27 Z1365 27),(R (R (R Z6949 u70 70) u82 82) u98 98),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2394,(R Z7288 u74 74),Z2394,Z2394⟩,⟨Z3206,(R (R Z7744 u98 98) u104 104),Z3206,Z3206⟩,Z5583⟩⟩,⟨⟨⟨Z578,Z5849,Z578,Z578⟩,⟨Z1606,(R Z7035 u70 70),Z1606,Z1606⟩,⟨Z2665,(R Z7449 u98 98),Z2665,Z2665⟩,Z3613⟩,⟨⟨Z773,(R (R (R Z6350 u21 21) u82 82) u85 85),Z773,Z773⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7116,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2853,(R (R Z7546 u82 82) u108 108),Z2853,Z2853⟩,Z3873⟩,⟨⟨Z1148,(R Z6896 u70 70),Z1148,Z1148⟩,⟨Z2234,(R (R Z7209 u74 74) u82 82),Z2234,Z2234⟩,⟨(R u121 Z2979 121),Z7638,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z5373⟩,⟨⟨(R u27 Z1396 27),(R (R (R Z6965 u21 21) u70 70) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2441,(R (R (R Z7322 u21 21) u85 85) u98 98),Z2441,Z2441⟩,⟨Z3265,(R Z7777 u108 108),Z3265,Z3265⟩,Z5637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1499 u85 85),(R Z6990 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7371 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3303,(R Z7810 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z673,(R Z6056 u70 70),Z673,Z673⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7061 u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),Z7474,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3666⟩,⟨⟨(R Z828 u72 72),(R (R (R Z6424 u21 21) u85 85) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1971 37),(R Z7149 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2875,(R (R Z7576 u21 21) u85 85),Z2875,Z2875⟩,Z5077⟩,⟨⟨(R u8 Z1217 8),(R (R Z6916 u70 70) u74 74),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z2320 101),(R (R Z7238 u74 74) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),(R Z7667 u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z5444⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z5763,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z1529,(R Z7007 u70 70),Z1529,Z1529⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z7406 u82 82),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3376,Z7836,Z3376,Z3376⟩⟩,⟨⟨Z690,(R Z6137 u104 104),Z690,Z690⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7087 u82 82) u104 104),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2777,(R (R (R Z7496 u21 21) u82 82) u85 85),Z2777,Z2777⟩,Z3749⟩,⟨⟨Z993,(R Z6572 u104 104),Z993,Z993⟩,⟨Z2086,Z7169,Z2086,Z2086⟩,⟨(R Z2908 u104 104),(R (R (R Z7595 u21 21) u85 85) u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z5120⟩,⟨⟨(R Z1252 u72 72),(R Z6934 u70 70),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2374,(R (R Z7266 u74 74) u104 104),Z2374,Z2374⟩,⟨Z3186,(R Z7698 u108 108),Z3186,Z3186⟩,Z5490⟩⟩,⟨⟨⟨Z475,Z5798,Z475,Z475⟩,⟨(R u27 Z1559 27),(R Z7023 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2649,(R Z7424 u98 98),Z2649,Z2649⟩,Z3449⟩,⟨⟨Z753,(R Z6262 u104 104),Z753,Z753⟩,⟨(R u37 Z1876 37),(R (R Z7103 u21 21) u85 85),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2807,(R (R Z7526 u82 82) u98 98),Z2807,Z2807⟩,Z3820⟩,⟨⟨Z1110,(R (R Z6884 u70 70) u74 74),Z1110,Z1110⟩,⟨Z2214,(R (R Z7192 u74 74) u98 98),Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R (R (R Z7617 u21 21) u85 85) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z5176⟩,⟨⟨(R u91 Z1379 91),(R (R Z6953 u70 70) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,(R Z7292 u74 74),Z2407,Z2407⟩,⟨Z3219,(R (R Z7751 u98 98) u108 108),Z3219,Z3219⟩,Z5602⟩⟩,⟨⟨⟨(R u68 Z608 68),Z5853,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1631,(R (R Z7039 u74 74) u82 82),Z1631,Z1631⟩,⟨Z2670,Z7455,Z2670,Z2670⟩,Z3617⟩,⟨⟨(R u8 Z785 8),(R Z6368 u82 82),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 Z1909 37),Z7126,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2857,(R (R Z7550 u82 82) u108 108),Z2857,Z2857⟩,Z4565⟩,⟨⟨Z1181,(R Z6900 u70 70),Z1181,Z1181⟩,⟨Z2239,(R (R (R Z7216 u21 21) u74 74) u85 85),Z2239,Z2239⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7646 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z5379⟩,⟨⟨(R u27 Z1403 27),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2445,(R (R Z7329 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3269,(R Z7781 u108 108),Z3269,Z3269⟩,Z5656⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5747,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1504,(R (R Z6995 u70 70) u98 98),Z1504,Z1504⟩,⟨Z2541,(R Z7376 u104 104),Z2541,Z2541⟩,⟨Z3312,(R Z7814 u104 104),Z3312,Z3312⟩⟩,⟨⟨Z677,(R (R Z6072 u70 70) u104 104),Z677,Z677⟩,⟨Z1733,Z7070,Z1733,Z1733⟩,⟨(R Z2748 u85 85),Z7482,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3691⟩,⟨⟨Z896,(R (R Z6440 u21 21) u85 85),Z896,Z896⟩,⟨(R u101 Z1995 101),(R Z7153 u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2879,(R (R (R Z7580 u21 21) u85 85) u104 104),Z2879,Z2879⟩,Z5090⟩,⟨⟨Z1228,(R Z6920 u70 70),Z1228,Z1228⟩,⟨Z2339,(R (R Z7248 u74 74) u98 98),Z2339,Z2339⟩,⟨(R u121 Z3138 121),(R Z7671 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z5462⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5770,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1535,(R (R Z7011 u70 70) u104 104),Z1535,Z1535⟩,⟨Z2623,(R (R Z7411 u21 21) u85 85),Z2623,Z2623⟩,Z3395⟩,⟨⟨Z701,(R Z6174 u74 74),Z701,Z701⟩,⟨Z1821,(R Z7091 u82 82),Z1821,Z1821⟩,⟨Z2786,(R (R (R Z7500 u21 21) u82 82) u85 85),Z2786,Z2786⟩,Z3756⟩,⟨⟨(R u68 Z1021 68),(R (R Z6604 u104 104) u108 108),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z7176 u74 74),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,⟨(R u121 Z2930 121),(R (R Z7602 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z5141⟩,⟨⟨Z1321,(R Z6940 u70 70),Z1321,Z1321⟩,⟨Z2378,(R (R Z7270 u74 74) u104 104),Z2378,Z2378⟩,⟨Z3196,Z7721,Z3196,Z3196⟩,Z5505⟩⟩,⟨⟨⟨(R Z484 u2 2),Z5819,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1585 91),(R Z7027 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2656,Z7431,Z2656,Z2656⟩,Z3491⟩,⟨⟨Z758,(R (R Z6298 u21 21) u85 85),Z758,Z758⟩,⟨(R u37 Z1885 37),(R Z7108 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2817,(R Z7536 u82 82),Z2817,Z2817⟩,Z3830⟩,⟨⟨Z1114,(R (R (R Z6888 u21 21) u70 70) u85 85),Z1114,Z1114⟩,⟨(R Z2221 u108 108),(R Z7198 u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7621 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z5272⟩,⟨⟨(R u91 Z1383 91),(R (R Z6957 u70 70) u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2429,Z7301,Z2429,Z2429⟩,⟨Z3247,(R Z7764 u98 98),Z3247,Z3247⟩,Z5613⟩⟩,⟨⟨⟨Z640,Z5863,Z640,Z640⟩,⟨Z1642,(R (R Z7043 u74 74) u98 98),Z1642,Z1642⟩,⟨Z2687,Z7460,Z2687,Z2687⟩,Z3635⟩,⟨⟨Z804,(R (R Z6376 u82 82) u108 108),Z804,Z804⟩,⟨(R u37 Z1913 37),(R Z7132 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2862,(R Z7559 u82 82),Z2862,Z2862⟩,Z4914⟩,⟨⟨Z1193,(R (R (R (R Z6904 u21 21) u70 70) u74 74) u85 85),Z1193,Z1193⟩,⟨Z2249,(R (R (R Z7223 u21 21) u74 74) u85 85),Z2249,Z2249⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7650 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z5404⟩,⟨⟨(R u91 Z1424 91),(R (R Z6974 u70 70) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,(R Z7335 u104 104),Z2449,Z2449⟩,⟨Z3273,(R (R Z7797 u104 104) u108 108),Z3273,Z3273⟩,Z5691⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5751,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1512,(R (R Z6999 u70 70) u98 98),Z1512,Z1512⟩,⟨Z2557,Z7395,Z2557,Z2557⟩,⟨Z3316,(R Z7820 u108 108),Z3316,Z3316⟩⟩,⟨⟨Z681,(R Z6090 u70 70),Z681,Z681⟩,⟨(R Z1737 u2 2),Z7076,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2760,Z7488,Z2760,Z2760⟩,Z3703⟩,⟨⟨(R Z908 u2 2),(R Z6456 u98 98),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u101 Z1999 101),(R Z7157 u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2890,(R (R Z7586 u21 21) u85 85),Z2890,Z2890⟩,Z5095⟩,⟨⟨Z1234,(R (R Z6925 u70 70) u108 108),Z1234,Z1234⟩,⟨Z2351,(R (R Z7252 u74 74) u98 98),Z2351,Z2351⟩,⟨(R u121 Z3149 121),Z7678,(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z5469⟩⟩,⟨⟨⟨(R u8 Z363 8),Z5778,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1547,(R (R Z7015 u70 70) u104 104),Z1547,Z1547⟩,⟨Z2632,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2632,Z2632⟩,Z3418⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z6202 u74 74) u104 104),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1829,(R (R Z7095 u21 21) u85 85),Z1829,Z1829⟩,⟨Z2798,(R (R Z7505 u82 82) u108 108),Z2798,Z2798⟩,Z3794⟩,⟨⟨Z1033,(R Z6614 u104 104),Z1033,Z1033⟩,⟨Z2132,(R (R Z7181 u74 74) u108 108),Z2132,Z2132⟩,⟨(R u121 Z2934 121),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z5150⟩,⟨⟨(R Z1355 u82 82),(R Z6944 u70 70),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2382,(R Z7279 u74 74),Z2382,Z2382⟩,⟨Z3200,(R (R Z7734 u98 98) u108 108),Z3200,Z3200⟩,Z5545⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5840,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1592 91),(R Z7031 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,Z7439,Z2661,Z2661⟩,Z3536⟩,⟨⟨Z764,(R Z6320 u104 104),Z764,Z764⟩,⟨(R u101 Z1892 101),Z7112,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2830,(R (R Z7542 u82 82) u104 104),Z2830,Z2830⟩,Z3861⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z6892 u70 70),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z2227,(R (R Z7204 u74 74) u82 82),Z2227,Z2227⟩,⟨(R u121 Z2974 121),(R (R Z7628 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z5316⟩,⟨⟨(R u91 Z1388 91),(R (R (R (R Z6961 u21 21) u70 70) u85 85) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,(R (R Z7312 u82 82) u104 104),Z2437,Z2437⟩,⟨Z3260,(R Z7773 u104 104),Z3260,Z3260⟩,Z5631⟩⟩,⟨⟨⟨Z660,Z5872,Z660,Z660⟩,⟨Z1647,(R Z7048 u74 74),Z1647,Z1647⟩,⟨Z2696,(R Z7464 u104 104),Z2696,Z2696⟩,Z3642⟩,⟨⟨Z810,(R Z6396 u82 82),Z810,Z810⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),(R Z7136 u98 98),(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2866,(R (R (R Z7568 u21 21) u85 85) u98 98),Z2866,Z2866⟩,Z5021⟩,⟨⟨(R Z1198 u85 85),(R (R Z6908 u70 70) u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2287 37),(R (R Z7228 u74 74) u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3076,Z7655,Z3076,Z3076⟩,Z5412⟩,⟨⟨(R u91 Z1430 91),(R Z6978 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,(R Z7343 u98 98),Z2455,Z2455⟩,⟨Z3278,(R (R Z7801 u104 104) u108 108),Z3278,Z3278⟩,Z5711⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5719,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z1495 u85 85),(R Z6986 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2477,(R Z7362 u104 104),Z2477,Z2477⟩,⟨Z3283,(R Z7806 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z6050 u21 21) u70 70) u85 85),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1652,Z7057,Z1652,Z1652⟩,⟨(R u37 Z2703 37),(R Z7471 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3661⟩,⟨⟨(R Z825 u72 72),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1962 37),(R Z7146 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2871,(R (R Z7573 u21 21) u85 85),Z2871,Z2871⟩,Z5039⟩,⟨⟨(R u8 Z1209 8),(R (R Z6913 u70 70) u74 74),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2310 101),(R Z7233 u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),(R Z7663 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z5433⟩⟩,⟨⟨⟨Z346,Z5757,Z346,Z346⟩,⟨Z1518,(R Z7004 u70 70),Z1518,Z1518⟩,⟨(R (R Z2590 u82 82) u98 98),(R Z7402 u82 82),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3372,(R Z7827 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z687,(R (R Z6120 u21 21) u85 85),Z687,Z687⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7084 u82 82),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2774,(R (R (R (R Z7493 u21 21) u82 82) u85 85) u104 104),Z2774,Z2774⟩,Z3743⟩,⟨⟨(R u91 Z980 91),(R (R Z6538 u98 98) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u8 Z2030 8),Z7165,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2900,(R (R (R Z7592 u21 21) u85 85) u98 98),Z2900,Z2900⟩,Z5105⟩,⟨⟨(R Z1248 u72 72),(R Z6931 u70 70),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2361,(R Z7261 u74 74),Z2361,Z2361⟩,⟨Z3174,(R Z7691 u98 98),Z3174,Z3174⟩,Z5481⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z5789,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1552,(R (R Z7020 u70 70) u108 108),Z1552,Z1552⟩,⟨Z2646,(R (R Z7420 u21 21) u85 85),Z2646,Z2646⟩,Z3445⟩,⟨⟨Z739,(R Z6222 u74 74),Z739,Z739⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z7100 u21 21) u85 85) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2804,(R (R (R Z7523 u82 82) u98 98) u104 104),Z2804,Z2804⟩,Z3816⟩,⟨⟨Z1107,(R Z6640 u108 108),Z1107,Z1107⟩,⟨Z2170,(R (R Z7188 u74 74) u82 82),Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R (R (R Z7613 u21 21) u85 85) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z5158⟩,⟨⟨(R u27 Z1372 27),(R (R Z6950 u70 70) u82 82),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2403,(R Z7289 u74 74),Z2403,Z2403⟩,⟨Z3208,(R (R Z7745 u98 98) u104 104),Z3208,Z3208⟩,Z5591⟩⟩,⟨⟨⟨(R Z586 u4 4),Z5850,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1621,(R Z7036 u70 70),Z1621,Z1621⟩,⟨Z2666,(R Z7450 u98 98),Z2666,Z2666⟩,Z3614⟩,⟨⟨Z776,(R (R (R Z6352 u21 21) u82 82) u85 85),Z776,Z776⟩,⟨(R u37 Z1906 37),(R Z7118 u98 98),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2854,(R (R Z7547 u82 82) u108 108),Z2854,Z2854⟩,Z3875⟩,⟨⟨Z1158,(R Z6897 u70 70),Z1158,Z1158⟩,⟨Z2235,(R (R Z7210 u74 74) u82 82),Z2235,Z2235⟩,⟨(R u121 Z2980 121),(R Z7643 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z5376⟩,⟨⟨(R u27 Z1399 27),(R (R (R Z6966 u21 21) u70 70) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2442,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2442,Z2442⟩,⟨Z3266,(R Z7778 u108 108),Z3266,Z3266⟩,Z5641⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z5736,(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨Z1500,(R (R Z6992 u70 70) u98 98),Z1500,Z1500⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7372 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3306,(R Z7811 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z674,(R (R Z6062 u70 70) u98 98),Z674,Z674⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7062,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),Z7478,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3668⟩,⟨⟨(R Z829 u72 72),(R (R Z6432 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1972 37),(R Z7150 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2876,(R (R Z7577 u21 21) u85 85),Z2876,Z2876⟩,Z5078⟩,⟨⟨(R u8 Z1218 8),(R Z6917 u70 70),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2322 101),(R Z7242 u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R Z7668 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z5452⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z5764,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1530,(R Z7008 u70 70),Z1530,Z1530⟩,⟨Z2594,(R Z7408 u82 82),Z2594,Z2594⟩,⟨Z3378,Z7846,Z3378,Z3378⟩⟩,⟨⟨Z691,(R Z6138 u104 104),Z691,Z691⟩,⟨Z1818,(R (R Z7088 u82 82) u108 108),Z1818,Z1818⟩,⟨Z2778,(R (R (R Z7497 u21 21) u82 82) u85 85),Z2778,Z2778⟩,Z3750⟩,⟨⟨Z1002,(R Z6574 u108 108),Z1002,Z1002⟩,⟨(R u121 Z2093 121),(R Z7173 u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2910 u104 104),(R (R (R Z7596 u21 21) u85 85) u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z5123⟩,⟨⟨(R Z1253 u72 72),(R (R Z6936 u70 70) u98 98),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2375,(R (R Z7267 u74 74) u104 104),Z2375,Z2375⟩,⟨Z3187,Z7701,Z3187,Z3187⟩,Z5491⟩⟩,⟨⟨⟨Z478,Z5799,Z478,Z478⟩,⟨(R u27 Z1565 27),(R Z7024 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2651,(R Z7426 u104 104),Z2651,Z2651⟩,Z3452⟩,⟨⟨Z754,(R Z6268 u108 108),Z754,Z754⟩,⟨(R u37 Z1878 37),(R (R Z7104 u21 21) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2808,(R (R Z7530 u82 82) u98 98),Z2808,Z2808⟩,Z3822⟩,⟨⟨Z1111,(R Z6885 u70 70),Z1111,Z1111⟩,⟨(R Z2217 u108 108),(R (R Z7194 u74 74) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z5177⟩,⟨⟨(R u91 Z1380 91),(R (R Z6954 u70 70) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,(R Z7293 u82 82),Z2415,Z2415⟩,⟨Z3240,(R (R Z7753 u98 98) u108 108),Z3240,Z3240⟩,Z5604⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),Z5854,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1634,(R (R (R Z7040 u21 21) u74 74) u85 85),Z1634,Z1634⟩,⟨Z2673,Z7456,Z2673,Z2673⟩,Z3618⟩,⟨⟨(R u8 Z792 8),(R (R Z6369 u82 82) u104 104),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u37 Z1910 37),(R (R Z7129 u98 98) u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2859,(R Z7554 u82 82),Z2859,Z2859⟩,Z4593⟩,⟨⟨Z1182,(R (R Z6901 u70 70) u74 74),Z1182,Z1182⟩,⟨Z2242,(R (R (R (R Z7217 u21 21) u74 74) u85 85) u98 98),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7647 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z5383⟩,⟨⟨(R u91 Z1421 91),(R (R (R Z6970 u21 21) u70 70) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2446,(R (R Z7330 u21 21) u85 85),Z2446,Z2446⟩,⟨Z3270,Z7789,Z3270,Z3270⟩,Z5659⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),Z5748,(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨Z1506,(R (R Z6996 u70 70) u98 98),Z1506,Z1506⟩,⟨Z2547,(R Z7380 u108 108),Z2547,Z2547⟩,⟨Z3313,(R Z7817 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z678,(R (R Z6074 u70 70) u108 108),Z678,Z678⟩,⟨(R Z1734 u2 2),(R Z7072 u98 98),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2753,Z7483,Z2753,Z2753⟩,Z3692⟩,⟨⟨Z898,(R (R Z6442 u21 21) u85 85),Z898,Z898⟩,⟨(R u101 Z1996 101),(R Z7154 u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2886,(R (R (R Z7581 u21 21) u85 85) u108 108),Z2886,Z2886⟩,Z5091⟩,⟨⟨Z1229,(R Z6921 u70 70),Z1229,Z1229⟩,⟨Z2342,(R (R (R Z7249 u74 74) u98 98) u104 104),Z2342,Z2342⟩,⟨(R u121 Z3142 121),Z7673,(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z5466⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5774,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1538,(R (R Z7012 u70 70) u104 104),Z1538,Z1538⟩,⟨Z2626,(R (R Z7412 u21 21) u85 85),Z2626,Z2626⟩,Z3412⟩,⟨⟨Z707,(R (R Z6180 u74 74) u82 82),Z707,Z707⟩,⟨Z1823,(R Z7092 u82 82),Z1823,Z1823⟩,⟨Z2788,(R (R Z7502 u82 82) u98 98),Z2788,Z2788⟩,Z3757⟩,⟨⟨Z1022,(R Z6606 u104 104),Z1022,Z1022⟩,⟨Z2117,(R Z7177 u74 74),Z2117,Z2117⟩,⟨(R u121 Z2931 121),(R (R (R (R Z7605 u21 21) u85 85) u104 104) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z5144⟩,⟨⟨Z1324,(R Z6941 u70 70),Z1324,Z1324⟩,⟨Z2379,(R (R Z7271 u74 74) u104 104),Z2379,Z2379⟩,⟨Z3197,Z7725,Z3197,Z3197⟩,Z5535⟩⟩,⟨⟨⟨(R Z485 u2 2),Z5820,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1586 91),(R Z7028 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2658,Z7432,Z2658,Z2658⟩,Z3495⟩,⟨⟨Z759,(R (R Z6300 u21 21) u85 85),Z759,Z759⟩,⟨(R u37 Z1888 37),Z7109,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2824,(R (R (R Z7539 u82 82) u104 104) u108 108),Z2824,Z2824⟩,Z3833⟩,⟨⟨Z1115,(R Z6889 u70 70),Z1115,Z1115⟩,⟨Z2222,(R Z7199 u74 74),Z2222,Z2222⟩,⟨(R u57 Z2949 57),(R (R Z7622 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z5273⟩,⟨⟨(R u91 Z1384 91),(R (R Z6958 u70 70) u82 82),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2432,Z7303,Z2432,Z2432⟩,⟨Z3257,(R (R Z7769 u104 104) u108 108),Z3257,Z3257⟩,Z5616⟩⟩,⟨⟨⟨Z643,Z5869,Z643,Z643⟩,⟨Z1643,(R (R Z7045 u74 74) u104 104),Z1643,Z1643⟩,⟨Z2688,(R (R Z7461 u104 104) u108 108),Z2688,Z2688⟩,Z3637⟩,⟨⟨Z806,(R Z6382 u82 82),Z806,Z806⟩,⟨(R u37 Z1914 37),(R Z7133 u98 98),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2863,(R Z7562 u82 82),Z2863,Z2863⟩,Z4917⟩,⟨⟨Z1194,(R (R Z6905 u70 70) u74 74),Z1194,Z1194⟩,⟨Z2276,(R (R (R Z7224 u21 21) u74 74) u85 85),Z2276,Z2276⟩,⟨Z3052,(R Z7652 u104 104),Z3052,Z3052⟩,Z5405⟩,⟨⟨(R u91 Z1426 91),(R (R Z6975 u70 70) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,Z7337,Z2451,Z2451⟩,⟨Z3274,(R (R Z7798 u104 104) u108 108),Z3274,Z3274⟩,Z5703⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),Z5752,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1513,(R (R Z7000 u70 70) u98 98),Z1513,Z1513⟩,⟨Z2558,Z7396,Z2558,Z2558⟩,⟨Z3317,(R Z7822 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z682,(R Z6092 u70 70),Z682,Z682⟩,⟨Z1765,Z7077,Z1765,Z1765⟩,⟨Z2762,(R (R (R Z7489 u21 21) u82 82) u85 85),Z2762,Z2762⟩,Z3726⟩,⟨⟨(R Z909 u2 2),(R Z6462 u104 104),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u101 Z2000 101),Z7158,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2892,(R (R Z7587 u21 21) u85 85),Z2892,Z2892⟩,Z5098⟩,⟨⟨Z1236,(R Z6926 u70 70),Z1236,Z1236⟩,⟨Z2353,(R (R Z7256 u74 74) u98 98),Z2353,Z2353⟩,⟨(R u121 Z3150 121),Z7680,(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z5470⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5779,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1548,(R (R Z7016 u70 70) u108 108),Z1548,Z1548⟩,⟨Z2639,(R (R (R Z7416 u21 21) u85 85) u108 108),Z2639,Z2639⟩,Z3433⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z6204 u74 74) u104 104),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1830,(R (R Z7096 u21 21) u85 85),Z1830,Z1830⟩,⟨Z2800,(R Z7506 u82 82),Z2800,Z2800⟩,Z3799⟩,⟨⟨(R u68 Z1034 68),(R Z6618 u104 104),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2135,(R Z7182 u74 74),Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z5151⟩,⟨⟨(R Z1356 u74 74),(R (R (R (R Z6946 u21 21) u70 70) u82 82) u85 85),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2388,(R Z7281 u74 74),Z2388,Z2388⟩,⟨Z3201,(R (R (R Z7741 u98 98) u104 104) u108 108),Z3201,Z3201⟩,Z5555⟩⟩,⟨⟨⟨(R u91 Z557 91),Z5843,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),(R Z7032 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2662,Z7440,Z2662,Z2662⟩,Z3578⟩,⟨⟨Z765,(R Z6322 u108 108),Z765,Z765⟩,⟨(R u101 Z1895 101),Z7113,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2831,(R (R Z7543 u82 82) u104 104),Z2831,Z2831⟩,Z3862⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6893 u70 70) u104 104),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2229,(R (R Z7206 u74 74) u82 82),Z2229,Z2229⟩,⟨(R u121 Z2975 121),(R (R Z7629 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z5317⟩,⟨⟨(R u91 Z1390 91),(R (R (R Z6962 u21 21) u70 70) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,(R Z7314 u82 82),Z2438,Z2438⟩,⟨Z3262,(R Z7774 u104 104),Z3262,Z3262⟩,Z5632⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R Z6030 u70 70),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1648,(R Z7052 u74 74),Z1648,Z1648⟩,⟨Z2697,(R Z7465 u104 104),Z2697,Z2697⟩,Z3644⟩,⟨⟨Z813,(R (R Z6402 u21 21) u85 85),Z813,Z813⟩,⟨Z1958,(R Z7137 u104 104),Z1958,Z1958⟩,⟨Z2867,(R (R Z7569 u21 21) u85 85),Z2867,Z2867⟩,Z5022⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z6909 u70 70) u74 74) u104 104),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2290 37),(R Z7229 u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3089,Z7656,Z3089,Z3089⟩,Z5414⟩,⟨⟨Z1446,(R Z6979 u70 70),Z1446,Z1446⟩,⟨Z2458,(R Z7346 u108 108),Z2458,Z2458⟩,⟨Z3279,(R (R Z7802 u104 104) u108 108),Z3279,Z3279⟩,Z5712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24999 ok24999)
